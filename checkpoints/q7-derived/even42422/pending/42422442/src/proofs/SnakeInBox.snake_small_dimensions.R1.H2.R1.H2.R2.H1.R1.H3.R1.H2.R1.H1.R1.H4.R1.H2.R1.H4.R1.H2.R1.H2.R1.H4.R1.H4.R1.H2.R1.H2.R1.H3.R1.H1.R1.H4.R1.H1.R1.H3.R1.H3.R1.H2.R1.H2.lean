import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s36089 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 139654890193088) (lf 134156391448686) (lf 90117)) (node (lf 128104447402149) (lf 12214362166) (lf 128104447402149) (lf 128104447402149)) (node (lf 12027736542807803314182) (lf 9150548925446248644652) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852597349) (lf 16846225512) (lf 7852597349) (lf 7852597349))) (node (node (lf 7305658333200028598407) (lf 3277107) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071961176664227982) (lf 16644333688) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 44535388872717) (lf 9298023803242437673012) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726059) (lf 7674728314962298044424) (lf 15906726059) (lf 15906726059))) (node (node (lf 10134659219) (lf 3408241) (lf 10134659219) (lf 10134659219)) (node (lf 135801968418967) (lf 8264952079822667284510) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426915254343) (lf 9150503900445091135552) (lf 65426915254343) (lf 65426915254343)) (node (lf 68727597867109) (lf 91269397528596) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1843359) (lf 1008913530189774888) (lf 1843359) (lf 1843359)) (node (lf 16980123837) (lf 9371810772940340330536) (lf 16980123837) (lf 16980123837)) (node (lf 8389402717) (lf 9298276029010826690656) (lf 8389402717) (lf 8389402717)) (node (lf 1693419988264583272) (lf 129753378816036) (lf 1693419988264583272) (lf 1693419988264583272)))) (node (node (node (lf 1335435) (lf 3482023) (lf 1062968271664152664) (lf 1335435)) (node (lf 7181033515) (lf 963875884313002048) (lf 7181033515) (lf 7181033515)) (node (lf 48933703852103) (lf 7527091332868290822190) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443547845) (lf 972885282054144068) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476770955) (lf 3473729) (lf 11476770955) (lf 11476770955)) (node (lf 1482805) (lf 1117015865977405536) (lf 1482805) (lf 1482805)) (node (lf 121509793800333) (lf 138550545711156) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127639725) (lf 6051207673089068548108) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 2080563219) (lf 3375485) (lf 2080563219) (lf 2080563219)) (node (lf 136901614297257) (lf 9298023791147809767454) (lf 136901614297257) (lf 136901614297257)) (node (lf 8191327264458147414166) (lf 9150503904843137646664) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980582645) (lf 8560172037099036901396) (lf 16980582645) (lf 16980582645))) (node (node (lf 88255274378863047984037892) (lf 1008900880973791267) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575607) (lf 9371909852132142661672) (lf 12953575607) (lf 12953575607)) (node (lf 6376054815) (lf 1044920334828765192) (lf 6376054815) (lf 6376054815)) (node (lf 136905641238745) (lf 9076770951952484466724) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 9463472261) (lf 3408153) (lf 8560262135479863541828) (lf 9463472261)) (node (lf 95119232770189) (lf 13422362691) (lf 95119232770189) (lf 95119232770189)) (node (lf 99135754527527676485877828) (lf 9298059828740921819182) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257863) (lf 1130537662727225452) (lf 15638257863) (lf 15638257863))) (node (node (lf 11610988677) (lf 3391821) (lf 11610988677) (lf 11610988677)) (node (lf 134702591025317) (lf 7895963155152276619294) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101206733) (lf 9371810780636921724982) (lf 15101206733) (lf 15101206733)) (node (lf 8523735087) (lf 7969876222341210996748) (lf 8523735087) (lf 8523735087))) (node (node (lf 963857191810515078) (lf 109962102112323) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1007679) (lf 138549069316126) (lf 1007679) (lf 1007679)) (node (lf 14564384969) (lf 9372081006510169096264) (lf 14564384969) (lf 14564384969)) (node (lf 65428660084791) (lf 114359276273686) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1368103) (lf 1008901984982138926) (lf 1368103) (lf 1368103)) (node (lf 21475369022) (lf 9297969755648862617644) (lf 21475369022) (lf 21475369022)) (node (lf 15101321425) (lf 101165472841748) (lf 15101321425) (lf 15101321425)) (node (lf 14020088513050675347548) (lf 15570763880) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1543626759) (lf 3227941) (lf 1543626759) (lf 1543626759)) (node (lf 61026049777679) (lf 1008918477656555596) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595131529) (lf 9298167915131978907694) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835915945) (lf 9002758780282980319240) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11745353871) (lf 3440993) (lf 11745353871) (lf 11745353871)) (node (lf 65424633159703) (lf 6715398556030482104350) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443400341) (lf 8265105215404137693238) (lf 16443400341) (lf 16443400341)) (node (lf 202317522370640) (lf 9076536752677232869390) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 156134677839884) (lf 10603749406) (lf 156134677839884) (lf 156134677839884)) (node (lf 2056363) (lf 9371720700947792756776) (lf 2056363) (lf 2056363)) (node (lf 1810643) (lf 123159664394326) (lf 1810643) (lf 1810643)) (node (lf 135805995245751) (lf 7674737329858134196246) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 127005338427527) (lf 1008905279020367907) (lf 127005338427527) (lf 127005338427527)) (node (lf 1613893) (lf 109962706092076) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 101166211096614) (lf 1925349) (lf 1925349)) (node (lf 17114783983) (lf 134153707094086) (lf 17114783983) (lf 17114783983))))) (node (node (node (node (lf 548875) (lf 138555109933248) (lf 1044942878038360132) (lf 548875)) (node (lf 101716168319113) (lf 1135007172595253302) (lf 101716168319113) (lf 101716168319113)) (node (lf 118210990497927) (lf 9298167914032467279916) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315693637) (lf 16846274670) (lf 7315693637) (lf 7315693637))) (node (node (lf 4899282953) (lf 3359031) (lf 4899282953) (lf 4899282953)) (node (lf 3557187603) (lf 16912449603) (lf 3557187603) (lf 3557187603)) (node (lf 100344237589254090412032012) (lf 8265042163909842763828) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9224444023324234301610) (lf 7674737322161552801800) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14161207443) (lf 3228021) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 7379517371482252951582) (lf 135801968320663) (lf 135801968320663)) (node (lf 103366625961301253300994070) (lf 123158187999296) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13724936103172250681444) (lf 108861583835156) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 303139) (lf 810742501865848876) (lf 303139) (lf 303139)) (node (lf 1135012671898681516) (lf 8265042157312772997160) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1024093) (lf 1269883) (lf 1024093) (lf 1024093)) (node (lf 16712130805) (lf 882806693040783396) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 7158066364012550996100) (lf 3178761) (lf 1099005864776204392) (lf 7158066364012550996100)) (node (lf 15772000427) (lf 1116998271643877440) (lf 15772000427) (lf 15772000427)) (node (lf 48933166964745) (lf 9297978763947629002798) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892455) (lf 1130517868967493702) (lf 1892455) (lf 1892455))) (node (node (lf 13624500363) (lf 3178821) (lf 13624500363) (lf 13624500363)) (node (lf 11363464594523139899412) (lf 1135043456478969976) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 8707800064226900869260) (lf 9298122882434240004148) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307497500845) (lf 828752500785184780) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5838921751) (lf 3473789) (lf 5838921751) (lf 5838921751)) (node (lf 136902151184553) (lf 9150485867354883948574) (lf 136902151184553) (lf 136902151184553)) (node (lf 9076798001593970114710) (lf 123158724870216) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114357) (lf 8560226080294565445652) (lf 16712114357) (lf 16712114357))) (node (node (lf 95119098552453) (lf 1135001675037114412) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819292335) (lf 6715398563727063498796) (lf 12819292335) (lf 12819292335)) (node (lf 17114587351) (lf 1130493675819008012) (lf 17114587351) (lf 17114587351)) (node (lf 16712016057) (lf 114360350015526) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 10000375941) (lf 3391773) (lf 8781587036667273412678) (lf 10000375941)) (node (lf 130303739076749) (lf 1117002671837872200) (lf 130303739076749) (lf 130303739076749)) (node (lf 110514274869385) (lf 8265060175009817395246) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911015) (lf 9076437670186895654920) (lf 16040911015) (lf 16040911015))) (node (node (lf 918828891447050372) (lf 3359063) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702859460757) (lf 6420241643651337650206) (lf 134702859460757) (lf 134702859460757)) (node (lf 7718232147) (lf 9371846809433940754486) (lf 7718232147) (lf 7718232147)) (node (lf 139654017663206) (lf 8707836057283482812428) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 7896026205551422750854) (lf 878296495940796446) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548467) (lf 9298122870339612098590) (lf 1548467) (lf 1548467)) (node (lf 15101272265) (lf 138552156323916) (lf 15101272265) (lf 15101272265)) (node (lf 113039213253971786519593046) (lf 130851950936086) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 56628003266567) (lf 1144021519413788718) (lf 56628003266567) (lf 56628003266567)) (node (lf 12953559225) (lf 100067101294636) (lf 12953559225) (lf 12953559225)) (node (lf 1843421) (lf 16845553686) (lf 1843421) (lf 1843421)) (node (lf 114852565098911132447113276) (lf 16510287990) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4764917767) (lf 3162407) (lf 4764917767) (lf 4764917767)) (node (lf 11142328842320922066958) (lf 1135019267223158860) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8560262142083443769540) (lf 9372080992216517935150) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108474212521) (lf 114358336749576) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9597722761) (lf 3539297) (lf 9597722761) (lf 9597722761)) (node (lf 11437512780695877238806) (lf 95668115193886) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14564237461) (lf 9298167919530025418806) (lf 14564237461) (lf 14564237461)) (node (lf 7986913395) (lf 118756785979406) (lf 7986913395) (lf 7986913395))) (node (node (lf 1302559) (lf 1134996726899245086) (lf 1302559) (lf 1302559)) (node (lf 4362575925) (lf 9297942731852075089960) (lf 4362575925) (lf 4362575925)) (node (lf 1827027) (lf 136354475212896) (lf 1827027) (lf 1827027)) (node (lf 135805189939383) (lf 8707836062781040951318) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 8486285992611741450374) (lf 1135006073083625524) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953940561512599404548) (lf 112161729380396) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1925351) (lf 1507483) (lf 1925351) (lf 1925351)) (node (lf 9408965512754617893054) (lf 129756331606096) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1044943977549987910) (lf 1204357)) (node (lf 828755251310133384) (lf 1144021519950659638) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1035937878814244998) (lf 9372080991117006307372) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6778560549) (lf 16846340214) (lf 6778560549) (lf 6778560549))) (node (node (lf 110512261111943) (lf 3391803) (lf 110512261111943) (lf 110512261111943)) (node (lf 92487031301390908245950482) (lf 1117010366271782998) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130305886871749) (lf 7896125296833490157620) (lf 130305886871749) (lf 130305886871749)) (node (lf 8389501029) (lf 7969930263337716285448) (lf 8389501029) (lf 8389501029))) (node (node (lf 3556941843) (lf 3252619) (lf 3556941843) (lf 3556941843)) (node (lf 9076626847213796245654) (lf 8264961087021922041886) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441649815) (lf 8265105220901695832128) (lf 119311441649815) (lf 119311441649815)) (node (lf 13724936101522781798452) (lf 129752305074196) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1351843) (lf 878307491996762156) (lf 1351843) (lf 1351843)) (node (lf 4362592287) (lf 8265060171711282511912) (lf 4362592287) (lf 4362592287)) (node (lf 1810637) (lf 16845438984) (lf 1810637) (lf 1810637)) (node (lf 16712130777) (lf 7305793448880598712356) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 2483101701) (lf 3326217) (lf 1108016362565845102) (lf 2483101701)) (node (lf 1417261) (lf 1135014321366990912) (lf 1417261) (lf 1417261)) (node (lf 44535120437257) (lf 7896071250339426730030) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986864231) (lf 1071965573368102982) (lf 7986864231) (lf 7986864231))) (node (node (lf 5167489035) (lf 3342661) (lf 5167489035) (lf 5167489035)) (node (lf 101716973740197) (lf 1144050653250650179) (lf 101716973740197) (lf 101716973740197)) (node (lf 1712209) (lf 9371954894725486215220) (lf 1712209) (lf 1712209)) (node (lf 1067481769849749676) (lf 9076536751577721241612) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 100615985488019) (lf 3383707) (lf 100615985488019) (lf 100615985488019)) (node (lf 1116998273120780456) (lf 7896125284738862252062) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 6510288983) (lf 8265105225299742343240) (lf 6510288983) (lf 6510288983)) (node (lf 16443547829) (lf 7305649325995941199894) (lf 16443547829) (lf 16443547829))) (node (node (lf 125906229502117) (lf 810743601377476654) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325167) (lf 9150368781461153497132) (lf 17114325167) (lf 17114325167)) (node (lf 1843297) (lf 891797947766325260) (lf 1843297) (lf 1843297)) (node (lf 2056315) (lf 134151559610406) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13221666949) (lf 3522845) (lf 8781695123058330501190) (lf 13221666949)) (node (lf 1062952877763674252) (lf 1144024267454660680) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128107668906183) (lf 136351119769646) (lf 128107668906183) (lf 128107668906183)) (node (lf 9076870068535266164902) (lf 82472499068936) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1215988393071165446) (lf 3277145) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 9002857885867424759956) (lf 7527046288075924013086) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309215443) (lf 9150503894947532996662) (lf 16309215443) (lf 16309215443)) (node (lf 139654017630382) (lf 828744804337893390) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 5972860937) (lf 819744752982736926) (lf 5972860937) (lf 5972860937)) (node (lf 1564851) (lf 9371954882630858309662) (lf 1564851) (lf 1564851)) (node (lf 778333) (lf 9298122895628379537484) (lf 778333) (lf 778333)) (node (lf 136905775538359) (lf 972878684648833046) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 100617059377319) (lf 900827139937992756) (lf 100617059377319) (lf 100617059377319)) (node (lf 565315) (lf 9371765739143089799212) (lf 565315) (lf 565315)) (node (lf 1843409) (lf 11007123492) (lf 1843409) (lf 1843409)) (node (lf 16980484285) (lf 127556503011396) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 11208302727) (lf 3326247) (lf 11208302727) (lf 11208302727)) (node (lf 131403384971431) (lf 1144026468625399884) (lf 131403384971431) (lf 131403384971431)) (node (lf 8560262142083443769480) (lf 7896026217641687826484) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1049465172316979368) (lf 130851011411976) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1712271) (lf 3309923) (lf 1712271) (lf 1712271)) (node (lf 135802102669491) (lf 9297942726354516951070) (lf 135802102669491) (lf 135802102669491)) (node (lf 16443285653) (lf 9372080996614564446262) (lf 16443285653) (lf 16443285653)) (node (lf 16577880275) (lf 9076734911060837531662) (lf 16577880275) (lf 16577880275))) (node (node (lf 1288081174635470862) (lf 1144021518340046878) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 4094074925) (lf 7379517376979811090472) (lf 4094074925) (lf 4094074925)) (node (lf 1728715) (lf 139654620758136) (lf 1728715) (lf 1728715)) (node (lf 9150697582724241866934) (lf 8560036937906308562980) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 22542605918217) (lf 1144021519816441908) (lf 22542605918217) (lf 22542605918217)) (node (lf 15369576645) (lf 9298077842039919706156) (lf 15369576645) (lf 15369576645)) (node (lf 1990891) (lf 16845930564) (lf 1990891) (lf 1990891)) (node (lf 17114800353) (lf 127557845188696) (lf 17114800353) (lf 17114800353))))) (node (node (node (node (lf 1204359) (lf 3326211) (lf 1044949475108126800) (lf 1204359)) (node (lf 1044936279962452104) (lf 918839882200670272) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 44535120453701) (lf 7896017207143898185774) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241445) (lf 891820488761327684) (lf 15638241445) (lf 15638241445))) (node (node (lf 900812293645844612) (lf 3350935) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12282388627) (lf 1135024766928781398) (lf 12282388627) (lf 12282388627)) (node (lf 130306155323589) (lf 9371864822732938641460) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315497005) (lf 9003056017858387312648) (lf 7315497005) (lf 7315497005))) (node (node (lf 12147925139) (lf 3449251) (lf 12147925139) (lf 12147925139)) (node (lf 101717107974313) (lf 7527136360068471586846) (lf 101717107974313) (lf 101717107974313)) (node (lf 135804653068487) (lf 9298276011418640646208) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905641320629) (lf 1062950677062189076) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1351717) (lf 11543085091) (lf 1351717) (lf 1351717)) (node (lf 8523341879) (lf 138549740404776) (lf 8523341879) (lf 8523341879)) (node (lf 6510338135) (lf 1130512367248523272) (lf 6510338135) (lf 6510338135)) (node (lf 136905775325369) (lf 7969885242734605287460) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 4630618117) (lf 3211535) (lf 8560181070686570725444) (lf 4630618117)) (node (lf 11068532865973856059428) (lf 918844280247222307) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57730333810761) (lf 7527172397661583638574) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986798631) (lf 1044949473161969744) (lf 7986798631) (lf 7986798631))) (node (node (lf 9887797121270128132100) (lf 3260743) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 103916265447589) (lf 6420223629252828135454) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510223433) (lf 105565330604086) (lf 6510223433) (lf 6510223433)) (node (lf 8523735147) (lf 114358605185036) (lf 8523735147) (lf 8523735147))) (node (node (lf 118208171532423) (lf 3506559) (lf 118208171532423) (lf 118208171532423)) (node (lf 499755) (lf 9371864810638310735902) (lf 499755) (lf 499755)) (node (lf 8120967257) (lf 9150593976835685220424) (lf 8120967257) (lf 8120967257)) (node (lf 69827109511223) (lf 828753600967917590) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 8412526040113757855906) (lf 878307492130979886) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 175926223028284) (lf 7379508371979579588652) (lf 175926223028284) (lf 175926223028284)) (node (lf 1585320401457348696) (lf 891797947900542990) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2089211) (lf 13154844740) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1006706695) (lf 3490079) (lf 8781695128555888640080) (lf 1006706695)) (node (lf 25841409253391) (lf 13691805772) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107132035269) (lf 9150548926545760272430) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047028777) (lf 7969732104954111623176) (lf 7047028777) (lf 7047028777))) (node (node (lf 10671480971) (lf 3539291) (lf 10671480971) (lf 10671480971)) (node (lf 1499191) (lf 9150359766565317345310) (lf 1499191) (lf 1499191)) (node (lf 16443449555) (lf 123157516910646) (lf 16443449555) (lf 16443449555)) (node (lf 7449944145) (lf 7231862345302922264590) (lf 7449944145) (lf 7449944145))) (node (node (lf 153937533632520) (lf 900827138461597726) (lf 153937533632520) (lf 153937533632520)) (node (lf 1466539) (lf 7084324435803647606824) (lf 1466539) (lf 1466539)) (node (lf 1007711) (lf 9371954907919625748556) (lf 1007711) (lf 1007711)) (node (lf 136905775440055) (lf 1107986673470193686) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 127005875314855) (lf 12080021539) (lf 127005875314855) (lf 127005875314855)) (node (lf 1614019) (lf 9150449846254446313516) (lf 1614019) (lf 1614019)) (node (lf 843843) (lf 138001058660388) (lf 843843) (lf 843843)) (node (lf 14093884496544902529086) (lf 118760544075846) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 13355835527) (lf 3391789) (lf 13355835527) (lf 13355835527)) (node (lf 855780147877691534) (lf 14362894422) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15772246155) (lf 7527136372163099492404) (lf 15772246155) (lf 15772246155)) (node (lf 7449976939) (lf 972878683709308936) (lf 7449976939) (lf 7449976939))) (node (node (lf 114358739894408) (lf 3260777) (lf 114358739894408) (lf 114358739894408)) (node (lf 135802102669479) (lf 7379508364282998194206) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098997070428668052) (lf 9371846814931498893376) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2007157) (lf 7674521155976508391444) (lf 2007157) (lf 2007157))) (node (node (lf 12819095695) (lf 918841537642201128) (lf 12819095695) (lf 12819095695)) (node (lf 8389107757) (lf 105564391079976) (lf 8389107757) (lf 8389107757)) (node (lf 1663131) (lf 9371954913417183887446) (lf 1663131) (lf 1663131)) (node (lf 66528440393833) (lf 108862657576996) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1333122667058085896) (lf 900819985864613942) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 8412634141899923931268) (lf 136350985551916) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990819) (lf 16846028880) (lf 1990819) (lf 1990819)) (node (lf 16980582593) (lf 129757942218856) (lf 16980582593) (lf 16980582593)))))) (node (node (node (node (node (lf 90119) (lf 1144052860462039232) (lf 891820490707484740) (lf 90119)) (node (lf 101716168335497) (lf 963870386754863158) (lf 101716168335497) (lf 101716168335497)) (node (lf 98531217821732469624815622) (lf 9298122878036193493036) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258181) (lf 15838961772) (lf 7047258181) (lf 7047258181))) (node (node (lf 1122313) (lf 3375413) (lf 1122313) (lf 1122313)) (node (lf 8781505959233624260750) (lf 16643981379) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162573) (lf 9371810779537410097204) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943819) (lf 7969876220142187741192) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013707411) (lf 3457393) (lf 12013707411) (lf 12013707411)) (node (lf 105015642742935) (lf 9150395795362336374814) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106488855) (lf 9298077853035035983936) (lf 48934106488855) (lf 48934106488855)) (node (lf 68727597867061) (lf 828753600833699860) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1843393) (lf 1116985077504344104) (lf 1843393) (lf 1843393)) (node (lf 12685058221) (lf 7527172394363048755240) (lf 12685058221) (lf 12685058221)) (node (lf 794717) (lf 9372063005305799114848) (lf 794717) (lf 794717)) (node (lf 1693419988264583256) (lf 130852890460196) (lf 1693419988264583256) (lf 1693419988264583256)))) (node (node (node (lf 1597579) (lf 3514795) (lf 1071975470918910040) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 963875879145463872) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874311) (lf 100067235512366) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547813) (lf 1130522266879852612) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624254603) (lf 3506497) (lf 13624254603) (lf 13624254603)) (node (lf 64324987412517) (lf 1135030262339436640) (lf 64324987412517) (lf 64324987412517)) (node (lf 130305886822541) (lf 139650057355316) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307900154029) (lf 82472767504396) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3691241495) (lf 3391869) (lf 3691241495) (lf 3691241495)) (node (lf 106115288703145) (lf 109961766567966) (lf 106115288703145) (lf 106115288703145)) (node (lf 9076798002144061571222) (lf 9298077857433082495048) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104933028021) (lf 7674737328758622568468) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 88255274414891845003001860) (lf 1008900885470511148) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575599) (lf 9150593959243499175976) (lf 12953575599) (lf 12953575599)) (node (lf 8523603999) (lf 698136016963354636) (lf 8523603999) (lf 8523603999)) (node (lf 136905641238713) (lf 9003056033251550101540) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 10000343173) (lf 3424537) (lf 8707836088069808390212) (lf 10000343173)) (node (lf 130303739125925) (lf 13423370312) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455614661) (lf 9371846805035894243374) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257831) (lf 76974940848136) (lf 15638257831) (lf 15638257831))) (node (node (lf 13758472325) (lf 3457357) (lf 13758472325) (lf 13758472325)) (node (lf 134702591025301) (lf 8264898036627138740254) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101206729) (lf 109963377180726) (lf 15101206729) (lf 15101206729)) (node (lf 69826438324271) (lf 7969885229540465754124) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 963870386419851410) (lf 136350381572163) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 417835) (lf 139648580960286) (lf 417835) (lf 417835)) (node (lf 16711885015) (lf 117661435084876) (lf 16711885015) (lf 16711885015)) (node (lf 69826975162455) (lf 118757322850326) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 30239724216359) (lf 1116988376039227438) (lf 30239724216359) (lf 30239724216359)) (node (lf 21475369020) (lf 9371756731943835041836) (lf 21475369020) (lf 21475369020)) (node (lf 1843423) (lf 101165002874900) (lf 1843423) (lf 1843423)) (node (lf 14020088513050675347516) (lf 15839199340) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 2617368583) (lf 3260709) (lf 2617368583) (lf 2617368583)) (node (lf 61027123585039) (lf 1008918479804039244) (lf 61027123585039) (lf 61027123585039)) (node (lf 128107668971721) (lf 9371954891426951331886) (lf 128107668971721) (lf 128107668971721)) (node (lf 128108608430249) (lf 12349145096) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 96217938911371) (lf 3473761) (lf 96217938911371) (lf 96217938911371)) (node (lf 11437260579116744491030) (lf 7084333437505344225310) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 16443482329) (lf 9298122883533751631926) (lf 16443482329) (lf 16443482329)) (node (lf 202317522337872) (lf 91268994875406) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 156136825323532) (lf 13087522846) (lf 156136825323532) (lf 156136825323532)) (node (lf 2056347) (lf 7084333443002902364200) (lf 2056347) (lf 2056347)) (node (lf 1810635) (lf 136353804124246) (lf 1810635) (lf 1810635)) (node (lf 140204310323415) (lf 8560181045397803286550) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 127005875298439) (lf 1008905283517022260) (lf 127005875298439) (lf 127005875298439)) (node (lf 11953832472922519257092) (lf 7896107278036934131756) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1990885) (lf 891803996086911014) (lf 1990885) (lf 1990885)) (node (lf 17114783967) (lf 135253218738246) (lf 17114783967) (lf 17114783967))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162371) (lf 1062957276547874884) (lf 77978150488493595035746308)) (node (lf 128105521160357) (lf 1135007169977540662) (lf 128105521160357) (lf 128105521160357)) (node (lf 127007083520135) (lf 9371954890327439704108) (lf 127007083520135) (lf 127007083520135)) (node (lf 7315693605) (lf 16375832692) (lf 7315693605) (lf 7315693605))) (node (node (lf 9740205152082650513412) (lf 3424567) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7717953587) (lf 16913031292) (lf 7717953587) (lf 7717953587)) (node (lf 100344827939109294114947084) (lf 9298059832039456702516) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 7969885227341442498568) (lf 1941613) (lf 1941613))) (node (node (lf 7748434236364146507923) (lf 3277173) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 7527091324072197799966) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151126) (lf 136352327729216) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 112434676557187077582389300) (lf 114359142055956) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 319523) (lf 878300894926897196) (lf 319523) (lf 319523)) (node (lf 1564735) (lf 9150485872852442087464) (lf 1564735) (lf 1564735)) (node (lf 1843421) (lf 738675560167014408) (lf 1843421) (lf 1843421)) (node (lf 136905775554793) (lf 891813892295540772) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1089541) (lf 3211529) (lf 1108013064030961768) (lf 1089541)) (node (lf 11745452171) (lf 1116998268757762112) (lf 11745452171) (lf 11745452171)) (node (lf 57729259986953) (lf 9371765740242601426990) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986815079) (lf 972886381565771846) (lf 7986815079) (lf 7986815079))) (node (node (lf 7453250302387237781643) (lf 3195205) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11363716799950764785700) (lf 1135043453861691459) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 8707854109071898132620) (lf 9371909858729212428340) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127393965) (lf 7231862344203410636812) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 47830836371475) (lf 3506557) (lf 47830836371475) (lf 47830836371475)) (node (lf 864792845495992488) (lf 9298059819944828796958) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1777753) (lf 136352864600136) (lf 1777753) (lf 1777753)) (node (lf 16980549861) (lf 90170020102166) (lf 16980549861) (lf 16980549861))) (node (node (lf 99517145063557) (lf 1135014320024813612) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819292319) (lf 95669054717996) (lf 12819292319) (lf 12819292319)) (node (lf 14967038111) (lf 10403020812) (lf 14967038111) (lf 14967038111)) (node (lf 16711884985) (lf 118758396592166) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 11074117765) (lf 3440925) (lf 8560262136579375169606) (lf 11074117765)) (node (lf 846771849111306380) (lf 1135017068199903304) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119311039013063) (lf 9298077843139431333934) (lf 119311039013063) (lf 119311039013063)) (node (lf 16577781959) (lf 81372987424776) (lf 16577781959) (lf 16577781959))) (node (node (lf 1171471) (lf 3424599) (lf 1171471) (lf 1171471)) (node (lf 134702322458773) (lf 6641602572536254922782) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761491) (lf 112162400469046) (lf 1761491) (lf 1761491)) (node (lf 1144045712696983726) (lf 828743704826249230) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1543675913) (lf 783715955963707422) (lf 1543675913) (lf 1543675913)) (node (lf 1548459) (lf 9371909846634584522782) (lf 1548459) (lf 1548459)) (node (lf 16711950553) (lf 139651667968076) (lf 16711950553) (lf 16711950553)) (node (lf 113038991888536552793096246) (lf 135249997512726) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 88859811084653856798556166) (lf 819754099167117364) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953559225) (lf 7896026213243641315372) (lf 12953559225) (lf 12953559225)) (node (lf 15101272273) (lf 101165472858134) (lf 15101272273) (lf 15101272273)) (node (lf 16980549869) (lf 108864805060676) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 4765048839) (lf 3211559) (lf 4765048839) (lf 4765048839)) (node (lf 11142328850567594852366) (lf 1135019269370642508) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7969930299079227113608) (lf 7084369478396991160372) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136904835670185) (lf 118756383326216) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1171597) (lf 3162467) (lf 1171597) (lf 1171597)) (node (lf 11437512784544503480342) (lf 7895990176750040891422) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16443449493) (lf 9371954895824997842998) (lf 16443449493) (lf 16443449493)) (node (lf 7852679219) (lf 127552879132686) (lf 7852679219) (lf 7852679219))) (node (node (lf 1288063580368977934) (lf 1135014319085289502) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4362575917) (lf 7084360464600666636328) (lf 4362575917) (lf 4362575917)) (node (lf 1827019) (lf 138553498501216) (lf 1827019) (lf 1827019)) (node (lf 9372063017957968363734) (lf 91270471270436) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 8486322021408760414342) (lf 1135006070465912884) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13758963909) (lf 7896125292435443646508) (lf 13758963909) (lf 13758963909)) (node (lf 1990887) (lf 1507451) (lf 1990887) (lf 1990887)) (node (lf 17114833145) (lf 130855843250256) (lf 17114833145) (lf 17114833145))))) (node (node (node (node (lf 1335429) (lf 3227907) (lf 1071965575314260038) (lf 1335429)) (node (lf 1044936279962468516) (lf 900827140743299136) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8486466154191170060422) (lf 7084360467899201519662) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906709733) (lf 134152767889524) (lf 15906709733) (lf 15906709733))) (node (node (lf 11342520453) (lf 3473723) (lf 11342520453) (lf 11342520453)) (node (lf 12282405043) (lf 1117010363385823299) (lf 12282405043) (lf 12282405043)) (node (lf 112713566560397) (lf 8265060178308352278580) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693613) (lf 8560226073697495678984) (lf 7315693613) (lf 7315693613))) (node (node (lf 172037) (lf 3277175) (lf 172037) (lf 172037)) (node (lf 9076653869361651826838) (lf 9297978755151535980574) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415255) (lf 9150548936441364922432) (lf 135804250415255) (lf 135804250415255)) (node (lf 13724936103172250566708) (lf 134150351650836) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1368227) (lf 900814494413422636) (lf 1368227) (lf 1368227)) (node (lf 8523358271) (lf 9371864816135868874792) (lf 8523358271) (lf 8523358271)) (node (lf 2072797) (lf 882790748243132424) (lf 2072797) (lf 2072797)) (node (lf 16712130745) (lf 7969876235535350530084) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 4630585349) (lf 3178765) (lf 1108019661100728436) (lf 4630585349)) (node (lf 24741897609229) (lf 1144019869408149568) (lf 24741897609229) (lf 24741897609229)) (node (lf 57730333745221) (lf 8265006131814288850990) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449927751) (lf 1130537660177088582) (lf 7449927751) (lf 7449927751))) (node (node (lf 3020005381) (lf 3162439) (lf 3020005381) (lf 3020005381)) (node (lf 101716973740181) (lf 1144052854756982908) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750395977) (lf 9298276004821570879540) (lf 53331750395977) (lf 53331750395977)) (node (lf 1135037413930401964) (lf 91268860657676) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 118208171532435) (lf 3408255) (lf 118208171532435) (lf 118208171532435)) (node (lf 1116998273120764072) (lf 8265060166213724373022) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 5973401673) (lf 9150548940839411433544) (lf 5973401673) (lf 5973401673)) (node (lf 9298276040563618513076) (lf 8560027923010472411158) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 125905692565637) (lf 819750793317302307) (lf 125905692565637) (lf 125905692565637)) (node (lf 17114325151) (lf 9297942734051098345516) (lf 17114325151) (lf 17114325151)) (node (lf 53332690018385) (lf 747682759824424974) (lf 53332690018385) (lf 53332690018385)) (node (lf 1024123) (lf 972878685722574886) (lf 1024123) (lf 1024123)))) (node (node (node (lf 13221798021) (lf 3359007) (lf 8560262142076933308496) (lf 13221798021)) (node (lf 8707709974640019669132) (lf 1144024264971190339) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119310502125705) (lf 138550143057966) (lf 119310502125705) (lf 119310502125705)) (node (lf 1908841) (lf 828744803935240200) (lf 1908841) (lf 1908841))) (node (node (lf 1215997189164187654) (lf 3359067) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 9002839869819446395028) (lf 94568603549726) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134419) (lf 9298077847537477845046) (lf 14430134419) (lf 14430134419)) (node (lf 1144045712696983726) (lf 6125057700878335901710) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 153933104447496) (lf 864780749256523806) (lf 153933104447496) (lf 153933104447496)) (node (lf 1564843) (lf 9298275992726942973982) (lf 1564843) (lf 1564843)) (node (lf 761939) (lf 9371909871923351961676) (lf 761939) (lf 761939)) (node (lf 140204444672215) (lf 1044936278686892054) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 96218610196615) (lf 918833290969448500) (lf 96218610196615) (lf 96218610196615)) (node (lf 581699) (lf 7527136367765052981292) (lf 581699) (lf 581699)) (node (lf 843877) (lf 11006861348) (lf 843877) (lf 843877)) (node (lf 16980353213) (lf 129755526299716) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 13355786375) (lf 3457321) (lf 13355786375) (lf 13355786375)) (node (lf 105015105872015) (lf 14362001443) (lf 105015105872015) (lf 105015105872015)) (node (lf 8560262142083443753096) (lf 8264961099116549947444) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9150634525732254580904) (lf 135249057988616) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1155209) (lf 3342691) (lf 1155209) (lf 1155209)) (node (lf 105015777091735) (lf 9371729702649489375262) (lf 105015777091735) (lf 105015777091735)) (node (lf 1098999269854691524) (lf 109964048269376) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16577880243) (lf 9076770939857856561166) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671546511) (lf 774711505823563816) (lf 10671546511) (lf 10671546511)) (node (lf 499765) (lf 7896026211044618059816) (lf 499765) (lf 499765)) (node (lf 2056403) (lf 139654889193596) (lf 2056403) (lf 2056403)) (node (lf 9372063017957162926262) (lf 9002758795676143108132) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 57727112241189) (lf 864791194952532022) (lf 57727112241189) (lf 57727112241189)) (node (lf 13490495621) (lf 9371864818334892130348) (lf 13490495621) (lf 13490495621)) (node (lf 1925315) (lf 13288824902) (lf 1925315) (lf 1925315)) (node (lf 17114800321) (lf 129756868477016) (lf 17114800321) (lf 17114800321))))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 1062963873617641552) (lf 1335431)) (node (lf 1400875) (lf 918841539252813888) (lf 1400875) (lf 1400875)) (node (lf 48933166964805) (lf 8264952088618760306734) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443613413) (lf 1130512371275055172) (lf 16443613413) (lf 16443613413))) (node (node (lf 1006739467) (lf 3375425) (lf 1006739467) (lf 1006739467)) (node (lf 16308953267) (lf 1144031964036055126) (lf 16308953267) (lf 16308953267)) (node (lf 114912724033677) (lf 117659824472116) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792429613) (lf 6051171644292049518604) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 12147925125) (lf 3539321) (lf 12147925125) (lf 12147925125)) (node (lf 136901614297269) (lf 105563719991326) (lf 136901614297269) (lf 136901614297269)) (node (lf 122609976533143) (lf 9372062987713613070400) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549875) (lf 1071957876316946452) (lf 16980549875) (lf 16980549875))) (node (node (lf 29140078370853) (lf 11544059948) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228243487) (lf 139649252048936) (lf 4228243487) (lf 4228243487)) (node (lf 8523620447) (lf 936833943771676680) (lf 8523620447) (lf 8523620447)) (node (lf 16712114409) (lf 8560181053094384680996) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 2483200005) (lf 3244303) (lf 8707755023276515573828) (lf 2483200005)) (node (lf 11068532857727317475340) (lf 918844288233209928) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48933703852041) (lf 109962840309806) (lf 48933703852041) (lf 48933703852041)) (node (lf 6912794663) (lf 1130537660848177232) (lf 6912794663) (lf 6912794663))) (node (node (lf 11610988683) (lf 3293511) (lf 11610988683) (lf 11610988683)) (node (lf 103916265447573) (lf 7084306415907579953182) (lf 103916265447573) (lf 103916265447573)) (node (lf 1513262256791060552) (lf 7896071254737473241142) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 7449960495) (lf 118756651761676) (lf 7449960495) (lf 7449960495))) (node (node (lf 118209782210711) (lf 3539327) (lf 118209782210711) (lf 118209782210711)) (node (lf 1007677) (lf 117658348077086) (lf 1007677) (lf 1007677)) (node (lf 8120901705) (lf 9298167929425630068808) (lf 8120901705) (lf 8120901705)) (node (lf 66528440148023) (lf 12349259798) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 8412490009117514285188) (lf 11678277678) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 175926223028284) (lf 7527082324569524437036) (lf 175926223028284) (lf 175926223028284)) (node (lf 1585320401457348688) (lf 10403086356) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2056435) (lf 13289062470) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1543577607) (lf 3522847) (lf 8707908156658962727000) (lf 1543577607)) (node (lf 61026049810471) (lf 963882481382768716) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912455598217) (lf 9298122879135705120814) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500509225) (lf 9002749773083725561864) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11745222795) (lf 3318163) (lf 11745222795) (lf 11745222795)) (node (lf 30239992635415) (lf 9297933719155262193694) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564352149) (lf 136351656640566) (lf 14564352149) (lf 14564352149)) (node (lf 7315726417) (lf 7305649321597894688782) (lf 7315726417) (lf 7315726417))) (node (node (lf 1302683) (lf 918821190502735902) (lf 1302683) (lf 1302683)) (node (lf 1466523) (lf 7379472340983537303592) (lf 1466523) (lf 1466523)) (node (lf 680011) (lf 9298276018015710412876) (lf 680011) (lf 680011)) (node (lf 136905775308983) (lf 7305793441184017317910) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 127004935774343) (lf 12080930868) (lf 127004935774343) (lf 127004935774343)) (node (lf 1630403) (lf 9298023798844391161900) (lf 1630403) (lf 1630403)) (node (lf 942147) (lf 1044925283906158628) (lf 942147) (lf 942147)) (node (lf 14093884496544902398014) (lf 127556637229126) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 11208417415) (lf 3457325) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664260774) (lf 15033720928) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1053954476615417994) (lf 105565196386356) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449960491) (lf 1044936277747367944) (lf 7449960491) (lf 7449960491))) (node (node (lf 1204243) (lf 3309929) (lf 1204243) (lf 1204243)) (node (lf 135802102669463) (lf 7527082316872943042590) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098999269451923604) (lf 112163071557696) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 68727597867123) (lf 6125057704176870785044) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14966841503) (lf 11275624488) (lf 14966841503) (lf 14966841503)) (node (lf 1024061) (lf 7896071247040891846696) (lf 1024061) (lf 1024061)) (node (lf 9224371956932425629850) (lf 9298276023513268551766) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 66528440393817) (lf 114360215797796) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1333122667058069512) (lf 918834384642531382) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 1630279) (lf 138550008840236) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 14496784472) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 16980385985) (lf 130857453863016) (lf 16980385985) (lf 16980385985)))))) (node (node (node (node (node (lf 548871) (lf 139654889996480) (lf 936856486981271620) (lf 548871)) (node (lf 128105521160359) (lf 1008906383028650038) (lf 128105521160359) (lf 128105521160359)) (node (lf 12027736550504384708614) (lf 9371909854331165917228) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047258149) (lf 16846258284) (lf 7047258149) (lf 7047258149))) (node (node (lf 2751537159) (lf 3391797) (lf 2751537159) (lf 2751537159)) (node (lf 1466419) (lf 16644595832) (lf 1466419) (lf 1466419)) (node (lf 59928551661581) (lf 109963242962996) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 8560172030501967134728) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161191059) (lf 3482023) (lf 14161191059) (lf 14161191059)) (node (lf 135802505322663) (lf 9297969747952281223198) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426915254295) (lf 9371864829330008408128) (lf 65426915254295) (lf 65426915254295)) (node (lf 66528306044981) (lf 12349243412) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 15033958558) (lf 1134999476013858856) (lf 15033958558) (lf 15033958558)) (node (lf 16980091061) (lf 109962437656616) (lf 16980091061) (lf 16980091061)) (node (lf 8389369933) (lf 9372081019704308629600) (lf 8389369933) (lf 8389369933)) (node (lf 1693419988264484952) (lf 134151425392676) (lf 1693419988264484952) (lf 1693419988264484952)))) (node (node (node (lf 1335443) (lf 3547567) (lf 1098997068683182168) (lf 1335443)) (node (lf 11745468587) (lf 963877535526600768) (lf 11745468587) (lf 11745468587)) (node (lf 44535120453641) (lf 7896026214343152943150) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369543845) (lf 1130537660042870852) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476787339) (lf 3522881) (lf 11476787339) (lf 11476787339)) (node (lf 64324987412501) (lf 1135030264486920288) (lf 64324987412501) (lf 64324987412501)) (node (lf 8707854109071898132676) (lf 8265105214304626065460) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127590605) (lf 6125057699778824273932) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5838725143) (lf 3416479) (lf 5838725143) (lf 5838725143)) (node (lf 136902151184565) (lf 7896107270340352737310) (lf 136902151184565) (lf 136902151184565)) (node (lf 9076770979996205891734) (lf 9371864833728054919240) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712114405) (lf 8560181044298291658772) (lf 16712114405) (lf 16712114405))) (node (node (lf 88255274414894044026257412) (lf 1008913530458210348) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575583) (lf 9298167911833444024360) (lf 12953575583) (lf 12953575583)) (node (lf 15101321431) (lf 698139315498287116) (lf 15101321431) (lf 15101321431)) (node (lf 136905641107641) (lf 12349390886) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 11074084997) (lf 3490073) (lf 7969930297422576746566) (lf 11074084997)) (node (lf 130303739125901) (lf 963880282359513160) (lf 130303739125901) (lf 130303739125901)) (node (lf 119310502125765) (lf 112161863598126) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577847527) (lf 7969624018563054534664) (lf 16577847527) (lf 16577847527))) (node (node (lf 13758734477) (lf 3490125) (lf 13758734477) (lf 13758734477)) (node (lf 103915996881045) (lf 9297915704756752678942) (lf 103915996881045) (lf 103915996881045)) (node (lf 123159329734856) (lf 7896107283534492270646) (lf 123159329734856) (lf 123159329734856)) (node (lf 140203773485231) (lf 7969930265536739541004) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 963870385950048390) (lf 756694358199435294) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11585104751533025017898) (lf 8265105202209998159902) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 123709622509769) (lf 123158993305676) (lf 123709622509769) (lf 123709622509769)) (node (lf 69826975031351) (lf 127553416003606) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 30239724199943) (lf 1135014320159031342) (lf 30239724199943) (lf 30239724199943)) (node (lf 12953575609) (lf 7084369473998944649260) (lf 12953575609) (lf 12953575609)) (node (lf 15101305049) (lf 138001058529300) (lf 15101305049) (lf 15101305049)) (node (lf 14020088513050675216444) (lf 15973417070) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 4764852231) (lf 3309861) (lf 4764852231) (lf 4764852231)) (node (lf 11142112669538808283150) (lf 1117004868713644108) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128107132035209) (lf 9298276001523035996206) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835899593) (lf 107761266884616) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 96217938911367) (lf 3490145) (lf 96217938911367) (lf 96217938911367)) (node (lf 11437512784544503578662) (lf 7379481342685233922078) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832836757) (lf 9371909859828724056118) (lf 14832836757) (lf 14832836757)) (node (lf 202317388120144) (lf 12349194254) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 156136825651220) (lf 963859941058854942) (lf 156136825651220) (lf 156136825651220)) (node (lf 9224227824150015983770) (lf 95668786282536) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056413) (lf 138552827412566) (lf 2056413) (lf 2056413)) (node (lf 140204310323383) (lf 7969930271034297679894) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 6715398561535624495238) (lf 1008913530995081268) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 97926681079912863791333380) (lf 9298059827641410191404) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 1044926383417786406) (lf 1876163) (lf 1876163)) (node (lf 17114718431) (lf 118761215164496) (lf 17114718431) (lf 17114718431))))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 936857586492899398) (lf 1106053)) (node (lf 128104447385737) (lf 1144014371850010678) (lf 128104447385737) (lf 128104447385737)) (node (lf 1035945575462789314) (lf 9298276000423524368428) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852564549) (lf 16846323828) (lf 7852564549) (lf 7852564549))) (node (node (lf 11342520455) (lf 3506487) (lf 11342520455) (lf 11342520455)) (node (lf 3691405331) (lf 17046683715) (lf 3691405331) (lf 3691405331)) (node (lf 114912724082885) (lf 9371846808334429126708) (lf 114912724082885) (lf 114912724082885)) (node (lf 8389501035) (lf 8560181037701221892104) (lf 8389501035) (lf 8389501035))) (node (node (lf 1220629) (lf 3309941) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 100066161770526) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215052822) (lf 138551351017536) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13724936103172250681396) (lf 118757188632596) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 352291) (lf 819749701120606252) (lf 352291) (lf 352291)) (node (lf 4362592311) (lf 9298059825442386935848) (lf 4362592311) (lf 4362592311)) (node (lf 15101305037) (lf 747682759421771784) (lf 15101305037) (lf 15101305037)) (node (lf 136905775554745) (lf 972878685588357156) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 872488965) (lf 3260681) (lf 1099008063799459948) (lf 872488965)) (node (lf 15772016811) (lf 1135012670153392192) (lf 15772016811) (lf 15772016811)) (node (lf 48933703852101) (lf 7527136368864564609070) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047274567) (lf 1130522267014070342) (lf 7047274567) (lf 7047274567))) (node (node (lf 1155085) (lf 3260741) (lf 1155085) (lf 1155085)) (node (lf 11363716799950764785684) (lf 1135043458626453624) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 8707854107422429315212) (lf 9150593965840568942644) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135037413930598604) (lf 7969732107153134878732) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 47832447049751) (lf 3539325) (lf 47832447049751) (lf 47832447049751)) (node (lf 1116998273120780468) (lf 9371846796239801221150) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 53332287348809) (lf 138551887888456) (lf 53332287348809) (lf 53332287348809)) (node (lf 139104664461493) (lf 828752501456273430) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 125906229469349) (lf 1144008874291871788) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325175) (lf 7895990184446622285868) (lf 17114325175) (lf 17114325175)) (node (lf 17114587295) (lf 16845471756) (lf 17114587295) (lf 17114587295)) (node (lf 136904835801273) (lf 127554489745446) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 13221601413) (lf 3473693) (lf 8707836089169320017990) (lf 13221601413)) (node (lf 1062952877763674276) (lf 1135017065582231619) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107132035271) (lf 117659421818926) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577781927) (lf 828743704423596040) (lf 16577781927) (lf 16577781927))) (node (node (lf 25840603750411) (lf 3490135) (lf 25840603750411) (lf 25840603750411)) (node (lf 6936804533563976614036) (lf 6715389548831227346974) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1990867) (lf 7896125297933001785398) (lf 1990867) (lf 1990867)) (node (lf 131407344877742) (lf 6051207674188580175886) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 5972877333) (lf 878297595452440606) (lf 5972877333) (lf 5972877333)) (node (lf 1548443) (lf 9150593953745941037086) (lf 1548443) (lf 1548443)) (node (lf 16711885001) (lf 8265105227498765598796) (lf 16711885001) (lf 16711885001)) (node (lf 140204444672243) (lf 891813891356016662) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 88859811120682653817520134) (lf 864790095440904244) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1581245) (lf 8264961094718503436332) (lf 1581245) (lf 1581245)) (node (lf 15101272273) (lf 138001058545686) (lf 15101272273) (lf 15101272273)) (node (lf 16980549821) (lf 114362363281476) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 9597689991) (lf 3227943) (lf 9597689991) (lf 9597689991)) (node (lf 11142328850567594819598) (lf 1144026466477916236) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8560226109437932765320) (lf 7527091336166825705524) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1117020816129425608) (lf 127552476479496) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 14026924173) (lf 3195235) (lf 14026924173) (lf 14026924173)) (node (lf 101717107957927) (lf 8264925058224903012382) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443482309) (lf 9298276005921082507318) (lf 16443482309) (lf 16443482309)) (node (lf 16577896691) (lf 129751902421006) (lf 16577896691) (lf 16577896691))) (node (node (lf 1288081172555022350) (lf 1144003926154002462) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 532541) (lf 8264952085320225423400) (lf 532541) (lf 532541)) (node (lf 2056415) (lf 139653010145376) (lf 2056415) (lf 2056415)) (node (lf 9372063017957968363702) (lf 7231871364596804927524) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 8486322024707295297670) (lf 1144013272338382900) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125907840344261) (lf 8265060173910305767468) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892547) (lf 2056376) (lf 1892547) (lf 1892547)) (node (lf 17114833121) (lf 134154378182736) (lf 17114833121) (lf 17114833121))))) (node (node (node (node (lf 1597573) (lf 3293443) (lf 1107994372333289542) (lf 1597573)) (node (lf 1044928033423917192) (lf 918839882200645667) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1035945575395639430) (lf 7527082325669036064814) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443580645) (lf 138005085356148) (lf 16443580645) (lf 16443580645))) (node (node (lf 13490004101) (lf 3506491) (lf 13490004101) (lf 13490004101)) (node (lf 12148170899) (lf 1135024764781297750) (lf 12148170899) (lf 12148170899)) (node (lf 130305886871693) (lf 9150503893848021368884) (lf 130305886871693) (lf 130305886871693)) (node (lf 8389501005) (lf 8560262102494514708488) (lf 8389501005) (lf 8389501005))) (node (node (lf 434197) (lf 3342711) (lf 434197) (lf 434197)) (node (lf 9076653868811560468630) (lf 9371765731446508404766) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164807) (lf 9298122889031309770816) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104933028083) (lf 936849887495585812) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1400995) (lf 918828892922937388) (lf 1400995) (lf 1400995)) (node (lf 4228309039) (lf 117659019165736) (lf 4228309039) (lf 4228309039)) (node (lf 16980353229) (lf 1130511267736879112) (lf 16980353229) (lf 16980353229)) (node (lf 136905775456473) (lf 8560172045895129923620) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1409392645) (lf 3244301) (lf 7674737355146901635140) (lf 1409392645)) (node (lf 59926403964941) (lf 1144019866924638272) (lf 59926403964941) (lf 59926403964941)) (node (lf 48933166948361) (lf 9298023799943902789678) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927719) (lf 972891879123910736) (lf 7449927719) (lf 7449927719))) (node (node (lf 5167489029) (lf 3211591) (lf 5167489029) (lf 5167489029)) (node (lf 99517816152213) (lf 1144052852273938499) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436448841) (lf 9372080995515052818484) (lf 5436448841) (lf 5436448841)) (node (lf 1135037413527748780) (lf 12349177868) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 118209782145171) (lf 3441023) (lf 118209782145171) (lf 118209782145171)) (node (lf 516157) (lf 9150503881753393463326) (lf 516157) (lf 516157)) (node (lf 8120901719) (lf 9298122893429356281928) (lf 8120901719) (lf 8120901719)) (node (lf 2023543) (lf 8781388851895389683734) (lf 2023543) (lf 2023543))) (node (node (lf 125906229436549) (lf 819750800632234030) (lf 125906229436549) (lf 125906229436549)) (node (lf 9371810785588483047582) (lf 9371729710346070769708) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 12986944728738600517712) (lf 10403037198) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1040507) (lf 8560262118987189125158) (lf 1040507) (lf 1040507)))) (node (node (node (lf 7231862348606289805445) (lf 3408159) (lf 8707836094666878156880) (lf 7231862348606289805445)) (node (lf 1062952877763625100) (lf 1144024269602144328) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128106595147913) (lf 139649654702126) (lf 128106595147913) (lf 128106595147913)) (node (lf 8121032777) (lf 7674521149379438624776) (lf 8121032777) (lf 8121032777))) (node (node (lf 1215997190170861578) (lf 3391835) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 9002857884217955877012) (lf 7895981169550786134046) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309182611) (lf 9371864823832450269238) (lf 16309182611) (lf 16309182611)) (node (lf 7449976937) (lf 90169483231246) (lf 7449976937) (lf 7449976937))) (node (node (lf 153937533648916) (lf 900809546275553310) (lf 153937533648916) (lf 153937533648916)) (node (lf 1564827) (lf 9372062969021915398174) (lf 1564827) (lf 1564827)) (node (lf 1007709) (lf 9150593979034708475980) (lf 1007709) (lf 1007709)) (node (lf 140204444672183) (lf 1062950677196406806) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 127005338443943) (lf 918833285130903604) (lf 127005338443943) (lf 127005338443943)) (node (lf 614467) (lf 105564659515436) (lf 614467) (lf 614467)) (node (lf 942181) (lf 16845668388) (lf 942181) (lf 942181)) (node (lf 9335178535360133824700) (lf 130855037943876) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 10134610055) (lf 3162411) (lf 10134610055) (lf 10134610055)) (node (lf 131404458746023) (lf 14362632278) (lf 131404458746023) (lf 131404458746023)) (node (lf 15772262603) (lf 9297978767246163886132) (lf 15772262603) (lf 15772262603)) (node (lf 1117020816129196200) (lf 891813890416492552) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1712269) (lf 3178857) (lf 1712269) (lf 1712269)) (node (lf 135802505339063) (lf 6715425577628246376478) (lf 135802505339063) (lf 135802505339063)) (node (lf 990910679371776148) (lf 7896107289032050409536) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16309182643) (lf 82473304375316) (lf 16309182643) (lf 16309182643))) (node (node (lf 12819095703) (lf 900812295390167080) (lf 12819095703) (lf 12819095703)) (node (lf 8389107765) (lf 8264961092519480180776) (lf 8389107765) (lf 8389107765)) (node (lf 1728667) (lf 9150593984532266614870) (lf 1728667) (lf 1728667)) (node (lf 9372058511608756486326) (lf 12349374500) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 57727112241161) (lf 878307492667850806) (lf 57727112241161) (lf 57727112241161)) (node (lf 15369609413) (lf 117659287601196) (lf 15369609413) (lf 15369609413)) (node (lf 1925283) (lf 16845946950) (lf 1925283) (lf 1925283)) (node (lf 17114603713) (lf 130856380121176) (lf 17114603713) (lf 17114603713))))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 1107999869891428432) (lf 1597575)) (node (lf 3154485291) (lf 12886237248) (lf 3154485291) (lf 3154485291)) (node (lf 57729259987013) (lf 9371756733043346669614) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 936856485035114564) (lf 15906676933) (lf 15906676933))) (node (node (lf 2885787659) (lf 3408193) (lf 2885787659) (lf 2885787659)) (node (lf 16308920467) (lf 1144031961552699459) (lf 16308920467) (lf 16308920467)) (node (lf 130306155323533) (lf 123157382692916) (lf 130306155323533) (lf 130306155323533)) (node (lf 68726792233005) (lf 6051198665889813790732) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 98966046916740) (lf 3187075) (lf 98966046916740) (lf 98966046916740)) (node (lf 106115288719529) (lf 7896071241543333707806) (lf 106115288719529) (lf 106115288719529)) (node (lf 135804116066455) (lf 9372081002112122585152) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664576181) (lf 7305793440084505690132) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 24741763391493) (lf 13087637548) (lf 24741763391493) (lf 24741763391493)) (node (lf 8523341871) (lf 8265105207707556298792) (lf 8523341871) (lf 8523341871)) (node (lf 6510338079) (lf 972862740790706184) (lf 6510338079) (lf 6510338079)) (node (lf 16712114393) (lf 8560262117887677497380) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 4630683653) (lf 3277079) (lf 7969930296323065118788) (lf 4630683653)) (node (lf 11068532865973856059404) (lf 13422362659) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57729796874249) (lf 7896107279136445759534) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 1044953871208480856) (lf 16040927463) (lf 16040927463))) (node (node (lf 13758472331) (lf 3342663) (lf 13758472331) (lf 13758472331)) (node (lf 134702859493557) (lf 7379454321087469649950) (lf 134702859493557) (lf 134702859493557)) (node (lf 123709085556937) (lf 8265006136212335362102) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523735143) (lf 129751768203276) (lf 8523735143) (lf 8523735143))) (node (node (lf 118209782145159) (lf 95668450910254) (lf 118209782145159) (lf 118209782145159)) (node (lf 516147) (lf 123155906297886) (lf 516147) (lf 516147)) (node (lf 12691900407449987498056) (lf 9371954905720602493000) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 69826975260759) (lf 107762206408726) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 8412526037914533249156) (lf 13087653934) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 175926223028284) (lf 98967589650476) (lf 175926223028284) (lf 175926223028284)) (node (lf 1585320401457315920) (lf 9933119508) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 2056427) (lf 13960151120) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2617319431) (lf 3178789) (lf 8781695132953935151192) (lf 2617319431)) (node (lf 61026049810447) (lf 963882476215304259) (lf 61026049810447) (lf 61026049810447)) (node (lf 128107668906181) (lf 9371909855430677545006) (lf 128107668906181) (lf 128107668906181)) (node (lf 108807751456828358694338600) (lf 91268592222216) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10671480967) (lf 3375457) (lf 10671480967) (lf 10671480967)) (node (lf 65424633258023) (lf 9371720695450234617886) (lf 65424633258023) (lf 65424633258023)) (node (lf 16443400389) (lf 138550679928886) (lf 16443400389) (lf 16443400389)) (node (lf 1657385143260479568) (lf 8560027918612425900046) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1269907) (lf 918841536971112478) (lf 1269907) (lf 1269907)) (node (lf 2056371) (lf 8264916056523206393896) (lf 2056371) (lf 2056371)) (node (lf 12765696389844770111562) (lf 9372062994310682837068) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 140204310421719) (lf 7674728322658879438870) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 100617059360903) (lf 12080144436) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663171) (lf 9371810775139363586092) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 11141341222) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14093884496544365527102) (lf 129755660517446) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13355901063) (lf 3359023) (lf 13355901063) (lf 13355901063)) (node (lf 1071952929991475342) (lf 15033172035) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1679437) (lf 8265006135112823734324) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 1062950676256882696) (lf 16040960235) (lf 16040960235))) (node (node (lf 1543675923) (lf 3285391) (lf 1543675923) (lf 1543675923)) (node (lf 100617327796375) (lf 98966650126366) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269854576788) (lf 7896125303430559924288) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 66528306159669) (lf 90169885884436) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 8191210140077751713934) (lf 1008898681950502947) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559221) (lf 8265006128515753967656) (lf 12953559221) (lf 12953559221)) (node (lf 1810525) (lf 9372062999808240975958) (lf 1810525) (lf 1810525)) (node (lf 66528440295513) (lf 118758262374436) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 101716168335525) (lf 12214255651) (lf 101716168335525) (lf 101716168335525)) (node (lf 12027736550504451858498) (lf 139649520484396) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1876069) (lf 16846094424) (lf 1876069) (lf 1876069)) (node (lf 16711950529) (lf 134155988795496) (lf 16711950529) (lf 16711950529)))))) (node (node (node (node (node (lf 155659) (lf 139654621561024) (lf 972885284000301124) (lf 155659)) (node (lf 128104447402121) (lf 1116992774085738550) (lf 128104447402121) (lf 128104447402121)) (node (lf 127008023060679) (lf 9150593961442522431532) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852630117) (lf 15973179502) (lf 7852630117) (lf 7852630117))) (node (node (lf 4899020807) (lf 3424565) (lf 4899020807) (lf 4899020807)) (node (lf 3691421747) (lf 16912769148) (lf 3691421747) (lf 3691421747)) (node (lf 100344827939109294114947140) (lf 7896107282434980642868) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15772246187) (lf 8707745983091911983112) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013723795) (lf 3178869) (lf 12013723795) (lf 12013723795)) (node (lf 135802505322647) (lf 9371756724247253647390) (lf 135802505322647) (lf 135802505322647)) (node (lf 65426780905495) (lf 117660629778496) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329300533) (lf 107762072190996) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1335331) (lf 1144006675268616232) (lf 1335331) (lf 1335331)) (node (lf 16980091053) (lf 7896107275837910876200) (lf 16980091053) (lf 16980091053)) (node (lf 761933) (lf 9372081032898448162936) (lf 761933) (lf 761933)) (node (lf 1693419988130267224) (lf 135250937036836) (lf 1693419988130267224) (lf 1693419988130267224)))) (node (node (node (lf 1597587) (lf 3383707) (lf 1108004267937939544) (lf 1597587)) (node (lf 11611234443) (lf 1008911880586788928) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745223) (lf 8264961095818015064110) (lf 57730333745223) (lf 57730333745223)) (node (lf 9003074085041038983332) (lf 936857584546742342) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13624270987) (lf 3547567) (lf 13624270987) (lf 13624270987)) (node (lf 64324987297813) (lf 1144037461594194016) (lf 64324987297813) (lf 64324987297813)) (node (lf 8117504253868195217548) (lf 9150548929844295155764) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127590573) (lf 90169349013516) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5838659591) (lf 3441021) (lf 5838659591) (lf 5838659591)) (node (lf 136901614280873) (lf 8265042151815214858270) (lf 136901614280873) (lf 136901614280873)) (node (lf 9076798002144061472918) (lf 117661166649416) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905641205941) (lf 7969930269934786052116) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 99517413531813) (lf 1116987276527599660) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114341567) (lf 9371954888128416448552) (lf 17114341567) (lf 17114341567)) (node (lf 17114603743) (lf 738675560435449868) (lf 17114603743) (lf 17114603743)) (node (lf 16712016089) (lf 107763280150566) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 13221568645) (lf 3375389) (lf 8560226107782356140102) (lf 13221568645)) (node (lf 130304812884133) (lf 963880277192015939) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595147973) (lf 7896125293534955274286) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911047) (lf 78074452492296) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552835717) (lf 3178833) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702859460773) (lf 9371702681051725103134) (lf 134702859460773) (lf 134702859460773)) (node (lf 1728595) (lf 8265042165009354391606) (lf 1728595) (lf 1728595)) (node (lf 140203773452463) (lf 8560262104693537964044) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 963870386419851398) (lf 774708756708950046) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1564861) (lf 9150548917749667250206) (lf 1564861) (lf 1564861)) (node (lf 136903762043081) (lf 136353133035596) (lf 136903762043081) (lf 136903762043081)) (node (lf 65427854778423) (lf 129752439291926) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 56628540203047) (lf 1144009973803499566) (lf 56628540203047) (lf 56628540203047)) (node (lf 1581247) (lf 7527091331768779194412) (lf 1581247) (lf 1581247)) (node (lf 15101305041) (lf 10403102742) (lf 15101305041) (lf 15101305041)) (node (lf 14020088513050138345532) (lf 16376070260) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 2617434119) (lf 3326245) (lf 2617434119) (lf 2617434119)) (node (lf 11142328850567594852390) (lf 1117004870861127756) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 128107668906121) (lf 9372062977818008420398) (lf 128107668906121) (lf 128107668906121)) (node (lf 136904835899561) (lf 108860778528776) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 783713206178758790) (lf 3514795) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11437512784544503578646) (lf 7527055295275178770462) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16443449541) (lf 9150593966940080570422) (lf 16443449541) (lf 16443449541)) (node (lf 1990771) (lf 114358739402766) (lf 1990771) (lf 1990771))) (node (node (lf 156136825651212) (lf 1116982328389730334) (lf 156136825651212) (lf 156136825651212)) (node (lf 1548349) (lf 8264925063722461151272) (lf 1548349) (lf 1548349)) (node (lf 1810587) (lf 139652339056726) (lf 1810587) (lf 1810587)) (node (lf 140204310192311) (lf 8560226081394077073430) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8486322024707362447522) (lf 1116991674574110772) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 11953940559313576148996) (lf 9371846803936382615596) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1876131) (lf 1071947981182058534) (lf 1876131) (lf 1876131)) (node (lf 17114718399) (lf 127557308317776) (lf 17114718399) (lf 17114718399))))) (node (node (node (node (lf 1138821) (lf 3195139) (lf 972886383511928902) (lf 1138821)) (node (lf 128105521160329) (lf 1144014369366499382) (lf 128105521160329) (lf 128105521160329)) (node (lf 963880284776317062) (lf 9372062976718496792620) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7852564517) (lf 16510050422) (lf 7852564517) (lf 7852564517))) (node (node (lf 13490004103) (lf 3359035) (lf 13490004103) (lf 13490004103)) (node (lf 7717969971) (lf 17047249022) (lf 7717969971) (lf 7717969971)) (node (lf 130306155323595) (lf 112162266251316) (lf 130306155323595) (lf 130306155323595)) (node (lf 68726792478765) (lf 8707754990291166740488) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 172051) (lf 3162487) (lf 172051) (lf 172051)) (node (lf 9076653869361651925142) (lf 7896026205547059920926) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415303) (lf 139650862661696) (lf 135804250415303) (lf 135804250415303)) (node (lf 13724918087124272316468) (lf 127553281785876) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 417827) (lf 864785697394393132) (lf 417827) (lf 417827)) (node (lf 4362592303) (lf 9371846801737359360040) (lf 4362592303) (lf 4362592303)) (node (lf 16980386013) (lf 10402988040) (lf 16980386013) (lf 16980386013)) (node (lf 16712130793) (lf 1044936279626416164) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 1409359877) (lf 3293449) (lf 1099009163311087726) (lf 1409359877)) (node (lf 8633859947400709554314) (lf 1135012667535679552) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874309) (lf 105564793733166) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 1044943975603830854) (lf 7047274535) (lf 7047274535))) (node (node (lf 3020005387) (lf 3293509) (lf 3020005387) (lf 3020005387)) (node (lf 11363716799950764670996) (lf 1144050655733727352) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 8707854109071898083468) (lf 9298167918430513791028) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135037413930598572) (lf 9002749775282748817420) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 84023517546408279781031942) (lf 3359103) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1116994424628740264) (lf 112160789856286) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 66526963769431) (lf 139651399532616) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980549813) (lf 7231862349700968775702) (lf 16980549813) (lf 16980549813))) (node (node (lf 99517413499013) (lf 1144021519279570988) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819226783) (lf 8264925065921484406828) (lf 12819226783) (lf 12819226783)) (node (lf 1144037465621446814) (lf 101165472776204) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9187586568371679461560) (lf 129753513033766) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 11074183301) (lf 3490077) (lf 8781623065464292442182) (lf 11074183301)) (node (lf 1062944631225090188) (lf 1135017070347386952) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912455614601) (lf 123156980039726) (lf 114912455614601) (lf 114912455614601)) (node (lf 15503777959) (lf 7674512142180183867400) (lf 15503777959) (lf 15503777959))) (node (node (lf 25840603750407) (lf 3211609) (lf 25840603750407) (lf 25840603750407)) (node (lf 9002857885867424759972) (lf 7379472335485979164702) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728659) (lf 8265060179407863906358) (lf 1728659) (lf 1728659)) (node (lf 139654017663150) (lf 82472901722126) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 5972877321) (lf 810737553727979550) (lf 5972877321) (lf 5972877321)) (node (lf 2056381) (lf 9298167906335885885470) (lf 2056381) (lf 2056381)) (node (lf 1117015867454570696) (lf 9150548943038434689100) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136905775538391) (lf 936849887629803542) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 88859811120685952352403462) (lf 864790088998453300) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1581241) (lf 9297978762848117375020) (lf 1581241) (lf 1581241)) (node (lf 1843417) (lf 747687708499165220) (lf 1843417) (lf 1843417)) (node (lf 16980484317) (lf 118760409858116) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 10134560903) (lf 3309863) (lf 10134560903) (lf 10134560903)) (node (lf 96218744414351) (lf 1144026463994478659) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560262138234951729288) (lf 100067638165556) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1117020816129425576) (lf 129751499767816) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1171593) (lf 3260771) (lf 1171593) (lf 1171593)) (node (lf 101717107957911) (lf 9150368773764572102686) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832672917) (lf 9372062982216054931510) (lf 14832672917) (lf 14832672917)) (node (lf 16443662515) (lf 972878684111962126) (lf 16443662515) (lf 16443662515))) (node (node (lf 1288081174635470870) (lf 1144001175226966046) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 8389140541) (lf 7084369471799921393704) (lf 8389140541) (lf 8389140541)) (node (lf 1826971) (lf 138555109113976) (lf 1826971) (lf 1826971)) (node (lf 9372063017957968232630) (lf 7969741127546529169444) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1384489) (lf 1144013269854871604) (lf 1384489) (lf 1384489)) (node (lf 112713432342661) (lf 9150503889449974857772) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892515) (lf 13154607172) (lf 1892515) (lf 1892515)) (node (lf 17114833089) (lf 135253889826896) (lf 17114833089) (lf 17114833089))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 972891881070067792) (lf 1138823)) (node (lf 1044936279962468488) (lf 918839888039215168) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1646665) (lf 98967723868206) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 135252279517302) (lf 15638241477) (lf 15638241477))) (node (node (lf 13490266249) (lf 3522875) (lf 13490266249) (lf 13490266249)) (node (lf 16308936883) (lf 1135024762163740739) (lf 16308936883) (lf 16308936883)) (node (lf 121510062301381) (lf 9298077846437966217268) (lf 121510062301381) (lf 121510062301381)) (node (lf 8389500973) (lf 8707836055084459556872) (lf 8389500973) (lf 8389500973))) (node (node (lf 3556941829) (lf 3424633) (lf 3556941829) (lf 3556941829)) (node (lf 106115288719541) (lf 7379562407478526738462) (lf 106115288719541) (lf 106115288719541)) (node (lf 118211661586583) (lf 9371909865326282195008) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114419) (lf 972878684514615316) (lf 16712114419) (lf 16712114419))) (node (node (lf 1466531) (lf 918841537910636588) (lf 1466531) (lf 1466531)) (node (lf 4228309023) (lf 123156577386536) (lf 4228309023) (lf 4228309023)) (node (lf 1826911) (lf 891797947497889800) (lf 1826911) (lf 1826911)) (node (lf 136905775456441) (lf 9076680879959936892964) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 2483134469) (lf 3162383) (lf 7969885260326791331908) (lf 2483134469)) (node (lf 59926403915789) (lf 1144021520621748288) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259970569) (lf 9371810776238875213870) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798663) (lf 1130522267685158992) (lf 7986798663) (lf 7986798663))) (node (node (lf 5167751181) (lf 3227975) (lf 5167751181) (lf 5167751181)) (node (lf 134702322573477) (lf 1144052856904466556) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510223437) (lf 7527136373262611120182) (lf 6510223437) (lf 6510223437)) (node (lf 1957999) (lf 108861046964236) (lf 1957999) (lf 1957999))) (node (node (lf 100615985488007) (lf 3473791) (lf 100615985488007) (lf 100615985488007)) (node (lf 499763) (lf 9298077834343338311710) (lf 499763) (lf 499763)) (node (lf 6510288969) (lf 9371909869724328706120) (lf 6510288969) (lf 6510288969)) (node (lf 69827109511255) (lf 91269531746326) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 6641602578041397330052) (lf 864786796906020910) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1581121) (lf 7084360466799689891884) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517712) (lf 16845488142) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2072827) (lf 9003056034351061729318) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1105927) (lf 3440927) (lf 8781623070961850581072) (lf 1105927)) (node (lf 1433647) (lf 13690830915) (lf 1433647) (lf 1433647)) (node (lf 119311039013061) (lf 8265105211006091182126) (lf 119311039013061) (lf 119311039013061)) (node (lf 8121032745) (lf 90169080578056) (lf 8121032745) (lf 8121032745))) (node (node (lf 1215997190170861574) (lf 3490139) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 9002857885867424645268) (lf 8264916051025648255006) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564352197) (lf 117659958689846) (lf 14564352197) (lf 14564352197)) (node (lf 7449976913) (lf 828752500919402510) (lf 7449976913) (lf 7449976913))) (node (node (lf 153937533648904) (lf 900806791725080606) (lf 153937533648904) (lf 153937533648904)) (node (lf 2056383) (lf 9372080983420424912926) (lf 2056383) (lf 2056383)) (node (lf 778315) (lf 9298167931624653324364) (lf 778315) (lf 778315)) (node (lf 136905775440087) (lf 1071957876451164182) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 100616656707719) (lf 918841538447507508) (lf 100616656707719) (lf 100616656707719)) (node (lf 680003) (lf 7896071249239915102252) (lf 680003) (lf 680003)) (node (lf 827459) (lf 101166076878884) (lf 827459) (lf 827459)) (node (lf 14093884496544902529118) (lf 114362497499206) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 11208351879) (lf 3260715) (lf 11208351879) (lf 11208351879)) (node (lf 131403384938639) (lf 14362001475) (lf 131403384938639) (lf 131403384938639)) (node (lf 13758980235) (lf 9371765743541136310324) (lf 13758980235) (lf 13758980235)) (node (lf 1117020815994978472) (lf 936849886690279432) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 1712265) (lf 3211625) (lf 1712265) (lf 1712265)) (node (lf 101717107859607) (lf 7084360459103108497438) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269854691476) (lf 8265042170506912530496) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 9224480056519836713138) (lf 828744804740546580) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14966579351) (lf 918826693899681832) (lf 14966579351) (lf 14966579351)) (node (lf 499757) (lf 7527136365566029725736) (lf 499757) (lf 499757)) (node (lf 2056395) (lf 9298167937122211463254) (lf 2056395) (lf 2056395)) (node (lf 2039929) (lf 107763145932836) (lf 2039929) (lf 2039929))) (node (node (lf 57727112224777) (lf 900819991971561526) (lf 57727112224777) (lf 57727112224777)) (node (lf 13758931077) (lf 123156845821996) (lf 13758931077) (lf 13758931077)) (node (lf 1990851) (lf 13959913552) (lf 1990851) (lf 1990851)) (node (lf 16980582625) (lf 135254426697816) (lf 16980582625) (lf 16980582625))))) (node (node (node (node (lf 1204363) (lf 3449251) (lf 1044953873154637912) (lf 1204363)) (node (lf 3154468875) (lf 12885450816) (lf 3154468875) (lf 3154468875)) (node (lf 40136939708425) (lf 7379517380278345973806) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 1130517868833275972) (lf 15906676901) (lf 15906676901))) (node (node (lf 9597722763) (lf 3440961) (lf 9597722763) (lf 9597722763)) (node (lf 8929043885775664726162) (lf 1117015863829921888) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130306960629957) (lf 136351522422836) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127639757) (lf 81373255860236) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1237015) (lf 3219847) (lf 1237015) (lf 1237015)) (node (lf 136902151184567) (lf 9150449838557864919070) (lf 136902151184567) (lf 136902151184567)) (node (lf 9076798002144061571270) (lf 112163608428616) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443662517) (lf 7674728321559367811092) (lf 16443662517) (lf 16443662517))) (node (node (lf 55528357437477) (lf 963864889196724268) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523341855) (lf 9298122875837170237480) (lf 8523341855) (lf 8523341855)) (node (lf 8523604055) (lf 1130522262853320712) (lf 8523604055) (lf 8523604055)) (node (lf 16712114361) (lf 8781623046772594769956) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 4630814725) (lf 3375385) (lf 8560226106682844512324) (lf 4630814725)) (node (lf 11068532865973856010252) (lf 13423108168) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57730333745161) (lf 9150485876150976970798) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577798375) (lf 1130533264412213352) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552835723) (lf 3424585) (lf 112711552835723) (lf 112711552835723)) (node (lf 101716973625493) (lf 92369580261406) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027432137) (lf 9150449851752004452406) (lf 14027432137) (lf 14027432137)) (node (lf 7449927727) (lf 7305793435686459179020) (lf 7449927727) (lf 7449927727))) (node (node (lf 819742003734659206) (lf 98966985793588) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 516139) (lf 136350046027806) (lf 516139) (lf 516139)) (node (lf 15101272279) (lf 9372062992111659581512) (lf 15101272279) (lf 15101272279)) (node (lf 69826975260727) (lf 108861718052886) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 8412526040113556504708) (lf 963865988708352046) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 175926223028284) (lf 8264952087519248678956) (lf 175926223028284) (lf 175926223028284)) (node (lf 1585320401323098192) (lf 16845537300) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 2072701) (lf 14497022040) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4764803079) (lf 3195173) (lf 4764803079) (lf 4764803079)) (node (lf 34637770711055) (lf 963882483530252364) (lf 34637770711055) (lf 34637770711055)) (node (lf 119310502109321) (lf 9150593962542034059310) (lf 119310502109321) (lf 119310502109321)) (node (lf 136904835915977) (lf 7969741112153366380552) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11745222791) (lf 3408225) (lf 11745222791) (lf 11745222791)) (node (lf 65424633258007) (lf 6641611579735509680158) (lf 65424633258007) (lf 65424633258007)) (node (lf 14161584277) (lf 139650191573046) (lf 14161584277) (lf 14161584277)) (node (lf 202317522370664) (lf 9002749776382260445198) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 1269899) (lf 10940039198) (lf 1269899) (lf 1269899)) (node (lf 1400987) (lf 9297933724652820332584) (lf 1400987) (lf 1400987)) (node (lf 1827037) (lf 9372081008709192351820) (lf 1827037) (lf 1827037)) (node (lf 140204310421687) (lf 8560172038198548529174) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 127005875364007) (lf 963869287243235380) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728707) (lf 7527172396562072010796) (lf 1728707) (lf 1728707)) (node (lf 1892581) (lf 16845684774) (lf 1892581) (lf 1892581)) (node (lf 115457101795695841518534718) (lf 130855172161606) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13356032135) (lf 3457327) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664260750) (lf 15033983072) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 59928820162629) (lf 9150449850652492824628) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 7305793433487435923464) (lf 15906726091) (lf 15906726091))) (node (node (lf 3422724115) (lf 3375473) (lf 3422724115) (lf 3422724115)) (node (lf 135801968418983) (lf 7896017198347805163550) (lf 135801968418983) (lf 135801968418983)) (node (lf 1761367) (lf 8265060184905422045248) (lf 1761367) (lf 1761367)) (node (lf 68727329415221) (lf 828752501322055700) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1581215) (lf 1008898686447255592) (lf 1581215) (lf 1581215)) (node (lf 12953559213) (lf 9150449844055423057960) (lf 12953559213) (lf 12953559213)) (node (lf 6510321741) (lf 9372081014206750490710) (lf 6510321741) (lf 6510321741)) (node (lf 66528306077785) (lf 127554355527716) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 92919941079177) (lf 12215148598) (lf 92919941079177) (lf 92919941079177)) (node (lf 12027664485213765386246) (lf 8265105209906579554348) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7315726437) (lf 15570526312) (lf 7315726437) (lf 7315726437)) (node (lf 139654890193120) (lf 130857722298476) (lf 139654890193120) (lf 139654890193120)))))))
set_option maxRecDepth 524288 in
private def p36089 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23b648f88ed0bb922be0c981ea902f00cc3e88709102e22ba487c91d121d474e30b8672a3a319f435851cf888e19b28e6c2f903d5472e33e86cca3930f4401983e6a38f212442a515b845a0d92455d15b1155471601987d0a387062c31c82e1039947060c5863b039944863219120a37f18f436651bd87a6062c31d81cd08060b6427f8770a37722ec8d781caa37303ec0a251b787a618dc2808402a36b1ba43a551b38252100a8d8d0cd116946be46d886ea35b15ac25251ab8c8a1f848b885f10da51f461e8860d07cd149e3e883648a4b14942b48526a35301fc87651a78996148a8d2c6ed0c4217ea488c2e11221468e31b85070805468646d882ea33f01bc04c43138c9601cc209431186220d44189519d8c2a1e8433951958c2a1e8c339491183164652436c86d1077244441d519b8a22104a8ccc011001a04fa8cbc00d0281465631780670399464e376878d0ee110361ed840c907b23f441e519180f2104216bc1ab02360b4e16b834905a5432e03f90caa31f143c206414788b2185c3364143828e00640a1518d8322012c0db46b582020472359c6b50bc21aca8c5c4bd0b1a12ba8c4c92910f7241443d51878c5a19728c2c21d04d506fe31281bea307137c2bd51818dda1cca17ac6ed0c421cca178c2f505e20d928bfc3a9061545f60808140a2f7187485c41a1831200dc11b81a08ee71ee43db88028edf1dbc2f58772a2f33fa47f586d51fcd248e1a28923124107b632681eca2ef0e8c86f51759fda3f9c3bf8fe4927724ec44bc345114e225a8b9c2e7126a222e48c888aa2e319143f0876ca2df133437b516d832a089c014515780be455a8b5c01b0bf545a631d840187a61002819d0330efe409a8b3c3d300d6100a431c863121723f4485516585260d928b1c77b203d45860c986490bf5457e83d8828a2bb080c324807103d1456e48f882aa2b341ec47a48c7a292231a8abc3d30802022c459891d105145561128278a2a717ec3dd86f10af5454631e866ea29f0d1444d89239262223a40ec923103a453646f85b8a2970e3c1de491786da0ef240fc81f122d0f961e883e487fb0f4c1fe5149923a22ca8a3c5670af2129a3e1c7b30f85451631e866ca2870f44301842f07c94506366822506c944fe30184330cb944f689885b8a27716441f584a6a2730e5c091816ea2230e3c88851378e561c6c2fd51358f6a1cdc3eb469d86f21a743e351338b7644c61df912f91ca239c451512d8f6e164c39087d49203161434a8900a257232c42b48118322011431182c1041206f2407c00b1022203a894c68308f5105603e8414a24f16ec3ee9125a0da2372421c919108510561ed851d0c961052891c3b10fd144860c982f7040a07aa88fc605034143161ed90c4a23b143c20944ed89ba13b42bd511b8c2a19ba88cc29b06c9445e2c884aaa22b1ca43d7511385260c32888c36f077d407680b90190efa4072887c10102891fa63dc87e8a21b0f640c880530051442e265857aa21308941254817902e2432883c62500a60fe2882c8db115d217e48f885ea2071134880c64121fd4316288844b0825219e08183649037206c43340ab82be02aa468c8fd11a1214e8628852881f0f6c20750ff87b6104287ec7cb101143ee0c990faa1db0f6c87650fb83d6190c327846ea1f316745fb50e3a1c6214a87bc6b704fd209e4138852a1eb187c35847c18f661f02879c67d0d9143c61e78f3aa1df1ee40f686490c9a1fa2876c64f082143ae32681eaa1d3064c0f650e7820e04fa872c101027d438e49888dca1c317c439950df844a09fa86ec59109e9436e1ed8414a1b3431c2dd50d787b6193c20a50d58326193c0f650d38b1a12f425350d1899613ea41ac9111069356e3f787f31ab5433e2c684a6a19b247c45550cb8c9e07aa464c9311191432642488de90f3249443c4827904e23742dd50c7a0ea237a862c9311241233647388cc9197207c46550c38b2a12b2860c37f214d233e455891f119d42fe4438919109542f6455891f11ed42ee38183750f8942e633e86ae91ff23fc37050b78c8a1b2285ac22504f519de31f866c8ceb19d42ef8676a16717ac2f886c8a163177c2f086c8a15f0f0c49550ad815a1a2c853492f8c8a1db247fc92f126223fa481c11b07ee13f2410c821120542361bb908ca15741b4490509f86e6427a854c195032e0d92853c22504a1429623b857aa1471edc1c386ab0fa9428632b86e2a0fb1ecc83e509f8f66162438187c4a13b0e3483f509b913a21264928848a133420c1dd4875870608940d39097093a0932406c80d10ea088a84bc1a7212b0e0c1254885924a2212849c3dd07be15ea848c2b12111423e08686f909ed42362c486970f8d422e1499089844a0e0c1b250878b120592842c10d02a9420e83a889ca103209c464850aa0ff0a1c173507d8b121f1283dc91d10d11b4642783c08d9f1b3c2f486d0914b226c1dd4825904a2292475c80d11d6177243fc90510fd21f6498887ca0f304040145077899613da480c6e10f8e240483ac925124541ce44d90719262214a837c93910b3239c42c506d926224ba835c0ad04a141a61c1824ca0cf0efc427c92f1262226a411c59d167d0f0e411884e87830f0c19a83c0a0cb160c1b68164a0c716741c8816e8b7f11d425245bd8b7e15442de5061871a0f0282fc4b71a8d) (ReplayFast.packedGroup 6 0x48fe27a923d8ae2129a8ecc03922c618b48ec4f339d423ccc7988f2f0c5a019401c91d922c53e561fc862109ed3e4675085031d593e3e039840e923b01cc48e4f718b5a05f2769c47701553ac61ac8314947b4864498c81510dd174e7bd806f1da600440158047008228f4498814102d248fc7b885d31da93a9686683e28ba701949218ea521d6190c0f4825701ae20e441d90cd116e10042e986371f2e3ac47b6c48107c93a960328ea51eda48f404d80d11f1320e441d90cd116e0f942e984009ee301bc51e891d1ef13bee3098670926301bc51e891d1da6011c7bd91bb126128f676a806f1da600440a2814102d23e547bd804700823e44021802b147a290477d82f71f163aa47c48eff1f1e01949224efb9ef201949218ea51eda3bec7b892458136458c087880b1151490e0329169116e20ec068924181363a9a7c8c06f1f2148fe0498ed2a47b3a942408f6c9f2b01bc2074f91881e3e547cd842f1f213b4e0378ed3013247761078f749da701bc04c806f081e47740798ed32477080c7ba5221a19a486a8eec06f081e46e68ee8f7a9da707bc7bc8f6b1da646f477e82d9221d3b4e76983d31daa3dac753818b22d246f404d8035117a0b648dc8818a42b18b420051dd9ef2108c7bf51bda2d246be8d791c0a377173c8d2c7a70a9d468e309866ca2c712048a14f95884610647ca51358c3a0fe288fc035101d1e5633387950f421bdc2fd50efa162451285dd0b3242d423683a88d690db034c43681ca9f3319240f4493192623e6420c8f92926310b42108f90924b193c209491d8c82104a48cc06b2379205e21a881692031ecc48049138c6646ea482c19321dd126e1ec849a920701ec91048fd884e4852479c3d9234923c603591dc91df0f4c8d148e78ef2458a472c189223d1a763d9869c91b7167c89a48d98b22240a3e4c7b30f9106960c481a4834706240d143e387a20f8a1f4c3d107d1073e0c581ce88070f4c20141cb8316072a3ecc7b50fb11f7e3da87de8fb71ed43ed47d78f6a1f5a46bc7b32119229e3d990ba8f8b1ecc3e243ff87a60ffa202c3d308091f1e3d987c68fbb1ed43ee403d886600f242dc8a710b5214645388509123239c44848c591ce239244cc8e71189211647388449033226440c4831913220c240ac8db102922ee46d88ba918724144614873920a21ca45fc919117d221e48c8886910324944404813924a204a460c9251181224e4988892911324c4444429191fa0a4246ac8fd1225202e48e880a8bbb23cc2ee48d391e2177244ac8ef0bb9157646c855c9127234c2ae489191ae1572440c8d50ab90d1644a834490ef224c1a2481391220d12148c8810521088e43b82228017204c005480b9016002a40ac8150015206640c800aa47317c435751f78c8e10328eac06523ed470603591c0a32310a48ea516f87b646420dfc191037d45760c9915c8c171eec8b741a18c1606828b4c06b22d144a61ee9128a18b01f4862410b82ba042a37bc7bb0ded08be0ca822e83d3064c0f441e78326079a23dc3dd08f506f60c881bc837306440dc41bb832206ea0f2c19303c91a263de868888270f6c209429f832e0a7a0dbc191036d05f60ad817c8fab1edc3ea507d86f641f21fcc3d907f143ae03d90eaa24301ec89050d580fe4352883c3d9220d428e2ca90a29da701940358ed28937126c1fc523786b20d4c18652358996147a919c8371151464e40387211009456628e864b04ab0bec8c941cd8c5e062c8ac81cc849f093c1a58254a463112487f522f88920262916c07321fd0f9e04d80d2807b00f41f3522b80e648a632390fe8627114c1ed850f0625489e33e86aca3b346c420051b382ea04fa459c61d23b121a60c5862d07a6461c47a891d10d222cc8d981cca1170ea48454275820e05120f5c20300e2064c8ae864904e209d40f5522182024882912c07104064732438c89910e1488e3f0876ea4430c240a2521f88ee12aa0f5c1eb05da0d9290bc645242d45668ac865ca1d7064c18490eaa39b064c8e6518f8c96463a1f3c3d10c060f9a909d09b0771460e1e9921289df13bc8c1521d831609840e5521b87a20f9a90cc18b039946ee0c591f704c246ea90bc7e10ed507b603d8193061207b290ac6010efe461a865c1932195484e2818402a4230b0c1e78332a1970bdc865520f80f2436a8e6c64d2399483633e87e10d91482e33f857aa1fb0f3c87e520991f620be46d882f0115435e03f90d6a40f1f2c35645158a3214528cdc07d2335136e26d857aa40b164427b51278b36449a901c20701314806306870e906f247441b51ff808602628fec1730281223e498888f0689473e32091cea3f71bb43b551f9a3de47de3198400922b17c4366441187b6190422a84108e97064c86544fd8e96245443844f989f2158427e51f586fe092a8f9c75b0a4947c620091ef81a647b641d88b6a3d7178436651e98ae215ac28f51e786b209e28f2c34b04f1474e23091d2a3b30f6402691d8a3c70bec19842b385760acc1b2519b8c820f6c228919aa3c3133c2bd51df8bda17bc01451dd87a60b848d191c1235f46bc45d51db87b6184c026844723b3128c1fc44a18942124c2bd51cf8c2e473a28ac5150af544761ed863f08a244728ebc6430cdd475602f91b6860b1f2c40042ff85fe0c141b2491f888e19c248ac8991229)) (q (ReplayFast.packedGroup 6 0x188c0dc529f924e207c3c3529d88f615ea94dc3e1090d4a664248840a52f092c94ac2290d594a4e279929180a244d2082c04f02094a3e02781b6a51b047c39a830ea517074413c52898c3206e2943c07d081d4a1630c9283808a06ea48ec4551239247e30b891ea4eb185493a528190524524200507980ea41e293fc63b039549f6081829e89b701dc26d527b80ea47f2082c105023949e63028031105620a442f907b11ca068c2578371043a21da93bc05b011521de317805d095e4864143839504d621fc43b52758c7a1e6c337527380f248a2938c62508ae126a1f3c07707cd24562f58914a4df012c0dd525b809e496a46ac61111a949b603d82f7115d49ae0278623059606f2910d221105549a644e83bca4cf00b402c808aa4cb07f48655263858206f2930c261095d497e15f811ca4bb185c22c849b809a126a797c2011e5d473630b91cca4b7082c30c9259857e06f292bc6150f3619b292ac07d2201477632091dca3e318d401691f09edb18447b652538c66490e0169156a48311d4344523b85260c3a919d21b116220c404552238c6a01748f8c26122bf022c8af81caa3df18cc8ab51ed8f5a118c33a51dd889a45ba8eac6410f5a114433951cd888e0fe28dcc64f03d1460e40588330171457631181bc9f430a4c1d4830e9f3f157c2914f998bbe06ea7cbc383214d3e4e06284a89f2301c404c4f8d8c7a19c27c4c0f309553cc6281842108053cbe32186191d5f22bc0f481bd211606ea756c62503793aae1a982509d5318940dd4ea180e6104274ec045036d36a6039910091ab00fc90d44af8c5e07d40e544a98952158c25744e58fc242ea26dc2770c9243a21f3c2771f3107ae1d5830e825f139426d412b80d2460a003c0071da9034e0b48184800f001c8ae820700e203cc32181e904ae04ac230845508ce105c7bd8f9300ca3aac46a83e701a63ab404d848100723e22069c071040e190c0f4825701e60f9c0328f2f1f223a846d38da907fe22d445b90cd1076034c0a680011d3a1f447578ea90f460b0c09781ea9e5f019404d803901a63cc441d8503116e0ffa1f3c0651e5e0f9c8f683fe91ab3aac7c98065000e4574103807101e6190c0f482570256119c20b8f9f00ca235445b883b2482034a755cf9300ca3dec003915d040e01c4079864303d2095c095846108ce105c89090eb1d563ab47d0809b0c6e47c2755ceab1d5201947c64eab80ca3aac7cb809b23de46da7cfcf9f1d5a475404d91ee9f27457409584551ef13cbe7c985031e5d45767bf91b9025647340038f7b00ca105c3168401116e20ec07991691d4e457404d825701a547662dc888111bd3e3604d803909023e328e6cf7f237204ac032800700e2105c3168401116e20ec8e68649012e03cc0f4825701a6026c75451cd9ef645a636c8f82a2c70a4c166511f8c9a07a279ac29b0c150f9e7978eab00c20f9a06bc22d0bf5035606b800301a9235603291d507fe140c79a483d8bd21ab21e5c2bd025f0f2c19940079daa001c7b540fb8e5213ca003d1b90256105c07d8f2b000e11847bb80f322d222d40c5806507a6490c753809b0072048440740078256105c8dc8f7b00ca001c7be845f01e6458a003c12b082e46e47bf83fb01f63cac2958469000e1dfc7c284f124a5001e281841722d201947ba88b911a220f445b883b07f6235429e911f02d2035c06881c3000e04ba88fcf75079e46d207dd169116a062c03283d300de03cc9218ea702d2026c8be81411dfa03ec88f51b99ef604ac7bc845500e63dfc36c89251f0546d62d881849f1718f4770c6130cdd3b7e30a863f0f1619ba76ec3ad06c93b6e0918cd69db342cc3ba4ed785861e7c1994ecd9092419274dc06f22f9249632390da91e30b0c27948ef9126211a46acf6b00c23de44788913237a3e1c7c182d90f26488a41cc6ed0f12485a2e9c58d094904ae7bd85d3237204ac038892510723b3476d806911aa026401580470082010c76c8e9b090246d476e86431f16467476b8edf244a183477083e9236223ba8dac069248a141c77091cd1dad23561018ed690733dec2e991b9025601c449288d5040e026401580470082190c0f482571e62010c41c4f8d81a648cc1f14f8b8c86081c7c5919509f13e2e77f814d1f1920e60308f771d4e494c04d8481233a034c7c288390c1a43341f44f319e623cbc7508065013612047c4cf8901a523560958071124a46e42e98f7b11aa01847c58099008e01047bc91639efe3ddc8ec8ea69f1748ec0954f338232042a796c03922c52356038892511aa026402380411e6523561018f2c82573b547b58f8b0ba646e446a91dd22d222d445e88711e5603cc9218f751a4e18ec0c5806507a6141c095812d039e03347538f87101e493401c86171eed3e2e46a891d23ba3e2c7cdc7a90ce9235676a91b90ba63dec7c780f31e563de47ba8f6b07a601840c58f9b22d2490c45a88b9117a048c090812511aa21c40e780cd1efe3a9c4079245006a3ddc77e84f11f0a46d43bf84e91ef946d66998793236a3e1a929cf7d029a3bf2924cb87024a2af28dcd249237646e2005c00b01a54946023924f8c2e0fe28dccf8f23713e6e317863b1f3549267bd8f8f2491493631f87970ce5492e45d8125080949267be84211ef1491e14c810a801720ec0055245807218b48b191b10805) (q (ReplayFast.packedGroup 6 0x11766dd845b1bde000c6d58e0708ba01146c787a70c1237dc2189253233a37ca304c61308c619b222ec45b0006184c02a846726cd116e001861300a6011c0288dd11b1e36ec22d8a3908ba18249b3c7a70cd9475600980150c260d6c2ba90c58cfa19b43ca8670917746746f9863b10c310948ab46099b76363c0ad86290c8619046ee8df300ba052c6e3860909fe466416c91c110de22ec202460982ba056c0a0445b83de07c46f48ddd2242190c6e3844b029a37ea225c45d0f5a19ca001c45b0c1237bc02980471ba2363c51c800303de07dc0f88dff1bd2377430b845d0f5a190c3394003869a0d7c128845b1c0636ac3048def1472014c6e8823700a236ec0238d8f005606844308865106a46848ea8dff089637dc241843d0172000c045444b9bfe37440d088652342363c22b844b16b637cc02f842b01152d6e8629104889737fc6c78b5b085637cc22586d51c0d2d6e6e882371b1e05740ad8b5b02964cfc09f8dc6a3ab014c6e88e031b56068442e907b00a236ec0238d8f02b64d9c8ce91d51be6190c6ee91c102960b648cc8dc6a6cf36ac7018dd1046e36ec1a6835f04a215e42b3835b095637dc24184e71c160b541538bbaa3ab1e9c0a3519da33644160a58dc69473011c6c78051233a36ea304cdab1c06116c1a6835f04a215e42b383e10c1212142569105046e3744022804f1b1e36ec51c919d82a237ea51cc04f008a363c1f0802b0ace15d451c919d07ca22a483d91d50372188c27d51d5809e36ec0228d8f02ba056c0f7814b1b8e37a48cc814103fa0b642888ddd238237ca8cec417086e107c9b98dfe947301146c7804f069a0d6c0d581b5147210dc20f8dff1be619048ea919d05a128e60d5804f1b7601146c783d100560f94454936714722e0c04280af26d54d9e0278dbb008a363c0ae815b0296371c6f4919902820c5c2a28184a20b159c2bc83e1095a36ac701848508b60d341af8251220a013c9b38de8a33b105c21a919d1bf54d9e9b38dbb058204545dd536787c24d9a882c5670af20f842568dab1c061214304845b00560d341af82511ba244146c7805526e237a29b9d1011be54dc6242815b15a218241f488b11036068404481f117be37749858dc7024a053c5f585411bf544166e8802b008636ec08a81a5834a4414432444b889648a29b7c04726db010c27a47a18c2a1e84336515f8c76457a9b5c10f10154da608a8dc0a6cf159c2ba84faa6cb0bdc8cc53638b3a0ce29aec64303d1441688283e8a6b3057c0ad80e6932b039c6da445b869a0d7c128857902ba159c0af8e031b564d646e8823708b64d74256445b9ba208dc0ae815f132a120c2428df71bde0f6401481930bce37741fc845b08b2363c10a81f112e54d666d58e03069a0d7c128857902ba159c0af8191221a4d8401484ad1bde07bc1ed84850c1200e46f9936314760f9404b88b11b1e20c49ac5363883a107c6ff820d1b1d4d860ae815f26c1457e0af815b01ce095c8af5361837606442f28028a6bf0e441de499582ba057c4ca899700514d761ec899b00514d6e224844704294d6602f808aa6af04940b65355816e059a9a9c61d0c3613ca9a8c58125c54d3e2d5875b0276148a9a6c38d05c60ef4445889ea6971ef4341857aa69306540c98278a68f160c34353458e5213e29a1c133027200a29a0c59b0f6a160c440533f83b2085299ec22b04fd4cee38e872d0bf54ce62cd92a7266f44942dc53358b32166c68b533388e611ac32090daa54f0e649535331a19216e2997d0c90b754cb62b8856b0a450ce60b8823fa1c616e211dc23f067208ea995c3a50766201a994d03f1d26107c82352d586d608f2140c34b068e074c96a427d85020d4c13e532783a20c42992c1d1264748dc13d47c38e060de434b87c3124e24a4443887b05554c8642787daa63f1adc0e083a304f54c7632681e6a637160445353198d824c5e1cf85a30fb94c5614382e2a627195c3c353119f861f2c7e3530f86e2066c15752c3821a4b0a986c5850f8d4c2e17b807b21c949f6379927ca1ef032c87b530980f60792983c61f03714c160e182648557066c11c834305554c0e36087d8a6030a1c15552ff843a2484494887d10f62084133823903e61b7a97ec1b90c46187c3ea52a78b364a9a11ec21d04791a762c2869ca5f707748bf52f9902a234a969c59f25a54bde1c987da919b233428552ed81824bb297ac225076209fa979c1a705994bc6321866ca5df1b043ee52ed817600a2975c1a704214ba614982d0a5cf42643e252e583ae0c2a954c5a325514b8e1dd92e1a1061f1a96fc4f7113315c425544879132121a96ec88b10ad4b6e32481e6a5b341b43ee4fad83e23eb296bc1dd25ab037c13c491b904a246a969c7370fb54b4632b8fc0a59f092c966c61f03794b2e1bd85890d161f1a964c7cb04994b1e0d382cea58b132c29052c38df20b42960c1c305c94afe08682d2a57b01dc01448ff8d8223fa95dc0c504a123fe47f87dc9db3191476c51898d2e235c8c48238a57341bc0b852b78c961032343c11502c902a612880a90d0e11ea95ac2d525670d64126448b8aae122a958c81f12694abe1d1827e89b313642bd52ad8e8a1f6a955c12905cd4aa61cc92a78e721f6a952c0e104fd3e368588f8ca547190c0f35299a532054a466c8cd1271226644c892aa543) (ReplayFast.packedGroup 6 0x13c6dd481788220ce46fd812b1bfe01142298dd103e643b46ee471583ee07d46e88de91bba49948824411825637fc19c87151bf6000c1af834d0822205c6c78437087a10ac6f78df71be6014c0288499049636ec5ad893f8bd21ac240bc0471bde10bc07b8df6882304ac6ff8339123200ac6d58411008e011402180f71bde37446dd8df71e5a22c440d8115034510460958dff067224640158dfb1b1e205c208808a9233180c3028def00a63742208c82b10be4334015921b1bde014c2088dd09177486c6f74829835e092a40bc15d02b6017c02e805b1be637746e3851102920bdc6f44715867200ac0958dff0006056c2fe861d0c3e186c6f788170e2a363c02a8437243622c44188de90116017402d91d48e2b159c2ba8714902f37442b3857503ee363c38ac04309f50ce66fd815d02be1c5401485e502be05746fd871500520f6c6f98339025637fc001870b1bde107407b8d8f00be180c6d580390ace15d490d88b11062022c0f781f70fa237a46e8926309f51f460f781f71bd249646e8471580060ce43858def025637fc6d5835f069a06441258715086e03dc6c747159bfe06446e881931bba07cc07b821512ea25cc05b84bf12ed1c2e30e845708b712641fc4411834613a42738dbb054e382a19cc003025637fc0af815d067200a42f385f5069a0d7c0c8824b1ba210446fb845d06b61abc3e58e0b08b6105c21186551be613a42098dbb05aa150c15389e688b737dc6ff86d9032237440c98ddd03e636ac01b8d8908b6363c02e808b01f2032c93c445b9bfe06446e881931bba07cc0ad845f12ea084c225c5cf079e0612208c5790ace112a19ccdf7025637fc6d580030af20d7c1a6856707b20f6c2f285f31bde129c796842f090222b451d890b08da1ac4356824b0f7e1f2c7058339041237a219cc3d91bde180c2f28979037a195c1508a670e161e443748e0e825736ac001857902ba159c0af845b08ba04ac01483d907b637bc6f984111bee129c240841914761c546fd846701f2032c6d583d91bde12042f9861306be0d34358824b1bf6056c4ae83d91bde0f6c6f984190f4e173c3378a6303de08042ce8583067237741cb91bc8e2b0f642f986130ace15d429586ad0f9613ca208cdab02be057422d812b00520f646f7803907b637cc2f985f708ba000c309835f069a46746fd841b0822092c6e886b10c2211f41f288a920f6452407b8d8f2322383c6f487970cde07bc10289191bb9104638a84110cdd1c566f483d90ace15d43d184f28823082c6f4412b88b61174001812b1bf646740958dfb069a0d7c0c8824b0bea116c00186131b5615e42b38df70822112e25386b0882306446e8803708ba0d341ad84e91b76139c70582d50c1e0a9c4c480af0822112c6f44411927e064c6ee81911ba2061c0f788bb0346363c43280ef1b6a043c0318814825736ac0c88dd1006e0d341af824b0bea064c22d845d0006184c20881ef0e2a105c358847d0fa2451c9ad84611be6363c02f812b1052022a3e8c4170322374422c844d1bde37cc308812b11520f9238ac6130cda1ea46f444118e2a363c3e884111be51f4622d845d0006184c3e884170ce11f4629587151b1e36ac0c88dd1006e116c22e812b115237a440b8def1eda1f446fb8e0b08ca465240bc45d0ace15d48e984610f4647fc27b412b83263774035863b02ba056c8a4812b236e100c6e38e0f09fe052417d8de88e2b36ac0c88dd1006e064c6ee834d06be092c22d845d0006020c0f8805d12e63bec05b841712ee12fc07c9147088e457c6f9445d82ba057c8ef445b8006184c6d5835f069a0054009845b1bde11740f789951b1e47746fd8435102e47b438a85e90d62092c0278a388e2b363c6f78dfb086a47b430986710cde113438a8df30cfa03c402f8db5013647f28f6c61323da12fc33851fd9b6a0d7c1aa8e0704fe47e40f482611bb947b61af83550c7a190c3208e071bba09ec6f9805d26b236d404d826123f1205e22d91dd08ba07bc00191ed23f91c562fd86ad0eee1b9c3df87151c16183440b51fd8c26159c2ba866f0f3613ca8f6c99523da03e28eec45d03de116c6f78dab00060d7c1aa91dd1bee451c24091fd0c7a190c8f68e071bba09ec6da8261188947f630987a70cdd47b61af835502be056c31e864304f6039a8eec1ef23da37a24cac45d03de116c4ca8dfb08ce3a963d38674932b010c2b385750a5613d222ec45d1bf6116c6f78dab132a363c7528df7147210d4015815b009e37447b688b11062022c0a7805d1bd247566e3930b1bb93a9622d8def08ba37ec4ca8d8f086a00ac0018dab06be0d34752804f0496374430891d5105643348e283e51c1611f43e586b2a3ab37ec0ae856f0aea056c9338db5029e47746f48dc723fa439417d851e9d4b11746fd89951b1e28e60a88dba932b117422d85670aea4db222ec45b1bde36ac1af835508ba18f432186411c0e377413d8df3132a363c07b84671bee451c240841901262e0a4cac06b02be056c20f91f11329117622d8def0056000c6d5835f069a1174021804f1b1e092c6e88a391c0e3a946fb919d8f4e1822752c43124a63db46f988b1233620c493b8dc69473184c2bc85670cfa47543588463094d117622d8def0056000c6d5845d23aa105c228846308ce37cc6fb8d8f00be12040458ea51055)))) (q (q (ReplayFast.packedGroup 6 0x21940908df30c1200f48f748f1805a23c46d549139c1e18dc8ab482f8c7a483222dc45908b5182620b841f084a25da090c8651c0620bc0908dfb087610d46fb92671bdd04864178417024201e46da83db10ca47746ee805d0fa200f47018e0b1c0e18246d5809b10d9182620b83db23ba1904041815f23b637bc2188df7093a182475280c90f5a0924108482f824201e46da83db10ca47746ee805d0fa200f470189131bf611447058e0723e2496c6d5886f11e220ba489c12100fa28e2090c3db10ca47743e886411c0605740af80030052476c6f789131232048251cc14f1b8d04866f48dfb024228e248ccddd06aa0d6c88e919b08a2383c18a8dc705c227da489c613082e10d49b38dfa90cb1f44701800d000601346f78865083e10c421a8df31bee37ec320919c90cb1f4470188651b4637a2432c9131be60034001802b0fa200f47018ddd10ca381c91180eb1b692196320800d0006004c00a86130cfa2192489c00d0006004c00a8e030fa2184c01e805f1bd2368c48c8ddd1c0e25d44898db49b47190c10292649b1303ac00149198cfa18f4432c5fb10ca48346c448658d5a031c35747d19c061f4443284171166498a432c8651bfd22ee0c8804b005121963e88da310ca013401e8def123203ac6da8059246521963e88da310ca22ec1ed91dd007a36cc701882b219a369a432c8bb07b647746d187d1007a057c06482311b5e239443291a11b67022c02e805901d636ca6d7ce0302be03241248dd09b471f444788e0291771f4401e8e0302be37cc02f88f1011620ac866885f1b46369c064804d123222ea6d3c47d093a128c6fb91431bdd368e01e8e03046209244728dd091e3057c0158033006237bc6e884a3049203223e8c00311e201dc6ee87d1232a37fc6d1802d1b55368e317803d22ae37ca478c7d111e237ca6c4c35b0aea1f2c37b48f18006015c006803d1bfe10ac31692430c5a10ac01e8da3250236246d747d18006020c03c80f9000601fc3e8835500f20d7c13c800d007a380c6d3926711e23772933c44308b523c670388f10006015c92d886f2342022c931cdff086e37ba92dc635039609846da50ed888636ea6c4c08b24ce36223e8c00300f2020c6ff80f91b56000c03c8db500fe377402b803d1c0643b48f887d11c0d43b620b84371b7637ba86cd0d90f8d36ee24c91068fa30d54001807906be01fc13c8da71c05112e32386cc807b380c225803d21da07bc6dd9253000601ec3e84dbb9bfe07dc6e8403d807a363a3e8c44b03de371c6ff81f71ba2187c9298003001a1f440a58dba889737a4225926303de184c9298003001a06f46f482c124b615d42b384f6a4a7012c9295263807a498c6ed52658c263792931c6430c2607bc6f48de58f5219ba6edcddd1ba207c46c74d8b9b1a362c6d04dcf8ece0c526c6cd8d1bca07c46ed4d8d83ea07dc6e74d8b9b1a07cc6c552538c3e09240dd524d811e497a01ec03d1bd148860748002807b00f492f806f1b8d00f601e800d0082000a4c9c15d02be17cc2fa8028807b48840f7925f00e200f44c9861300e601c40369253011e493292fc0f30005494e2b7811f0aea14a41aa835f04f236d46f98ddd1c0e383c1308507189900f66ff803d1bb948860f7861f102206f415f85670aea112c27b51fd8c8a1b328f6c4172441477e07a8002a3bb05740af819300fe00a2225c15b0895475603d82f703c921b6130863510d9474e2d18170a37f013c9b051bd8b120dec3e351b9a0e60ef28cacdff085637ca8afc07f237144162c487c6a1db37740fa8dfea1c3214449687c6a18b168c954906f22713db621292529df718fc3cb866e9327006c00e863d1325382e309801b003a0d6c2ba863d2189369e32391ca9b4b1d4c28f4d8982ba00bc478925f1b492d6e33e91be947b05740af83d9008e00a24bac35f06aa25d251dc6130c7a4d9a4cac2010cdd264e309835b0aea19f47c585fb0f461e5c37b497584f64d624b9d0e10d5d25064a08429083e38824a0ce19086a38aa478c031005a369a434c63d0d91205e0788d9a8e2b1914906441180a21ad219cc05f0805073633e91608007000c6f4412b81ee11a201ec1f31ba100de1ec83db08dd000e19c812b1bfe000c0ae815b006e050409f82d905ee0bec6ee8e0f082225d44b989190efa073438a805d11ee363c866803c882315d4295856f0a3e0f6c707877d02ba057c4ca80290322374430281f3039a01740318d8f01de36d201bc33902ba057c6e38411102e0f6401b80290326377240bc52b102e04860ae85670aea23c408e40379b8e019c0958dff0c5e000c19c8411132a36ac1af815d069a057c1ec910d0052092c6e880370c0a07cc090814f029a363c6dd844909e237cc705877f10d10486033818b02b625044c98955015e04840918a3c932b105c219843912ef37bc6fb845b8c3a116a208c411067125d621f84331b1e011c6f7497383e607d46e880451b1d10466e384110086205e0a68dba882310446e347158c561df432e4411829e363a01ec047008637bc01e8dba867304ac6ff8dab02b60ce420887151be618b440b8d8f008e01146f78dd1083a07cc07b8de91bba37dc9128f2d26ca383c4548dc7229201a42838402902f07dc0fa8dd11bd237740278dbb02b64d94882471588220ce40958dff102e363c0fb87151ba2) (ReplayFast.packedGroup 6 0xe7c6f7812d27654a661bd9299210d4fce15a8364a7e3222442353ef8786264a9f6c2930eaa0c329f5c06f02894fa6020824aa7cf089413c90b501961adc83791d2a7cb06c451c53e380e2447a9f0c071115d1b2e31e86caa7bf105c32e53dd821a0b52837d06f262d4b9609b92e4a5ab0ec496a53db8b3e40ca9ecc3af21114f5e3ad93d582760c3a9e9c12305cd4f462d191388b0b161424187c6a7830a4c9d2908b0f764f029e7c38d07794f36843907d26c304349b052df8b224b7a9e5c2290499218e431870e84d716b41d9826aa7930a5408082cca78f0d6416a53c586de1f129e1c7670fd14c0e39c9302a7334e643ec53c18526422c1d487bd23894efe0d3824ea6db1b1c89152d58d8e1b149b647278e4e06b41695269a5aa0dac43c9268a77b187c16a53bb8e6a1fa29dac1c327694ee634587cb04720664167538387621b1c13d864d24c5136e056825284d74e0c26d92628443088435d826aa76f1f2c16953b59f4a4a8c7e053b3a0de05ba946cdfb251a05ba9d8c5610ae212b29d7c19905a54eb61c89212a757065c9b850f7a62e43dc8e953a98f8e42bc4c953a78f7a08a41b253a5870606c439382cea74736cc13353a18ca6085a9cfc697043a08e29cec0ad222d4e6e142888ea7330d0c12d82e4a72f057414a908881cb16241bd939702c9038e07280e2a72f42bc83e539590f621329c9c07b03d14e46839816aa71f0d6413d538d87224e2e8dc8daea71341cc0b853878cfa09329c2c38306b20ad4125538383da241403b8976a3d7177c8f544db89b6241403d817ca70304a40aa537f83863e929bec35906960d7c06b537b86b20d2c16740e381c600a29bcc471093211ba9bbcce1024a2c429bac2970ded4dce16782d1009e06ea4d2c9a3134a17ea422c84511452fb634b8beca6e30a54014536d8706422485482970bf547e62c883eb23f213ca9b5c36526ae15ea9b2d25305a94d8637c82d4a49b1d94926535b83a6039413e535984f64c3413f535788ea11dc117535587621ee43b2875f01ad4d46026847281af42a406b8364a6430e441c68b10a5870e3c961530d80ee22ba977d09b07814b1e0d38214a5870e3461352bd852e0d92959c5e30bbe1dc2956c365215208a42fd5277870649da954c07b12094a2e00f81448de31bc42fd406d80da25da942c47308d201cc86d528180e20792848c2250706015c848824aa4ff0d0c13340a5814a08ba93cc541258949de126926785620d92931c5ad07661fa2930c70f1216225292dc6c70bf549461588252a49b1d7c2fd524b899a13ca924c2292481476e2a691daa48b0e3484c5243904a0ef2919d07d021a1be427c52238d8a4902910c3ab06c9483609685a102dd47e62b884a4a3e31a5498651ef835a08628eec22520d1476e1f584f8a38b17ec8ca81df0619467615a8252a32b1d443ac85faa31f0a1416841eb852607aa8c4c1a7043145fe112824c91ff0e7447f516b86f64622893c7b5224d455e1b79350a28701948fc511d88464912819c39d25dd219630088648c13183c30450258b424d5a343c3730d0d3cc61c192c680d301a47984f7180ba49821e5c79f07950a460c78290901b06344064223831a088a775c3771c1537ee2d18dfa9bdf0e646f7499386f6264a771c06b24fd247e320891e9d5310d48e24e4787b6463a718d0330ef21df48124e2f87b64772715c0531d51389e10692849c43118492841bf80a606fa70cc39f20e241b42d18dfb02de1cd408f85229c1f15fc25b85ba9c17161c9aa4e078b060dcc29c85b921924d1a6fdc39f0fb537de1bd8589109241d40b292c320f937ce0e8917e9bdf167c9564de78b3e0e4c39b93210781378e7f2814f1e8137762cd85b89b8f1ca427b4db98b3236d62c185b89b6741b43ec82dd111d36c61a98347049936be2d0812502dd36ae29885bc9b5316743da85bb224e237435b907122ee032c0b84da78b7244943ed4da387524a2a5c2c3590692069c1264a3b84f609fc04f92bc94730e0c95982ce93770e0c19381a725664b1a4c9c58902cd25de1d98f7092eb124424f857a85d7186c0e642e985d60cf417444af80ba12ba48cc4611b51244e037910e91e3391c77581f51dc522ee29d85390a6a34c2437c15d02be22ea436c50f0edd219631587790cb9182615381a28adf0fac239445d8efe1972090c07501cd015e0908d8f00ae01b4910405788ba37ec2b7925f00e201cc07b845d082e380c3ca88b31bee015c20b803d1c06108421c8db91b62378c717809b0c1221b471847958f2a38ac713842d1c311e563ca8e21084238723cac41b083238d22b7c45d007a497c2b7857502b601cc047806f011a14849248dc688bb1e5422e807324bd20be06286ac88bb1e5492f80f708ba20bc01e8df31bee108c0468b8488bb11746ff482fa49a1e560908d8e88bb048422e84671b1d1176701861308ba190c9b3445d9c0628ec22e474d81e6084222ece030c26048401e835f06aa09ec1ad85751b1e37cc7038ddd0e9a20bc0018975008236d44c9845d04c219c433689bb137a1e52417cdf300d6381c0ad806d00de36d492d8dc704c221bc9258ae88fa300748b5474d8c6618ec6f3460980360074309867d0c7a17ec33686c906b615d43a692570ded048643287d1007a380c0908df30c1223c448c8e07105e244a48cce0311e2)) (q (ReplayFast.packedGroup 6 0x424c378857aaa7f065c012801b02820c52960c19b174d49fe0e1927f258154f62c984f2aa77419c6f752b1a5621e12a71c12329c554e62c49522aa6f01ec87347df87321f7aa9ac5ab234d53361d494ccaa674a84983918d037e4a3ca4354318732168c091943102dd54c63ad8140aa5f0da4156552d86de1f1a8a9c64b22a554ae9e8873927a7215c44593d2aa530e5c1cf8ceaa7a70a1c9e95429873e50a49695527a0ea47c211cc87910260a8c11c552597da355c34c8c0897db1a545f65523a5de1a1aa90c38706c9547e190830caa3b092c33e951b8c3e1ab2a8cc6a10d4e4932a76c75329d9545e3aa87e8aa2b16442bd849309f5544e345824ea70314d49c050bfa17e1a1aa88c373022a52bea578686aa1f1b34931550da15a2272a85c6f509a60a7a19fc3a306fe0cfaa84c39329ed52061cf9480aa0f0a6c186546f872651ba26ac4d50ded54163c89504a69b0a1c9a655058f3a1bdaa81c3af0bde17d4364946caa0317bc2fa86c8a9ff41c483690f6a9fb167c6b0456f8cd615342b754fb86d2071a3efc59f0fbd4e661439398a10f421c83e810d271d53e61ba91f0a9ef484c34354f58322064c10954e186860a14a7054f3a9de35b2a78c3cf1f89031e0d480c7049d53be3608c4ea2e704a48b954ed8a86469a9ccc7b50e724e6284ec73b213953ae1c6839319d553a60928154a9cf06fc27c54e592ea13caa0dc21710d209f29e1c6ed0ed91c161d693c28dfb1bf438285dc9c170eaca0d423d847a4e54705545d83a2368c13e8ee386b25172498c06b12623b8aa1ec66b042d4c8e1d481d1063a50f442c89391bf64c5c39a86b7264550f618e839f0b46474c0b780cb023e50f46d1538f8df25092993c16d023e4c9c6f987e1271d538e1cb888920e20b8c0b581c1019609e2a1ec3591be5212ea1e884aa9c30c340e08266a9835304a5f517387321d148b98dee92e7186c4b954df8496533e30f94cea9bb077413c54db85fa09e2a6cc29906c9535e11290a729ab093402594d38c3206f2a68c7170c15533e02281bca99b41c4836928d06b243da19fc225215a24cc42a90f684db045494c426984da0cfc13454cb87ea521aa64c6150cde17ac39954c78c32093aa62c6d70f8d530ea3a857122755306428892d213d52fe2c48686a61b190c98654bd913a4f3a856c37b0b12212483a90aca1ef0e7c87b54bb908e1a1aa5cc043023948361cb920ca96f177c39950ad932642b43e354b59bde3292a59c84902c952c60298eaca95f212c44382a8a95b006408e54ab910e215aa54c6150e65529e85f82aca94b41f4a51c589294324ac1e18686a93f1c942fd47c98b120dec3e48992a93b0944126804b22b9526e1ef83d909e54e8e025804905991c4e8e38eea8e1b4e8c44d45d58e261754386549986d608e292dc6c524b5525e09b8976a92b0e14a1987d4a9270e1400a933b29230b4402782cea91f053c7df548d8b460e7c0b7548b870a1cbc2c987d4a3a70e7c8e9548987ee046c86e54878b2212b42b884faa90b011c25454838bd619baa40c3bd20e64f42a3fc40708e14afe37c92bea8fb186430a82d2a8f704a40918b44a8f317c42f48770a8ef1504265947587d64372a39c13725f551c630d86ae836b06d4169546fa0ce1f72a2ec7e128b951b60ca819304f551ae0ee92fb00ea09f2a34c8210dbd519e2d487e8a8cb3f0c7ba82371d694b7696e82e2a5734c5c1cf85a32571518e0fb8e62a8c30b34a1d81baa0df41bc9e8545f8c3e1aba3ebc6b70fad1f7e3a287dea2b71ef48ad545d84e20c32a2dc4cb0a8251662c883eb09e5515e309866f282317a435742dfa0da50443da839720e241b48e982df0196223c10d827ea8ab04dc0988028a8a7512ca28c07b04f1513e2c8942485bf0e642d18dfb05be05ba95ec7bb25795136024804b05a5512e13f827928931924457510b8b22442aa17d42f113d4aae39d92aaa88f132c27d84f70a8222caa22c4d30af5510e16e8812a8830dac1df543f90ae50f64218154a7af0eac9eb4a6194c2298c014526fa87649bc166528d8b460e7c838906d251950ee166862305a150e61d5830ca86f01f40a252e587564b92910c293244150d616783650332086c11c5433859e187c9b9543190ae50be4218152a85b084c10c807121d150ae9ab83649ddb3bb411b8ed4a85324e442c8daea74741b46fd52f9873a21f49d141c787260efa0e2c1c7038a4be29ccc39520da22249cc888ea84f046416854258a8641da9d7c10d275d508e2d5817ca8431d54187541fa10641f29eac29327a950762c884a4a83716ac09d817c8f9321443e4541987360e745a85417909a21ec11d54158b5a424a9fdc63d27f53eb6a0a8f7f1f5a39b2a0ad41503ea07dc7b553f783324fda15bc359056e093293bc7b7070649dc126856705821f52981c3952605500e1c182b12805505672b81f31cb9504e2f685f30d914fa61c181af27d1504635b9316a81f0dec843540d89a21d3c38c9374a817498ca04c79310114ece1cf85a327664c5aa03c41d1d114f9e1cf93e6a80b0a4c185406d80de01b29e6c37b27994fbe05693eea7530dec2c493a88f9324b43e4540384860d92a00d06d1bdd49e63b887e324f14ffe037813ea7fb454433793fb8c7e1fa29fcc35904954fde08682cca7771adc9dd53f590b224e46fd412d8b42) (q (ReplayFast.packedGroup 6 0x10dc8e44363ac560d8c20b843d087e10dc2158dfd10da06ac6f88df90e171c2c6fa8e050da61b54704486d9be237e40df805306c20d3c8d745ff8bfe18047208e3b21da38ca432c7bb0f6e0b043d295428adb00cc2b6436383de37b4b1583630c5e017490c82d90f761ee46f880330c0615b47068db70cba21943bb877f1c2237f43b6886d11fa37d26dbc033241115b630187bb0f6e0b04aa18777243642f4b0d4363ac5637b40f787bd0aee1eec1b1856d0aca1edc0c883d90c4a36dc8c391531c222194706921585821e7caa151879b6e588c6fa88fd1ee2383247ec7b70f72180443288fd230e38446fe87770c8a38243ff86d90b9637e27b8c4f109ce36fc0a88dfc9b6f588c02e88f5229236dc7048647242a37d26dbcf711b6e23ec8d0805d011600b40758dacac5737b41058e00a4e30afc0df4773879e1dca369c7bd06c20d5c3dc864724e609e436951afa4e21c2c12851678f761ee43b5876d09fe0b646cfd1af22cd366632082169b2b36546cf8e2d083e388a6cacd991b2a10a470d4d99883610d46cc52878a224a1ab14c2091bd9589e70486d91bf1589636c8df50c8e3822b11c7bd0f7606441ec86250bf5389630186011c4958863109076ac3f12dc34a90d8ac3b180c20e9186ac3718bc32e478b8f164602b0cc591247b48f427d54db86b2536ab0bd12f279d58563609126ac270e442ce9132ac230de434b90d8a5ab1ee496a560f86fe42b276ec3a91db91846091943f2271069630881a4a56f0e0c84493a70d9947fe03791fe8a33146495b51678c76459ab06d00d08364012b05d00f200610d473a54178336505ab04d21320c9581e9708be2ac0b2124a0756038b2212b2b00d06725ed57fe2c584f2abfb399420d8e66abf716742dd91251bf557e60cd8f748ac715c42b184f2abef169496255f59e3240840a88e7cabe703cc25455f18b2213caaf7c07103d157b6062824eabd705941bb8b5eabd3048c1cb823ea0ef162c29f9076a4a30e0c1ac9250a4174d4c35687bd2415471ea0791c702dd579e34391c71b5d57961439172ab43166c1b795a0a5c30dbc34b92e12881578e39195a6abc31b84aefc82111c5577629c85bcabb70ef4aad88a2abb3190420655d78a9a197c23452418d3e4902aeac6a50e561f52ae9c369077924ee3da821d127640ca297c5990a5e16e2ad7c39d1b4d53f6ad7843708563f2a9f6c31b27d92f6e1b68bdaa68f166ca7e5223845a488a304c03b0c1113561b99346853b0a7426a55d186be015c345834d04a121de0fa88769b530e7c6d44a3ba8da28ea6d9c3991b650aae1b882aaa1b3160486c532d85e64cb2ae7c36d2b8557361c69156a7cb18549f2494d873a253296cc59b25b216e2ae5c393071e0e3461555c9ab0e499cab0ce83085e3a52774cee92ac23eaaae3c37702cd57161a3830e97b70ddc5ed4bc59dd62f12ae1d21302cd57062cd859d0b322d2aadfcfcd1cd2107c7eb55bda15e1a72addc3911b5d56e603d917ca0d737dc4c9835920d51bde14b871f0ded245e1c88916ab6f3e742dd55b58a6e2f9aad9c5390a6e34faad8d0eb0a3d404680884371f7156be7e8841f1fb54046804841f20215626ac38e832b123a52ad6ce6d1cca107473355ab8ae2158c27b55a986ee0592ad3c3850fa94b6696c88dcab4b0d441a382ceab47166cad0c3932265567e2de959da25e0f02acdc2970c1556360c8958cab331534238559788da0f641f685faab2b0e4c8934bdb86f62f6aac9c011052a0464a304f33899e3cca0a4c4cf029155be14b956eab2310dc81e522182b64882ac7c36d02cd561eac39041083e412aac6c1950499562eac38e832b1310747455587885610dc81b558586de071aac1c68b00ad560630a8619059d55fe1d083a321a90ade1c182b6aafb0e1499d87d49b4f166c6d3557b8b2a12929c4c39b047d209e0c8938882db1674413816caaf306ac02a5577a7460322061c0c300513cce14a8f32aaeb187c94155738286042aab6d1072ad955c639882ceaadf1c7c3054d338a7214c429b8d32aadb13d416584f289c71c7c16844d989c61362a13c71f284d4ab61c192ac97b334047758bd8aa0f0d4408553898326084295ac8491dd5499e822905308563a42871c38325693ed61d6875f2a0d3e76871816e847f167411f816e9edf0e449c44edda49a1fa215cc2b924cd397e3dc82931db939667ce8e5903e607dc72f4e599cb207d47b74f9d9f3a3a540f88fb4aad70d641a582d4aad33e9473181f51f81559e1c69550aacb16042bf8d02a6e342a49b88364aac7420c1e0556184c23fd2973c36f25cd3aee75d82371ef9557e2dd90e302e155767a18e6b02963c32aadc8c50b79378e6f18e68aab314e43c255579f7e398c0a88f04aaab14c429c8d12a517005c9455553834e4f2287bd06d20e208941d490f6a93f1c5ca4f55519dd6426ca205417816e1a64a0b8eea847b02dc34c823caa9f0e6c6d75469a8d224daaa5c07b0a4146367159307231a12a2a55d28f1e0950c614381152956544c0f89430a9570a1c1b9811527a252ac1545513873e048caa5510586f6212483a8993220a02b4a89554da06642ac8f8554ba5ba4f42aa4c4cb1c31551e85587c6a8f71624a5088d6a6ef51ec9bb53d3872e4f4aaa2c6132171550e3118732aa830c840e892371b451c9e19387268de3) (ReplayFast.packedGroup 6 0xf741ec887513ca40e421e8e7f01e629844dd86ac94c30f6c1ec8ebf095a40ec254848314b1279643a83d907b61f244d2903690eb1f242568423084a0f741ec88751d0a03cc53f84b314b226ee2c884a690eb1f243388875134b179420b85ed26cd21d6211842507b23a0c820820f200d19c63e48417003a005404c84ad0f920f6c1ec88750ce226063d08e7f08423a023d0c42d08363a22338c4170bda17941ed83d90ce23a447408e89083a1e82338c4170bda17941ed8981083210bc74586711d19260620b85ed0bca0f6c1ec8e831cfe108c3388e8490eb12b43e484170bda17941ed83d9130221d446f89790b7a10c4212843d206e19c481c4979886a426243ac7c907b2212483a8875132646f4056868b095202244bc49818f9202244c048758f92105c2f685e507b60f6490a8e1d213240d4215903d0f434ca4338c7a70ce512b625680f70f92105c2f685e507b60f643388e2c895b03dc93887c9082e1efc2f985ed0bca00741ee83d913762a84a6089e501ea298437c907d12560f0c4d28a630b22387c25687a10d5e4b1c8c4887525e526962f985ed0bca17dc23e8eeb134a1ab49df52f3863243a2530c5f30bda1794013801d002a17dc01192f314c2526c49583c3281e3bac08689a5278f0e0c0d393c7212d526e2f985ed0bca17dc8de869d0d164efc4d252f387ba0f641ef859109f612b4086868b22cf459ca07514385260e0c97949bba4e217cc2f685e50bee526ca078851125a41f48de86f90d16450c4f289bb11ae26928a1d40f10a224b483e86f906f6009c00e801507b20f7c01182a1023a13ec2c89142a93749c4a4d8729022a2792a4dc10d0be617b42f28027003a00542fb83d907be008c27d859114c204544f2832705a6069c4d2935dab7a3baa938c7c9082e131493888df20ea46f434580f526a30f741ec9602a4e312c43e485370b7949660c6818f1025121e2c484872379486e2c884bf094d450e8f88a609c3f0f641ef90dd22a646ba533c6f901c91f263e484892436290a3e4c489228629fa244c7c914861624533848914b2290c1ec88df109241d44c991bd015a1a2c542c4bf095112262448a8511be38764249075132612148de4a858f92290c2c48a678b7a16ec53385391509299e2cb8a669b4b032c812448989121f2470e8a430b120f6470f8da511be29fc53385baa35f1644a4d4e1f87b2165c3e485891c3e16ec46f8a431b4a122270fc7c91c3a29fa533c3db07be16642cd8a7914ce2a3a6d2c54d235d299e2a38da489131f2470e858907ba0f6453f92591c3e264c426884910a2230c46f892d0b7646f42ab868b091250745334e1f815a496452183dd1c3e44ec52c4e1f8f92387470f8a7ea4b31f2470e8a7f148612fc70f8a58a46757745424a67abba299a70fc37b0b12587c8f886950aae121a70ec5d107b2387c70e85c8a30f0434a0747c994861f248c3921b8a9229fa904c37b23e1461e3e485892412237c8c35209909241d425883d9132646f4056868b095247228c3c52b0a82486c2dc47c989620f641ed846908d617b42f287c92017025c33747c9a41212c41ec83db08d2450c25887bf0be61794013801d002a0f6401187c90d5a29848c386950f52402a2e4c5c30b92424a90dc59914f148561bd884920ea16144c9520989621f248e4c4b714b146be42490752466503a8c3c48108fe4ea28b3d0af2379450e1ec83df0b16450c27a91538df20434072514387b20f7caff50fb8f72169c84950ed815a4ea23e4c3dd07b20f7c2c884f3283a129c37c868b015a1f2284cc3db07b210ec21490349fef15c4a0e4f958f461cca7b8c04126a139067fb85071e8538fe07b8fe49c7719f4340827e927f177c49f405980b210f40454e378136450a719d0fb07524d72716d4fd2b5938a61bc86970b021f1a712c7890c361f2c8c04e239f2a13d270dc4b71a3d38267048ba30cb234e2704c6570caa2e226f8c7570a3d21a6203851e8bbb0dec84c91bc8acb37d470885011bf90d8e2ee8363296218942b285731be237b416088689be337b43b9c5cf0ee536ee2d887fe921338ac062910691fb1c2c90248698e1613da2eec5dd121121963dc86c88bbb1ef43dc8dbb10d2380443285dd11fa1b6c7024dbb9c1221942ee8dbb0dae23f436c8e3e9b7718643de87b70d5a1b5c7024db78a9a15245d1490990ca37e247ec7bd0f6e546a436c7b70f721ffa3b9c7ab0ee521966f688358f6e1ee41e785d110091c2e02792588bff1b0469745dd86c615dc2b284a724a612922b6c56d0bba38b420c8e368bbb10b420d8e288adb386c70f84211c45126e387845d920e24244758835001202e20e7c18b0dd20b842ee8871039d0d8e1b181fd1bd90d8e1b18dde88af23dc866849a86c758a46c8962b06c641ec47a845703de37b422e842b1be215b4b0e8e0d0eee1de447e91671c211176b15845708560d8c83d88f51bda07bcb1185ff11fa383222bc36320f623d443590cd2c5637b40f7845708ba1c2c6db962288bb1174385c5ff1be237f47548e0c8bff1eec3db92148937180c436445d896211747b885fe88bb3dc4317845d0936110c6fa445da1da36ec7198e2d082e117224dc62506c20d3c2b28573093613dc128927088af58ac43280532c4636dc22b870a9b6f58946fc48659bda21941b1886b219a58ac7128df110db))))) (q (q (q (ReplayFast.packedGroup 6 0x206c236866f149e0314075827904021fbc356917e949f194c1bf82510d1616f4aef86dc903703bc1bf8225103512261bf8225076229fcb0687b90bda179433684892bfe03bc40dc0f32bc209e2244c7ef09111f4e2f985ed0d9903b6a0991d114fe58342f985ed01da2ab40bf86cd044a03d440487cf0fa60942076d4130f72474454c85f30bda293c36683b114fe12fc01b852b10360e1c076868b0d6e3af2076c22506ca17b42f28027003a00542fb8251049a03b413c8eaf03a2069c14f481b8be61794ac386ad2c52582c40d5629844a0dfc07a8250949f474454c941314fe58343dc80370a9e16a48498591098912262448a4ea1f7163c87d55e18bda179400e8015000603e412581ff1d5d47462e780369d7b57842de4e4186c60932530c39f25b1284e086898b815a058a4acc5f30bca1ac4a45898a806f17cc2f686c91516390453084b1025629fc25680370b2a12fc5568a132c16256201bc12b14c203d407b80f1003a477c2f985ed0d9a0ec43dc84c5006e58a42f28a6123a203d452c899d0d3202dc75e5629803a00541c3822504963cbc13c4e419c82298425683e92c5212fc52756298fde504a720c5f30bda1b243f78e40847b0ddc11e4e41825629fc2c18a6109620fa4535817f2b0e39042ce837f0b764ad44d54e4187d229ac0958a7f0be61794356858314c212c4ac3859d0b76237c4248eeb135629842f985ed01ea3902805c3e9156d25c62cd859d12e129860958a7f0bda17941ed83d928265834530846b201611a2b12c5950d5d588e013801507b20f7c07d811cac1b583484c8aacac3b0dbc8f8561b86d24f3ab0bc5832b59584e29885812bd158363f991b4ac17160c1b69612938b0fa44e255ff87b60f64aff9329083a580e2158e80abff0f6c1ec90350c1a411aadfc3b7030956f62988125047d505629c85b8a56b4ad446f4aad82b650524ebc3e91559274652489d10a7256b24c5c9d71dd6262aadbc59d12c556b62db90c9a1921352ac5c5392bd1561e1f4896aaa87066ca9ec2872a21546e08a8154a82b1ee4a0a543fab760494a1f516b843a45aaa84c3692719526e1d890b4a8bb1cec7ac515586fa4552a10c723280f0e1416853ed85260eb4a1052f387b20f7c397859309f549c61ee83d90d560314861521587b20f7c8d7c59309e9426e84d8164a2ab0a4c18b82d0a24b0dbc9e750998b262a2e1f48a8a9fbb0a4c18b83a106153f6e19381a705a53afe86485bc9d6f195caac4e41a14e1b3270fc39d25b1297e2b6854914bd387610188ae9b2f0eb49f64d95a24a16d23e4c20d037904ae3e481a50255364e1b99508825704ac2f685e507b60f64336866f0986025c23547c9895a1f245454aa58bca17b48054aa1818a129a095c3db07b22984095846e953300748ef4a638b4a147a530c4ad1485297e1f48a4e932f1a5434b8996934b39047ec49798b4a14824a0cfdd1ef208dc75b481b87d228c2339c3a322a912b640d84ad082e0f6c1ec8979134a108452f89410ce658324d2ca5f12f2206c256841707b60f644a090030ce717b42f2867292f3206c2568417003a005420d842d14be25e404c4673841e1ea4339494187b60f644a09039087240d24a0c427084240fa40dc3d91036297c4d284ad1282083c8038419202d206e1ed83d9206e26942568a5f208a10bc40d4a5f81ee12b24f2c3ad28b926962568417003a005404c4941928240f420e90529283108c20c9040895b250425649819f9e107c7ec44ad930212b41ed83d9201e107c803498187b20f6c25684292c1625061ec83db095a1e5420b85e50bda21d63d4866c8f2b561c214843f086a40e2338c5a90af5172620d84271d0906963908874807f00fc0d244ad882e17b41ed83d9095a1724ac592571d291726256879507b6105c2f6841b0866495c74644ad8f2a12b42f985e507b61724338841b0a5a46bc43a8a630d5a2a9434a8e8e8ce346bc20b8671095a131243ac3d907be54f22e4c5e50bda105c4a083d907b6562c74a866d0be60f7c8d784f30abe164c3568e9710ea17224a0c7950be617941ed83d907be106c4a091af09e6164c35685c91d1d25062f285ed082e0f6c3ca841b08663a3433683d907be13cc2af88758f1e147a3cac3d91cc9172652f8695153112b61ec83db1b2a172443a8795083610a46c984ac916310cc74647958b9221d41ec83db1b2a1e546cb84ac8f2b172443a83d907b636544a084ac8b930f641ed8d950b9219c4256c3dd07be12b2338c3db07b219c47418e8b08323a42338c3db07b219c42128431206d19c61ed83d9207a107c82245c987b60f644a08d9c8b8f16741cb95b68b83585c2de43e98f920fa42b6c5cf07b60f642b685c90ba21e522b6c3db07b217442b644ad8b8e17042bd43e98f920f6c1ec84ad0ce20fa443a88b112f210b421c9039041e400a4bcc87507b60f6481a8433208e083c80648b18f9221d41ec84210836109c81f820f200921d64bc83db07b226021f4c7c910ea0fa4458842f08320f6c4d28fda916321d43e483e9085e1064218867107b63a2c40dd04b041e403a1f4c8750ce212b41f48a7e8c1b10dca0343e983de1f241ed83d90b7a237c42490751c3a503c4c9907d237a00d430683e91162206c0d08f7b1fae56fc20e820d1fcd21d61ec8875095a3f3243ac4ad0f921efc2f985e507b6) (ReplayFast.packedGroup 6 0x17a423d4911a20600348e648fb80e648c2472c31b222521de0278f2e8f9301143e4481d8b02166c40e4865a23e0c3c0f2485f86de49149e24835a15637ea3d8c92b0786135217ac78905ea13d23b9c7730d2e1a545dd4773992e1a645e046d38f3652a232ec3631bb238541538dc48c130d8c6ea8dad046e3812302c643040e4f82018cded106a00c22b2c3631ba912be8a783ba806326bc7008865135e589c7008df9006210e430240319c020d8c6ea8ddf03e637e43dd80310da637d42578d9f09fe485c3b98564895f38046fc8031095e1eec3dc82d9125e38443be86058ee637f2257c0311c020d8c6ea86051bbe07cc31787b9171634fc32e821511ea41ec8a484af245637d2257c7bb00d6100c8e084ff0e8a485c70840319c020d8c6ea86051bbe07cc31786b70eee1e7c3c9865d1c1a384447b88f510be41ec30489111b7e3724018804323fe0c9c35a403191f6468447a907b11ee217c70083631baa18146ef81f30f621edc6c88215006212bc5c6805911ca068c10e837910ed21964e886490f7a21924e8c9af2c4e38024e4d0e506321ad24e2c0f3049526e66b386c1189917fe2ff8c3a935f1edc3dc87a9079e20024d5c20f0ce9265e265853f09e526461d3946692e30d641a582cc92d7014c7158f971d5908ee0cd823a8187005405e80c292c739d473d84231ced205e00a861f03991f4e00a886f00051b5600891968b8b12e470d456d802a3ed492d448588fa12cc70d447f8ada1214762847f1d8112162418485207915b682a8ec90902410a1f4c0e103090f7e149928c87b3226c9af41a58b063774095d12f02d9007676688de802b0074295812b030229fc1f485c50b064cdc00a401d803a42641ec83df2c4613d200ac12b030229fc2c1801d21320fa42e2815b07b20f7c54581a50e4214ac2a184fb1b6a043446f884920ca005200ec12b03020fa400e8806894b03841d790de87d329fc00e84a5155904ae1f4801d030a04ac3f68a5e87d315b41f4853f003a06122b6c96314f20fa436a8a7f0a9615242b68a492852295236ac01d23690fa600e812b0309009e1d792a4802b0fa400e8027002a0f641ef8a25146e28c43db859309f6043408e8def02ca4f6c4fa83771372422c4c8416d86da071a011c5a9258900764d589d1030629fc0bf89af12e216ec46e906d004600741f4900b12d640cc6d489c4803b05fc3db8963135627440c18a7f02fe26bc4b885bb11ba41b400e87d320662a3a00ec9ab13a2060c53f817f135e25c42dd88df10922374838802306fe00741d19177044a17cc6d480cb02da05c489c84d5023e0cd450889f102ca1b5417f814b01de205a3e9d06d1392265c3e949d18306160c53f49af8fde2a2a4d5c023030629fc8e49271151526761d086d492bb0c5c88949598b3640ca4a6c53901d924ee1ce96148be70e8c85a45ed8246171a2f2cd95254d0f6e0868164804726740c18a7f0b06008c25885f30ff224ec46f88490bda17941ed83d906ee059408692f30fde2a3c2cd894d097e19b44e880f71c5925362f9858306ee059408692150a5603b44ac493b804612c40c1923314fd17ce2c185f30bca1abc1f489ab1276212446f95dd0b76275c2cd960d156d24ee77595c714d602b49a846d5862e48ea2fbc3cf1f8116d61e78218895b25347ba43dd873a24ea011c99d00460f74256818314fe02b41ed83d901e605fc235852b2b6e160c1bb933102cd12b652185b50bee1b5425645f78bee57fa36ac5ed0bca4d9a2dac02301e60f761ee83d9094e16d425445f7830612e453f45c58b362a3a011c18314fe008c2e285f30bca1ac47f485f70d1600748bc45f7804617b42f285f70ff219b2011c02314b23f9c52c801d1fd61b542f985e50d6229641e7901a804717cc2f286b114b2008c4ae89af0bee1ea480d49af80461fe44aec3d907b62a942354949846e3fa2011c4670a5629640c18a7f004605fc1e780cb0b7a237446f9071109225743f7894914e23bac4d7495d8be6179435885f7203525268e9895d1dd6252252cc183239229fa011c0150046032407c4a4f81d609fa40ec81d0f8d286e1b08e40937b108c21e8e7e932f1b044de494d9f4a07cc7e0481b81c2382a3e9d317129a1f722e2ca590966290a14fc399224d03b675f84d4806f551c98b401d87ba0f6401b852b2826007425891d114fe0a7c54585952af62ab425386ab015a56dc076429fa3a229fc8e4801c81db160c2dc88df1092059c1bb899c803b1f4c14f80ed282600dc3f2801d0b8a29fc252d60d0b26202200ec7b9155a424c701801d0bee1fb453f84a513221a6450d44a5894a582c34c8948894b582c4ae401d803a0f741ec84a48fa703b42f985e50d5e1a2ca0987d314fe015c87d47d3a82603b42da8aad053e46d22dac5f30bca5894358429fa82603b43dc80370be6179400e83dd07b20a7c3fa87ef0d5e05fc2da90931c0617dc252d1df094916d62c8857d14fe14ac1f489ab14d625ac2ce92b50b6917de4cb89ab0d3229aa14fc7e5282503b6a0987b90be617b42f28027003a00542fb91d114fe5834076815b155a0ecc0bf86cd044a038413c897710120e1c3e7824d06ca3abc0d394db053d03b68e880ed0309122606580ad01f103b63e9837f044a504c1d880ed23a229fcb0687b9006e14ac35b85f30bda17941ed83d90912)) (q (ReplayFast.packedGroup 6 0x1c2688294bc8cf70e341c789b48afb0e441c9896c895f0e3470b425b8326065c1d5813b0eb60c5212cc259022a276a12cc18303020094009811d0fee096412d8a2d12a616242c587f101ca28cc37c839f284a579c510425b8302096c4b48e0d0fe225b212dc37307221fc42e185cf26be385c9c6889b0b12384caa48a9484b31fdc4e6894f13d2162ca07884720e256ec4ef8a672849088e390942482f32e140ca81911d7e088c2be89cd071a05e485487b71bb227a42c485dd2b9e1a2c056823704a626220bcc4af04463afc2be89cd004a004c08e83b313da0ebc4d8836d02ea05e43da838d0326096409489df0a8619ec0a68f0304b63b2a33dc38d1f663bbc12dc2db04b509663da838d03263ce4768825904c20ee46d9889a895f3afc1118025003604fc257894e8afb3afc1118b85032a065c2be83c706c915f60bf801b004a04fc4a781231b9912be0918f3a84b709642574223850e00940098ebf023a2e143bb8193032a065c0c88dc506ca0e2c6eb811506e6370c77f8f031e2a15f470b8e0d02da154444d889d20da223c42488850fb61f740b0952f0e7e096c33d8233013a183c384890b044515f678a95e5032604547818dc306e60a1c1e38a211bc2211c4418687055a15f49c74de1878e0e2c838888f27a2254c1d781791bc226da78ac38b1c26385c1e38a329c2f0dcca7b4e138b06162455387f71565375e1d38dd69b8b04546e24de184b23b926ebc3b31b971fc40c24dc18b5253b25c2c013003600940ad8ebf023a2e1409f8f151b82253c0918dca9b83009400d815b170a04fc0c981911bc2375c6e58dc105c20a9c70b87891c253c560128b8500263afc08e936913952e161aa815b0326006c012819717093afe0cb81910e520b3a75ecebf078138b608a89889a771e3c3374a658b3a168c6b64a1794b6299450b8de714d92e16185953106192af6320920e92c7074488947fda0421dec816407782ba057c0148d892691008e6f48077018a42641d1822512c641a40d88077272e012c51b8a590d6e1ff4845817f004612dc6658b2f20de352a011c225213201dc1d1837d21524e5c01180f301d603d44f8827900f62af25c1c59d2c3d2af67a78f15029639da4b1c077074608941be92bd00460924169861b01d6242613f81cd04f11ff603b80230ffa242412493b69213522c3fec07707464264844828521160df48549397044a38b48348b850362012c51b86b714b224245c187fd0f1e1e9c0bf80eb13e209e455e807b0a4a35b49bb93b3168a45cc5884909844a38b483481b100ee42641d19397009628dc52c837d215224240c187ff01e603d44f88abd2b3124261128e2d20d201dc84c83a321122e14484807701d605fc1d182252132422c84480771c5a2e1483481b1272e012c51b8a59030609e4a25807100fe03d44b18d3b1a7a0cfc5934963a022258a716c077018a008c03b824905a6186c1d186ad01d638ea03bd09921160e8c844822506fa425c12581af00ee2a2c06d944a80ef0df411283a3257a01dc06f8e7a80ef45dc03b85f29707475c8a885f28047089484c837d0746008c9c295d106c92af603c807f04f1008e1d18225004641a41be9099056a37a41b24023809242641d19397044a28dc1be868b0cfa015c95e80230c3a03ac849402381ea42643458057211609241d1822521a6177c353861301d609e45c18e2d115e4f843a5807b08de440c0c1817f0f422af475e802321f51e863ca95c90f42447e2e48e7e9d7b2dc45c68abd1712584c5c34e2da1a6184c7164b83844a0e8c86986a901d609e430985df21321a2c02b908b00924e5c51b82490d6e2e0c716c0f323112e0e2e7852b27c21d2c23691031c5a2e0c5c484b71d79440e2fb94631ee943ee5c7833f1719434e1d190990d16015c112837d257a01249cb8a370cfa27440758672a15717ec6ca863d08d1426e13f946d01c542661be835d06c60b3c3db87b903061ca43ff509393a209e2847c84b281d41e68dc816ea087162c1f590d30a9215c427a501b8b3a160c29b95aca01707fc9f04f9d871e5542797c22d24813b7629885b89d9b134c09985229d931d8c3ae85fa9d8314c46dc4ebfa25e16e2427d2d3109e05b26eec5831bb93abe1b792e29cf7089473d4ead844a437c73dc279214e205c1254e418d16522a70dc36d213605b270ac84920ea421a708c10d2c09104627b841109e538361c98e0586d21624a7b4e03909241d4a07908f0f891bce121824706c9027e31f86f30bf5005604f8049002937f63979447291528c62f4831b052617ac2ef8a309bf338acaba84a89beb030ca654dc98d2e235c494892b10f60f0ca4c93af281d36fe1698e2b290d36b608a92ef02c1367e03c840e9b2b19f432385fa97170dbc9af4ab78b4a48d22dbc59d1f3a16da556c6ed0f121dc2051c67f014611ea00ac01520f12a9600a8edc953300549564a8f802a55f2545c015275529fe00a937094f30054a4f4a71802a5462535c01528a9297e00a925a81c700540714a59802a4b5206bc01501ad295600a937c949300549e04a43802a493251dc01526a928de00a8a3a90df005443741cd802a0732175c01505d528c600a91c4944b00548ca4a11802a4d0a4fac015267527c600a92ec93af00548b649d1802a45824d7c015226d17ee00a85fa80530054014492fa1fe) (q (ReplayFast.packedGroup 6 0x16244e689f30d0e045414394a682b3008437c81790b6a179c2fc877702b21ccc18c82bd0a5e28741b68391077a227483a86f920fa2a1a3e6d41f279d14be2978953145a27cc0c082350b12289c519868f8a724ce2297c36d0d1e060411a852e8d1f25a44a8941f224914be29793cf113a41d483e8aa31566104e29c81a4868b14d439d8782846b056c51f4159804205e42da85ef0026006c012834502b208d418c8185023a1a3c4a78965022a14d478685cd09ce15247858f070826255420c8f088d1f272c0bc8235063226240ac83910772226c83895bb14e908d601081790eee16d411a415980421cbc1a289cb0b6a05e40108777030a1fb42be85cf0f9a16942c787b70df2064c0098195003600940c88989065a04741de84cb113e13d440f868f042a03cc00190a902b215ea347c7770ca6473c3c08735156d0d162da8a1d02b600841a287cd147d0d162da8179004206041a2815b0f6e06540cb852f07561f341b2452f940a14e44e343458eee0b6411ac72f065900864e58021046a0d144c48013004a06440c08e011346278c08e89c1022a0e3c10e8efd1b7a3c4c1dc82a3229d0d1601082351396034c0bc8319030238044d18a0513824b0c1b5821d0782226c44e8849068a2a8c3d985dd1326223c34582370d1d0d160ad87b7070a4cac8544235846a1edc010815b068a0e1485485b101a64caa1a2c0d302f216d419689cb13120d140108193032e06441d58e010cf6200c2c1852f0276382c18a80ef0e6a085432985b10a7226d41c7891a9007262433d82dd0b0614be29782da8cf7237c4748849104a0ef41c784d513610b761d58193032e04ec6e742dbaa46277a11ac5b10042056c06985b5046a0e2451f8802846b008470083451396034c0bc81ef063219ec700836d13360ef445188c50b06573c44e884920ca226c11a85dd150d08d605780350b0614bc0c9818703221a2c11a82371ba63dac44780ff13fe0b6c16e868f1e563e1c49e89bf1262105428985391fb11a3e0c981911ed617e416d82dd1e563e1c0b991711dda09847c143458042272c06981790326061c0cb8191134e250c1b581811c022a7c4e18583043a0e3c1dc889b113a212483a906502ce13540868113021e02bc4f3831905aa281c1c28aa90f66455c9e2888f0d361a3c11b86eb0689257e1c8838d12a100864af80d300422a021abc69722ad0bc62ce85390b0216e20acc2f1265900864e581790b6a17d42f38013032a006c0cb8191004206140ac83190b1638b43db83852b4e0b5434587ed021a015c3588a4514fe0d5c50190c5153538b64e5836d271a4d7c44d889d20e221247168a5a9c7f043483b4e2d94ea29ee8c3907694b7282454a913920ee15441ed4a458a6a50fa0acc9cb13120094009811d0b6a0614069907702b238b453d943f133d056683b83911c7e04540ac852b0a6a291427c83eb2aa2296a71fd38d13bd05660c98191287e38fc0ac8083042a4eb483b85ef0bce3bac0b08a5b015a410c3364e3f9086227c9af49cb8b6a28724dbc2611f510d160e28f6a81a705e42da8327064209644e5898f139a27cc5138371050e034c4a984d5078638044db821d072a0d143da87b314661fac5164e01832606541d78dc4939705e41938259139616d40c2498986d20dac4c449cb82f20c9c12c8321139626344c489a3071a160c70b49cb9c0205e43f5832704b20c844e54e13a0da2a9e2cd87dc93970dac4e5950313c6281455394eb1382574c14387b5043a453a4e5c36b2a06572c1de889b113a212426a89cb13da377c4d84e0182f20c9c0ad82590b6a0e2451f88049bd7278c5518e0d154d377e3da821d0d824be26e4c58125cd2916548853b148929ee4d38535133d28fe3dc83b3215127de77e8e9f046e3c420bcc179104f209ca7a85ef0bce377a4e3ca0d034a28124dac9c1034a271a48dc3bd12361e12386c70d02d905e6a7a866b0f4e1e6c3c788270326065400d802501ee03bc4da8a7b027e27dc0c0817502f209e41b38fbd1b9212e451f4dc98b6a064c51389c12586268c830821d113a37ac7d294431f9129eea7a878f0cd61e6c41380f70326065c0c8830d2b4a09647de8a3f097229ea4fbc01b004a04fc4fb8181140a12e429b8e3e936b16d40c98195032e06441888de113e626344fb8e01059e56941c28279141226d410e8dc89c03096450284b91f7937867e48f3b05c23e926efc0970cd9376e1bc8697097243626ecc1150559375e29b95e89bab24cc5c2c84909a9248e10e89228b6b0f1c2da43578b220d5c1aa84cb132e16944ba4a6792ce1c0c4a745b5879e37b42da49838bde179c337497f832606447008dd503e6377a2dacb850026008400d8195032e0e041b280030192159c02b868b0faa15e42f785b524ae12fc1f5957a8b6b06540cb8b8507020d942b380570d161f543fc80130042006c00180c90ff615e40c883cf01e6477c2da91032af6260c4bf84e714cd37363ee86d70b752e165c283cd032a006c0cb925f06c92e160ca8197079a0d941e7801b000602b40c881931bb6056c4138183128a26144c98b8512fe16742c488491306237ca0a4dc581c209e26e1c193032236ce7ba8e6303e23e92533c5391f7d27a62c489dba94246f2441c195032e0dfcac6958306c91f6e35583872b191cfe0c9801b004a065c0a094390289) (ReplayFast.packedGroup 6 0x4be24c2c38f24d125b61b4934c92d30e5ca9549678026524a4b2c3632805258e1bc939e92bf0c6c5244955852e509a4a8c61327c90ae61b182b892970d8452a49478b52448c7978ec8928b457c188493d8b022e62498c4cf09e9220e1c386ab257520be0ca81970f720e9c1b248038f6e54823d2c7a50ce51f361d883648f4b03ac125470986da1c223bac5f50bce06540c8824b105e563239fc5872b9d1cce2f785e71bc91b4644185b48cb71b4498c45f98b364cba2bec36d2c11136e1f59284869b237c70742dd85860cb2164d13b0026009482183eb023a1cbc2b142bb86da36b212dc36d0b0e0592129c6c1276508d632b9469262d07ee42488df1d81061e0c3853f030e08d4129825b05760b240c981970322196c3d282dd068e0c343b38aaf03f626b216ec19105ba250c4c642dd86da0e349e787cd0cf50b2612989468577094c0c385e7002600942fc873304b608d43ba425b84a608d40c3819703220b74498825b059e0b34278810d05760db40ca8191077a2274424893d02c10aee16e836d0bea179c4d483bd2aa22274534884902c202b426086af0951096e0c3823504a624c416e836d0326065c1a383831352096c1de8a0911365014186906d02761cd43b389691bf62aca12dc34f069a094c554818705ba08d42d2836d0bde006c9e79551113e29a4421858d099615ec16490ff14964b1428f853b023e1cd448d81570856403a129ca87030e08d412c81910fe2196c129838d0afa096c5064235846a061c15d84da846b061c2f38013004a17e4399873f0302061c11a87350b4a17bc2f38195003600942658ab70a46047c09f831905e619bc401839112ce25144a886571bfe397a401c3190f720db40c9819503220ef444e889f1092210c401810d0566503c0a98d8d1309200e18c84cb0b160db40c98013032a006c0c8907709ea1be415e867b1cbe26149178d8a8e7f06040c3836d0afa0ef444e88490e7e2acc3c0c67b0f1a503a39fc18706da0ef444d81810b4a132c70c895512d108d60c3873f046a0aee12c831b04b216241b6858b0e52509470a810d113a386c3f893cf141908d60c385e7002600942fc8733030e1cfc3c0838f07220e2c15d85a50026006c265852310061ee44a88235215201dc4a54803871a0e4c2be813b14191e061b683bd0cf6227437c884914f51cfe15d81870bce004c01285f909b60b7439f873285bb0e441c9838d12d22acc16e8a088e7f16941b683bd113a21242658523023e1cfc18c813b12d241e42a8878102ca1e3637c8e3e8e7f16942658523003600940c0813e89b70db412c831b14120e341de8259030e13fc1b6889b113a41c4424872914b6200a15dc18712be096418d87530f1a2a1c2c4819503220aec5068943071a26b475795cf07061a2c26d42bb8e7e0aec83b495f950e061c2f38013004a17e4399836d032e06444b1876712a208d44af83bd0cf6227437c8849230e0b524b1c3b71001255639f89518576253e15e9076928f061c498c5e7002600942fc87338e66047483b478186da0ef433d889f1552261440f86570f01094e0c8865b04a51dd61c187a4830f24c40c381810eea16241b68947125a1f145338391271a53dc4ef494786da2094428935f281e04544a74775832a06444a38993015a42543ba494790a224b48de868b032a064483487758eea0e444a38943aac6235a3bac58906da0ef444e90750eea4e349708946830f1fc40c3493d815a092a498ca9506da4e34401484f8632258a401c18112d11f3637c889d1c220b4a129c58925c2094c3d2c19703220b3c8a982cc8eeb235c4cf4253870626b20c3c18704b217bc0c9801b004a17e40cb82530eea0c6c75f8347061606040a0465b87260db42c4865a8e7f0e4c3d24253830e0964129836d0e7e06042be87cd271625b23e6c3bd113641b46f7938d12a11e961b681970322162433d93611c351cfe0c3825904a60db45018a9b290206044b2465b8cf64afc70d425383260c6c39f418786da061c3d282530726196c4a18aa91522167c706816d0bba19ec44d860720da1f7497b86790e861cf4930473f8e7e0c4232dc2530726196c4278a948cb7094c1c985f90bde1dac1b68193032e06442c48de70cf6386c37c8703021a277c16a8347030254fa129cab3155e16240ca819103f626b432d884920ea264c8de88a7015a1a2c12989ec8cb70db432d41fb86da07ec32dc89d26be1f320fdc5890322212483a940f13263bac8de907d114e0434056823714da1be44f682d30782410c18c88a114a2261c439865b011207ea3d2c7a515362834830889b20e248343e6c18112d91e961c9816d113641b43d292d314e91e965488def140d0b26009802507d651d42b182c90239094e1c1825285b71eac3d394f482f31e6c3cf94f482b3167489c40d38b024f12010c0210b6a05640bc80d3134e1cbc514836b13ce0b6c4b381850722170c3f685cf271a0ef45578a910a5f552444d42db86d606047008a9f138613541c7921282f300840bc82db0bce17e418c83210e650b6e2da817900421be40ac852f06da0b6c1938aa90f9a281a33dd41f07790b6e2da817900421be40ac852f06da179c0c985f903221ccc7ca83890f1a1e9412c8215030a025c0ad8e01046a37ac018867b215205d4a9a85831d820b6a297ca29131e28b4193832106ee)))) (q (q (ReplayFast.packedGroup 6 0x27ce32588fa93e3096491d49e384820ae24efc71f00a5274e071817c939b14e468549af8a72567a4cdd48b0e5e4d924c7c293280d260e34393f120fd25fe1ea83d7110125ee1b4811512bf484c0b0495386f643624a3c59101ca41f4086892b27de48fa479c69f00a523562c787d490c71e8c31f82fb0f164f0c3f7832c8e3319840d3906912a228e4114871900a520be1d4831d2649209e28285011e991f6e11580aa8f5b228c462889b20da0e4c2cd85811b9a455a3bac0e104f90a9e7a68f590a023d420d1c2a710c6068a3a6c63f0f1e19b2399c1ff140d1bc630d867f00a5004e00989de8da3004c501466b8026251a00ac013002917ee0098d948beb004c76445ef802642aa2f3c0131be916d60098a308187004c061456d802615b226dc0131549127e0098a8e8797004cacb43c580261bc21dac01314f10e2e0098a708657004c53542db8026297a071c01301c50b26009895e8583004c5214259802628920cac0131479064e0098a108323004c4fa4187802627c20bdc01311e505d600989ae80a7004c2fd4029802600a2012c6f30375008603391c28037014c16040138b6a00840f78733004216d40f783c5004a09641998175032a061c00d80130322064c7d680990986173c07980031cbe2004a4585b5078a096401081ef066606540ba801b0006397c400817b0bea179c16486b0830f16d401081ef078a096419985f50bce0e0c1c281870d5e263c51686970e9909660ba85b506360962012c01b004207bc009819103263eb404c897f02ea16d41e2802501de03dc079838b000606141d58e0b2152001c1e5849f06560c6c08e82db054e476c4f184b713a50cae2da83c5004207bc540880882f706540c8909482eb00842da81ef078a0cc43d4832b032606540c88fad02ea0e0c4e241759336006c01081ef002606442da83c506621ea40c98fad01321b443c987ab065617d42f785e7046219ac1da92630eea03dc0bd81752916469c26d86b08eeb16d41e287ac876b16d401081ef078a0cc433587a90da21dd46e583b48e9b00840c981911ff23e040f98fae8cd700842da81ef078a0cc43ed874d0cd51f6e01081ef0b6a0f1419887a90da225fc3c9832b02b6498c85483850f5b06044024775832609f40108193032203bc7d646d194ea380436895008e9b2a440c246d18b6a00840f783c51b960cc2335c5b5078a27cc01081ef06621ea40c9801b004a064409f895302463cac79b81f31e8916d60c98021032212b433587a70b6a07bc009801b1b863efc7ba8fa51f9202642308455082e3ee47dd88d500d646c48db466b832600840c884ad03de260a2dac1930042064425681ef0bde179c69d43c5804207bc2f785b506fe0f14ac6926512fd127e010819303223e147d881f31ff90f161e286d0871700840c9819106533f9c7bd81f31f510b6e010819303223bf478081f31e1d065e0a68f3a82f305340a88e5080430e2c4bd8021032a065c0bc82db06fe56343458057105e0f1c40187fe85b70e2c0c281791012056c1c5897b004206540cb932b100505e61c5897b004217d42f381930026065400d8025032e064419481850cd6425c127824b023a0d1c1c3874d0426084407786ad02f21e3c40282db2a3e25dc24f942502890b6e4bd8195004219ac84b8013004a047416d817909f11d360c8897b06520654010866b04960e1c1c581851c0217d42f787932a1e2012335c97b0042179c0c98013004a064407980c504220854193866b0f5a1e8c08e83f909f10ca64bd819303222a6c194874c871706440ca897b00421dd41c3824b2b1a1fdc0c980130036060441380f3042a173c2e187cb0716265c83b84cb239e2724290438b8eea1fb40c8897b03260654010838704961f6c07982150ca61fdc0c181972b1a1a2c02b8803071602b4510873f142d1dd63ba818313991dd64bd802107061dd24e6c187139928a63a99262944328cc5148a4514412736516825914d2273254dc195032247d42da4a95a27241cc8304a918fee061a543c72128b52a061c2833294f71a542ee4a758bea17bc3664a6d8d9a502a534d4c11451299e265853f0a45296e1d7880294ab38ac02784f894a30dbca404a4b8e9656c2524c5950fa9291639b92d30a6a4ac251fc1af15150c0e18182fd06c9289e0c880290456275c7cc81e88017018404d800a943b011c22f8f90943718f40a34a0d89964d3a24bc3f9092e123426b857a85830b048ae4a09802200340a24a07808a3e42176c2f705da042a2e5c5cb08c6469247ec811041223f2502c3792ac61f1a501c15d13e257420fdc1fb09a927fe2cc8b9493db1a549d449e787521eec3dc90df0f7a089413c90b113a1277e1d4822504f207743db838713be27c40ae94d893bf0e1c3db83a9044a574488c8eac93970db444d889d20e22124831814d02c9271e78b814b1cf125264a48eb893870eb477146f386c61bca4e0c5931bf921de1b18876937f056c9ec45c988521722306c42f0c1926d61a894da813f065c04f42238b26088a4d8c53f156d26b62d58ecc92bb0e844ae49978b16265a4d4c0490d69269e18d93ec93471654aea478b8c2a1e2a4a5c3531295028e24a80a28f9318643e4434f869e286a1b8c6a3249108e61b88238933f0dec843476da4f21db20e2c18b038926361ca927e93130cf4a7049878f6a) (q (ReplayFast.packedGroup 6 0xd3652f855d0b660db41e8834d001211045208a01096e17021a6c34d0b65175e05695ce8b67103c50f455d881e297c2ae85b30e5e381c4e745b394be160c4c7855d881e287c2d9855d001116ce52f8583071a1cbc70b89dc8abb2804220c17307a60f663b3813b14e90d3652f8583131d05ce1a68a8c800b0d3454687eb151200141e981731b8204ec2078a1f224a28020b9c7eb15121ecc52f858307ae0f540048a9123b100262208a5e800b22744248a5f0aba419408688a3118a1ddc76080050012088c5444009869a297454b400594be228c4628ec114ee17643bb85db14be228c4628ec1069a175c44e88490b061a1c83a907d0e1e241c4878749106e0f541eb889b0f66224c2ae906507a60f6400480050ea637042a1817301a23bcc2d981511de203dc724455d9146231444e90751092103c52f8ec114461fac5179209133e164450c44418b3229da1e9c3d912c10f4652f83d107a6195425c88bf0881103e1ec817f12c10f6652f85830b3a103c3ee83d914a616e43d9834111ba237c11f90711092047c4ab8a2f024a1a1c89c8a9713d6282c297c76713390f661ec87b311950f6620783d507ae297c2c1859d112224ac29783d90df241f4544452f94be16742c183d507ae157442887dd081e043429790650a72299c55543d994be160c2ce83d507ae157442d840f07b20db41b9837b145e27ac8aa913914150f661ec83d507ae297c2c1859d112224ac34591bd1197103c54443d994be160c2ce83d507ae15744288167015a14acad5897f11be16ec25888911256103c88b83d9237a2a221ecca5f0b0616741ea83d70aba21440b3897f11be16ec24183d91432232c1cb89fb22aa13544ea48cb94be160c2ce83d507ae15744288165029a232a1ecc3d507ae297c2c1859d07b11f762078a5f0b3a0d342c183d707aa2ad43d9837b0a5e1574448897f14a60434428892b11be14ac0b3907d0f8e16ec05685850df21a2c25892df14dd103e52f859d069a160c3ee8a530b720cec46e88df20e221240b2810d081e1a1c89c89ef141e263c39791551469103e0b487ef081d1f763ee8957876e05a4207c40f03091f761a68a450fba28ac3f78ab08fbb14e452f434d94be166c2c183d707aa1ed48ec85391506297c2c183d707aa1ed42cd91d90a6e2adc42886872682237c760852b069a0e7c1cc89570fb927e63ad899c92af297c2c18ab710a20cd40b380ad02ca0434519859b07ae0f549a088df0b7612c43da91d90a56224449587f92986255c6c589eb0b0a27524abca5f0b062adc428833502ce0e642cd83d707aa4d0446f85bb0f6a22444958a0b0b0a27ea3eeca4712ae28344fc434d87ae0f5452f93411266166c3ee85830f6a237c7608a330b76224449586d7237a0d343fc8a96869b297c2c183d707aa2adc42886870f6a166c8ec834d0a6e290439489dc9b1b1ca4a2d434d94be166c1eb83d526820d32519ca1f14be0f5c1ea93411465362e3949154956f297c2c183d707aa1ed42cd855c9567436c20a807912ed1d3e3ab874f00a52abe086822295530c5c011452f87ae0f542974aa5875a1d7c3f44aa389a24dd253ad263099616b44bb8a750a452a7e2cf946e953b12fc89d4a9b8b56064c0be4a938452089c94e4a918a6229da547c3eb097e2a062b184a6940b1a5c5024a7d8df2455253cc5a909960ecc0c9926302fa54d453ac5290a8249ca538c54109ed29ae1d9876727a9290652b945b1481299e3f98a2e94bf103c53e4a5387ae0f542ce91d8949b1edc2658721225a150ca724a458ff21fac51a48bf8b7a22fc4704a3d81ba0364014498f87ae0f542dc898f11ba0cec4494a078d56428c2788f92931f0f5c1ea913d06824762477c31b131d22060e182e88feb04348aa440f881e060c50f478188ea014a297d40f0b1223ba284d3fb0cd9103e20787f50a1214bc0c08957072222041b683bd148e226c44e85a509961e3470c878114991e3683a8849281e1e3483e47818fda294a297c40f0a121fd429f8a4711022912284ca3d0722103c3bb836d0a76142453b85a50a7e14bc1de8a8d113a1fb442487811511280e2d28a66881f103c541496f8e5e428a207c7f1081e06044b787f7156a280c503440f8302258420787f71511103e2d1858914bd1036206840f0bbe00341fc4a698b0e385a52fc36f07aa0f5c3da83d894bb2a743f58a928a131684284912b2b7529160c0895694874bbc77547f58fea28f60c08960946722740b64a31866e4aaa516c29327ad251e1f589470df247e42b1868b21da44ea512c6f90f8e1a2c8fc47f58fea1fb454687f50ff6287c2e187f50fee1524297ca831bce05b42978a7691970f5c1ea855d10b605ba440c5a12b7614d442b88cb0a111fd654487f514061fd44404a2191362e2a2b7c0970add22063d9854907ae0f542c4837b11262204423889b12422154a0786870f8a44e408686f914422894092935f20ee288a512d48d02de0e4451a4a21821a2884a4689ef22aa283a510c14d02960f3c1e883d3201e401c2248e788feb1ecc1eb83d50b120dec3fa84c307b20e442a485a106f619ec1de85dd0df22274345884923f2503c08690770d2a29723fac7f5143d285e3b391a6940f16245034a118d164302503c36f0f660f5c1ea83d991260f62501c5a3151914261eb83d3024a14224fac37d22c9) (ReplayFast.packedGroup 6 0xdb44a695dd182e23a438288251bd60ef2869c57f0fd616c41c789af06da385c64f83bf114623142de852b14a542ae474836d248542661b593ce8a27132c0ad8671127e19fc23d86cd0d62036493193530a2625da36ec6dd2aca426467d90a99a1a0dec8f886952c3e24ac2ab83c3090e150ca07868707c204349a28c7aa1331b7467d89cd1a1a16f484ac37b2a4e237a849c3b3018202ec0758a9a8dbb1b7467d4705876616ac0ad813b0e0a1d9c14992b70c92295236ecc2f0dba1fac2bf893b1a1d1b7661786dd0f0b16c440346dd9a162734aee894d047a238c4708c7b17aa208440f90930dba1adc93187350f091b7672086dca127194c32b865516f233cc04b89dca10f1a64370508386d6452a332ca3d0cc941fe29c85e58b361792839c5812b4141be34a8c10a0d730bc3608d0ea0cf26bc6a3502d8b56101c28b851d0af6498c34186cca04351f433750118a82469a7d9d29b09f5283683a8a0c9f63190428f476186fe0a4c4fa93a713ae04f43b0923a9f3f0114021897127d13ac61bd961e941b4b2c5064a4186fe16a452087050ece19249c981e91f3e1b344ce800d1d61387e3608e1e9f3f3e443664c1980a6288c60c4c3f8a6e14e461f4f0d9e1a19ba7ccc9d704951b2e33e86ca9f2b186c16a4f9184524e1a7b2c5a90fc214a279cd13919913c5e3e786a1253901d603a90e69e2b0ae41254f138ece2572338c7b90ce13c4626591ae9ddf3bbc6284f0f8c26531a786c4070c7e1492783c55f23593c0eab4915f08e13bfe14b8a229da3472c7684ef38b521c12778cb392bd23352777cc552672308a765c5411d953bb60d38971212d3b8e11380aa9da330643664ecd80de01cc9624ecb82ea101c331846e83db07b42904d99a3523662764c2511c7e1ab275fc40903ae02026cccd991b9b085c6e68210920b16a448290d52a953ae67be8fab03e63fc2758c5e103793ab6a6a82509d3f495428f483d844a0dfc96790c08aeb177c41e45738aea15ca71dc3a3044a0dfc8608e3f1c761ab2433c15d10cd394694b824e9c93069c9bd9096958f3c9c748814b1ec92ae6563893b157138fe128861f049538b64fd86a28ae715cca85836489a31344a8593a700a537661438dd89c2310fc2198e80859757c416590dc81f7132c2a180fa9a3714e468d4e018b521a843538a590bea448a529c4cb1012201c397948b0b2616a435086a709e613dc2fa92910a3e2a8c5294dff823251d26fec73114ad37c6265851f00fa469a3abc543281a132ca4587571446101c6f84df587260e3c62a4deb871a0e3c6114de58b2a127a6e9c10d28ed373e16d866a9b2b516c8a99476948f1fac1c384cb1b2a291a3abc5430996164c1c38721044644b485192928e9f150ca9a85430eae1d3a6e6c6190cd92ace2878ab294b7089452d4dc387362ad26deccf9190614dc0764dad808e44d26cac8052326164c2084c7182ba51123a4c36d0e911f463e880bf0051306611482508f9b1ee411287cc956f1ee43f393a722812ad62ce955e9567498c939897695631cac2fa4aab94b228da54bc13d026a00a2548c24f04a207f47584a8d87ce2952544d37b049528b618d8a2c950715847cf4a7786b2467252ac29306291a8e35486a300a51f4652a80288ec31da43b087d094df1c8c851479d8f3a1eac1684a6786c64fca52fd3290c1a580c81a46658272064c4eb80aa8cbf197c332805293a70ebc4e94a47aa6a291c896492f925e15ea52ed34b06e11d3e26583b50e9e295e1fa95f094ab275c7694a53880e014a523c6a70d421d3a522c2991005263639c898c94834b6c98e8990946b092c127861325291f5e39a87d704f928ce26a8ca6945f25c496482d29457069c84b824f0f964dea512c4bd07d6152423545db8bb609e2511c6a70d42014a50fc5e32471286634593b0930f1b0410e89871241087e69386591729071610f81c4941f167459d48d3902a234a506c84920d5282e34a869717d5280625e854923f127ee3dd9118931f0e444c7400ba4a24ada002c0050015073e00281ce8dfb001437e41c5800a071240cc0051031202e002880a91a7001446948ed800a23b244ac005112923ae00288ea902b001440a480f800a203a4f7c227065527ae1ca907e93bb4624963831904d505169cb908b0289275629c8d62939f0c8c8c4499f86ea587a4c7c38d161d25fe51287c492e70a4c6fb49618d0e31c24abc1d113ca032c993490f823e1cd44ce8c1892030c5ca6688dc8dcb195c37248cb933a56e44ae48bf91ae420ca20489392e63f1a448d3d3227111061c2868b0f96110242dd153059d1f761c990672065176e08385da8f5b1eb48884749871e44ca2edc07b0289176619280228b8314ac4a345b380c203342c2c84920ea00141bd8589281e059c8f880fd006a460a2aec1b725422952220c2d503325262207c7ad2b090f5e39a899c87ab4ad470743d390aa24cc6fd948d069b1cd408f899c86830dbc480433b87ee521a004c59101860fdc91f40058012297c29c8005150505ce3258ab280130014541834d081e297c2c183d707aa00248ec87b306820cec89e8a2e80130d340b983d3081e297c2c180091512287c1bd844114024f3c1c6889d1146455c42f95cf109241d4462868b0df202b4a0785bd021a12c42c28a57290e445c1fa83f708ea11dc1e8c5f514f1))) (q (ReplayFast.packedGroup 6 0x16ec46e90711d6e002c1cd816f023e02443f99139089e053c242893b19bd12162a3831f090a025c73144858eb60c7c4a291f2889f024400587f304c6440c24240919d6e098c00580910afe16742dd88dd20e20e6c55a80cb02de047c8938a170a56113c8b085a9074e132c8d38905235626da227c57f0b3a16ec46e9071073605bc08f9127142e14ac8b085a9074e132c2908905089a113c2bf859d0b760f3c10b95691731285e29591610b52285a4cfc57f14821a744cf40919d6e098c005809115be0df42bf859d0b76237c83a8a410d3a3b444cf4adf8016098c75b80910afe2b7a768c3cf14192906af48cdc933f57a45e440919b7616742bf85bb11ba41c41cd816f023e2ad477987670d6e26748438091177a267c5fd40918ece3bcc06583a706fe0f3c188830f0c92290414c8ed10122061a843c8e31042421a8b0c5391ae1453e29b8ae49e73167429b8f38a29714dc596509b89aa2bf2242c485064a0df42de88df0afe449c84d44858afe449caf48484a24f15fc49d512396ae53e4583510380161d6c2bf9389023e26742ce82630fe624ec6b9899f1945436eaf48c28a137426caf48cf0a13715fc4248a0d2bd21d8283cc5390a6e2ca2839d20916ad3b9e03d813e95932b2477749b79fd626dc7734eb780163adc8394b9991be41d49048b98a0e70f3c7de501b8c924e4a75bc5b1098938569048ac49bb303e40408186836b1cc408d81b495bf0e6caf4907318de530466e45ff82be55dc00140ed81da2c122dbc6950d322b6a131c00b0ff216dc6ec857f04c612dc61f95b3073a449c29b85fe8bcb0e042bf8aef159217940768ae115be0e84a45872f062e0a4c6e1c2cf0d16015c37941b3830e288c128824f0452275c0d98052938303b458347619dd62f42242c0ed18ed0f7e08d802883db07b428f42638b6e3764005857f090a098c0bf893b01da0f3c1ef83a11c290f7e2de88dd1c2a2ba41ef8c1684c716dc6ec800b02fe12142de88e31042098c6e08eb7210e2ff2131c48507021edc2bf826318862bcc75f901b074230741e7948b0e5e0a4c34586a722aa524402b81190ec1098e2bf89c1079e098a4e0c0ad0b7a237c42480ed02c604344e08ca284c7370c86d826321353bbe7758adc959315fc2cd893b07aa2b226e0caf3176a16741ea45b7896e002c3fc8dd900163bbc6e085b69d6f1b0411e8bfc8b6f370c29c83cf01ea0f1c2db4dc38afe41e22dbd103213616f446e857f20f2098c5748c55251a03b41498c1684c716f4470881f0afe370c3608263168616dc11e80ed023e2ff46518a2b133a2e6c39a8eb6a2071b3c2a09022a1b71b3c7e2509b8afe3852777cdd90afe3bbc29c907998a224ec6b84eef801615041e790169b8724ec6e18b429c2b3bbc49d8e149d7f30acaf48af29c2b2d0caf48cde9bb31fbc0054dc182fe002a048c0911d7d2a3e2c88a8e93370e144cd4719864e1c62012c61f0049272e2c189ca839f0f3c881406780ce073a559c5111565299e1b98dd8858b0b1453349f5874227d217ec2fd2a6d28761018a1c909f0ea442745b5875216d233dc37b1c2918e61b6867a8bdf19f42f74355872241e20e7c639039d01de1aa8076976f0ebc84d47ad86da4502332cb3508262ce21f9c38f07260e44579400b8016171489183f3165e436c622865b176e0f046a58767113616a48389063023e4042289c6b728dd0fce289912321b6452c1f98c451a921eb46a543f3988a35241c7858125c22fa484992e70df2151c3a989ad0afa043427c95ab1b820fcc332514b8a261d228a0c5392279144e89190db0a261fac6228d4b226f0db42cd87dc94a70db4a374513a246436c2d88d47188a104c1c785831c2e352c647948b0b2615045298512a2670e3c897c58306da44f2895ce171945448e25b800a896733ec2598cf2a23304548e350fb9dd62f5286ec53925b1436e00590d3896e33ea839c5b70246336a7ceceeb17b937ae34a952c8017002c8da4bb78b3a2a546654bab81fa001257bc69522ad2ade113822908f51c161c191050e0a283253bc68715ed247e2ce8b1a8e0b069c19846dd8b0616f446e88df20da21245ec86dd1a0a4ce465b46dd9dd62f149538bdc86833bac3438bb680171c1436e83410016352c8398d4880170d0462283410e0a1b741c7800b06af2fa41ab8d4880170d0436e9093071e0ecc3dc85ab02b6160c1b68e171bea323c6a3838309961d4c51487290a86147c3238ab72396002c53b93bf0f5e247c27c43418dba1c141a0857f21a60e3c2bf836d14f635cc2cd91328dc30e0c50643418dc20d045d5935d18a50d061b6838f1bea37ac51486b71f3a0d045fd4deb97f24d746b746e18dc2314c1ec8deb14f51b86849874914521adc1c7857f06da385c8a588a11146208446285bd0a561b841a08ca08dc328a435b875307661ee42d5815b0dc21b8c34586530996445428f8647001537d629c95da8e9316c440447058e0a1b742d58df5188a1d242c18d4b21ba2fa23a4c38f0b061d226fac7050dba37d42bf90db21a5071e1b581c6a1bb0dacad150db8afe3e740958bfc9beb15fc38286dd0b5637d43a490d398aa04ae2cd812b0b751d268698e170e92166c3ab8ca2a1a726bc6b8859b0e911c163f586dd20ce1fac36e870521a626bc62850d3935e3e745fc47058fd61edc36e90d318a2) (q (ReplayFast.packedGroup 6 0x32022a3c7eb0afe42a21b5c0b7060605fc1b58bd50b56002c0708e0b0f720ebc2d8822521262aac97a83870ae609e49c186c50fc2092c259d00b01f24254262436b82fe1d220d5c1ab043104ae2cd8d0e816f12dc0058303016e12cc1b583af01c2508c705812b0a8e21363db85ab02b6132c2a185930e4215ec20884f32bc61b7630e85f98cfe1ac22a3c5471dd64d744248cf1113a42622a3d06f17a25734608412b8afe04aa259c3af01c2508c09c81331c1617e2131c649284604cc09c8c0e816f12dc005830306d612cc0bf857f0a8e2f747ce869907aa02dc131884c8a8f002c181836b096615fc2cd85bb11be2124775817f17a912ce1d780e1284604e4099817f1c16089486f818728961adc84b84b71c1615fc2d886dd190636f426a854710a224b45238af486d70c0c00583af01c2508c09c813302fe382c25990db096e0daa86dc00b06060ebc0708e0b02fe508c0998139096617e611290df030e512c35b9097096e17e2607c387216606ca2fcce0b0afe565460744b38afe12cc25b85f88967089486f818728961adc2594cefa6ba3372607c57f19be0e3489544b3844a425c2bf8d0f0dba12c42598761812e03e236ec59b053e16ec8648c6a86d715fc36e836b181e1d8467780b7071a573a607c36b0afe568a36ec12b181e2f441b690da8bf31b7429c8d1b0bf22f623b0c5391bea16f41c688df10921d8286dc38d1be942562c981750a8210448d350918d2a2fea834c3cf29993e861d491649d6f213ca4a4e0181b6037c0144bc181be074c13e43218642074404b943c86070c0c8da4b6186363e8257ad2091a19272e1b689cb26bd2aae1c383b1044a4e5c555856700ae574434580c120d21f5451b81b10e3a0b6a555c3b1044a38047cb9069018206c455545ff96824d7456945b78d0e3bac5e0430386061fcc2db800b0bfe2bd43fc8b5695eb17fc4b3c59b0ff217b470785d911be2e1458245ff8fe617fc2ce87f90afe0f547078c1111be17644248687196917fe3fc859d0746259c83894ff22720d6411290950bfd259e2ce90da8e27237446f9071109244e43b043038b6e002c181871315ea2d844b384b72bba237c42487ef1ddd259e411896696c32d4c56d84b7144f289c7754af58e260e8c1bf822516821edc57a8539096e1fbc84889c095eb1fbc5aa4a279092237caee47138afe166c51387131482259c29c933907aa2b32520c7b70b360e8c2bf837f044a2cfc29c93391c0e424457a47138afe2c4c3898b52944f166c2bf85c712ce14e42dc88df10923bac569496787aa2b622f6c3d515b5171e1d1857f06fe089455485c70026037c3688803050a0a640c3824b033217b47038afc8bdb544458145c7960a381c5a9448b896e17b2155c88510f208e415543038b3a16dc005857f1d6e171c1818967091614e4af485b911be21243f78760891716743f7848a92cf16742bf8a410a7257a42ffc3d5179d0c0e2ce857f06061edc1c087ef0bfe14e42dc88df11c2212440f8eeb210e0a4c18b896713ea057cabb8003027a4bea4b3c31705261fbc1c0822b045a289c6f9884f027a04d43b489670051289e18b82930a720e8c5b086572ab21e1c39a86f9222626749bd949103ba04d451345ff87aa303a181c59d0afe448c52085390b72237c4248eeb18222f043dc8ef30a5e3c4c1be8293062e01ec13885ff060529061ea8c0c8b8f167400583a30afe0dfc112910314821edc2e385390b721fbc63b9091804633b69cb92770d161a9c02b9091257a061c06f89088b8f15fc676812320be171a676c7ef19dd290600591030afe33b429c8a4099db417c2f68ceca24716748915103844a0dfc1d1857f1552440c3f7801301be1b4440182850532061c12581992a22328a881c59d220614e46599123a192383a881c59d0afe16e446f88490d0e328275bc59d074615fc75b88dd11be41c483694ff109244e4a468dfb044a1a1c775811f0e6a2ef44ce8bc89d6f167470745b79d6e16dc00550db91ba383a2dbc7f30f7e4d745c190db15ba166c25b85b712a5436e5c187f30f7e1764758859b22461ec45835095863e4a32843c6871dd62f0a83fc123072e446263bc8dd11be41c442491390d0e31da75bc00b1d6e41fa5c1c37b170541fe83f935d1d62167456c507f8afe0dfc411905f0b7642b446f4eb78a72425475b4f398a723ade25b85bc9ab731c40144713896e41fa245ccef181e1c4c89c44858d0e2eea048cd5b1ab9002e0488c45090a0244005848b0b022e62245c4850122002c2458c158fe6352a245c00b0122121460a848b173335243f78d4a89170e6c6a38d4b0a720bc4af4823f11be332c08f90750ece122a242c091188a2e64048800b090a160446144858122002c2428c1582fe2cba242c39d1732024400586c112764b649d985c5023e048c0a7848519952e660488c450b060e746a38adf8d82437250bc6871829230e3fc8d488917267498d8c8e889f3ce42dc4091896e0242131c8c3091502461318091001605fc57442638016113c3f9809104c605fc2bf8a170b762ad62cd8b42942f15fc46f9075127641ca227c09104c6002c227817f0a722d4c34a882312a5113e0488263001605fc2de88df20ea48245a040eda41203b2048c09104c615fc2ce85bb11be41d422749458afe482486d444fa412314a048c57f0b3a) (ReplayFast.packedGroup 6 0x585c5ee884920ea210c64192090706347436e8cc102521e1438983af01c2089495e90df04f21924511912c8e271c8c61b8cc10e261dac5c081c31e764c247d2476b834e392450982d28e2730dc660832702ae2e0404481c319f215347d593091e851b763db838302b60eac1499221274e089c3c285c786361c8c9d2949104b20cac91d42c9801615fc0bf95c1059214c42dc88df1092171c36e876b0ede1c4c777476f879e008a3b5c8df10921a1c63b8b068dbb05fc0a1857f2b820b2429885b911be41d475f851320e61fe42988ebf0a262c54094876f0dba1cec1e78f588b8f15fcae082c90a6216e446f88490d0e3bac83a876b04ae482458783810b8e421c46d8eee8b8f1fe42bf85310b72237483880131b4a171a3b5c57f2b820b2429885b911be212425b876b1b82144c564476b8afe570416485310b72237c83a920910921a1c775837f0ed62bcc60e8b0f11b756f418b833502ca043439792e88ed715fc25b95c10a6216e446f90750a262704839831705261fe45aa85cb157217963978f308b97195c7de8fbf0b963f02164d5c10afe2d2c70783d511ba237c6029071109241d489c8687241233946558d7f07422aa418b82930ff2317436e839b0a7208fc08f8fdd061e19343b585e30e3a3cc45d0866f25a10a7e2bf800b0b62166c2f28185053e14c42dc88dd20da37bc65c83ab0afe166c29885b911be41d442488dd20da056c7758687121e03849048bd521be004c35b8c8111b60b2468c490f8afe12dc49d8c2e853f166c2bf84b71c1e24ec1ea88df18622f5c83a83af01c2482486f8d150d6e004c14f8cba8bcb166c2bf817f121e14c44e585b911ba237c836884920ea37bc2f28eeb096e24ec9048acd15c22c4c4b38a408bcb15fc2cd85310b72237c83a884913963bac90485e512ce171c56945e58afe166c29885b911be41d44e59209096e24ec57887f90bc9243e0bf859b0afe243c5818539096e383c49d83d511ba237c8389075163a48245cc8da922722f2a58ecaeb163a122a487c17f0b3615fc4878e0f07aa237c5b08ad510922aa45554b61a0d22372487c59b0afe12dc707893b11ba237c5759071109257eca468687121d2d4ea288144961f32d46348aa91821122e2bf848b16a52c0e2bf8b030f7e2d8458784b712764ce45758b9992ce2d1a5b0c57f0b722374836839f2bd24d8c98b80cb0d6e12dc49d83d5184a45dc5e54b038afe16e446f907516a657a45814b539d62338a58ec7f918b12c0e9048b4895ff48245894aab8d0e2bfa34ecd0d0d3a2f52538c08f01f128ce29c8d7a93970e7cade48c38ff2061236ec6dd16a921362cc8d668dbb319c6be8513873656f205bcb1d169202dc57f4357963e2d4c05b8b02860721245198d131af602de18b86e081235594af48cb68017002c46183af01c2508c70585ab01220c0c05b85830a260d5c3f58cd5071a385c64c875710990d5e0708e0b0dba0d5c1c68cca8dbb0ebc0709423027204cc08f8e0b044a061c13c944b0382425c647896d1995144e048836d1186002c1d780e128460c0c05b859b0a2621341c983568b8b0db42c1859d0722272c89e4091812202dc67d44d18d0e31e2259c11f16c10c0e2c180b70122230c555830309660f0444e88490d0e419408680b720ce323c26585930b8a1cbc53844b38f6e16ac0ad8d010a72160c26585930af612cc42488df21a616f2259c59317a60ddc343816518f20434397948b0dba13ea181c00b11862aac1d780e1284604e40998e0b0b56056c2d88225070e437c0c382792896429c71f824b06061f8432490970d4213442594aab8b62024440449c399f62fa44a18d488a27144c86f49018b0657a2332c6651631230e8da809182fe02dc0488c15016e2cbc04885830b36002c05b89011386332c89c8123118621549d9837b20ea53124e1c7f9063e3524a66833f1242235c5f449018b3616ec6d488df17d241d446b88c28a8f0bc409ed0c71c510246480809120be14e405b8b2f0b0657a4665905f0a7202dc2c18b2f0b3a16e446f907500162e6484f813d191d024648080b7165e02dc005859d0b0616ec46e88df20e244e46659075109202445dd813d955221242c1813d0fde2aac5f9413d95520c5c1be88490b621ffc2a38ef30a5e571c4e1813d015a000c72f4bbba0ea253464c87ef192e235cb078bba8123160c04885731c522aa45f74bf195a22aae1bb8bf09203002c05b8aab165e417c8628ccb0a72166c2c18e070b7224046474aab816e2aac5974bf182ca2f26086872f22a92aae6a385390b7a2374838906d291a37ec08f8aab218a1cd44ce8cca955725346474a2789aa31b23d8c68715f515ce3438c948a8f41d45f88bef263625cc5dd436b95f6381c59a4303a1be061c1c390b31cf502de25b80b70606002c0708e0b06d6151c3f585730f620e34aa8909122ae2fea3d8ccef179115ce07089770272047c70583af044a424ca258279212e07042b9896d20c215fc44e90751bd632822b9c57f19ba31bc3d88dea8a8f0dac181800b01c2382c2a38573135e559c66d457381c2382c5fc85390b7a23a441290611791151e18180b7001603844bb81390b5605fc70583af0b62089484992f5289609e49c186c5212e20243f08387049615cc259436b860605fc2a3836b144e342a2a3c30302fe151c05b4a47a412)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14c42dc88e11086237c460884911ba23243f5872f0b26522c5ec868b096e0f545e2812927021cec086850b0ab6131c7d943d5a9161cbc1c285ad07661ee414992210d021ac430f82cf063227045ac4341a36a03b60bf829f04ea027c1a087ef01d90e2e1d3895681db0a7c3f9859901da3ac42f640ed8afe14c42cc85b911be41d41c580ed0afe14c42cc85b911be212446e9071074e0c5c4ab8eeb0afe56f419a85310b3216e4470881f11be2124b0f8c0d16be059432b810d14fa1e1a1c5c57f2b7a0cd428985310b3216e446f88492c3e3bac5d94341813e0a7c3f7800b141e383c46f884906823bac5c18c0286833bac56a43038afe166429885b911be41d434e4275813e15fc005827502fe341c2cc85310b72237c424834084eb16c40c2809f053e1fbc00582750b3215fc29885b911be212483a85b70d0e1dcc8de4275941e0f545fa40ed933e17fa05bcbf526ba359204fc0b701da09d414f857f0016027c3f583030b3214c42dc88df20ea2bd204fc29f236a0ecc0ad87b90016027c0c8c22501c22d4c4bb409f8016555414f91b50b5a0ecc1c1857f04d61d2468385990b722384421838b034e121c0ab8155010604344ee93fb013e3e440c883e121c5027e1d985ad27f6498c55694792566027c16a4487825232e21c5c57f0b3216e4470881f108623744448331090e04a41c58b6316fe0e549c083452556043437c918e8717055c0aa8083021a0e2a243ccbf0e262dba1f0ceff05a90c0e1818d14871755a49fd902084eb05fc3b7829f0fde09d42bf85310b3216e446f907509162bfc094800b06af050c878427582fe0a7c00587ef06ae2d2425b86952412254c495855707862314243940f2bba16f41f0810d168e14ac9a240ed816e0a7c00580ed0afe341c3b585990a6208941d885b911be212483a838b2bd229dc0ad80e112ee09e4523807b04ea200a3b5c57f1a0e166429885b911be212483a8a470fd615fc2cc85310b72237c424838b0252238440f8843163a16b413583b3065a055c04184d518fe12dc39d89c12ab24e845b5438b89aa31aa076c0b707161dac14f87ef02fe15fc2cc85310b72237c42488dd20e203b4ade9025066a032c71d80ad02cd1dae005817f141e15fc70788dd11be41c4424896122722aaa1c5c0b7053e1fbc005838b091605fc076c57f0a6216642dc88df20ea03b2245c57f0a6216642dc88df20ea144c4a2438b82fe2b845078e0e86af167424540b7853e1ee42d88b07052602dc55489bf030902de05b8b07053e002c1ab8383053e1ee43b5838b2442262c372c2270dc91c4e25b89c08b970a4c1d683190b951b96149872f13aa0b521c5c29f0ed61fac2bf85310b3216e4470884311c620841c183ad00161cbca4586a70d420e2c79a805321a61b9497491132476078c8be46e5a9161a2c397829307060c6458182d5021a1c4c58f86e515752c0e15f948b13365744379476b8afe14c42cc85b911be41d41c187b90b621dac910898b044e0a4c4ea82cd06362022546d07510924f323b5c57f24121daa4c5c1a71315275608d8119065628f44bb498b8f720e0c9108227075a0a4c0ad93a7036206bc160832b24c62a344bb476b986a144c590435785260e0c1d684b7060634543f595551a2616f48da815b0b5a4e9c1ab89c116f6172e79881910eca07648894357875a0c644e08b7a860712dc904837b0d2a24acb0f83c3118a155ca0795dd0b7a121c0868d130a560f849a240b7960e02dc18b829f0fe61fbc0bf83030afe14c42cc85b911be41d4424829307060a840058357096e172c70a81a71e620b34398810d13163942181c57f0a6216642dc88e1103e237cade8513066a212418b8293070628340b28c65021a455416686f9034e4c4c5b440b7960e0c5c14f800b0fe61fbc0bf80b713aa167458140b7854215fc00588df20ea2c3c18185390ed64e2405b476b8016237c1818539053e0eb408f923b0e6a237c470881f10920e0c2bf8a0d06061e0c25b85cb0df21dac5cf4b0fa412316a583cb0700162c3c683857f0a6216642dc88df109223748388b55019603848128a7696ab41d44248013148d2c3e583829f00162c3c0bf829f0fde15fc29885990b72237c83a88dd20e208941bf83ad01da409406582791c7607740c386d105321f32076c4b701d92c3e587817f141d2c3e2bf89d511be21245644b07853e002c5838b55161d291e26a8a4696ab2c1c0bf8c7b0afe16642988b4ba19216e2587c17f1a0d2c1e5878b06963b166429885b911c2210c46f884914ee144c389811518252c3e2bf85990a6216e446f8849213615fc2cc85310b72238442187130a26045460b4b0795c2283c4ea4b039e722d1a4eac57f0b7227543f98d0695c3237c424857f15931a1c64d49c191c2207c47188210cae42849dd955887e70fccae9429f93820a7c0058ac88b8f0a4c1d5815b1006089c1c193a70b8d2b266b38ab98afe29062cc85311d7922561ac834b05a10a4614888949427087422049c1853e27041e049ef86de587a0f5c9ef03d527062cd88a3118a383a4b3c369033652641a182a891df1c8c477490f89063912466c7451199236e4ce895d0daa01ec8be94608faf077c2f947138a6253a236ed40111b90b260e887d72a810a7e2bf800b0b620a7c16493351a2e06147608531096e0f540ad88df11c2) (ReplayFast.packedGroup 6 0x24636e858307c20d5c19a809f053e23744749071104a024425b849b20c2340a24dc129053e23a441288df20ea212446e88890eee0dac150801d013e002c8928a151326503c8de907d015a044c34586070e821a5c3468191277e30b45bb849b110112de04f833507c21b74242c583053e23a441283c1196d024629880910cca1214831912516150f861ab87f300390d5e04f800b06ae350c26881290b060a7c474882511c2207c42188df20ea237446488890a6216640aa8157005e0f841a284b70e76340c50a850d2ab20ba48de86fb0e0216da1f0c3e11a01134604f83350b060d5c0058d430b3232dc05b8cd086af05fc2c1800b013e0cd41ab829f11c2207c42188df20ea212446e88c9111214c42cc866509a257a44ad8b37166a0deca0787c5237a1cec08986fb0e020ba4286955902ae16de31d806b085607d4045882b0d1a23b2268c583053e237c83a884919a62c2c66891bd0a26264c3458c21015a43042a38bc686af33346a785392bd20d5a1b5c335013e002c1b5817f0b6e14c42cc81fb09a116de6668583192212bc67e44d198da31e41f0c38d225d0dae1f083350016027c2d888c309a21664298836b0b6e04543088e0719a116de4808c6c89a32cc46488d4f0b3a381a1f0c5830b6e0cd404f869d053e237c4748849104a05fc26883e1224a289a0d1c60f03451a76005809f066a16dc6a88ccd19221354424889d224a1a72332c129024a2c2a048c091163116de19a809f0016160c2db8531053e237c42487b12bd2289a2dbcd51199a2cc42db8c908aff1604a96457386d2246c3c186db04710cd600e809f00160cd42bf85730cca3b0447488250782237c42485830fde1ee41c2922105261d0c5e9837702ca0434a45872f0d024ef435847438fde1fac68085ad02b60eb42ab8b7721a62702332c7ef0f720e14910821b052633f41e0889d109221e4a45872f20ca043422082d513162faa2b9c335003a027c00583d50fd6160c6a18599053e237c42484d1016e15ca2bfc3350b6206141eac7ef00390cd62c1800b013e007419a8d43053e23a4412857f0cca1e1c46f907507aa56743a0ce2917a519962c1800b013e0cd46a1829f11be212434388e9104a0f0463c457f866a46d2242cb372b76340a1c5c75524c6365c324829302b60eb43dc92b6866b05fc2c1800b013e350c2428293062e0df414f88df109223748388599003a027c0058df7166e0494ade8513066a312c0b28aa907160434a3086d521e112162c1800b013e350c14f88df20ea21243d895bd0a260cd450b868702ce325c0568e290f8e2844242435782fe2cc200ec09f003a002c6a983570afe34121abc00b013e00746a983570a62160c0bf8ef089371d043a3849a86af007404f800b06ae1d0c59c815b07021edc1d08d530b063b0446f88490d0e326418b82930cca48823a1cd530b063b04ade88df066a21243438165179232621abc00b013e00746a98d5f0b020a7c46f884920ea41f4a0786870df204348aa8c98803b007404f800b1a8604b404f8cca825b14c42cd83990e8a1d0c2a98da6803b1b743b5812d06ae1edc04f801d02b60eac3b983850526488418d86648ee7027c2c1829f11be23a4424882509a253ec647401d8ee623bc086858313960a7c00e8b188ee7160c4e58b191b262bea3b5c12d0f091b7604f800b1a851996a45872f0d020b3c37990f4869b164c3979494825b05fc1ab809f00160d34332809f0a62166c36e8553025a1d0c585412d8ff204b236ec9cb053e1b745854665966233348628664869b0d5c04f834d0b06272c14f88dd11be41b442489590f622b9c5548bf0869b027c2cd800b0b062cc41a686658ff2353a1abc5830016027c1ab8665053e23748368def11d2209446f876b0f0e1dcc2078cb68f0f0f046814773a0ea21240ad89591c52103c2688c2d17a60a4c845838306c62a323b5c17f06ad19966a8817f081e33f21abc583013e0d5c4e5829f166e237446f906d109241d46f789590f62235c5858ae715a22aa41c185ff0cc90d5e2c1859b013e002c6a88b3106f6171467e834d1a9e1dac3b78687281e3244086814d1b160d5a3b7c59b108e2124428906d11be24b498b94c50b751dae1bd8a61103a1b04505833f188d04b6096942919a11d0e6f7812911991cf63da839d2b5e225c39e874305211c4e11580288d3b05fc67e45ff863625ca1a6c39f0a724ce47038da7047e33341a68c908bdb421427d45cb822a212a2dbc59d20fd07ae1c1815b07560c6c14992e929220b3c9d393a5058a09640f5429f8b323b720a2c319280902de29c8ebc813f02dc14f87eb013e0514005857f17ea3bac42488df1e72358a2bfd59d1d81122e2cc9140816f027c0a2800b157202da0a2c57f00160a7c04f81451482122a2abc3870aad156e1d985db12ed12de1c68a31279d122e3f584b7091506461d9815b0f7206422abc293274e172a245c9af1ac5051604f829f00162ae40a24487870648821f0c8e9104a237c424836d0d0e4f3c63a4341871e574a0a2c7b90afe0d040ad83b307c20894070897704f201ec0a28d65159242bc6f543e19aca31341c78af687ab262c8824341941e27bc2e28b48860747f4366864912b909d609489ea81db0c5c8b1409f813e0a7c005827501da0d0468383030afe166429892b50b710c0e181857f0b32)) (q (ReplayFast.packedGroup 6 0x336206cd5bf01b20384042815b06da255c2d68977023e04bc0a983c11136227444f888910f2210c40f8cd90fd635a433585951ac20d14093822082a71fac0708977023e05841c68ce7078221140a941618fd603844bb811f0772227444f81611086054c119ca0b1939054e63981152a360aec0a9852b0a7602b40418265198d04be1b687b7199e0e344ea83b91136227444f888910f2210c2c9948b0e5e1fac6aa81271a9a132c2bd867f0d624d4c30e852b0bd9049e1c692ab0686049a06cc08506da036496194411136313c6b68ddf19b103664ad95bf076616b4042815b0f6e04bc1198289070a056c3db80d901ba522c8859357091e1254145428992ee04e409980c32916442c23b848f05122a6a164c4bf0ec10aae397945a84670db41c283b302b61edc1198977014a036406e82a981d603c4145ca7f05131654397811b07ee48f2119c7eb0766056c6b4928b25860ee444d8889070a1edca45869f045e0d941428d6125864aac66c42218df2569a097c7eb12b6165404292c32b7e0db41db87b7065a0ee444e8161025e0a2464e92c30772227c40f889d022a385c11082330aaa29d479d834301de03c473187351f7a053c2b942898b2a1edc4bb8c9d0443047c96183b9113a227c421815b022a546c11981530a5614ec1438083198e12fc1f5902d08d504be96183b9113a04bc6708a0b194904be097812919b105866738a0b195904be96183b9113622244df4127a7024aac086828508810216adf89571a8a165409782210756056c1db8085070a0a4c4e0915b0d4a25c4403408586da56fc4ab8d45025e08840708e0b09b6049c1e08c9d022a22744428085067a0e4c96082a8824f03840e88da32a821dd4057c22d216d021664e80e11c16358408a889d04660a24145834310921a1c2aa925902c202bc0598551113641b46b6946f05921af435c8b97010a0aac093869289b735846b48de71ad908861d5815b0b5a08841c2829322b60f664cf85952b4e379439686c709b508861e080e112ee04dc09880c3023e1fac7058595113e210c1108ca51aea546c4cf88bb097e25ca110c0e112ee04dc09880c3023e1fac2ca899f12e612fc0c7951b1939063e2998220825f56fc4ab8d450b2a04bc1d5815b06da0edc3db8c4f071e510444e8879031e0e1414989c10d161cbc403831b2869063e0978c9d189e0e3c1b68e170aa22402097d5bf0b5a255c6a2836d031e26341e083850f6e16b40ad8e5f26ae029409d81311346522c34f805312c2498c32383ab27f61cbc09b80c3023e086c149889d113e21e44218441021a04bc2778153151e0f64a7e8d30814b4d5c2ca8977014a03ac078869f09550f6644f8843113a21e43db85ad02b60e1472f935704360a4c3f583ab023e04dc09880c329161cbc4d1869f12c211040299263021a04bc27793fb0c8e05540a98a8f29fa088629a8d38831f063c1c78c4e831f0f6464e87eb0772227444f8843110a226c43e82d9022a25ec11980ad015e02cc1a1818f0512358408a82212a36054c29585330a6a020c69c8265897e44ec1f58a8f08ea13240ba4221823e049c4bb880f1032032c4358c4f230a088413286bf1ad21bf49879218810b510444f8843113a221443c8115046625ec0a98967051202bc05980850d271a4c4694a0b822a0a1c11949d59926333c08a95d3050e27524b8c31b12e127be0cd8ac293d70a1450949d5846622724e0d5e3100d26fe6b08cd91ad2427464e499f8b5a1a7c352896109b60b6c3e58f34931b24545524973895212ac1fb8477005125c6391829304b23ada38ecceb0fba309a335c66b0d3e1a946e785f50e3a2a8a335c5952b4e488c6f2872d0d8e19aa156c10d21a108e63958a5684672214424816502c20aa41568555046e08cc11c460b93460ec42ca87b71e5e09fc13e835906be075406b8175099a182c52484fb0fc625d22d0c5a11ac1258634f86a50581256e6a2895794862fda4a2caed1f422c0249ad3dd02a9246e8f3831492031f746b6435186a223b61ac88e3852e2422466c3932a75230e3e59432816b0db41c987b502da227492c85a306da161c1c9816d2b9e0d5470d889b016a03f4838800502e1127e1c38225049a429c1d887b9272e06c451b86c70d8a29642b3849e9183036c0144897875a545a440c3ad222648ec80d87e8909708941d88387002603ac06f8d89214e38fc4fd8a2305b6077ca4d482d8362216ca1d46dd8cae1b72415d3fb0d3a19ba3e2d3fb0d3a19b20c6c18d031e223a3c3c6c10f0d1ec618c82ce806f1b0401b4787926e21fc49a888b13191e0e2c584f68ee754345c5476b86f6380a3a3c1a7212e39248a989708e87435c13e474185821fa2380c29305a91b7636f848321410ade15b949c8d3b0e1c35386150fa919962c38e1a8c1f40fc82984351d25172e1998fa1066116de84b80f3258d154e3e5924b1445143611283a914891346ac48795223d1326239864108d512de00680e68937090c4b844859ca20d647ca43d5823e280a180c30114750cd62e58686813f024400e87eb066a1b741ab80910f7e0dac150809f07a90f862a9908087ab04a429885991d82237447088e911122324421881f104a4184680873b068a4e0428695590a160ba40ab811300be07d4300842b0992022c388890b10590cd636e8357066a027c242435787aa) (q (ReplayFast.packedGroup 6 0x50204dcad713de2c02042c00f096d009e04a808f0051004e04280130d56522c01383cf010a004c0138387018a1aac85387ef29e61b3c64e8221010a0e1c0138013018a1aac85387ef29e61b3c3fc95ed21461384935804f140e13c427586b5097e03dc8618d990ad614840369022804f021400986ab070e44b4403808500261aaca458027030a16b41d980850026220c11490a3018a1aac3f5824f02ea4fec19994b11f823e4c25f8e08804f02141c38013018a428c35581850fd6093c3118883044e08a41d980c7004e026c196832b05822a4204dc08500261aac06385ad0766220c11490a302ea4fec11387eb070e0314853809b01e203dc4bb8217065609aa04dc0850026220c1ac86ab21463e4c26e83eb09ce05f47df806d831e22ec6ba40278d6a281c0788976802702141c387b7002608d40ad806d044a009c07083af14b64af473d8279272e03040c3864903a601ec51189d3056e157cad3406d846a05fc0368085002608d404d85c70e461fac2c981db0316098c0f387ab09ee133c122825f04ca0794940807b02f355740bc8ef5029e392a132cf011f5605340a88f3727d63972122cb7d174e09145ce41e78e461ddc15087bf2842079c142828304be45cc5ce4263997a33ac670836d0b3e1c720f3cfc71f4a175486a81e7263a190c0f2928100f6241c7dd86291f923f047318f3b2292141c21583388317026c3f5810d031630cc624866518c5062e04282350026026c2e387eb03b604340c587eb1a12418444d889d20da212413193472065098e12d8d5884bf0a0c0e18c3318ae09161b688cc83b716ac3ab418b997a333c3328cea82fb056c401817d044e064a0bec10b147a05f204dc0130e5e01b40ed8331100e08d42d6932b010a09ac7d2859310563f0470484170026522c131829714460a540c582a10f7e3f1c12281af04920ad475a8a3d1e0a180401a8ee50136018c12f86b704c238dc931864b1f75097e1988fc52356043c7e488150dd22434388424580da08d440381db04d60cc47d285ad2656021400983870f6e28bc167937b1472219c9c287cf030e02b441580dd095a3b945be8b671722097c39f41db810a0e1c0098807046a262c3db86e5244101b60428013070e1edc0d3806d0e460c9c7ed937b2b4a219c0ed406d810a004c11a826502b60e1c403932b04d616b4a45806d048a4af41d585b680db522c39785930b5a069c1c3909706b20b5408d8119147a275c03689dd01f24fec3e2845b08c6154a1d5d3fb144509960ad83ab0aae201a11ac013010a0e1c3db8185046a089401183a319d908d6042818507d2004c28687f90fde0994720823484cb2bb45a88b4d0aaa2c4211ac23504ca318c1e783b8846b309c6738ceb16ea1b0411a45558aaa2b0a286c3230a1a0a540ed450d864617920edd48b0e5e28ac7988187052e023451181db25d50fa604280130526061418b83a104c70e1c3978dc32915004e131817f0ff2098c00983e918e632b458090c50fde32c21f4c3e90026098c2f683a3010a08946b6850d050e18446aa8b4d0b0e538ca5d461192d22cf2286cccf1622161ca7f94ba8027098c2f683a3010a089412b83870f6e004c42580df0da214344fd81b303be18444a293e71961184604282630bda212c1d182250026037c3688803050a0e1c28681870496066434389fb0366077c9f3861116651a1e6ac86118b0e5442305ca090d6917b6131817f193a351459e83e90b0e17b41f48d6c8bdb1a1c423906d29e64c5a2b9c00d02390fa63f782639a1215cc2f687eb07d2182c1318c931962161c8308e1b1136043483682232969098e04285730bda1fac1f4860b044a061401380e1075e09e40e0826312da04a46b0460ba9d6182a2f6c5ed100d182e6398a69199d17b62b983e90bda32742b983b1010a08940c280e112ee09e408f81c112d917b60428225070e31cc667858714d20cf4990951102b6038452d81990ab6424c12543e9810a0fa400940a98af63c5c05445739a1235142b98c1b0b0e548a2b9cc9d071e29a22aac7872605136e532913888830e149dc441181b64cf21f0c0cf019a234a1ecc0c312e508ce08a823302a90ee65d38d8319d6195c9da4345927e3b821a1c3170526560433791d70c7e257215dc4cb0ce10a0e6318ceb03862e9a093c12714121cbca4589a30686498c15d8331037643ac9bd828285770e14397948b13460d0c07082ba86871c54acd82da857719ac4bb838524c609f4481860a824f16b41c287b7244208b41ec4085824e05fc042428b8a86132c20842898a9a2a3a0a9c19b0cae054a119c33507c220fa0a9cfc125123dd2093cbf7167a02143fc8153024e08cc6b44265a7a2216449c90c52632317a119d0c519b104be89c88910c2221543bd812e8443045478d4161862e0a4c1c0872f29164554a488715020251ac460827c82a702140a9812707420a4c18b83d310f20e043db83770e5e522c34580572869049e0938d6c82a702140938153193a35b4991838102c2165497e83cf2bf22e5a0b0d3230702164c97e83cf299a211cafc8eeb1721054e04281271ada0f3c36794ef1f8904be4428a66810b02146844127810a1fbc68440d98cc2014a042cbf706da255c1db95bf02b6021406c8d450b2a049c1c2812f0b562934403412f99b235844668d6c824f53aca20889d0466) (ReplayFast.packedGroup 6 0x17fa285c59d0b0216e446f837d141a16042ce95e90b722ea484688de85e317fc46f41c98012024462885b115d20bc43ff835712de167429c872f03920e84149831722aa04342c185b911ba237c94688492b522ed20e4c59d0a72160caf485b9039226cc61588df06ee0e7c424816502ce08fc9b1810f02260012178cae90a720df43f7850d0b020bc4af488df0a16308c18b8a0c8a170bc446f85390b0257a41be850b0aa70a4c294c3171bed14363f78c5287b70ddc1ed450b9852151c5d444e190ca3f72048d1b500130244004817f185d09a61498317088107265da8bb10d1e2ea20b9c5eb296d00260bf8009012231ea09dc1c904d102962568e9d2ad100760b9892524c5002600e8091013e05fc2d88009014a25bc40440a58012027c0bf85b10fd60e2c052813a86d714ac2988537151e33d209dc17f0e52143465c8d0d1a0e2de409485311d82423c470810d1086476c0ab808919e502961c5826b06d5002604f817f0b5a0ecc0ad85b109c20024149813b2aaa263424583850e5e522c4d18e5f12c21a7c02980a524c608bc324811f0a16003c88988e10632210c0dd8934891705fc404400989c2027c0bf85ad07661ee40ad85b10b2220241c280090a16237444488c92aaa32e46858d070b32122a285cec11a0d13860bf87eb09c234346838581053e237c83a88d717a91386286809e898f03dca4244b7835a55c2247c993237a02b450c448b872a1cec09492ab0a160a14263936a86d7069c19387eb042607cc5ad871883d715dca154137a0ea21241bd8993281e1f1c056810d0d1636fa00ec091003a160c04f836b073a04dc3fc86c112764b6425c853119e6363468341378b6205fc40340ff873a2b7c5fc401d803a02441b5848b02fe166c3948d0d026e341c09680ff197207ac5ea41378b22160c33d8d8d11be04dc67940ff8a6203fa245c09106d6160c0bf839d15be342a1b5c17f1a1d0b5e5fd85371b2a2f8207fc39d0f6a08741bb85831b724b64ad7881d11ba237c47486c30e8a1a6c447884924b21cf407f81648123024460b809106d6024416b836d0b060e3c247848b1935123e04882d706da0e3c6fa84b90afa374c64243d187ee0fd41e843bd815a2a3a16bc09106d6024416b83bd0fd6327a1dec091077a328488888a3118a3b0464d43bd85ae16b43dc809102b6132c8858475193e1d4c514854307571b34323851e85af024489b8ca283f3237c09bc5370b710246048813703f2027a06ec0dd292d07e60fc85392b3a0ef20fcc1f90a5200263dc85ab02b60024a45848f221507e62098c54826f027c04884e103f231442d687290756269c6cb87550636225c1f381370c92220406186cd05ae1a142aa832a87571fac15683bd11d220941d543bd9b723132156c553097e14c42ac41f998a20edc2d88729055a0ef429581f911be2124832810d11de20121dec729055a07ac18d829302b612dc3db83852916268c477834d24420b3c34f92e504b248dc43b87ae855b0ef4832810d23b60ab40fc8ec10ab314dc61e45538a5614c429b8c5b128e30f2290cf330232042490244e1812213842868c5089c313845168c5089c30db4ae584e1226207e2270c3bd20ca04341419477187d0ef6424889d0757418461142adab9642aa0fccddd18a902460fc809080130e142d683b30f72056c397948b1346442c156945b00121a7c23b811b156617d41d541f9813e14a44b781f90a520db41c785210ab216645fa83bd043a15f444d889d111e522c086887913d507e629481f909c10ab62ca82ac8a530edc2d88777101114862c187ac89c300741b68583071e104c6fa9141077a166444e884920ca04342709477097234ba270c4e10b36359a270c38f0b064502048c4e1013e02443f5836d0a420e3c1df88a3118a3b046b14521812207e62d687b902b616541c781f8855b1cbca4584cb12ea43420fcc72f2916132c2be8975055902460488529076e16c44048521071603142a9850d071e44442be8dc91142228c08686f910e6231476091db172a335c10f8d27038602240fc4553864e1d1a290c0c50a1a0e3c2be810d0a4212fc2a694c28a5314a41db87488a5302441c785830a1a14a42a9859925c22fd22a9c583071e44cc29585530aaf12fc4a34555947a3b4a2a9c5310a6e581a294c38f0afa043439491db0a4314842cc8d648a430e3c1b683bf114623142c1913d1d8214dc69a450d82b61ee42d687531452442c6c685431be248a48f443e782623cca09dc3b31c163bcc53587670276295418c83e6801316b43dc815b221611dc23a84cb1bfa17d453c8df1135a046c00444e1896e13841db85b1100e29bc04f44e1a26e0e3c1db85b117fa420c2be88a3021a23144038ec10446359a25bc3b70b6220121f4c2271da50ee639484cf02321e7490243ab9536064c29484d314790ce62a6897e85ab14dc2988d411b1a35fa15bc58125c22ef2141c729289d09966c68d2c84c7363460f425fa7364a32122c94b04f508ee11d939502cd08861f58221227508d61c888be844311d42549471151d07de345939c83eb12a488b83f50f0107c60f88e5b1f4607d47b9418f83ce063a0f9d2630f1e20220f8c1f103e607dc73041f19f6e07c474c41e783ce384430741e7885a10e421d8e8483b73a4c93384271d11063eab08e90831701441fc417d80fa)))) (q (q (ReplayFast.packedGroup 6 0x27fc4a98b8c834b0fac25f846882ab16c40bf880501ab002c0ff832706360a84048868702fe03843948777075e05a40ad82570f7e1edc1c2948b0fd6268c34f87ab0cf61e4c3d4821d11da23642a9956f06ca0094029956b03c204341b580d5010203dc0478155034a12e41dc85311d71069625c8d2682ab0ca41dc81550a5a3f920aacb7b174214dc0d240d5823e4fac9bc8155094612743d083b911e207c42ea8907106e03521dcc611170d055607c84b102a90dae2cd884c82ab05542c185ba82ab237c470884910860554832836a83ff0a84048800b0d0e05fc0708729075e16c42db855b07ce19844bb83c5251616bc2d687b9075e1ca407085b70d0e16440ad866500520ee426781190a420d2ca8a91db09f61c9c24b81ff01f11996140935b096e0b6c3f094d08b5f0a84048945306964dec2d795930aaa0b44a198e2b27d601ec0869569127a27fc5ed81651092237c2dc85bb0a5612c42b1941c8cc3156c0bf880487cf038414983e728e6171e2e380288ab70ebc39480e10b6e056c3db838529161fac4d1867b11da156c1b2822b005202349ad866121e516de2c883f7023606d42db866509f6133448446878a8603fc09c467b852a0ee2332c3f702365134a4341ff875e09e46d1897703fe244c169466183aa198410b464b884a412a311d3a91a6918465b8812d171d15862b088988bdb252c9ac45db81e637e209cc0e1075e508c09c81331536171e06181288357024c0d545af86b20d2c2d745b786b20d2ca4845afab024dca093c605041a049a2adc1bb11864dec4714555a896154c1ac94908aa71c4ca254529845a09fa286c35924dd142e1ac84b7129511061bb858302c90f5e331866900a5087686b821d04f90f46a4881b513bd0eae16d84cd07550f161ac82930ab50ef61ac829705b609ea1d5c4e50dee0b6a185c3590bb509a61e79569039e1d2c715846c801705fc00542658996056c2c8867108ea0f4211fc54128ee03fc08c8028843b09e485990b10c8e252a0ebc0e1075e056c1128383094a031495e8e7a832308941c188288017002c3a44127a6f609e2005c09f0b62201c00583850542024407083af12ee0644093401d80fa0072005c2a1012216c4005866b100d04a61158ed281ff132ca44409181fe07240eb80910012072407f8129043a1fcc14987f9064a14c41be8583053e142c6fb88de843b024400481c901fe04a43fc8325043a08bc2c0829f11be41d4298837d1c3e38a45068adc845f2c4c0968b56843b1fcc094c12903af160c2894129813e16c410e812912de1ffa094c129043a027c27f85b10ffe0c5c149859106fa1edca45872f13465254345869f22aa524416781191196075c7ee917d002e08bc02b89f483af075c0ec80290fa611dc2d783c48253087427f81430a6215540948b14843b08742c0829f047e0a4c1be852911bd08fe27f814302522c3210ec7ef168104a609490f0827b08fc08f8d7f2bd2369c1eb8ce281ff0724004809101fe04f410e8b3b06fa027c1348dbb064a359c4ac8265126509a63f982691aca29cc0304265941a359210ec96f013d04f600481c9012203fc59d809f027a2fd41be826504d20c942c18d6506ee08741cd87b311ae2484494892b111e21ec1e1828512c64fdc0b242698a5634cc25f8947146509962c1859d0b72237c83a8e291ac904f65fa87f90b061fbc09e831704ca256470f89330a5634cc424872f077a571a132cd7d2b16339209ec377043a0e6c2ce813d12b20f74499828510f21104a45413d8b0616746be85390b7208fcaf488df023e339442483a105260c2c4ce81650c9a47ec3fa40ff812214340e4813d01fe0994005839b0b3a14dc13485ed02de44e46c6811f13f2330a16bc76f02c909a642a852b0b02132c2c8876a84cb16042ce85b911be16dc1be855281ff002c07f826912de099216ac53905aa361a134c0ff075625bc00540ff801609a407f82658a7214dc1328d6e81ff14ac00587f905ae458449984cb0e5e160c4249205021a05941bb80fe84d309a41d5c5551ae509a62c1948b2bd216742dc88df10f2387c5fe8cdf043a0ddc13442d780161fe415593192b6504f600585a9027a0314ae883ab05ae16041cd823f023e14bc2dbd5e913fa018216bc52b0996164452e82d68757002c2d487ef0736132c2c88a5d05ae14ac2c185b685af132c2d48dfd0bea0eac4c8413d80161fbc2e3813d13320b5c030413d8b8e002c3f9813d0bdb14e42f2c5371b2a34aa09ec5810b3a04f42dc45c78b061fbc3f9839b1ade14e42dbc23f2bd2047c2978cdc8ab31b045a1450d81220724004850d0fe6002c3fc85590b06161449d8d8d04c5161600585851b1a452a2c2c5910cf62ad48a645598b06002c28585371b1a2caa286c09103920024286855900162d046ca907904c616f446f837d1da22b4a2acc50d00162d0459f8e291b2a14e449582632ab515562c18e1e8a1b1fbc0058ab50556522c131868b11fe2d0a285ce1f16ad0ab686a81ec819b087498240378d2e0de401b40618b060e6c2ce823f26c616e403080cd11be41d446b858484c712e459141c9982e00240e4809106ae1fe43f98ae90a160ab429b83570ff2314c2aa853706ae0c941be850d04c60a4c6fb83d28aab3654621450d82b221542c8867a8a170c9462985810b3a16e428588df06fa) (ReplayFast.packedGroup 6 0x3f4002d0710f6a0e7c0c6800483f343ec67d4165a65e05920f5c38d18dd07862cc8d06836b24fc8d141aba19644842374163858248ea0b0c57903d504f6345805712e904de1c68b12825b197c3d74005a91a00148e940818b3a2ad2011c7b907624e5c1c180c5004657443e640238706089406280db0322094471f81370051002e2d882a10122002c040809f030a0e0c11283a300460314ae88f14824f18c483a907d0dd241d43d9837b237a41f492c888f0c0e19e41484081813e002c2d8818501021fcc1be8127010204b40b0813d02c6301460885311d821604af488df0bfe2f420b1c729073e058c2c089cb03ae04346c591db1796375c5f141639806160cade413d82c204b40938081027a058c2c08e291256231414f8d6682c735fc16a8583053e57a446f816319e104f60b0812d0102049c09e83d302c7362c4248162827b0e7c2ce82a101220e8c09e85811c52376c1bc86972b7a248440e82df0a56155c662413d8b061ca41cf82a101220e8cade813d19c614dc1bb82df1a6a211c8ed8163821a11020b0c12d0b3a049c04081ab02c230442c087290b22516c26585430ed656d48a6416185420244040832506fa06d414981612646058a0dac081024e1ca4a2d8283021a06d40ebc58106f60b5a0dacbcf17ca160c6eb41ab8102503409682a1012206ac0da859d0e52516c141810d0b061104423884920e2237c22741ab810250341508091035606d62da875b02c2014c3de8384835702040938283021a06ac2c0837905ad06ae2c181ab108e56a20d5d07102b23372096c37d024e02040058583025a06d40d58ad515b60bc414f41abab82160c0d58b49053e237c6c5884907b506d6096829301020c941be82a101221d6c427816102c71ca49b941618eb60a4c192837d2b02150c88a412d8016049c2c181612b82058c0d58ad5159a04b456e41ab9c5258446ed892b0962231414f85b90b822c920b1c22f1691058600581270b0602040b0859b02c62b6c394859128b6132c2a1876b03f22b3a0b1c59b0102002c394945b0506043413185830b76237c42495a882c3002c0938583010216145ab412781021fe400591b48103020404f4119899e37fa07fc4bf14e102062d8886d00160a840488185010203fc08c8293079e0e8c1be812703a2213c0a289e5096e0c0406fc0df1b11049e14983a306fa036cac984970fc21d7c3b2946b0186000c01481b501ad04662d882a10122002c0c2808105260f3c1d187ff069a07444278161028903fe14983cf07460df406d82a91de614bc1dc86c507a22a5a040c5b1001606141e782a101220e8c1be80db024e14ac07f8d33028602041f584bf1e661fbc013822108d611cc07590d704f209f41ac9581075503fe1e783a306fa21b426582a91bfa078407f811881b708ac06d8477017a02aa09bc0df11d9049e00582a1012216c40c2837d07460f3c09b81431e6602040b181ab075606d409381d304ee171a0d5c4111782030c01483f70236024cabc41638b62002c0c283cf026e06b40d587310bc2177c2f1800b026e0a8404885b1030a0df41d183cf0286020411687ef1e6612fc10e81d70c2651f40fa810d015a160c2dc88df1092058a116c599141d0876077808f0aa9075e25f85b1001606141e782a101220e8c1be83cb04d2435c90783c501f209e4086850c835716c40058185054202441be83a3079e04dc0a180810fde3ccc1d581ab035b153c7df41ab88220fac25f8027035a11b40d590d7077a4dca0d6c66f27fa17a43578f06835711cc23684eb21ae0ef413d82cd24de08b4a2f84a881033ccc43687ff29161cbc0d6868b069a524416882cf00ae0b14115802901be087404041378b62002c0c283cf054202441d1837d0b2221b426582a9077204dc08c80ff0bc606d425b81270a160d6c0e98a7f08ee19c207fc3b901fe19b208cc3b907460df40d5829701de02340798077025229fc01489550a1503fe1dc866b074612fca2d854128ee1c7c11080ff02320b6c4a58a36826f0a8404885b1001606141be83a3079e0aa41dc866b0b22078439883f528b6434433a810d078a075c9f081cf056a04dc24e859d1b69127613185bc826f002c46f81370b062124ad48df72bd22f3a09bc8490b0604dc0b2837715b5075e0eb80f32ad10f1649e83c511be16e42ce8abe878b212409b95ea83c30ee41e2956f03c10aa643687ff29161cbc345869f00ae06b41a6949105a20d9408c822b0052037c04681d3283506b6a45868b00ae268c1ac88ed01b6037c1544127835a084c108861501de049a24bc29306fa236a1f3c6d528c10a5e1be83b1035647bc10b81d300ee0f9c14b8a8b05b610421f3c3b90762035c1b2875d04e226421e2c3b10fc21d742f643b98d8e1d8c4c8438585260e8c1be895d133a077c0ee813501ae030c001431b8b7e1b220ffd45b058651da0f0c2db1321075eab484ad01ee37e20aac2931f420d8c167400b813e0a8404881d7001503562a69458810302340e980808017002c04f401da966237a005c00b03fe1ea400581ff0f260a8404880e102aa25dc0058687003a07fc3d581a5075e0c6c19387290a424faca29817f0b620354a0582712ade0b6c1fa84f9057e189c34581f103c203e40568623070a14c472c4385a7522e320f0c4b103c107c6ac484d10f2a172445841e19f5a)) (q (ReplayFast.packedGroup 6 0x31c00e85830a6214e426a884911be03742cd85bb05021354424889d01ba53ec423809f001212fc1f58d6528b634341d1817f1ade034c3928717129653fc5a040dd80c235ca069c4072bad031e06387f9018e027c00483810746007429581fb0a7214dc6b18d2b01ba165425f83eb28b6025c76580d31e5d03764d180db0f6e51dca2d82910e36009c0ae81010206035c78684070349031e06e80c70012027c1ad812b01ba166c00e858306e604b429887210262088ca2d810d043a0592098c583013e32ec29b8cf517ae550c25f856f16f504b60308784825703742c18d930012027c1ad858301ba166c00e852b139a1c840fd84d50a6e212446f85bb096204aca2d821c82570dcc67a8bd706420a248fc8b7b015a1a2c11d40dd803a027c2c185310a6e548c0308d1b19f22a1c68b401d81ba0074030858309aa212444e88df0b72337cb0d812b02fe0202095c0610255007600e80dd8b360372093c0c5218100761b985830012018426a81151092007446f85b9024e206c5a1412780c20daa06ec5831695034e33e85be812315340964009824e024400480dd01a6031e06394fa81a7034c61740dd81ba034e069809100120e7426a88470d82384a093c17f0121034e048817f012200240698341018f2e1444e409180c2027c063809103922bcc2cd858309aa381c4248aef113a237c1f985b915c614ac8a787f90aae2bc2048c0c701222bf4093839d018e01841348dd5154d049e06380611685031e04f80c70392049c1cf81310b020dd4ade8115003a313429b8d95187504c606381c90b3a17147038c2f18a21fe46294127818e03760308c54818f1674048809f073603742c0813106f6272c0638c9b1b2a321429b801d25b216e4af495af26c6043c46e88df04ba049a063c13101ba16742c089cb0b8a0dec3d9839b013e135408a8e07108e21248e3801d20e241b446f81230a5614dc8e993170796155c661825d018e33ca098c0dd0b021674048809f00c20dec289813109aa0454703884910a2007446f892d0a6e16ec1e583391a5d04c60308ca281bb03742ce8091026240cc6ea8ca0826317142c1839b026231ec3fc86c121ba327a098c4d5108e41b498c40dd80c235cc2ce809100c2171468787f900c2328c7038d7081a7018468740c7863e0e8412f40b7952e148a030c00b016e01840ac80c701a607ac13240d38472018405b81590b06027c10f81e101c225dc06d80dd1c1604c419583d901860a7c46f884920ea15fc069868b0df24194086833a843f056465040c7813e08e406d8159016e160c03083b1018a089414580e112ee328406384b1097203e464282c9004e04c4a2940c782b20ec404f80e112ee089413c807b043e512c063859918de326c09c81a90e11031e0708977044a0ec413c807b013e0dbc10f944b094a16c42dd90d911be1a2c83a80c701a604e437c8246843f129435b80e1013e382c0e882f7078222844518fbd1042231425f86e31b56087a145c15900c207862e28afc816f027c3f5806102b217141458afd0972327c6428583016e166464d854103c10a2e3f58159135e327a030c06102b231ea11cc1590122002411c8afc84cb0adc65042398b8a0564030809118f5056626a8849113a0f0404f80610542135411c81590fd634342c88851125a46f43459223022a039437c81fb06ae341c145874e847307ec04f815900c2099411c8d0684cb09941abc4d51092237c0fd8583013e018448f8d070b76365410e426582b201843f58d0c847316b40ad87b90ea628a4885854308ea112c8f4415987d20f141f4815883c316b40ad87b90996442c11c847508ee17d4132926323d2158c323817482b3027c0ac83570b5a056c03087b90a72253410e85831c0e0cd40f0811f2216516c53a847515610fa62c19522826f0e4409b422d872208b21e2c0611a150d5e2d88061101105668da806180c2027c0bf835706fe031401187ef07b61fcc1e2858307d242b442a8afd02b231ba1f4ccb318ea562c58243c586ae018404f80c5044a0dfc128868b0fde160c1b984d521c20f121edc3a707a21b1c3eb43578fde0d5a1ecc00b19350d5e3f9800b06ae05fc57e8bbd1942151c0058c9e87a308941bf90c12ba238b2030c7ef01220f4400481c90fe6328464f853915fa276403043d18fe60d5e1e281fb06ae05fc26a884911be53041e5c5811046358c2f285b8878b1fcc0bf8b410b3a381c6b74221897e08821dec643062105060378140800f03bc00343ab869257121cac6ab1f25091e424940f021a42b41a49223018a091ca4383f507d6135c4e895050a9d0e1637c848f09f50d6e06286ab070e429a1a8c5ad112e2022140c4b91a59091e2c880db018a212483a90ad220a1dac12384cf091e25ac140910c869b1f84291433989620ce21a1c7b9076206449cb849f1c021a2c353835100ae4222180c3b1077902960f780a485e316441ec42df86fa0d0a020c041098d03361ca80cc83cf14ac0f341918182064216bc59d0b410b560e48c1a81230a8404840bf817e0fa215ac7b71e2d068e0f78f02807700ec0d142a992923dea14bc70326010a464d183eb097e1324337847284d31564574422f9d763fca00ec59d003a16e2116c38f15e103f62ce85830b72387c07e421d897233ca07ec8dd20e2523446f88490b060ddc22095c70166) (q (ReplayFast.packedGroup 6 0x91e70b827e819f03841958385019e0c2c09540cf8c4e16241c2832b0d36033c2078543022a385c8b3833d0d161a54a888539033257b2067c6270b120e14195869b06de03844bb83af00260e34257849d279e129411285dd10be22746e294530d161a5437c80cf092e06a406d8193048d0e1634d89430c4d0cae0bf86270d361624380832b140a1274a60861107b10cae07089770c4e1a6c380870901b60cac1e0889d109241d42c883f702360e1483e470980261664383d56323791c0631385890d361ee40ad908b2a4609fa37fd523092d1a6e0bf806082e30dec34d8170816b196c05a45b38d824c649d992b90b6624ca0b8c5a30f6a05c237ec4cb2ad91bde33784c90ce91b967aa86d71ead1b8e7a78e77029e405a362cb650d822e6a354c6a90d8912ae34184aa8d8f1b0c2118e948d8b0fb48c546c383b6192c21c84211d19192e21e843b0c951af6160830c83b7076c933843f0852411a069c4c101a51ae62298f8e8d630e0c380469f904e4052338c3ad0e8118363388a5f0c1a26f234dc5a32a991a667b38f6308323d7a349d4090fd11a3e8f592268d0f188446a467b9a961b04622467194be19c421884191d1919c6742842520710d7e1af8a928cd7089c05d80ab08f23b22332c10d22cd19861b6938c8c731cdc1c99600846708cc2a88334890f1ee44c5956b090d18c639490768c23189c307861104fe54e4030461187161842313c01306410c2e4bb83b30f72056c112908928a6425c849830a8c1f05fc30746238d2e459a308c58900c22814095460f80262012303c6072bfa39aa303c981086a10a47e545ff830207ea2f6c1af1ca105c634a81708bcb0f640cd844a8bab186c16740b387021a6434b833b14920d32002c8d72752459c49080b3021e00122e4c5df2821171e7aa8f19029639f22e2ce531ea2054477b431ba1e60c6a1aec35d06c60b321edd29f0f810a5e009812704c61a2c2c482970bb2276c2684297844a0dfc062824b0332004c131837b024e1a2c26391bd124e221c3ff802307b6134414b84d48917134413194c1098d03663d78f350cce036219cc013091507c60f882172ad20ce22e0c013101116f61c1836514fe28fc060806c8b771a548b3417186f648248b393a9124200d4838818d02de2eac0b845b984c6482426b429f8d2a0a7a2dbc797239d01b61a493f88013002403645b5801253ca009c009002516c60048e088b5f00246db45a180124dda2cec0092a51166e0048bec8b330024a924595801253aa2c2c0092831160e00492c28b030024670457f801226822bec009175d15e60048aec8adf002463044bb801212ea2adc0091b0115660048d568aab00246a245538012355229ec0090a79151e0048c268a87002463945398012333a29bc009198d14c60048cbc8a5f0024673452d801233a2295c00919d514860048bfe8a2700245a2450d80123442285c0091aed13ee0048d7889d7002459344d780122cca26ac009162113460048b00898f00245a644b9801233fa25bc00919ed127e00489e0893b00245df44978012324a247c0091949113e0048c7c889700246564441801232ba209c0091961103e0048bcc87e7002460443e980122b5a1ecc009180d0f56004897c879700245ce43c580122db21cec00916cd0e060048b5c86eb0024561436b80122dd21abc00916f90d360048ba4868300245d3433b80122e4219cc00917110cde0048ba2864300246b542b780123362152c009172d0a7e0048c488523002462b428b8012313a144c00918650a060048c5e84ff002464e4265801235a2131c009169d097e0048b5084bb00246ac423b8012361211cc0091b05088e0048c62843f0024605421d801234f20fdc0091a5107ae0048d3883cf002464441e1873e168c3c6893310aa37ec0b7873507a9075e2d183910246520489c833725b9072678f8f29083a3c8a0e3c2252a3a429a05bc767016d063e3b1936c82fb19fc1eb416589ea11ac267817c82b3252c13f413b8c26489a09cc7bb0f7a014a098c1c31f5d045e30c89948223373433a40cf8012441465740b9868e3aaa04ec58906de1ecc48b95cf0c72177444d889d0dfe1c1c346869510fa0634424940f0222045c152888f013a02e4419880b101a23ac06786bf027504b60048b4516a24f6c576412b80122fda07ec009167903769fa948c81a7163455040c7818e38c481440c78df2239c718902a813f063c0f3809f0c1e10c4820409f887a564204dc009013502062d4834c80c30024684401d8d6e502a005cd6d0013002c040817f00c20024207801d18f50026040817f003a3284030801d001231ec1c98413193e2abc2be4009803a00242988c9a801301842cd8009013e0d6c0638583003a16e44748825038e31ea063c01d17790206040801d15f9020603080810012031c19f859b06f6160c04f801d0012095c0eb876f021a044c0878993000a02b446e89210b7216ec714852b0a6e12c4a618bb8818f00746508081003a031c29c87f9193d031e03080c7003a03f45de40c7813e0074004835b19410186030801d1945020600e8afd003a171463d401d818e160c04f801d0a56002403085310a6e135408a884901ca237c37c85910aae034c26584f709e6014409c80810b76098c0eb80611a5d034e26a83730b06018469b8e0d0ede33d40bf8b24818f) (ReplayFast.packedGroup 6 0x2940ee8791079a15740e780f301ee000c7de8ded1f820bfc36c827129e10556008811b02aa09fa06fc0410fc61f843b387550f7206dc008811b07460f341e781df03e2089485a92f501be0bfa0f8c3cf002607c49838fc32a6616620f8c01303e20f3c0e780f7000e4b442f241df80261e2c9fe861329ae3f0c0dc81df00ab015424e41df8e063f1a0dcc69707b106de18e81b7063a07440098041023605fc17581b906b237cc3ff875b0f121e3c3c886d504261ad4a7341b983a2004c6d180ef042e1e3c3ff41b783a201041d18fb50eca27943f080ef04f6085c1088619129500460098011069a046c22080410e6a05fc131932304761fcc3b3855b0a1614d409282328023004c08d8441008207bc08a81df05360bac1f992a1260e4a3c0dc81b7002200342f394170ab10bae02083a306fe089433990b501d619148608e3f07a2489a14dc36303ba0be43e9829b07e60dfc11282fe853707bc11894aa83bf046c0098441022a07bc020829b05f2077c02082f903ba0dfc11286d11bda0bfa14dc01305360fcc1bf82cd844a1e9214dc11b0026110408a81ef04620f3c0ef42899ff21b5c7fd42778b1e004a13ad4c104fd01061e7804082ab0454a60862307b1010608d818304fe060c009817f0082046c0aa8115105e077ca5f884710a224b484f88d707d20f64a6687f3043d077e1a683f3295657e20aac183002645dc1bf80eb214e1a2c08a91670641015634b84408083015403b83cd008101de1d492d68083060c009805500ee00440ef80410d66055202ac271246d010603b80110186000c0ef811b00aa368ca998da3075209e44fd811b04ea03dc0218041008e0bacb0c42758306004c07c84bf03e2073c33a87f31f1907c61a6838128f60f1202ac0770022030c0ef81830026046c07880ef04ee07c417882110d1655148bd80a500aa19941a641f1a31a06fc10b95450951077e0c1801302fe1adc1d4811b044a1b440c389fb214e092c71f8e7b0d16205c2b6922701960a5c95c830b047501de1d4811b00ee0d6414d8299023a00a470080db04f226d46d181df03e2061c41e41f18306004c0db827f0d6609d4079809903e202ac23c809084eb1acc2cc85c683e303cc0f8409187e6530404883d883e304544fb41dfa2ba0bac1268183002605562cc8fc280ef01dc0c1801302fe1adc1d4811b061a0c3c0e8827704e2047c35a836513f61ee41b189e703be197437c86d302aa03cc0e781150651077e26893b30825055637c82eb0c120fcca52849c82370ea4554837d05260c5c0c1801304ea04340f8895d109e077408d827102aa1be493592750652073c079800322b627ec39889d0823707c44ae81df023626720f8c1f106120b340f882750306004c18b837d15521f8413881550f121ffa0aac1d103ba0a4c16791bf02a907c613a8183002605fc18b829306fa0ea4a02810105121f84195883922fa3a6c93d82cf00fa09e434287ff0f221e3c12c862503e10cae3f080130eb61ffa144c293062e05fc13a811b0c8a1da4a35917c84eb05fc18b837d15520ea413a82890c8a193413e80ef0c7e0caa144c37d052609d418b82d10dda50ec1ae83a901ae252c14480df29b90cae14987690c9a501410b83e684eb0df418b916306ba25744ce81dd03be1f4c4fa827102370a4c18b946b06fa0ea413a8293062e51ac0bf83a9082245f408d8a96865303941a641f188de07c2166c293062e51ac1be83a908223f740ef82891e660f7a144c293075209d61ae916305a250ec3e9871f01ad099e1d4891a848f18d490e41979f7e065c782424386460b320f9d00f1e9a053c73a41eb83d6087439c853683871a5c4c387c682771a944794131826240148038439201104c60989017085e407a098c433085a4062067c69b003b189c4a1812b02fe004c00e8804806b0e0c12784850495007631385890262033c0f98583003a1a2c757401d8c4e033c01a8131027616240f98583003a02b42c4836f2b8500761c180cf03e609ac09885830c4e0dbc01a817f00264efc128821b25c60eec14f8695113614e419d887d26fe070c00e826683e704c401a862702fe004c195813b8b121c1c34a86fe826300d4067862702fe004c25c86950262091c09d8351244e186c8b3810d022a121c227413b8b5a0ecc009815b0a6209ac09d86f30486187c91392630d2607cc40487350ea614348de8921111209d40d78295212e28f41ab897727d655a213ac28904ea113a09dc26b0b5a0ecc009813b06521a4c0f982128653004c347413b84d614c425c828900260d5c0e18eb3069e489c09d861d1f5a3e9c07b848106510d3e2d683b30d2607cc256424782fe091a098c17f0262091e31380350972063634a90ec8263093c313817f006a12e434a80cf0512459c08a844f277e262c1ab853104d604c201ac69b019e189c01a818d02fe004c3088808831b16242c18246806b189c06780c50e0e1a2caf686910d1a16241b7847d04621ecc0bf801305420e0c9df8251043608a41a78583077e4b9cae7889b113a223c0c688490dc21baca078331006a1ddc387845d0c1e18a4536434f9316183a19ec31922850cae1c58808861727a420940cf870a04ac067869b075e189c0ad84a5044a42c48598dc5039a0d3c185908b0b120caca9184128657383413f430b8b1216542eb85951f2e))))) (q (q (q (ReplayFast.packedGroup 6 0x4cfc03f82ed03650bfe0c1801284830be408d821500fa09043e9880285f30e1c10583d70d424f2a00dc38700360bc63e5825085d73c9c77c814f1c9d006e00980f90302089411380e700f2046c3e5824f0416006a174c7f70025027e04f847301910b960928d4f1a2602d46be42c9819219d404f42bd896a0322122cfc1048a3ef214dd04120a610648254273912a29fa137c20d0ce909ae3e58996848b1b647e2423da26a1a1c1fc422d834e06bc33a919f03cd08762b884d31dc600a20fdc48d221507de067818483e7179419b41eb92d6093a044c0890191046e238811b019100ee374803a83cf11b430680c883af168c360931907ba24dc43f898883930f1c1e68364832751941f4415b83e61b8c21084251cf104de2c8858906f6212483a876b02ce46f42b881f6819304dc0648cf2826f060c0fd40e38996482a064c1fb026e1fb42ff80c902b6038cb0e892d104a44445c58ae481c7038c68f415b83f617fc59580c91882038c691822d06da08f42c3873f077e2f94056889b113a41c4424825b021a162c70b8daf191634d401a853f0df9038e1b681fb09821634071838f077e227442490751a5a16244c991bd015a1a2c2b085cf0ed5038e61d80c983f604dc0eb8169019208c43f680e2826f064c69740c98bfe064c1db80c917ce2cb411283910062056c6a0838706b634940e481e7191a1cfc05695d1212e2e3c33a81370b963f020f3c3910326056c6a0835b14d234920e4c7f703f5056e1c88193048a381464640c983f61fb4064889d0bfe245c59140c99a5a17fc06480230392056c1c8809c82b717fc064802303920db40fd878d02b5072642494bf15f103260648ace8327064c0e481d703ce02d45ef41e783ae0db40f394811985079e0f381d706da0e4c87b88a483cf0db40eb85a30fba072405a8c3883af17fc59141c983260db42ff8be11646168ca4087dd198630ec1ad90f7144234b20c9c5ff072607eca20889b20da064c69592d303922c8c69385a52a9107261c99441113641b40c98d2b25a607ec29f8d2683270e4c45f81fb0fee34b20add38d190d04ce092812316e504a60e481291e4a10647904129884604a206bc0d71ece3d7420e8f60825310bc78e40e39646032469640e18b3e18e2064c23517c1007615e9121003a11cc0f380c907e204e2064c2f722420af400e847102b60a6c28b851b08e601ec0f388af03fa43a407080e32332439c872813f003e060c094832d019203e4139826f129e29fa064c4a1019204cc8ee41298306007c0fe8327025203e425080c9026636c40f5858b18e104ce05184ed20ed04a63fb827301d609bc1b28389049e25d430e86ad0b1619fc63840e38302038617b9121057a0074238815b0536145c28d847300f6079c87480e107de12840eb81330326038c09441d785ee056c03d88af21d2439c0eb82c882b7056c8cc8e2e83d711ec341852881c3448415e801d08e2079c17b807b21d207ac07c80e100ea075e13781d683d7448415e801d08e2079c17b807b21d23dc406782f700f6439c09f801f019208940ebc185079255fc1b2401d857a4484178801c81bb58841fc401da35203740eb817f003a12da0ebc18101bb0bdc03d826b0536070408f81d70e6a07ac58480dd199107ae174888d1116216444f81eb291a34ba0f5c3cf20c22c5a0f3c2bd04d60a6c89082f700f60704a3f864f0c9a046c0eb85ab2469075e08f813f0212147c2cb85a509d6087429b859d2272215c44582e905c607ac14381e7064a075c25b42bd85360bdc03d8203057a292c2af85ab21ca0b941e78dc706610b96197879f09ed0af6265829a84d70a6c17b807b0b5209ac0c78e1d057909ae2d4807b04d60ab4084813e857b0a6c17285a905ee01ec0c788af064e0bac15e42f1a352046a175c18106710af617282f700f60a6c1d882eb0f724664872813f003e057408482f104de29fc15e907703090bc63dc83b1272e057400f81850b521ee407c80c90942163427a42eb8b520bdc1d383232552063c93642e5879e0bdc196829f9b961fc4067429b85ee050c13dc181019d049e1bf94d71f16184c0934271a3d64542119c2930742138210dc29f0add071e39c83990f6a0a1c83688892732223c3ec82e50af2086c98f40ed86fa03b20c8c589006e16ca0c6c079124904de32b86591652348405a8d3e80ef168c54a40238466060c0c887b907624e5c700822504f20d0c01183830cd607c403d897700ee3524597824519f501de119818303221ee41d893971c02089413c834300460e0c33581f100f625dc03b90df038e02b42c3818d1a1a04dcae7418d83221ee41d893971c020d0c011838321be06340e3424587061dca119c1910f720ec49cb8e010686008c1c190df038e02b42aa89ed064107c636885bc83bf05341aa41dda17e299a0edc413218a112a0e7c23b0a5a43142ad41b7872e223c10d94e282ab0ec416d8244824f475c2f9411b83b61b0c32586c71d15037e10c92f10421035e34c842f08463d6a008c183002102be13c80af04f902967fe86d92001010609c80d68023037c052801102360104209811522ce1a2c34a812704b901060aa893302fe010439a8dfb01f90556052837f215a0042052c0df036e00440208735014a0e041a0837b0b1205fc34b87c7106a0dd2052c11b008206dc0aa831f0f1e) (ReplayFast.packedGroup 6 0x409a1adc5030d3d0d5e1b6895e851f38ac2e99253219d0a3619b8341218a0daa066c0cd051a0a3c1f04355925a2094888806086a3046c27381e6869f45ac2bf821f0b660fa21a4c4fb04be553c11143438c2e451205cc35329be02e2033c67900cd037602380dc8673162c71142a9855208bc1378940866b0e0c128432f9c021f6a195c4f909964814710408b882e022a194c41709750c7620b83e28617105c1f24309882e14f2183c41708050bfe20b840085f3105c1fe42f1882e0ffa064c43501910bbe21b80c885db10cc06442eb8a760322172c43101910b2621780c8810f021c06442c58876032215fc53301910ad621580c8855f10a4064429f884e032214dc42501910a2621180c884df10840644247883e0322121c41d0191090620d80c8847b10640644239887e0322119c43d019108b621c80c8844b1954064421d86e652ba10bc3831511085618b823284170d841af4209875a1af205bc5a9016d07f61be8242800f03dc00341058b260412031c063048d045e3218116831f16a40c741df84ee569a0eec1391531076e2d1858903be386a0e3c6170315006600c857283671b5435a41a9885a03220c9c7f3053d061e1bd87b31246235a0b3d1a709963a7a097c115072e048c0b38551025d059e0ee83350ef6260a0b2d23711ca0c341a48eac82b70fa413188d7124e221c49583c302b613441be892910f6004418b82930af2258c0cc885b01d9056e131858907d20de426382a10e061f0c08a8167055e299c1ba80ad0332135418e8893032504c61bd85890262131c26a825f09a2229c0e38920826304c411c94c1082504c62d181310a5e53042a14131a0fe076a094c9a50a0614047a540e78c7e34ea06fcf3f134a14147f140d7844a0dfc1d18364818f45e414491790db21b6c7ff40938126023401440c18f4626aa00dc01b0ba2004a054c1871f31006e00985cf0035029e55b84d880871184137401b80261fb400d80430d560d6c85195ed0d9e25bc40887c90489010e00985c3003603bc0798277070e1edc02180a70126023404b821d019208f41af909704961f241048130814f010c00985c3003603ccae8818104ee0e1c3db8ecd09960d7c9b78251049602643e5826b299e112483b92c513620b1418390e48087004c3f680a7021a010c00d80130302060c04182e91a162cfc172942f122d010e00d80a70086035c39780f30026170c05480ef05d203042b18ee3004e00a40648f8f011a14ec32a867505350306009801b014e035c39785c30fda03ccae882e9070e1edc71084ef156e092c15f80c721760912053c0d70e5e004c2e187ed003603bc079818105d20e1c05380c109f1035e00d80f30026170c05487ed01de060417483872972029c06084f90e561f2c1278251037a02344eb40a9aba209dc1c387b7003e133c05440c180260e1c11e80c10ae2133c7718026818309dc1c387b709ee0d7c17840a78182024c04a8045008e1b5412580c91f1e19d4112812901ae1b3c0a680a31fe9006e1748277003606cc04f869d01ce029c27c87cb01be006c00982770366029c4988f11030203e40c381a902ca01f40ad41a9803609dc0d980a712623c4408282e9013e1a740738179040a0be4aec8dd882f317140bac9c7029a053c72640df81d6093c1059556814f006c0d9809f04ee1a7417480e701be041417c80a72bb2056e30380c8820b1c6c92540e78dee027a06fc01b036605e40538277013e1a74174838701ce037c2f885e90cda306499980c12959037e04f80df09e61c6c0ba83d70c82056c06440df899a04141eb80de81cf09dca45872f034e3cc435084f301be1bd407340a782f2029c13b801b0366027c34e80130b4a265c265826b258a280c38d8edf0e9a0f5c17c84090da24d2c731948f0dc9029e05381790366378a0bcc17900360e5413b8013070e1edc2d28997099609ac397835f135209420bcc0130366060400d82e9070e45f436a814300fa1ad4235872f052608b43d882c8814f09dc00d81b3013e004c0c08f11014e059406492550c0d029e56382eb029a054472a40a384d204944dc401b8366006c0098387014605e446a40a38036029c00985c301f21edc34580a300ae13bcaab417989e2555a073c3d70431029e073948b0d16015c009801b12de170caab87b709be13bc05382b481cf05e4075838700260604a5880850036092c112822701ce006408e9556810b03040424179802606041c381a9018205e20d4c0eb002609dc0c0801b05d206a4355835b07d6487c0648d990242056a0d4c01b00260e1c11e83f103521c6c60c86630236085ca3f90d683530e1c009827700361f542e182412aad05e60d48085a212021200dc01b0366428c13b83870faa004c0fe85c305d203e410a824109ee133c83b927b02f10906345805700a2047426f801f0569085613b83870faa1a2c02b90a30f6e085415f824b156e13ba10ac277070e1f54345805700261fec9e383310d622594179817883fb006c0d98277070e1f5434580570d4e1a8400987fb21460ba43db80bb014622cc07585c3056a13bc26784cd030e014c205811b0c860f5c6ec833306620bbc4cd41b38b9e004a00dc4e70c42006c06280c109e20fe426e872f0e360bfc1748333065a0be408d81b303fa08540c3807d02f10856923829905e609020d9c387042a)) (q (ReplayFast.packedGroup 6 0x185c17580011fc6007422d80511e123e6c3d481ef0cda17a400a803b1fc100760648fcb24ba093c4a087a90ba20f6200ac499240d001e0038e69055e3f5a003c26f058a399a000c0211efa001c72b80010eee005411c82c5055e03247bf8f7b1ef23ddc3208146802b00043bb80071cae00847be8151029e3bf47958f75005a3de400a8f870efa1dec8c88f7f1f0a22f489083cf058621c47b582dd06660b640f791c0802b00b40038e5700423df40a88efd000200547bf82f908dd00560038e5700423df47ba814f1e56054477e80151f0a0b0c4314015803a00b47bc800100e600847be80071cae053c7958f7522423dac31d8307117a21c445a90cd05f6054477e87771d523ddc1e7845906623dec0f781cb04ae46ac7c18f6d00c63a9c00a8ed4805b00847be80071cae053c79581511dfa04047ba802d1f0e147417d9436805b001c72b8dd10aca00847be801d02a23bf40a78f2b1eea01f40198ea7005a00043bb877d0ef63dfc7c28447089a0f3c1618f771ef60ccc24081ef063a22ac045401d8002001c72b80211efa016c02e805f1e563dac7bc8f7522423dfc3be80688003001c72b80011e5600840a78f7c8003001c72b80211efa054477e8f7500ca001c72b801d1ef200047bb80391efe00847be84ff0a023e1c31f879704aa3e1475488ad121600bc3b886e724020a843054065803a3de401c8f7f22423dac31d80071cae017c0108f7d00023ddc17080c8803b00847be80071cae00047bb80c900723dfc2b28dd100fa11347bd81511dfa3dd40198ea709020072019c101009226a401480a105660d6c8d9401d800e395c0108f7d00023ddc06480391efe113403e9333000e395c0108f7d00023ddc064803309fe0ad2000c0391efe001c72b80211efa03a401c8f7f088e3de422c80f100423dd400e8f6b0c7600040038e5700be0bfa000c0071cae00847be8f7500ca3e1c17d81511dfa040402f88b7117222f441d88d110620c2404584ff0002050c93d816901a23b52032c0211efa001c0328e5681e300e47bf8617000e395c0108f7d03de03c42238f791eea3bec7c38065a322140403240f1800e395c0108f7d01d30abc92a8f78807303a401c80071cae00847be83eb047103a601c847d000e395c0108f7d04723ddc07480f10066180c89f90bd061500e60038e5700423df401c8f7701d203c422b913e81e3001c72b80211efa08e432981ef1f5a06ac7ba40e98ca6001c0108e571efa08e4237862b00d310547c34039800e395c0108f7d007213c40a88efc80733e143008f7500723de403e80071cae00847be82390886194c00e8f6b1f5a017431793df11ea23e483d88d12432054416c8efd221e13fc1844039800e395c0108f7d0472194c2b28dd107f6017c316811b02a23bf47ba805100724f7c47a907b229246441838f8709fe00bc07889032516050c76a8f6b02ee018c7c1912909dd00e608081ef1f5a01ec17b91d526165124014822b176d001e0108f7d01d203dc003803908c211247bf8f790c5a3dd40a6806905e23caa034c14d01d200e42248f7908c23dfc316800701ee3dec01080691ef905361778f7501d200e42308f7f00423df43bf877d1f0a3e1c27882fb1dfa053479542ef81d200e42248f7908c23dfc316800700423df417788b911a20c240748f750eee0f3c04b833085f31dfc17c406980ca01a217cc4f11f090bc600e8f6b00d60b86183806585c222e201cc0e9012e00847be806501d200e422a8f7f0efe3e143be8f871eea4564795814d1dfa1ddc90840399ef200e431b863b1f0e3dac9128f7480733de40798f7701ee3dec7538481007203a417788b5219a0c72177c00705f203a2032c0651eed0ad615a830880cb001c07b8f7b01d200847be80ef01e63b54753848100ca3de41ae88ad05c32344184406580ca0ca4178400789fe001a15ac8cf063900be0108f7d0a02140c0178f8681d300847be80e91ef209bc1b2418d8b4a442a074c36500423df40d4822d1eee24647bf4073804214d47be402f85f63caa010c021005e3dd426180130f5601661e78808805f173c7ba8059005e3ddc1b08f7f1ef601cc47b90cd1e5a03ac753407380b201cc7bc83611efe3dec0748f870a1e06348b440e986c23dfc0178f770c0603a415a8f7b004218ac9ef87790db63e1487e8f8080b303a40178f77004201cc7bc84531cae00cc1b08f7f0c063dec76a91ed00b10ad601083611efe1ddc3cc93df0c563e1a074c02100e63de4229836103de3eb48af874b002207da039c02f06c20fec0f38007005e0d841fd81e709fe3ddc7bd8f7f00e63b54032911d01e63a9a039c02109fe0d847bf862d01d23a9c79688a922920be2017cf750f56008422f8e57088a3de47bd836109d2139c77e8f85005e052c79582b5079e01ca15ace571efe18b40f7886080e700841b08f7f23c60cc47c382f70ef23eb42d7402186c23dfc0108e57056a3de41c083611efe008472b82ef06bd008607b8f7506c23dfc7bd82c905123ddc7bc84e7008e287418980731f0a02647b58f870ef21ba40f786b906c23dfc31784ff0a223cac01082e109f90e069438f2a86cb03dc7bd4329918e0ca21b0c5cf0f4e004c40483cf1ee90d7e0a58f7709d23bf21aec4491d423ddc7968f7e86b70bcc15942619e6e3d241308ece854f0a9c1ad900f0a0e) (q (ReplayFast.packedGroup 6 0x2ca087c0cf0026073c13140b3821e0f3c15e80b3055e051408f80130422033c0d3815b025e3c4c00882d70226043431391c722ce0e6c34b857c82ab1a2c34080571cbd044e08783cf057a02cc157814512ba1054108812f0fc60054160874d05260df41b182d10df2044c2c884bf08ea0fac23585bf2b061362089c2af079e0af40598211025e069c0cc865300261664359862722ce16240a88112825f004c3ff410f80261ffc035810f055d0446009812f0ab5043e313837d079e0af40598211034e066400a80cf0226043c1f4916b0d2e15e402b811122cd044e1be801507b206e48b5805722ce0a04088c10d0602055413a84e30081043e1be83cf057a02cc10881a7002a044434b86910d1a103c87c839706f61ecc89c91c710aa215c089810f20ea37dc445907d050a0c0437d881305c607142be4111879e0af40598211034e004c9d480ad051a1acc2e4945f022219fc54e428da37a24844449167021a4ea4056858906fa0f3c32980cf0b8e050c2d481ab051a1be40a8ce7d02a20f6a146c5c7019e0b44142807501f20adc23183970ffa0b9a059c0cf00260d341ba833729820f141be82df051a01ac16189510c2a184ca3e80b30cc90b0e19b836b019e454407394670796050ca2e42bd879e033c00981ef1b660f1c3ff861927fa039c2d482b3056b16840a18f3a8567033c16f83110daa534a157c01300c504be296812f088109d600880cf0cc60ee42a785a10012050c7b441558026172450f815484e71ea46d9421b8026086a12cc01328ad095688c907f0736151a0dac0cf06ea0dac1a081b50789093606785a10692523426a87df0a25091e7a78f53045a3d4211cc0cf01f908de0038e6b05363f620face691fca08e400395d91fcd05fe030862706de033c0bf41f1801a493a08ec0f303e9029e1c181f1014e09ca024c867023a013c024806c846b035c359422b9cda3f9c1628ff083f708bc23f8be883d7076c1de866c83cf0b1413781a91cfd077680f8289201d076e33a80150ced051e0a381db1c7208e46cd41db858a08b46d04147828e36720e5c13b03bd05c61cf8170836b168c83f41ab8a12005433a419b836e211a0bfc00b00c20adca4080fc82ef0e742a382d5044605fca188578829f08a412c923682971354a9e84d0825304a40d482ed1fcd04a67e6822d1fa1049e9d281dc81bf008c09340c98cea00548a240678252037a02cc1e709d2046a01fc58d243d005602c8015007e3ef202cc0f7002a185c02c8fb880bb06e42ad40598cd201648d480151cc6091c7dd4059802a19a433385df1b9900be017903d1d020abc81a402f805e03241239044805f3a241208e90802b185c1078669002a00bc01f8fe50cce3f3430a8fed1cd2053c8cd8f4102963c2c2fe8613040a3fa42ef8e4722de576487f8fef0032019c19190ef132e29d40c2401580b2083c30c86690c2e005433386150bbe43fc2e8801310120c8c00c84f880b31734333801300b1005600a805d1fb1019e7d489b700ce3faa0a7ce69048e3f5a01fc4b10c32185c309814f007e12a4af680ad02ee4ea40c0c697025505de309803f0962185c254866902ed00fe0a78669057a199c01f855303361a5c5f78f0f015a06042c4837b166a06ac68093ad2b1d06ae333803f0cd20af40c185528337199c334803f0c2e184c15e85531fa606a40d5403f829e1efc333819b1012066c0a78669007e0af43df89c28357173c7f9403f807e053c8768f0e807f053c33482bd0c32185c30a869700020baca60803f132e46ec7e7419b829e19a415e86190c2618540c1819b0b360dfc12694c1092e0c8c9bd419ba2ce043408a849706460b4a0a7c6270cd20af425886170c26053c0d58d48829f12c430b86130cd2177c3f690b1029e48b42e7808a829f053c107819b0dae3f0a0a7c14f0dae3f541728e70835705dc254419b9faa08f47ef41778b9e03cc045414f829e08f414d8e86829f40ec1728e8e829b13bc084c5df0212005c87f41499a922fa4597823519f5051e71a82331c7902c60c480b1021e202a099ce9705364132091cc052aa2354a084c5e107ea11ea078cec720b6120c82940e99d22243c74b40d186da076a050cf451e8208b47a1408b805e3f3c7f282e51cd501f61c1882c80e73dbc48b406b819e03f409182b680d3098c091852c80cb4f24773406384ca09d4190405f8ba2046a02ece6b048e3f3a02dc34723c901461f5854d076a1644540403b8336000201cc10927fd00ce0f584a8805b04cc560401da0ee05243c14015802a576400a9255003a00b417584cb006600e45418a030076497427987a304c900ee501824f007601443d483d880a3000411b814f1e8d00ee0a78ea280730bac00a801d006649542db80c9029e3cf2019d2551b1e364401987970a3200e401d8d911b1e190487f801700a214542c584c480a311ec2f0867680771e5c26595f10c2a19da01cc1fb122100ce50187a904c9007600a802f0c2e0072017c02f058a06a4732402f9cd203247e6402d802a184c00ec64110e900560038015055e09047328617003a12643d481b50cda008600d8574803b00541578007000239bc3d482af0482399492e8e430c2e286c73886330cee19b433a8e730c8607bc2808e5d034201ac42e9149080900560038e6701923f2c30b80150f2e19da00ac0c91f96) (ReplayFast.packedGroup 6 0xde09588d71252208434b81f7000a0004009822505d63fc47fc86df0a9e1ffc2e486b71de6018c15283232859001602480610256033c00980370af215bc3f9822306f21a5c00240378fe604ac1bb80cf002600dc131825f0d2e16248b581c322ce066426a810d022a03b4268403782560ddc02a8589006e002a02ac01300d208ec08983a1063e04940eb875b0a1501261db81f6802b0e6c0c3916b050a06640fe40018002019413f400181020124035801500ea045400094bf22ce211c428892d0d2a41c402a948d0fe60972000c0810092005403a80010382004c29682872a26056a02ac11501020124035800100aa08040e094bf22ce235c423868b111257b4207839726290206032800100aa0804067801304c61344a5f811510a2459c496868b0d2e16e4af683e8802b000402a8205019e012404080150569020603a80650092033c098810e802b0004321803b00ea012402a80150272081c10280cf00260e9c2a084cb120a074c04082fd027e43940ae947701ae166435995f48103015400a8075074e01240008643007601942a084cb120a16a409c801320224b14040875d0bea46048e7894b28b613e4279856324fa159c11a868880eb1704024814480cb0124032817f03261704032c00100aa08040678049040a0df4032819a80831c7c020405d8026156c02e9166809301240fb805500020804076810d052608141be82cf0df20394313404983ee004c0318055074200040e88643002a04e41038205019e004c3d3878f0fe601d413184410476044c2b7837303ae047c0ba83f307560c3c1ac804880eb0154067807509a204543c7879b0f4e0004100820522ce0f3434b869501b20fa426b8f9106e101d602a87f30f3600040e8828b00aa00041008075220a24cc03dd319001501d6067858500020154102834f0312064410f8413030e0a8c7e340558002190c0fb805500f600440f493930122006432193932bde01d2048c78f133901ee02a80010c861d2c457807b0f4e1e3c29280b280eb1e9c3d4817880ab07dc00080130ffe01d495180df00aa00043218075115e01ec3a581f700261ffc33786171dc200ec06783cf1f86166425f8ff71eca168487840558002190c03a88af00f61d2c98692a303ee004c33785e10bc63b8488d803b022e033c957835906960f3c167848b1f861db408880550d2e024203ac1f705be0aba01dc675002a19b2000c1b5029e0f3c000807501de19cc0da818501e600ec0dc824f0fe61e9c3cd86cb042e06040bb806b04c106e6000807501de19cc1bf81b5030a020c3e481b906b21fcc3cd806905a2043403592988373000403a80f31d421f241b180ef0ce606d40c295d1019e1fcc3d3878f039201a414a86e127fe24cc42a85b50a4a09320dac18500ea03cc00081f706fe0e8418f878f246e444c3e4824a830b000403a80f31e1e03dc01d80130cea454433784610bd218fc0c2812f1de619c42af856b0b820f341e784a7056628d20c2c00100ea03cc787803b0cde18fc07791510cea119c009821104fa033c2d081431e86098414885350501053e0bf81930b8100ee067803b029e1fcc0c2414f807601d4106820f002a0004041814f02fe0dfc07982cd00d201ac3a381b4829f033c0a7818506fe271201dc0130ffe005403a80970cda18f42f481db041e033c0f9854f001200ec0f581c5041100ee06785a102863d0a000c0750372000401d8015041e025c33681db0c7a190400981cf04231ffc0f9c9910b81073e06781430a9e084201dc00100ea06e406780130cea023c233803b028643942e087ff074e16a49fe86150655026e0798a84807701d40dc867508ce118423282590002004c3ff803b0b3201ac7a3403b8b820e9c33a8f0727fa18548fc400180ea06e471381cf03d619d422a846703ee033c0098fdd000207cc04d821d007614943b387fe843b049429a8f4280770f2c290803b091d07ae00a820f012e07aa0e7c0750372033c00987ff0b820eb410e8015041e025c8a281db1322073a10ec1b90b82004400987ff00ea033c33a82df08c2119ca64821d1d3613e210ec2711de508466f080670b01073e18681c5853205020dcc1f70f1e1ea43d3879b0fe637b46f48075010606e40089237062227d408f8113036b09b40da41b980ea06040cdc06b1e750606067806f02864394195414b8302189a03ac07503ed02ce06780b2828b064c0bf40b3828616843d48f3a80eb004c05983c7028a0044035814b00ea056e3f9823a80eb02cc1e38145002201ac0a5815b019e1fcc29583cf0f4e1e6c1e681650826176410f869722ce043444a82d102f201d413c416586f61ecc143819b297d056e06787f304bd052e11c801327ce523442a90750642235c09541458166052c3f9831f0f1e0c4408f8113028a25740da83c7061a04548b3868b02b60594944415b84220664142815a836b033c268841304a60b52089c0cf0026044c131415b822a162410e414b81661fcc0678069079e052c0a28199069e056a0a2c2111b6605120a5c06900d606e40a58199042236cc0da41b980d21b8442a80cf01fa5234005414b8b12033c035814b0372168c129825505a906e6295953d08250516067837507aa05141ce415b8af2088c2a3857d27a2214c46b414583220d02034c0cf0026098c03481138476094c2b740b3878e)))) (q (q (ReplayFast.packedGroup 6 0x2c01d802f0236441c92781c7001e00ac026822f049e2fa40748087011203b47628f7b1e4e41540d080b110b903b6099829b09063b0a01dc061001603cc01d80ff01da441c0239135045e093c5f480f105123b0c241904c81ff03bc079806100163884064800f024a11fc399827d1dd2311201dc06100163f92007c0210075003600681f12201003620680310996020403581470af604241fc818b001a003a076c0ed01fd00be01781e7005e049c741823d1d15049e017829b05ca40da092c24f03f503b6092822d01d90496092826f035240e2092d03f0482411a076c0ff053e0bb481a400f80d603b40a3800f125d048602e815f2149038e04080e2822f020401d81db1f6104065218adc81fb03f44f980ba81c701ac07140598202045c1378058822f4014120900c8227044c13781a91f95044e7eb82411f990446088811320ae0a7c8244113845a0a248274111a0ba41441379058821f04a47f84101a01e405c11e900681ff03fc81e90370512410207fc0ff208a090c82940ff847a0b2482540019402000201fc03f0001037606e800081fb57dc00040f7851e000207ac979000103b619c800081cb0634000401d803a000206fc26b00010366318800081af1e0c00040d38d520002067c1e1000103360698000817f1e3400040bb94060002059d0430001029e4cb8000812341dc00040818b4a000203ec53f000101ee2a5800080eb1524000406d8a8a0002035c58b000101a62d3800080cb1fb40004063897a0002030c5d10001017e2e1800080bb163400040598352400a010c021127d015600086490b1a073425580528093191c47d4039a41e1d0a01bc0010b4a1e3c0b340258306000200fc0010b1a18f45ad85bf0d99005e000858d0c7a0c6a00aca630001004e19383231001002e2e780008013017c0004005944a000600581f70002001406780130012098c2688297294616e2004c1f7001600441d18009000200140098015088208ec29693e7050e0704a89401583ee002c00883a300120004002833f08260594295400b8516189c11c800900020014118800b001252fc423906d00f5002e24f85b30825002600082af0fe607da000c1f70012002c00a80050002004c00b831705260e8491d8fdd0ffe1e443c487510eb23cc409393e322be574407a811a802f0f3c00580488013002c00a8005023e044c1e786e11266215400f80490012005c002838300260a4c54b807d274617b200fc0cf025a52341a4400b806e047c00583a7019e001407e8009002a0004009801f261200941e782450fc200e4ab4839d069a0cec1cd86e10d2a21549d4848902d500e60008245019e050c2d491990f72002400b8015000a0e0c07993ff00de467c01c95d1020e04049d386cd014e21a2012c037003e002c00a930901ee0f3c0008054803f00dc08f800b0fe60e9c067800501fa002400a838300020c5c14980591de61b5401280c701ea03dcae8801f274e06c416086711196165c8aa86270df216246fb80e510aa05bc1cd839d0502086c32b8150804b0a4c00480050706004c345815500ae1ab401285d480b31f943f08880806f002c1d38005002a000402e80f501e600dc18b923b1fba1f848af80c706a2016412486b080bb0f3c00295d100160e9c00f81af00ba0094149803680bb001400f81b1074e0e0c128822902c600da00fc009000a0e0c009824f00da1754728400b802e00141c18001034e002a004c017000a0e0c0008009034e07dc005c9cf0646024c9e48f32801307dc00280c52ba2005c00a8383019e004c00f81210016017418b8293074221b43ff81c9274e0c0c7798009000a031400080cf097e03fc063917d0935002600481ac80bb002c0678017002a007c090814300ba001406280170b6203fc11f405d800217da005c01f023e0c9400581930093005400280cf00d21b8442a80fd09b60ada005c325002a001406787f302261b8407e83d30015007e002804906b20d4c114805d064a4e943f989f1003d0176002804904520d4c00a8013006e08547ee831724761ffc0f1875f05821a8c0d895ec8093001406295d10706092c1b189f5006f01ac878401f802a1b3c2da812f064a01ac7ab4017802a00141c180cf001e005c00f815f044e02a41b1805d13ea04fc01b86cf0b6a01ac7a4403780ba005c00f80050706003c054836302be089c4fa80150176425c0f2803700020e9c15c804880bb0014113838301760944345801500260c84145835523790156ab482a480930a94020c0ef2ad100de0028013017e19aa00ac0050046004c0fb85d90ffd001600983210472015400281f7002200dc1d180490296015c00987b306f646f48b38921021a41c400a8063056e0a941be81b722720c8c14282d728760b441dc804080ab0994024c00503ee00443f98037847201ac0a5801314ca16740b7885520ea46f41904005800a0a2a00ac001009100160fb80050002004c00a80370092156a01bc0cf01fa04ac46b892110fa00548b5819d033e062434b837703ee00041cd818725fe459c35d86bf021a033401b80498cae17da01bc19903ee00142f280ed0a5d005606781f7000a04ac00980370ab6131c02e8337021a045400a844a806f04ac0fb80050002033c009862722d6066401b804906ea025c10c83230915012634b9167021a004c152801500c5) (q (ReplayFast.packedGroup 6 0x52487b8cca806334140678d02805b33eca848d42805753046af401d8bc6520a00ac6130c2e026a009c1011671003e397810d012100361d28142800f0174323831a8007000c026800d000e3e3c0098dad008e0fe4007819321620072009c0070006003415f8061009a09ec6d691071f1e009407982a9049e2f5c56a806703260ba460280d11805003602f806100060034009804d008e09ec015801500e202641018244802b000c077802504fa005415f802d1dd230ba00ac00704fa0052016c00301de09f415f8ee90cc22ba2004c025001100ae0018061000e3e3c0068013022203bc012827b03260ba4015873304fa09a483589b9072236bc15f88551dd204dc629402b80c20ba402e81930006001c7c7800d00260444018804d008e03bc079802504f60074345861d0922015c2bd84cf099a00ac77187d10d46024c038865104fa1e4c25686c480571abc34080ab005201c413e8008803b003403080c68027018400180071f1e013402380ef01e609ec02e8013013206540378561007e4d2c0148043003a064c85890b30d9e1b2402a864500b65504853814300563ccc0df802c803b018400180f30ac2001c7c78037049e0aa4003800300ce0db427286b7004a09ec041804d00c20fd4024820300b20a6403c801d17e901e603287e7062a047c0ab8841108604dc44f935f15b5019e15f82eb180101660a18f330659012600180f3009a03bc13d800d000e018410980552166245414e86ef13ca13c4ab94037800e1394030800301e615840068f8f009a009413d86250e6623f402488010fce01640df80670462050c015898f006e0bac6bd8b47013a329a033c2990411016679991130285010e030800301e601bc2b08025000e3e3c006804d0086016403380370c4a23f2037c04d0006004c0ca8047013200c407980ef092225d426780930fa20cbc8bd80650d9d019e0038025000603cc7c78061049e0aa45ea4059857e0bac6894043800601340098195008e026400380ef004a09ec02e81930d9e036c01484cf26961b243229541028600ac683403783ba405a016c2a917e9007654f938d15b9004e001807101de09ec003801303261b3c00e8ed9075202ba00ec00300e201bc0778267003a00ae00180071f1e019a00ec0071676000c03780071db6003403080a08027000c038806f011a03cc077802504f6001c7c7800d00c2139400986cf1002099c00d83311bf20a9c12384ad0059004e00384e5000601c4037808d004a3e3c00680610fce004c00e802b06662954198402b83ba407200ec0671ac5004e17582bf1ac50036001800d0c7a013471080610192064c87990b30239003600180ef0006004c0ed827b000e003474d89ab123a0a9c001804d008e021413e8013000e005600a8ee905d6358a00ac0071899004e026800304f6001c0068e9b123a011c04281930026005413e802505d21e3c3d48311054e316c6128c5d18622944575401581de000a009c00301de095c001819304f6001c0068e9b0f52004a006c04d00063884006856b00ba01847c48003009a38840068569240a0304251879b24ae1f2c33a85c91dda05ca006c007000609ec00684cf0282021c0cb40138006013413d8007123a011c04280611dd226dc130826f0146404a006c04d00063884018813d009a000c71092050f36010c02680031c4248143cd80f300c2001c48e82a9049e19d402680031c42481492b85e90f360d0c018812104f6185c0038093001a19c40d581432a0d0036001804d008e03bc042834304fa0094003800d1dd20afc5fa400d976200345d640078006013404080071c4209ec76684cb032a00c4072801d02ce56ac23a8058800f013400980070006011c0408ecd0132084c265803701ba00c40ca8975009209ec09083f501fa2a5c873805d0af611d4048802500c2005401582830e3e0b1c4008053031e05843f380c6802b000c0268013000e011c0408ecd0132084c265803701ba00c40ca89750092024402e806105ea0052024c01b291606fa009c081009a000c01b80dd0062011c012805d00c23b34265809107ea02640ca857b02421e7c07e897508ea2a5c196948b0026005600a8049018d004e2fa8012806f001c040804d0006011c2658ecd04f60264018801d220e084c4e480f500060134023808109963b3413d8031003a0fe40ca814c803b02047668047024203f454b90e4800f132c0268003008e01c404c800703a209ec00e90e503aa48b407a401d809a000c02380710132001c0e881d504f6020406e805d01b600a401884d318e211d4916801501ea05ec00e40078006013402380710132020426582ad03da07649164003800e000caec8061046e07d2001c061009a000c07c80071166046c8fb80c6801b31546f38c2e801326e4134866120d5001e0268061000603e404084cb000e00dc08b4007806200240a384a10019000e026806101d6001c9398079000600348808d9f010200c48858491018d016631f817a800f01840038e6b00b202a4119807900c24404115405980c23f6414d8fe4809b02c4044804d00b2022a058c089015301847f240898112022e030808a811302240308ea102250226030812880b33a840308059010f1ea44d5408580e2480a026c061021e0b247e7403b810a02a2017c347017100ae1c18f9f0132554c014400f80c2) (ReplayFast.packedGroup 6 0xe440c982e9016a29a412d8cb5021a0362003c36d001a4d7a002c005000e002c002800306da000401280611002006c9c6935f1ac6227442480131dd600b46a98c9100ee0044a45872f0b461c345298ccd06320d148ba86b7014a1b643bd8ff08027000c0008c05016a2fa2008c00100060db49c6801b00160e4403081231f7e3ef42d1870d14a61dec36b9310800f000c1b6938d00220ba4003401180060db49af889b20e200049c680250cb61c3405a9481291a1cd40168ccd192212cc623400780060e440008d5314f635fa002c00307220db4000938d000a29ec6a1400580060db49af88a1104222744248001271a00141d6819300ca01a41c88d7b1aa2554439f8a6904b6300c0568ca9021a0e0c19e95d1052600d49d38b9f036219c435b86dc800b0194001836d03264e346b2800306da4d7c44e8001271a0e4401288bf1c0a29ec5f587051921000e00282e9000209ec597800504f60044001800702da2274424839306da038400d8a4314d2096c56a800f1595004600280650036000c13d80010025001e002827b0036000c0008b3514862b62002c27b168209ec0018001165e558c9044003804a09ec58d40018006009400080211a19000e0018001800200fc030807507d6041409d84c901e61f2c5474003800e008427f8661007e0fac03a800100ba01840018a8101e6027c3098004800700fc1f58075000209ec030861b000a025c5628003003e1c5c00e9284800b00fc1f5807500021a2c13d8061000a132404f8abd01f202b40628adb2172261401c8af0800f0084003801107220064005805f007e009408c80270e521c7c40087b90052023c04a80ef01e61f4411040298002018401f83eb0d16015c26486f122163592013c03f07d6017403084f91502043405683568033002c003800100ba00fc03087cb07d6041454081cb01e61322008c007004200fc1f5807500021a2c02b805d004a09ec03080111692029c0ff80fb0c361c7c40080030bde0aec562817d0489004601f827b05562cea003c02100021a2c02b805d04f600fc030800700ea0fac014805f0032009c5a487b70f9600445404027807e0fac000827b01be2d02003c021000209ec01f806100ea0fac02f80290032009c06f80a709963894291811f21ca1ad409a89a9012a013c07c8221019600ec1b38006805300fc1f5807500020184059947509f203cc26687cb0da6027a013c03f07d601d40308019266609ec0d9836d007e01d4000802500c2025c07994b922762a3c081935f0cfe1be43e5861b1c4a3b5c44e86af195222140178a67061e338a010c03f00ea155a000c03f00ea00fc1f58061007e2a14079809f09923fdc02e85bf000251d43cd911b07ae1c7c37689a9003202ec999401f8bd6000c0104017803617e40ef401582e2320a008c06b018612548f0400d817e2272004c20b0669001e9af83912721000e01f8003000e0012001c27b00c200fc00380030016005a001c1ef00123a940014009801a00540f7801100c203cc25489bb08ce01742b584750cbe007c00483cf00660c14540400983de00540308467002203cc4dd856b01ce11d432f800d004e12a48a3802900a615c400f8007004a0a9c004801b10024fec1a3835301720b2c12540098d5e01943e580091ac6408c817877b206100a60f784750aee15ac0088061003e050c0a081070ce2009400488010d564d5c7e2926505e6149c2e4402783de018400380270022002c001801501ce03cc8f489ba804f002c00180070349005e1f58468801b009c01f800700c200340058468801b0184006801188c200fa006c011001a03bc13e86050c860ea40ac40118c2657ca006c2db002d001e01f83eb03de00fc0148031001a001c323864f001612b40f7921b0ad611d42ef8063079e00cc542857100ba00443e58a808067064c3388330802320043cf80d4800f00fc0148a8503de00c40068063027600cc003801108a601b490780f88023486c23b857100c607bc04f9285095a0f3c400803d0661001e90d84770ae2018c0f790d70e96457c036809f0022001c01ec095016d00467798011100100ce90d847500c60142018c641088e486c54284750cbe3b82014c00b007e003401880f300c6017404f8f7107da124c05e802921ae3eb2018c03f08a2111c3208ea1001a018c02e81ef0062014c2df86810cfa19bc019807f22be38cc52740339d4209ca018c6150c260002014c08128fe102409c8d5a801b0034013c3eb007d00360f7803f008600cc03180410bbe101c205870b001a1a2c929803d243615c423b800b013e4a0c01394cf04f60a54085896505e6050a006c70b00c62a14a0e8ff7009600c44378477037a06ec03d80290562278c08582f3001a0cc2020c1ef007e018c020804300a6187c542800b0061010602e80408087018c02e8641088e1864029804188ea16fc92989ba806700fc03181ef0016010401981a3089201140218f93259a15c416540419c56176c04f4033807e018c0f780c50066034c35185fb0c9e010413e404380c603dc22480cc807f002c001403181e6027a015c02d00fa0da49af889b005a0204aa48003072200c403082a11aba00ac4bd8e17003602b42a88be900e6032c07c80970666054c5c94031805a0ba40c9837300620e4401b8e051abd00de9af889b02d2168ca40946f0cf6))) (q (ReplayFast.packedGroup 3 0x360028003000200946868801001a34142dd810d022a036400a400d819e000a003c0251a0d00160028003000e003403280011a92000c1c88005001a0194aa8873f14d202b4008800f1941004603280572ba24242007c03f00da019400080e317f6132c035808100020022006c00d004a2004001836d000a4d7c44d8001007e01b40408025001e00acaa482770f6e00fc036808100023264265948b0e5e035c34580df26a6015c00b84ee801f006c001836d26be22744248391016a5544534825b001e2f0a006c00500060db49af889d017e00140c982e906da00340018001004a00dc6af400d80060db49af889d1092) (q (ReplayFast.packedGroup 2 0x940328d0d06f633ec0c98d0b23e24d74a60892117aa31ec83880232a9e30ba003c007000a00040128cfa800f001c03480050002009401f8d0700da064c0328d0b1a1a530434a935d18f6015c9d48bd500d6132c07180ad0011001e002805f0016001c006800300020014012801b1a1e132c70c884703f1) (ReplayFast.packedGroup 1 0x9000e00140018001004a33ec6878171285234341748d0a8013001c00280030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36089 : (runProg 6 (evenMask 217) (s36089,get4 s36089 0) p36089).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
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
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h14 h24 h28 h39 h56 h64 h72 h76 h80 h88 h103 h106 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s36089 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u128 (R Z3312 u120 120) 128),(R (R Z7682 u24 24) u88 88),(R u1 Z4 1)⟩,⟨Z1019,(R (R Z4483 u39 39) u103 103),Z1019,Z1019⟩,⟨(R Z1788 u39 39),Z5496,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2524 49),(R (R Z6472 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z139,Z3559,Z139,Z139⟩,⟨(R Z1199 u88 88),(R (R Z4638 u39 39) u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1937,Z5606,Z1937,Z1937⟩,⟨(R u113 Z2714 113),Z6840,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3827,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1402,Z5242,Z1402,Z1402⟩,⟨Z2197,Z5722,Z2197,Z2197⟩,⟨Z2957,(R (R Z7215 u24 24) u88 88),Z2957,Z2957⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4296,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u93 Z1530 93),Z5372,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2332 45),Z5866,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R Z7507 u24 24) u88 88),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3335,(R Z7713 u28 28),(R u65 Z29 65)⟩,⟨(R u29 Z1057 29),Z4530,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1823,Z5523,Z1823,Z1823⟩,⟨(R u113 Z2556 113),Z6542,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3617,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1307,Z4700,Z1307,Z1307⟩,⟨Z1968,(R (R Z5630 u39 39) u103 103),Z1968,Z1968⟩,⟨Z2769,Z6918,Z2769,Z2769⟩⟩,⟨⟨(R u12 Z513 12),Z3873,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1448,Z5266,Z1448,Z1448⟩,⟨Z2237,Z5758,Z2237,Z2237⟩,⟨(R u106 Z2984 106),Z7251,(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨Z906,Z4349,Z906,Z906⟩,⟨(R u93 Z1580 93),Z5407,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2395 45),Z6006,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3092,Z7550,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3433,Z7748,(R u65 Z62 65)⟩,⟨Z1127,(R (R Z4559 u39 39) u103 103),Z1127,Z1127⟩,⟨Z1839,Z5549,Z1839,Z1839⟩,⟨(R u113 Z2604 113),Z6680,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3672,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1348,Z5202,Z1348,Z1348⟩,⟨(R u72 Z2071 72),Z5662,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u56 Z2796 56),Z6994,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z560 u76 76),Z3935,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1476 29),(R (R Z5290 u39 39) u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u106 Z2270 106),Z5788,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3015,(R (R Z7335 u24 24) u88 88),Z3015,Z3015⟩⟩,⟨⟨Z936,Z4402,Z936,Z936⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5441,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u80 Z2470 80),(R Z6190 u28 28),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R Z3179 u64 64),(R (R (R Z7637 u24 24) u28 28) u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3491,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1167,Z4602,Z1167,Z1167⟩,⟨Z1860,Z5579,Z1860,Z1860⟩,⟨Z2663,Z6815,Z2663,Z2663⟩⟩,⟨⟨(R u72 Z334 72),Z3760,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1380,Z5223,Z1380,Z1380⟩,⟨(R u106 Z2172 106),Z5693,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),Z7093,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R Z4223 u39 39) u103 103),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1497 93),Z5326,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2314 109),(R (R Z5823 u39 39) u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3041,Z7362,Z3041,Z3041⟩⟩,⟨⟨Z981,Z4449,Z981,Z981⟩,⟨Z1712,(R (R Z5465 u39 39) u103 103),Z1712,Z1712⟩,⟨(R u113 Z2507 113),(R Z6406 u28 28),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u128 Z3242 128),(R (R Z7657 u24 24) u88 88),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u128 (R Z3316 u120 120) 128),(R Z7691 u28 28),(R u1 Z14 1)⟩,⟨Z1029,Z4506,Z1029,Z1029⟩,⟨Z1800,Z5501,Z1800,Z1800⟩,⟨(R u49 Z2528 49),(R (R Z6480 u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u12 Z161 12),Z3572,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u29 Z1260 29),(R (R Z4643 u39 39) u103 103),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1946,Z5612,Z1946,Z1946⟩,⟨Z2731,Z6848,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z447 65),Z3845,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1406,Z5248,Z1406,Z1406⟩,⟨Z2211,(R (R Z5727 u39 39) u103 103),Z2211,Z2211⟩,⟨(R Z2967 u42 42),(R (R Z7229 u24 24) u88 88),(R Z2967 u42 42),(R Z2967 u42 42)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4318,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1552 u78 78),Z5377,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z5907 u24 24) u88 88),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u128 Z3079 128),(R Z7512 u28 28),(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3351,(R Z7720 u28 28),(R u65 Z34 65)⟩,⟨(R u93 Z1077 93),Z4542,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1827,Z5530,Z1827,Z1827⟩,⟨Z2575,Z6572,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z239 65),Z3632,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1328 u28 28),Z4722,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z1973,Z5641,Z1973,Z1973⟩,⟨Z2779,(R Z6948 u28 28),Z2779,Z2779⟩⟩,⟨⟨(R u12 Z522 12),Z3877,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1457,Z5274,Z1457,Z1457⟩,⟨Z2241,(R (R Z5763 u39 39) u103 103),Z2241,Z2241⟩,⟨(R u106 Z2988 106),Z7266,(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨Z921,Z4362,Z921,Z921⟩,⟨(R u93 Z1590 93),Z5419,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2420 109),Z6048,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u128 Z3096 128),(R (R Z7570 u24 24) u88 88),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3452,Z7772,(R u65 Z66 65)⟩,⟨Z1140,Z4580,Z1140,Z1140⟩,⟨Z1848,Z5554,Z1848,Z1848⟩,⟨(R u113 Z2614 113),Z6746,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3716,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1352,Z5208,Z1352,Z1352⟩,⟨(R u45 Z2095 45),Z5671,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R (R Z2834 u103 103) u120 120),Z7017,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z564,Z4196,Z564,Z564⟩,⟨(R u93 Z1485 93),Z5301,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u106 Z2279 106),(R (R Z5794 u39 39) u103 103),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3020,(R (R Z7339 u24 24) u88 88),Z3020,Z3020⟩⟩,⟨⟨Z955,Z4420,Z955,Z955⟩,⟨(R u80 Z1644 80),(R (R Z5446 u39 39) u103 103),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R (R Z6248 u24 24) u88 88),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3183,(R (R (R Z7641 u24 24) u28 28) u88 88),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3498,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1171 u24 24),Z4614,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1865,Z5586,Z1865,Z1865⟩,⟨Z2670,(R (R Z6821 u24 24) u88 88),Z2670,Z2670⟩⟩,⟨⟨(R u72 Z380 72),Z3764,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R Z1384 u28 28),(R (R Z5227 u39 39) u103 103),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u106 Z2177 106),Z5700,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u49 Z2895 49),(R (R Z7111 u24 24) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z724,Z4246,Z724,Z724⟩,⟨(R u29 Z1501 29),Z5338,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2318 109),(R (R Z5829 u39 39) u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3045,Z7378,Z3045,Z3045⟩⟩,⟨⟨Z985,Z4462,Z985,Z985⟩,⟨(R Z1737 u42 42),(R (R Z5473 u39 39) u103 103),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2511 113),(R (R (R Z6450 u24 24) u28 28) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3263,(R (R Z7662 u24 24) u88 88),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3320,(R Z7699 u28 28),(R u65 Z21 65)⟩,⟨(R Z1036 u88 88),Z4512,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1814 u103 103),Z5508,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2532 49),(R (R Z6488 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z177,Z3591,Z177,Z177⟩,⟨Z1278,Z4682,Z1278,Z1278⟩,⟨Z1956,Z5619,Z1956,Z1956⟩,⟨(R u56 Z2745 56),Z6856,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u14 Z465 14),Z3854,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1410,Z5253,Z1410,Z1410⟩,⟨Z2224,Z5738,Z2224,Z2224⟩,⟨(R Z2971 u42 42),(R (R Z7233 u24 24) u88 88),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4328,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1556 29),Z5385,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R (R Z5984 u24 24) u88 88),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R u128 Z3084 128),Z7522,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3359,(R Z7728 u28 28),(R u1 Z38 1)⟩,⟨Z1095,Z4548,Z1095,Z1095⟩,⟨Z1831,Z5536,Z1831,Z1831⟩,⟨(R u49 Z2586 49),Z6586,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u14 Z256 14),Z3641,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1335,Z4727,Z1335,Z1335⟩,⟨Z2030,Z5646,Z2030,Z2030⟩,⟨(R Z2783 u120 120),Z6957,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z550,Z3881,Z550,Z550⟩,⟨(R Z1464 u76 76),Z5279,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u12 Z2249 12),Z5774,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u106 Z2992 106),Z7311,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z927,Z4370,Z927,Z927⟩,⟨(R u93 Z1594 93),Z5428,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2435,Z6066,Z2435,Z2435⟩,⟨Z3105,(R (R Z7575 u24 24) u88 88),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3458,Z7783,(R u65 Z70 65)⟩,⟨(R Z1145 u88 88),Z4586,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1852,(R (R Z5563 u39 39) u103 103),Z1852,Z1852⟩,⟨Z2626,(R (R Z6767 u24 24) u88 88),Z2626,Z2626⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3729,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1356,Z5213,Z1356,Z1356⟩,⟨(R u109 Z2121 109),Z5677,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z7057 u28 28),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u12 Z580 12),Z4206,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1489 93),Z5306,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2297 45),Z5805,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3029,(R Z7346 u28 28),Z3029,Z3029⟩⟩,⟨⟨Z967,Z4432,Z967,Z967⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5453,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u128 (R u80 Z2481 80) 128),(R (R Z6354 u24 24) u88 88),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨(R u128 Z3199 128),(R (R Z7646 u24 24) u88 88),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3506,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1187,Z4620,Z1187,Z1187⟩,⟨Z1869,Z5592,Z1869,Z1869⟩,⟨(R Z2677 u120 120),(R (R Z6825 u24 24) u88 88),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3773,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1390,Z5233,Z1390,Z1390⟩,⟨(R u106 Z2182 106),Z5707,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u113 Z2933 113),Z7150,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4252,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1505 29),Z5353,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2322 109),(R (R Z5836 u39 39) u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3049,Z7495,Z3049,Z3049⟩⟩,⟨⟨Z992,Z4468,Z992,Z992⟩,⟨(R u106 Z1752 106),Z5479,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2515 113),(R (R Z6456 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u128 Z3296 128),(R (R Z7667 u24 24) u88 88),(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3327,(R Z7706 u28 28),(R u65 Z25 65)⟩,⟨(R Z1041 u88 88),Z4519,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1819,Z5515,Z1819,Z1819⟩,⟨(R u113 Z2552 113),Z6534,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3613,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u93 Z1292 93),Z4688,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1962,Z5624,Z1962,Z1962⟩,⟨(R u56 Z2750 56),Z6871,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u106 Z495 106),Z3861,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1441,Z5259,Z1441,Z1441⟩,⟨Z2232,Z5750,Z2232,Z2232⟩,⟨Z2976,(R Z7243 u28 28),Z2976,Z2976⟩⟩,⟨⟨Z883,(R (R Z4337 u39 39) u103 103),Z883,Z883⟩,⟨(R u29 Z1566 29),(R (R Z5395 u39 39) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2383 45),Z5996,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3088,Z7532,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3384,Z7735,(R u1 Z42 1)⟩,⟨(R Z1117 u24 24),Z4553,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1835,Z5542,Z1835,Z1835⟩,⟨(R u49 Z2590 49),Z6606,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3647,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1344,Z5194,Z1344,Z1344⟩,⟨(R u56 Z2047 56),(R (R Z5655 u39 39) u103 103),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u56 Z2789 56),(R (R Z6974 u24 24) u88 88),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z556,Z3885,Z556,Z556⟩,⟨(R u29 Z1470 29),Z5284,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u12 Z2261 12),Z5780,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3006,(R Z7321 u28 28),Z3006,Z3006⟩⟩,⟨⟨Z931,Z4380,Z931,Z931⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5433,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6134,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z7633 u24 24) u28 28) u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3465,Z7804,(R u1 Z89 1)⟩,⟨Z1160,(R (R Z4592 u39 39) u103 103),Z1160,Z1160⟩,⟨Z1856,Z5574,Z1856,Z1856⟩,⟨(R u56 Z2647 56),Z6799,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u72 Z328 72),Z3741,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1360,Z5219,Z1360,Z1360⟩,⟨(R u106 Z2165 106),(R (R Z5682 u39 39) u103 103),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u56 Z2846 56),Z7085,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4216,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u93 Z1493 93),Z5316,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2304 45),Z5810,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3034,(R Z7351 u28 28),Z3034,Z3034⟩⟩,⟨⟨Z971,(R (R Z4437 u39 39) u103 103),Z971,Z971⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5461,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2497 49),(R Z6360 u28 28),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3233 u64 64),(R (R Z7653 u24 24) u88 88),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3528,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1195 u88 88),(R (R Z4628 u39 39) u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z1917 109),Z5599,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2682 49),(R Z6832 u28 28),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3797,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1395,Z5237,Z1395,Z1395⟩,⟨(R u106 Z2186 106),Z5716,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2946,Z7180,Z2946,Z2946⟩⟩,⟨⟨(R u80 Z758 80),Z4280,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1509 29),(R (R Z5365 u39 39) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2326 109),Z5856,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3054,(R (R Z7503 u24 24) u88 88),Z3054,Z3054⟩⟩,⟨⟨(R (R Z1014 u24 24) u28 28),Z4475,(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1761,(R (R Z5485 u39 39) u103 103),Z1761,Z1761⟩,⟨(R u113 Z2519 113),(R (R Z6464 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u128 Z3303 128),(R (R Z7673 u24 24) u88 88),(R u128 Z3303 128),(R u128 Z3303 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u128 Z3313 128),(R Z7688 u28 28),(R u1 Z8 1)⟩,⟨Z1023,Z4490,Z1023,Z1023⟩,⟨Z1789,Z5497,Z1789,Z1789⟩,⟨(R u49 Z2525 49),(R (R Z6474 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z141,Z3563,Z141,Z141⟩,⟨Z1200,(R (R Z4639 u39 39) u103 103),Z1200,Z1200⟩,⟨Z1940,Z5607,Z1940,Z1940⟩,⟨(R u113 Z2719 113),Z6841,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3829,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1403,Z5244,Z1403,Z1403⟩,⟨Z2198,Z5723,Z2198,Z2198⟩,⟨Z2959,(R Z7216 u28 28),Z2959,Z2959⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4302,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u93 Z1531 93),Z5373,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5867,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z7508 u24 24) u88 88),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3337,(R Z7714 u28 28),(R u65 Z30 65)⟩,⟨Z1065,Z4531,Z1065,Z1065⟩,⟨Z1824,(R (R Z5524 u39 39) u103 103),Z1824,Z1824⟩,⟨(R u113 Z2557 113),Z6544,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3618,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1316,Z4702,Z1316,Z1316⟩,⟨Z1969,(R (R Z5631 u39 39) u103 103),Z1969,Z1969⟩,⟨Z2770,(R (R Z6920 u24 24) u88 88),Z2770,Z2770⟩⟩,⟨⟨(R u12 Z518 12),Z3874,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1450,(R (R Z5269 u39 39) u103 103),Z1450,Z1450⟩,⟨Z2238,Z5759,Z2238,Z2238⟩,⟨Z2985,Z7257,Z2985,Z2985⟩⟩,⟨⟨Z907,Z4350,Z907,Z907⟩,⟨(R u93 Z1581 93),Z5409,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2398 45),Z6030,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3093,Z7554,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3434,Z7749,(R u65 Z63 65)⟩,⟨Z1128,(R (R Z4560 u39 39) u103 103),Z1128,Z1128⟩,⟨Z1845,Z5550,Z1845,Z1845⟩,⟨(R u113 Z2605 113),(R (R Z6719 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3675,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1349,Z5203,Z1349,Z1349⟩,⟨(R u72 Z2074 72),(R (R Z5664 u39 39) u103 103),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2802,Z7002,Z2802,Z2802⟩⟩,⟨⟨(R Z561 u76 76),Z3963,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1477 29),(R (R Z5291 u39 39) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u106 Z2271 106),(R (R Z5790 u39 39) u103 103),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3016,(R (R Z7336 u24 24) u88 88),Z3016,Z3016⟩⟩,⟨⟨Z941,Z4410,Z941,Z941⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z5442,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z6191 u28 28),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨(R Z3180 u64 64),(R (R (R Z7638 u24 24) u28 28) u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3493,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1168,Z4604,Z1168,Z1168⟩,⟨Z1861,Z5580,Z1861,Z1861⟩,⟨Z2664,(R (R (R Z6818 u24 24) u28 28) u88 88),Z2664,Z2664⟩⟩,⟨⟨Z340,Z3761,Z340,Z340⟩,⟨(R Z1381 u28 28),Z5224,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u106 Z2174 106),Z5696,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R Z7095 u24 24) u88 88),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z4224 u39 39) u103 103),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1498 93),Z5329,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2315 109),(R (R Z5825 u39 39) u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3042,Z7364,Z3042,Z3042⟩⟩,⟨⟨Z982,Z4450,Z982,Z982⟩,⟨(R Z1734 u42 42),Z5467,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2508 113),Z6414,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u128 Z3243 128),(R (R Z7658 u24 24) u88 88),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3317,(R Z7692 u28 28),(R u1 Z18 1)⟩,⟨Z1030,Z4507,Z1030,Z1030⟩,⟨Z1801,Z5502,Z1801,Z1801⟩,⟨(R u49 Z2529 49),(R (R Z6482 u24 24) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z164 u8 8),Z3575,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u29 Z1261 29),(R (R Z4644 u39 39) u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1948,Z5615,Z1948,Z1948⟩,⟨Z2734,Z6849,Z2734,Z2734⟩⟩,⟨⟨Z455,Z3847,Z455,Z455⟩,⟨Z1407,Z5249,Z1407,Z1407⟩,⟨Z2212,(R (R Z5729 u39 39) u103 103),Z2212,Z2212⟩,⟨Z2968,(R (R Z7230 u24 24) u88 88),Z2968,Z2968⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4320,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1553,Z5379,Z1553,Z1553⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5974,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3080,(R Z7513 u28 28),Z3080,Z3080⟩⟩⟩,⟨⟨⟨Z35,Z3352,(R Z7721 u28 28),Z35⟩,⟨(R u93 Z1082 93),Z4543,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1828,Z5531,Z1828,Z1828⟩,⟨(R u49 Z2577 49),Z6574,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z244,Z3633,Z244,Z244⟩,⟨(R Z1329 u28 28),Z4723,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z1974,Z5642,Z1974,Z1974⟩,⟨Z2780,Z6949,Z2780,Z2780⟩⟩,⟨⟨Z525,Z3878,Z525,Z525⟩,⟨(R Z1460 u76 76),Z5275,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2242,(R (R Z5765 u39 39) u103 103),Z2242,Z2242⟩,⟨(R u106 Z2989 106),(R (R Z7308 u24 24) u88 88),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z923,Z4364,Z923,Z923⟩,⟨(R u93 Z1591 93),(R (R Z5423 u39 39) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2421 109),(R (R Z6054 u24 24) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u128 Z3097 128),(R (R Z7571 u24 24) u88 88),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3454,Z7776,(R u65 Z67 65)⟩,⟨(R Z1142 u88 88),Z4582,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1849,Z5557,Z1849,Z1849⟩,⟨(R u113 Z2615 113),(R (R Z6752 u24 24) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z300,Z3719,Z300,Z300⟩,⟨Z1353,Z5209,Z1353,Z1353⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z5672 u39 39) u103 103),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R Z2835 u120 120),(R Z7042 u28 28),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u12 Z567 12),Z4198,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1486 93),Z5302,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u106 Z2280 106),(R (R Z5795 u39 39) u103 103),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3023,(R (R Z7341 u24 24) u88 88),Z3023,Z3023⟩⟩,⟨⟨Z959,Z4422,Z959,Z959⟩,⟨(R u128 Z1645 128),Z5448,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u128 Z2478 128),(R Z6250 u28 28),(R u128 Z2478 128),(R u128 Z2478 128)⟩,⟨(R u128 Z3195 128),(R (R Z7643 u24 24) u88 88),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3500,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1172 u24 24),Z4616,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1866,Z5587,Z1866,Z1866⟩,⟨Z2674,(R (R Z6822 u24 24) u88 88),Z2674,Z2674⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3765,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R Z1385 u28 28),Z5229,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u106 Z2178 106),Z5701,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u49 Z2902 49),(R (R Z7112 u24 24) u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4248,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1502 29),Z5341,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2319 109),(R (R Z5830 u39 39) u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3046,(R (R Z7489 u24 24) u88 88),Z3046,Z3046⟩⟩,⟨⟨Z986,Z4463,Z986,Z986⟩,⟨(R u106 Z1749 106),Z5475,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2512 113),(R (R (R Z6451 u24 24) u28 28) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u128 Z3291 128),(R (R Z7663 u24 24) u88 88),(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3321,(R Z7701 u28 28),(R u65 Z22 65)⟩,⟨(R Z1037 u88 88),Z4516,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1815,Z5510,Z1815,Z1815⟩,⟨(R u113 Z2549 113),(R Z6522 u28 28),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u72 Z179 72),Z3594,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u93 Z1281 93),Z4683,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1957,Z5620,Z1957,Z1957⟩,⟨(R u56 Z2747 56),Z6857,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z3855,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨Z1411,Z5256,Z1411,Z1411⟩,⟨Z2225,Z5740,Z2225,Z2225⟩,⟨(R Z2972 u42 42),(R (R Z7235 u24 24) u88 88),(R Z2972 u42 42),(R Z2972 u42 42)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4330,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1557 29),Z5389,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z5990,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R u128 Z3085 128),Z7524,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3372,(R Z7730 u28 28),(R u1 Z39 1)⟩,⟨Z1101,Z4550,Z1101,Z1101⟩,⟨Z1832,Z5537,Z1832,Z1832⟩,⟨(R u49 Z2587 49),Z6592,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u14 Z264 14),Z3642,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1336,Z4730,Z1336,Z1336⟩,⟨Z2041,Z5650,Z2041,Z2041⟩,⟨(R Z2784 u120 120),(R (R Z6959 u24 24) u88 88),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z551,Z3882,Z551,Z551⟩,⟨(R Z1465 u76 76),Z5280,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u12 Z2251 12),Z5776,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2994,Z7314,Z2994,Z2994⟩⟩,⟨⟨Z928,Z4373,Z928,Z928⟩,⟨(R u93 Z1595 93),Z5429,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2440,Z6118,Z2440,Z2440⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7581 u28 28),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3460,Z7797,(R u65 Z71 65)⟩,⟨Z1146,Z4587,Z1146,Z1146⟩,⟨Z1853,(R (R Z5564 u39 39) u103 103),Z1853,Z1853⟩,⟨Z2628,(R Z6768 u28 28),Z2628,Z2628⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3733,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1357,(R (R Z5214 u39 39) u103 103),Z1357,Z1357⟩,⟨(R u109 Z2122 109),Z5678,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2839 u103 103),Z7082,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4210,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1490 93),Z5310,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2298 45),Z5806,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3031,(R Z7347 u28 28),Z3031,Z3031⟩⟩,⟨⟨Z968,Z4434,Z968,Z968⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5455,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2490 49),(R (R Z6355 u24 24) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u128 Z3200 128),(R (R Z7647 u24 24) u88 88),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3512,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1191,(R (R Z4625 u39 39) u103 103),Z1191,Z1191⟩,⟨Z1870,Z5593,Z1870,Z1870⟩,⟨Z2678,(R (R Z6827 u24 24) u88 88),Z2678,Z2678⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3774,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1392,Z5234,Z1392,Z1392⟩,⟨(R u106 Z2183 106),(R (R Z5709 u39 39) u103 103),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u113 Z2934 113),Z7156,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z755 80),Z4254,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5357,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2323 109),(R (R Z5837 u39 39) u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3050,Z7498,Z3050,Z3050⟩⟩,⟨⟨Z993,Z4470,Z993,Z993⟩,⟨(R u106 Z1753 106),Z5480,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2516 113),(R (R Z6458 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u128 Z3297 128),(R (R Z7668 u24 24) u88 88),(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3328,(R Z7707 u28 28),(R u65 Z26 65)⟩,⟨Z1042,Z4520,Z1042,Z1042⟩,⟨Z1820,Z5516,Z1820,Z1820⟩,⟨(R u113 Z2553 113),Z6536,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3614,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1293 93),Z4690,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1963,(R (R Z5626 u39 39) u103 103),Z1963,Z1963⟩,⟨Z2752,Z6887,Z2752,Z2752⟩⟩,⟨⟨(R u106 Z505 106),Z3864,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1443,(R (R Z5260 u39 39) u103 103),Z1443,Z1443⟩,⟨Z2233,Z5751,Z2233,Z2233⟩,⟨(R u106 Z2978 106),(R Z7244 u28 28),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z894,(R (R Z4338 u39 39) u103 103),Z894,Z894⟩,⟨(R u29 Z1567 29),(R (R Z5396 u39 39) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2385 45),Z5998,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u128 Z3089 128),Z7533,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3385,Z7736,(R u1 Z43 1)⟩,⟨(R Z1118 u24 24),Z4556,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1836,(R (R Z5543 u39 39) u103 103),Z1836,Z1836⟩,⟨(R u49 Z2591 49),Z6620,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u72 Z276 72),Z3649,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1345,Z5197,Z1345,Z1345⟩,⟨(R (R Z2052 u8 8) u39 39),Z5657,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u56 Z2791 56),(R (R Z6975 u24 24) u88 88),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z557,Z3886,Z557,Z557⟩,⟨(R u29 Z1472 29),(R (R Z5286 u39 39) u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u12 Z2262 12),Z5781,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3009,(R (R (R Z7332 u24 24) u28 28) u88 88),Z3009,Z3009⟩⟩,⟨⟨Z932,(R (R Z4390 u39 39) u103 103),Z932,Z932⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5434,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6186 u24 24) u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7634 u24 24) u28 28) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3467,Z7818,(R u1 Z90 1)⟩,⟨Z1161,Z4598,Z1161,Z1161⟩,⟨Z1857,Z5575,Z1857,Z1857⟩,⟨Z2648,Z6803,Z2648,Z2648⟩⟩,⟨⟨(R u72 Z329 72),Z3756,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1374,Z5220,Z1374,Z1374⟩,⟨(R u106 Z2166 106),(R (R Z5684 u39 39) u103 103),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u56 Z2852 56),Z7086,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4217,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1494 93),Z5317,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2306 45),Z5814,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3035,Z7353,Z3035,Z3035⟩⟩,⟨⟨Z972,(R (R Z4438 u39 39) u103 103),Z972,Z972⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5462,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2502 49),Z6378,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R Z3234 u64 64),(R (R Z7654 u24 24) u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3531,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1196 u88 88),(R (R Z4630 u39 39) u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z1920 u103 103),(R (R Z5600 u39 39) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2694 49),(R Z6833 u28 28),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z406,Z3799,Z406,Z406⟩,⟨Z1396,Z5238,Z1396,Z1396⟩,⟨(R u106 Z2187 106),(R (R Z5717 u39 39) u103 103),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2947,Z7202,Z2947,Z2947⟩⟩,⟨⟨(R u80 Z760 80),(R (R Z4282 u39 39) u103 103),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5367,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2328 109),Z5860,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3055,(R (R Z7504 u24 24) u88 88),Z3055,Z3055⟩⟩,⟨⟨(R (R Z1015 u24 24) u28 28),Z4479,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1765,(R (R Z5486 u39 39) u103 103),Z1765,Z1765⟩,⟨(R u113 Z2521 113),(R (R Z6466 u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u128 Z3306 128),(R (R Z7674 u24 24) u88 88),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u128 (R Z3314 u120 120) 128),(R Z7689 u28 28),(R u1 Z11 1)⟩,⟨Z1024,Z4494,Z1024,Z1024⟩,⟨(R Z1791 u39 39),Z5498,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2526 49),(R (R Z6476 u24 24) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u12 Z149 12),Z3564,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1254,(R (R Z4640 u39 39) u103 103),Z1254,Z1254⟩,⟨Z1943,(R (R Z5609 u39 39) u103 103),Z1943,Z1943⟩,⟨(R u113 Z2720 113),Z6842,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3830,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1404,Z5245,Z1404,Z1404⟩,⟨Z2199,Z5724,Z2199,Z2199⟩,⟨Z2961,(R (R (R Z7227 u24 24) u28 28) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4306,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u93 Z1533 93),(R (R Z5374 u39 39) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2337 45),Z5868,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z7509 u24 24) u88 88),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3339,(R Z7715 u28 28),(R u65 Z31 65)⟩,⟨(R u93 Z1070 93),Z4532,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1825,Z5526,Z1825,Z1825⟩,⟨(R u113 Z2558 113),Z6560,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3619,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1317,Z4704,Z1317,Z1317⟩,⟨Z1971,Z5638,Z1971,Z1971⟩,⟨Z2777,Z6946,Z2777,Z2777⟩⟩,⟨⟨(R u12 Z519 12),Z3875,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1452,Z5271,Z1452,Z1452⟩,⟨Z2239,Z5760,Z2239,Z2239⟩,⟨(R u106 Z2986 106),Z7259,(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨Z908,Z4352,Z908,Z908⟩,⟨(R u93 Z1582 93),Z5410,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2409 109),Z6034,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3094,(R (R (R Z7567 u24 24) u28 28) u88 88),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3437,Z7769,(R u65 Z64 65)⟩,⟨Z1131,Z4566,Z1131,Z1131⟩,⟨Z1846,(R (R Z5551 u39 39) u103 103),Z1846,Z1846⟩,⟨(R u113 Z2612 113),Z6724,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 Z289 72),Z3677,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1350,Z5206,Z1350,Z1350⟩,⟨(R (R Z2077 u103 103) u120 120),Z5666,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2828,Z7009,Z2828,Z2828⟩⟩,⟨⟨(R Z562 u76 76),Z4190,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5298,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2273,(R (R Z5791 u39 39) u103 103),Z2273,Z2273⟩,⟨Z3018,(R (R Z7337 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z953,Z4416,Z953,Z953⟩,⟨(R u128 Z1639 128),Z5443,(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u128 Z2473 128),(R Z6192 u28 28),(R u128 Z2473 128),(R u128 Z2473 128)⟩,⟨(R Z3181 u64 64),(R (R (R Z7639 u24 24) u28 28) u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3495,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1169 u24 24),Z4610,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1863,Z5584,Z1863,Z1863⟩,⟨Z2668,(R (R Z6819 u24 24) u88 88),Z2668,Z2668⟩⟩,⟨⟨Z343,Z3762,Z343,Z343⟩,⟨(R Z1382 u28 28),Z5225,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u106 Z2175 106),Z5697,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R (R Z7107 u24 24) u28 28) u88 88),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4230,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1499 93),(R (R Z5332 u39 39) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2316 109),(R (R Z5826 u39 39) u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3043,Z7370,Z3043,Z3043⟩⟩,⟨⟨Z983,Z4452,Z983,Z983⟩,⟨Z1735,Z5471,Z1735,Z1735⟩,⟨(R u113 Z2509 113),Z6426,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u128 Z3245 128),(R (R Z7660 u24 24) u88 88),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3318,(R Z7697 u28 28),(R u65 Z19 65)⟩,⟨Z1031,Z4510,Z1031,Z1031⟩,⟨(R Z1812 u103 103),Z5506,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2530 49),(R (R Z6484 u24 24) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u72 Z173 72),Z3578,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u29 Z1266 29),(R (R Z4647 u39 39) u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1951,Z5616,Z1951,Z1951⟩,⟨(R u56 Z2736 56),Z6850,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z459,Z3848,Z459,Z459⟩,⟨Z1408,(R (R Z5250 u39 39) u103 103),Z1408,Z1408⟩,⟨Z2214,(R (R Z5730 u39 39) u103 103),Z2214,Z2214⟩,⟨(R Z2969 u42 42),(R (R Z7231 u24 24) u88 88),(R Z2969 u42 42),(R Z2969 u42 42)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4322,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1554 29),Z5380,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2357 109),Z5978,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3082,(R Z7515 u28 28),Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3355,(R Z7724 u28 28),(R u1 Z36 1)⟩,⟨(R u93 Z1083 93),Z4546,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1829,Z5533,Z1829,Z1829⟩,⟨(R u49 Z2578 49),Z6576,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z247,Z3637,Z247,Z247⟩,⟨(R Z1330 u28 28),Z4724,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z1975,Z5644,Z1975,Z1975⟩,⟨(R Z2781 u120 120),Z6952,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z531,Z3879,Z531,Z531⟩,⟨(R Z1462 u76 76),Z5276,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2247,(R (R Z5766 u39 39) u103 103),Z2247,Z2247⟩,⟨Z2990,(R Z7309 u28 28),Z2990,Z2990⟩⟩,⟨⟨Z924,Z4366,Z924,Z924⟩,⟨(R u93 Z1592 93),Z5425,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2424 109),(R (R Z6056 u24 24) u88 88),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3098,(R (R Z7572 u24 24) u88 88),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3455,Z7777,(R u65 Z68 65)⟩,⟨(R Z1143 u88 88),Z4583,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1850,(R (R Z5560 u39 39) u103 103),Z1850,Z1850⟩,⟨(R u113 Z2616 113),(R Z6753 u28 28),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z314,Z3722,Z314,Z314⟩,⟨Z1354,Z5210,Z1354,Z1354⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5674,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7054,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u12 Z569 12),Z4200,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1487 93),Z5304,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u106 Z2282 106),Z5802,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3026,(R Z7344 u28 28),Z3026,Z3026⟩⟩,⟨⟨Z960,Z4426,Z960,Z960⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5449,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u80 Z2479 80),(R Z6252 u28 28),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R u128 Z3197 128),(R (R Z7644 u24 24) u88 88),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3501,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1173 u24 24),Z4618,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1867,Z5589,Z1867,Z1867⟩,⟨(R Z2675 u120 120),(R (R Z6823 u24 24) u88 88),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u72 Z383 72),Z3767,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1388,Z5230,Z1388,Z1388⟩,⟨(R u106 Z2179 106),Z5705,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u113 Z2921 113),(R (R Z7113 u24 24) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4250,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5347,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2320 109),(R (R Z5831 u39 39) u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3047,Z7491,Z3047,Z3047⟩⟩,⟨⟨Z988,Z4466,Z988,Z988⟩,⟨Z1750,Z5476,Z1750,Z1750⟩,⟨(R u113 Z2513 113),(R (R (R Z6452 u24 24) u28 28) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u128 Z3293 128),(R (R Z7664 u24 24) u88 88),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3325,(R Z7703 u28 28),(R u65 Z23 65)⟩,⟨(R Z1038 u88 88),Z4517,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1817 u103 103),Z5512,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2550 113),(R Z6524 u28 28),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u72 Z180 72),Z3595,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u93 Z1286 93),Z4686,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1960,Z5622,Z1960,Z1960⟩,⟨(R u56 Z2748 56),Z6863,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z3857,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨Z1412,Z5257,Z1412,Z1412⟩,⟨Z2229,Z5741,Z2229,Z2229⟩,⟨Z2973,(R Z7240 u28 28),Z2973,Z2973⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4334,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1564 29),(R (R Z5391 u39 39) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2363 109),Z5992,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3086,Z7525,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3375,Z7733,(R u1 Z40 1)⟩,⟨Z1105,Z4551,Z1105,Z1105⟩,⟨Z1833,Z5540,Z1833,Z1833⟩,⟨(R u49 Z2588 49),Z6602,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u14 Z265 14),Z3644,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1341,Z4731,Z1341,Z1341⟩,⟨(R u56 Z2042 56),Z5652,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R Z2786 u120 120),(R (R (R Z6971 u24 24) u28 28) u88 88),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z554,Z3883,Z554,Z554⟩,⟨(R u29 Z1468 29),Z5282,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u12 Z2252 12),Z5777,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z2999,Z7316,Z2999,Z2999⟩⟩,⟨⟨Z929,Z4374,Z929,Z929⟩,⟨Z1604,Z5430,Z1604,Z1604⟩,⟨(R Z2456 u64 64),(R (R Z6122 u24 24) u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7612,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨Z87,Z3462,Z7798,Z87⟩,⟨(R Z1147 u88 88),Z4588,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1854,(R (R Z5565 u39 39) u103 103),Z1854,Z1854⟩,⟨(R u56 Z2645 56),Z6771,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z3735,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1358,Z5216,Z1358,Z1358⟩,⟨(R u109 Z2128 109),Z5679,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u56 Z2841 56),(R (R Z7083 u24 24) u88 88),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4214,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 Z1491 93),Z5311,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2300 45),Z5808,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3032,(R Z7348 u28 28),Z3032,Z3032⟩⟩,⟨⟨Z969,Z4435,Z969,Z969⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5456 u39 39) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2492 49),(R (R Z6356 u24 24) u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3209,(R (R Z7648 u24 24) u88 88),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3517,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1192,(R (R Z4626 u39 39) u103 103),Z1192,Z1192⟩,⟨(R u109 Z1905 109),Z5596,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2679 u120 120),(R Z6830 u28 28),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3793,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1393,Z5235,Z1393,Z1393⟩,⟨(R u106 Z2184 106),Z5711,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u113 Z2939 113),(R (R Z7176 u24 24) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 Z756 80),Z4274,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1507 29),Z5358,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2324 109),Z5854,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3051,(R (R (R Z7501 u24 24) u28 28) u88 88),Z3051,Z3051⟩⟩,⟨⟨Z999,Z4472,Z999,Z999⟩,⟨(R u106 Z1755 106),(R (R Z5482 u39 39) u103 103),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2517 113),(R (R Z6460 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u128 Z3300 128),(R (R Z7669 u24 24) u88 88),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3331,(R Z7710 u28 28),(R u65 Z27 65)⟩,⟨(R u29 Z1044 29),(R (R Z4522 u39 39) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1821,Z5520,Z1821,Z1821⟩,⟨(R u113 Z2554 113),Z6538,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3615,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1299 93),Z4691,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1966,(R (R Z5627 u39 39) u103 103),Z1966,Z1966⟩,⟨Z2754,Z6903,Z2754,Z2754⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3866,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1444,Z5262,Z1444,Z1444⟩,⟨Z2235,Z5752,Z2235,Z2235⟩,⟨Z2979,Z7248,Z2979,Z2979⟩⟩,⟨⟨Z895,(R (R Z4340 u39 39) u103 103),Z895,Z895⟩,⟨(R u29 Z1568 29),Z5403,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2386 45),Z6002,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u128 Z3090 128),Z7546,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3427,Z7741,(R u1 Z44 1)⟩,⟨(R Z1119 u24 24),(R (R Z4557 u39 39) u103 103),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1837,Z5545,Z1837,Z1837⟩,⟨(R u113 Z2602 113),Z6630,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3651,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1346,Z5198,Z1346,Z1346⟩,⟨Z2067,Z5658,Z2067,Z2067⟩,⟨(R u56 Z2792 56),(R (R Z6977 u24 24) u88 88),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z558,Z3919,Z558,Z558⟩,⟨(R u29 Z1473 29),(R (R Z5287 u39 39) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2263 u42 42),Z5782,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3011,(R (R Z7333 u24 24) u88 88),Z3011,Z3011⟩⟩,⟨⟨Z933,(R (R Z4392 u39 39) u103 103),Z933,Z933⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z5435 u39 39) u103 103),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6187 u24 24) u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7635 u24 24) u28 28) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3488,Z7819,(R u1 Z91 1)⟩,⟨Z1164,Z4599,Z1164,Z1164⟩,⟨Z1858,Z5576,Z1858,Z1858⟩,⟨Z2652,(R (R Z6806 u24 24) u88 88),Z2652,Z2652⟩⟩,⟨⟨(R u72 Z331 72),Z3758,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1375,Z5221,Z1375,Z1375⟩,⟨(R u106 Z2170 106),(R (R Z5685 u39 39) u103 103),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R (R u56 Z2861 56) u64 64),Z7089,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4220,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1495 93),Z5322,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5815,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3037,Z7354,Z3037,Z3037⟩⟩,⟨⟨Z979,(R (R Z4439 u39 39) u103 103),Z979,Z979⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5463,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2505 49),(R (R Z6402 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3235 u64 64),(R (R Z7655 u24 24) u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3536,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1197 u88 88),(R (R Z4631 u39 39) u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1924,Z5603,Z1924,Z1924⟩,⟨(R u113 Z2708 113),(R Z6834 u28 28),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3823,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1400,(R (R Z5239 u39 39) u103 103),Z1400,Z1400⟩,⟨(R u106 Z2188 106),Z5719,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2950,(R (R Z7203 u24 24) u88 88),Z2950,Z2950⟩⟩,⟨⟨Z776,Z4293,Z776,Z776⟩,⟨(R u93 Z1527 93),Z5368,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2329,Z5861,Z2329,Z2329⟩,⟨Z3060,(R (R Z7505 u24 24) u88 88),Z3060,Z3060⟩⟩,⟨⟨Z1017,(R (R Z4481 u39 39) u103 103),Z1017,Z1017⟩,⟨(R Z1786 u39 39),(R (R Z5487 u39 39) u103 103),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2522,(R (R Z6468 u24 24) u88 88),Z2522,Z2522⟩,⟨(R u128 Z3309 128),(R (R Z7675 u24 24) u88 88),(R u128 Z3309 128),(R u128 Z3309 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u128 (R Z3315 u120 120) 128),(R Z7690 u28 28),(R u1 Z12 1)⟩,⟨Z1025,Z4502,Z1025,Z1025⟩,⟨Z1799,Z5500,Z1799,Z1799⟩,⟨(R u49 Z2527 49),(R (R Z6478 u24 24) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u12 Z150 12),Z3566,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u29 Z1255 29),(R (R Z4642 u39 39) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1945,Z5611,Z1945,Z1945⟩,⟨(R u113 Z2726 113),Z6843,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3842,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1405,Z5246,Z1405,Z1405⟩,⟨Z2209,(R (R Z5726 u39 39) u103 103),Z2209,Z2209⟩,⟨Z2964,(R (R Z7228 u24 24) u88 88),Z2964,Z2964⟩⟩,⟨⟨Z830,Z4310,Z830,Z830⟩,⟨(R u93 Z1535 93),Z5376,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5872,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R Z7510 u24 24) u88 88),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3341,(R Z7716 u28 28),(R u65 Z32 65)⟩,⟨(R u93 Z1076 93),Z4534,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1826,Z5527,Z1826,Z1826⟩,⟨Z2574,Z6570,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z233 65),Z3620,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1327,Z4706,Z1327,Z1327⟩,⟨Z1972,Z5640,Z1972,Z1972⟩,⟨Z2778,(R (R Z6947 u24 24) u88 88),Z2778,Z2778⟩⟩,⟨⟨(R u12 Z521 12),Z3876,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨Z1454,Z5272,Z1454,Z1454⟩,⟨Z2240,(R (R Z5762 u39 39) u103 103),Z2240,Z2240⟩,⟨Z2987,Z7265,Z2987,Z2987⟩⟩,⟨⟨Z920,Z4358,Z920,Z920⟩,⟨(R u93 Z1583 93),Z5411,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2411 109),Z6046,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u128 Z3095 128),(R (R Z7568 u24 24) u88 88),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3451,Z7770,(R u65 Z65 65)⟩,⟨Z1139,Z4567,Z1139,Z1139⟩,⟨Z1847,Z5553,Z1847,Z1847⟩,⟨(R u113 Z2613 113),(R (R Z6736 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z292,Z3689,Z292,Z292⟩,⟨Z1351,Z5207,Z1351,Z1351⟩,⟨Z2083,Z5667,Z2083,Z2083⟩,⟨Z2831,Z7016,Z2831,Z2831⟩⟩,⟨⟨(R Z563 u76 76),Z4194,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1484 93),Z5300,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2276,(R (R Z5793 u39 39) u103 103),Z2276,Z2276⟩,⟨Z3019,(R (R Z7338 u24 24) u88 88),Z3019,Z3019⟩⟩,⟨⟨Z954,Z4418,Z954,Z954⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5445,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u80 Z2476 80),(R (R Z6246 u24 24) u88 88),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R Z3182 u64 64),(R (R (R Z7640 u24 24) u28 28) u88 88),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3496,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1170 u24 24),Z4612,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1864,Z5585,Z1864,Z1864⟩,⟨Z2669,(R (R Z6820 u24 24) u88 88),Z2669,Z2669⟩⟩,⟨⟨(R Z352 u103 103),Z3763,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1383 u28 28),Z5226,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u106 Z2176 106),Z5699,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2893,(R (R Z7110 u24 24) u88 88),Z2893,Z2893⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4242,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1500,Z5335,Z1500,Z1500⟩,⟨(R u109 Z2317 109),(R (R Z5827 u39 39) u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3044,Z7371,Z3044,Z3044⟩⟩,⟨⟨Z984,Z4458,Z984,Z984⟩,⟨(R Z1736 u42 42),Z5472,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2510 113),Z6434,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u128 Z3246 128),(R (R Z7661 u24 24) u88 88),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3319,(R Z7698 u28 28),(R u65 Z20 65)⟩,⟨Z1035,Z4511,Z1035,Z1035⟩,⟨(R Z1813 u103 103),Z5507,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2531 49),(R (R Z6486 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u72 Z174 72),Z3589,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u29 Z1267 29),(R (R Z4648 u39 39) u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1953,(R (R Z5617 u39 39) u103 103),Z1953,Z1953⟩,⟨Z2743,Z6851,Z2743,Z2743⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z3850,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨Z1409,Z5252,Z1409,Z1409⟩,⟨Z2223,(R (R Z5731 u39 39) u103 103),Z2223,Z2223⟩,⟨(R Z2970 u42 42),(R (R Z7232 u24 24) u88 88),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4326,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1555 29),Z5381,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2358 109),(R (R Z5982 u24 24) u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u128 Z3083 128),(R Z7516 u28 28),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3357,(R Z7727 u28 28),(R u1 Z37 1)⟩,⟨Z1091,Z4547,Z1091,Z1091⟩,⟨Z1830,(R (R Z5534 u39 39) u103 103),Z1830,Z1830⟩,⟨(R u49 Z2579 49),Z6578,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u14 Z255 14),Z3639,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R Z1333 u28 28),Z4726,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z1976,Z5645,Z1976,Z1976⟩,⟨(R Z2782 u120 120),Z6956,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z538,Z3880,Z538,Z538⟩,⟨(R Z1463 u76 76),(R (R Z5277 u39 39) u103 103),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨Z2248,(R (R Z5767 u39 39) u103 103),Z2248,Z2248⟩,⟨(R u106 Z2991 106),Z7310,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z926,Z4368,Z926,Z926⟩,⟨(R u93 Z1593 93),Z5426,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2433 u103 103),(R Z6058 u28 28),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3102,(R (R Z7573 u24 24) u88 88),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3456,Z7778,(R u65 Z69 65)⟩,⟨(R Z1144 u88 88),Z4584,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1851,(R (R Z5561 u39 39) u103 103),Z1851,Z1851⟩,⟨(R u113 Z2617 113),Z6756,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z317,Z3726,Z317,Z317⟩,⟨Z1355,Z5212,Z1355,Z1355⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5675,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z7056 u24 24) u88 88),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u12 Z574 12),Z4202,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1488 93),Z5305,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2293 u76 76),Z5804,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3028,(R Z7345 u28 28),Z3028,Z3028⟩⟩,⟨⟨Z962,Z4427,Z962,Z962⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5452,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6350,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨(R u128 Z3198 128),(R (R Z7645 u24 24) u88 88),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3505,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1186,Z4619,Z1186,Z1186⟩,⟨Z1868,(R (R Z5590 u39 39) u103 103),Z1868,Z1868⟩,⟨(R Z2676 u120 120),(R (R Z6824 u24 24) u88 88),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3771,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1389,Z5232,Z1389,Z1389⟩,⟨(R u106 Z2180 106),Z5706,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u113 Z2928 113),(R Z7121 u28 28),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4251,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1504 29),Z5352,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2321 109),(R (R Z5835 u39 39) u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3048,Z7494,Z3048,Z3048⟩⟩,⟨⟨Z989,Z4467,Z989,Z989⟩,⟨Z1751,Z5478,Z1751,Z1751⟩,⟨(R u113 Z2514 113),(R (R Z6454 u24 24) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u128 Z3294 128),(R (R Z7665 u24 24) u88 88),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3326,(R Z7705 u28 28),(R u65 Z24 65)⟩,⟨(R Z1040 u88 88),Z4518,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1818,(R (R Z5513 u39 39) u103 103),Z1818,Z1818⟩,⟨(R u113 Z2551 113),(R Z6526 u28 28),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u72 Z186 72),Z3596,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u93 Z1287 93),Z4687,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1961,Z5623,Z1961,Z1961⟩,⟨(R u56 Z2749 56),Z6864,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u14 Z476 14),Z3860,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1440,Z5258,Z1440,Z1440⟩,⟨Z2230,Z5742,Z2230,Z2230⟩,⟨(R u106 Z2975 106),(R Z7241 u28 28),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4336,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1565 29),(R (R Z5392 u39 39) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2382,Z5994,Z2382,Z2382⟩,⟨Z3087,Z7529,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3382,Z7734,(R u1 Z41 1)⟩,⟨Z1114,Z4552,Z1114,Z1114⟩,⟨Z1834,Z5541,Z1834,Z1834⟩,⟨(R u49 Z2589 49),Z6604,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u14 Z267 14),Z3645,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1342,Z4732,Z1342,Z1342⟩,⟨(R u56 Z2044 56),Z5654,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2787,(R (R Z6973 u24 24) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z555,Z3884,Z555,Z555⟩,⟨(R u29 Z1469 29),Z5283,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u12 Z2260 12),Z5778,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3005,(R (R Z7320 u24 24) u88 88),Z3005,Z3005⟩⟩,⟨⟨Z930,Z4378,Z930,Z930⟩,⟨Z1606,Z5432,Z1606,Z1606⟩,⟨(R Z2457 u16 16),(R (R Z6124 u24 24) u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7620,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨Z88,Z3463,Z7799,Z88⟩,⟨Z1148,(R (R Z4591 u39 39) u103 103),Z1148,Z1148⟩,⟨Z1855,Z5572,Z1855,Z1855⟩,⟨(R u56 Z2646 56),(R (R Z6794 u24 24) u88 88),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3739,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1359,Z5217,Z1359,Z1359⟩,⟨(R u106 Z2164 106),(R (R Z5681 u39 39) u103 103),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u56 Z2843 56),(R Z7084 u28 28),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4215,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 Z1492 93),Z5312,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2303 45),Z5809,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3033,(R Z7349 u28 28),Z3033,Z3033⟩⟩,⟨⟨Z970,Z4436,Z970,Z970⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5458,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2493 49),(R Z6358 u28 28),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3232 u64 64),(R (R Z7652 u24 24) u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3522,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1193,(R (R Z4627 u39 39) u103 103),Z1193,Z1193⟩,⟨(R u109 Z1906 109),Z5597,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2680 u120 120),(R Z6831 u28 28),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3794,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1394,Z5236,Z1394,Z1394⟩,⟨(R u106 Z2185 106),Z5712,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2942,(R Z7177 u28 28),Z2942,Z2942⟩⟩,⟨⟨(R u80 Z757 80),Z4278,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5364,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2325 109),Z5855,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3052,(R (R Z7502 u24 24) u88 88),Z3052,Z3052⟩⟩,⟨⟨Z1005,Z4474,Z1005,Z1005⟩,⟨(R u106 Z1756 106),(R (R Z5483 u39 39) u103 103),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2518 113),(R (R Z6462 u24 24) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u128 Z3302 128),(R (R Z7671 u24 24) u88 88),(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3333,(R Z7712 u28 28),(R u65 Z28 65)⟩,⟨(R u29 Z1056 29),(R (R Z4523 u39 39) u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1822,Z5522,Z1822,Z1822⟩,⟨(R u113 Z2555 113),Z6540,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3616,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1304,Z4698,Z1304,Z1304⟩,⟨Z1967,(R (R Z5629 u39 39) u103 103),Z1967,Z1967⟩,⟨Z2768,(R (R Z6905 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨Z512,Z3868,Z512,Z512⟩,⟨Z1446,Z5265,Z1446,Z1446⟩,⟨Z2236,(R (R Z5753 u39 39) u103 103),Z2236,Z2236⟩,⟨(R u106 Z2982 106),Z7249,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z896,Z4346,Z896,Z896⟩,⟨(R u29 Z1569 29),Z5406,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2394 45),Z6004,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u128 Z3091 128),Z7548,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3432,Z7742,(R u1 Z45 1)⟩,⟨(R Z1121 u24 24),(R (R Z4558 u39 39) u103 103),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1838,Z5548,Z1838,Z1838⟩,⟨(R u113 Z2603 113),Z6656,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z283,Z3654,Z283,Z283⟩,⟨Z1347,(R (R Z5200 u39 39) u103 103),Z1347,Z1347⟩,⟨(R u72 Z2069 72),Z5660,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u56 Z2794 56),Z6992,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R Z559 u76 76),Z3923,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1474 29),(R (R Z5289 u39 39) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u106 Z2269 106),Z5787,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3012,(R (R Z7334 u24 24) u88 88),Z3012,Z3012⟩⟩,⟨⟨Z934,Z4398,Z934,Z934⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5438,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6188 u24 24) u88 88),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3158,(R (R (R Z7636 u24 24) u28 28) u88 88),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3489,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1165,Z4600,Z1165,Z1165⟩,⟨Z1859,Z5578,Z1859,Z1859⟩,⟨Z2662,Z6811,Z2662,Z2662⟩⟩,⟨⟨(R u72 Z332 72),Z3759,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1376,Z5222,Z1376,Z1376⟩,⟨(R u106 Z2171 106),(R (R Z5686 u39 39) u103 103),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),Z7092,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4222 u39 39) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1496 93),Z5325,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2313 109),Z5816,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3038,Z7356,Z3038,Z3038⟩⟩,⟨⟨Z980,Z4446,Z980,Z980⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5464,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2506 113),(R (R Z6404 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3237,(R (R Z7656 u24 24) u88 88),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3540,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1198 u88 88),(R (R Z4632 u39 39) u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1936,Z5605,Z1936,Z1936⟩,⟨(R u113 Z2713 113),Z6839,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3826,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1401,Z5241,Z1401,Z1401⟩,⟨Z2189,Z5720,Z2189,Z2189⟩,⟨Z2953,(R Z7204 u28 28),Z2953,Z2953⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4294,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u93 Z1528 93),Z5370,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2331 45),Z5862,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3066,(R (R Z7506 u24 24) u88 88),Z3066,Z3066⟩⟩,⟨⟨Z1018,(R (R Z4482 u39 39) u103 103),Z1018,Z1018⟩,⟨(R Z1787 u39 39),Z5494,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2523 49),(R (R Z6470 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u128 (R Z3311 u120 120) 128),(R (R Z7678 u24 24) u88 88),(R u128 (R Z3311 u120 120) 128),(R u128 (R Z3311 u120 120) 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36089 ok36089)
