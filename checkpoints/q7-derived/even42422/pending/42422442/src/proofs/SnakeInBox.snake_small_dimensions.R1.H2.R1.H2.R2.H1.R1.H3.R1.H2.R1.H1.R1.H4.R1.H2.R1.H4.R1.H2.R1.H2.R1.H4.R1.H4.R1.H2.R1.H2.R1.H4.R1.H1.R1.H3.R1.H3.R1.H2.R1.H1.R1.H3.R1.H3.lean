import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s38614 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3391797) (lf 8560027917512914272268) (lf 286725)) (node (lf 128105521160329) (lf 1117015860944044099) (lf 128105521160329) (lf 128105521160329)) (node (lf 15638012101) (lf 8264961095818015064110) (lf 15638012101) (lf 15638012101)) (node (lf 132507057873101) (lf 1130531058946473992) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 900812293645844612) (lf 3244397) (lf 6125057705276382412822) (lf 900812293645844612)) (node (lf 35737416605737) (lf 7896026205547059920926) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544308438262509879364) (lf 7896125296833490157620) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 139104933028083) (lf 101165472841748) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5704687637) (lf 131952670957608) (lf 1044936279760633894) (lf 5704687637)) (node (lf 9076653869361651925158) (lf 1080959579355201576) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138553499295948) (lf 1080973874617188416) (lf 138553499295948) (lf 138553499295948)) (node (lf 16712114393) (lf 138003206160422) (lf 16712114393) (lf 16712114393))) (node (node (lf 29140078370853) (lf 1144014369366499382) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523358271) (lf 1080962878158569516) (lf 8523358271) (lf 8523358271)) (node (lf 15369543845) (lf 9298167931624653324364) (lf 15369543845) (lf 15369543845)) (node (lf 1135043461647171776) (lf 138004682096720) (lf 1135043461647171776) (lf 1135043461647171776)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 6051207674188580175886) (lf 1409359877)) (node (lf 1417261) (lf 1144052852273938499) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 9298059828740921819182) (lf 44535388921925) (lf 44535388921925)) (node (lf 9298240007368016167084) (lf 1130494775330652172) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13758472331) (lf 3375481) (lf 1107967979624464406) (lf 13758472331)) (node (lf 8929043885775664726162) (lf 8265042151815214858270) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16577650899) (lf 1080987067951611956) (lf 16577650899) (lf 16577650899)) (node (lf 69827109511255) (lf 1130537656821645332) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 118208171532435) (lf 1008900885470511148) (lf 107757508788272) (lf 118208171532435)) (node (lf 1116998273120780468) (lf 8265006128515753967656) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 17114587295) (lf 1144019866924777536) (lf 17114587295) (lf 17114587295)) (node (lf 2056427) (lf 16844980272) (lf 2056427) (lf 2056427))) (node (node (lf 6641602578041397330052) (lf 1116998271643877440) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325151) (lf 1080969475228434476) (lf 17114325151) (lf 17114325151)) (node (lf 2023655) (lf 1144037459110920276) (lf 2023655) (lf 2023655)) (node (lf 3227913) (lf 1071986464089030764) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074183301) (lf 3539285) (lf 118759604994062) (lf 11074183301)) (node (lf 846771849111306380) (lf 7895981169550786134046) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130305886871749) (lf 9298122879135705120814) (lf 130305886871749) (lf 130305886871749)) (node (lf 17114718443) (lf 1130534357749841932) (lf 17114718443) (lf 17114718443))) (node (node (lf 11745222791) (lf 3441023) (lf 882795691481890852) (lf 11745222791)) (node (lf 134702591025301) (lf 1134993975838146590) (lf 134702591025301) (lf 134702591025301)) (node (lf 778315) (lf 9298023804341949300790) (lf 778315) (lf 778315)) (node (lf 140204444672183) (lf 1062934734277804054) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 18790645768) (lf 1008901980485607470) (lf 129754720993360) (lf 18790645768)) (node (lf 1564843) (lf 9298077839840896450600) (lf 1564843) (lf 1564843)) (node (lf 106994141370981130044981282) (lf 918844280784126024) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14093884496544902398014) (lf 16845832272) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 96218610196615) (lf 963882476215304259) (lf 96218610196615) (lf 96218610196615)) (node (lf 680003) (lf 131952938745900) (lf 680003) (lf 680003)) (node (lf 132506789388489) (lf 1117024664016584800) (lf 132506789388489) (lf 132506789388489)) (node (lf 3440925) (lf 972867688592605192) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208351879) (lf 3490145) (lf 118757188304916) (lf 11208351879)) (node (lf 91277957943850287122169894) (lf 9297942726354516951070) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130856783528078) (lf 9297978767246163886132) (lf 130856783528078) (lf 130856783528078)) (node (lf 16577896691) (lf 137998239399950) (lf 16577896691) (lf 16577896691))) (node (node (lf 1543675923) (lf 131952335372318) (lf 1044953871812460580) (lf 1543675923)) (node (lf 11437512784544503578646) (lf 6420241649148895789096) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2056395) (lf 1116992771199762486) (lf 2056395) (lf 2056395)) (node (lf 2039929) (lf 1130533259848810532) (lf 2039929) (lf 2039929))) (node (node (lf 14966579351) (lf 1116991674574110772) (lf 127557845188688) (lf 14966579351)) (node (lf 499765) (lf 6715398563727063498796) (lf 499765) (lf 499765)) (node (lf 7047258149) (lf 9298276015816687157320) (lf 7047258149) (lf 7047258149)) (node (lf 17114603713) (lf 1130531062973005892) (lf 17114603713) (lf 17114603713))) (node (node (lf 57727649128487) (lf 136347495596099) (lf 57727649128487) (lf 57727649128487)) (node (lf 1761481) (lf 9372080991117006307372) (lf 1761481) (lf 1761481)) (node (lf 7449976939) (lf 1130485978969063432) (lf 7449976939) (lf 7449976939)) (node (lf 3211559) (lf 1044953869933412360) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138821) (lf 3506487) (lf 1062926485121531916) (lf 1138821)) (node (lf 8560118005452542083208) (lf 1144037461594194016) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15638012041) (lf 9371765740242601426990) (lf 15638012041) (lf 15638012041)) (node (lf 130307900154029) (lf 1130534357481406472) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9597722763) (lf 3211631) (lf 972867689532129302) (lf 9597722763)) (node (lf 1369129474381414440) (lf 9297978755151535980574) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 12544308438262509764628) (lf 9371864822732938641460) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 139104933028021) (lf 1130511268542185492) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 98966046916740) (lf 810742494416699427) (lf 1071947978161913894) (lf 98966046916740)) (node (lf 9076653868811560468630) (lf 7084360464600666636328) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338079) (lf 918839882737614912) (lf 6510338079) (lf 6510338079)) (node (lf 136905641107641) (lf 1130533259983028262) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 88255274378863047984037892) (lf 918839888039215168) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228243487) (lf 7084369473998944649260) (lf 4228243487) (lf 4228243487)) (node (lf 7986815079) (lf 1144046260438679628) (lf 7986815079) (lf 7986815079)) (node (lf 3219847) (lf 138004280311912) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483134469) (lf 3293509) (lf 7231862345302922264590) (lf 2483134469)) (node (lf 26941055082509) (lf 8264898036627138740254) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928551710733) (lf 1080976072432517166) (lf 59928551710733) (lf 59928551710733)) (node (lf 9298240007367613317292) (lf 138001058463756) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 112711552835717) (lf 3539321) (lf 1107986673470193686) (lf 112711552835717)) (node (lf 11363464594523139899412) (lf 9371846796239801221150) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 16577650839) (lf 1117024661063794740) (lf 16577650839) (lf 16577650839)) (node (lf 69826975260759) (lf 1130494776001740822) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 118209782210711) (lf 1116987273641295907) (lf 130849266335792) (lf 118209782210711)) (node (lf 499763) (lf 9371810772940340330536) (lf 499763) (lf 499763)) (node (lf 193520556818524) (lf 9298122889031309770816) (lf 193520556818524) (lf 193520556818524)) (node (lf 14020088513050138345532) (lf 138004279394352) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 8412526040113556504708) (lf 1144019866924613667) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1441187619047702576) (lf 7527172396562072010796) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 66527500754985) (lf 1144050653250650196) (lf 66527500754985) (lf 66527500754985)) (node (lf 3244301) (lf 1108015258960576620) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1105927) (lf 3490135) (lf 1071934784022380558) (lf 1105927)) (node (lf 8707709974640019669132) (lf 9297933719155262193694) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886822541) (lf 9298167915131978907694) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203773452463) (lf 698139315632504846) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1433743) (lf 756694358199435294) (lf 1071946878650023972) (lf 1433743)) (node (lf 6936804533563976614036) (lf 9298122870339612098590) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1827037) (lf 1080973873946099766) (lf 1827037) (lf 1827037)) (node (lf 140204310421687) (lf 1130494776941264932) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 156134677839884) (lf 1144009971319816227) (lf 135254427238518) (lf 156134677839884)) (node (lf 1466523) (lf 8265105207707556298792) (lf 1466523) (lf 1466523)) (node (lf 1876131) (lf 1008916274136907848) (lf 1876131) (lf 1876131)) (node (lf 17114783935) (lf 138004280049768) (lf 17114783935) (lf 17114783935))) (node (node (lf 100617059360903) (lf 131955086876748) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681115943860034904130) (lf 9150548925446248644652) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 128108474212521) (lf 9372063005305799114848) (lf 128108474212521) (lf 128108474212521)) (node (lf 3359007) (lf 8560036922513145774088) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1368199) (lf 3195235) (lf 882806691967041556) (lf 1368199)) (node (lf 131403384971407) (lf 7527082316872943042590) (lf 131403384971407) (lf 131403384971407)) (node (lf 184724396580940) (lf 864790090139303988) (lf 184724396580940) (lf 184724396580940)) (node (lf 9224480056519836713138) (lf 1130531059349127182) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013707411) (lf 1134993975838007326) (lf 8781695104366632828964) (lf 12013707411)) (node (lf 105015777091751) (lf 774711500521963560) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510321749) (lf 9150548930943806783542) (lf 6510321749) (lf 6510321749)) (node (lf 206716307161192) (lf 1130537657895387172) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1843393) (lf 1144013269854871604) (lf 135254426697808) (lf 1843393)) (node (lf 1024061) (lf 7895990184446622285868) (lf 1024061) (lf 1024061)) (node (lf 7852564549) (lf 1008918473160163404) (lf 7852564549) (lf 7852564549)) (node (lf 16980517089) (lf 1130534361507938372) (lf 16980517089) (lf 16980517089))) (node (node (lf 57727112224777) (lf 139648916504660) (lf 57727112224777) (lf 57727112224777)) (node (lf 14430052487) (lf 810743596075876398) (lf 14430052487) (lf 14430052487)) (node (lf 15906726059) (lf 1130494775062216712) (lf 15906726059) (lf 15906726059)) (node (lf 3457321) (lf 1108004264716713992) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1204359) (lf 3522875) (lf 1062950676525318156) (lf 1204359)) (node (lf 3154485291) (lf 138554572562556) (lf 3154485291) (lf 3154485291)) (node (lf 1044953874296242312) (lf 8265006131814288850990) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 139104396091597) (lf 1130538755527983112) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1155085) (lf 3482023) (lf 9076536757075279380502) (lf 1155085)) (node (lf 7717953587) (lf 864777995511398430) (lf 7717953587) (lf 7717953587)) (node (lf 12618104422856248672278) (lf 1116991671688134708) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9298276040563618513076) (lf 118757188919316) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 3691175955) (lf 864785697394393132) (lf 9076861025044543668262) (lf 3691175955)) (node (lf 106115288719529) (lf 9297969753449839362088) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101321431) (lf 9150503900445091135552) (lf 15101321431) (lf 15101321431)) (node (lf 136904835801273) (lf 1130537658029604902) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 95119098552453) (lf 963875879145439267) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575599) (lf 8264961094718503436332) (lf 12953575599) (lf 12953575599)) (node (lf 7986798631) (lf 1008923970718318676) (lf 7986798631) (lf 7986798631)) (node (lf 3350935) (lf 138004682965102) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3178833) (lf 9002749776382260445198) (lf 4630814725)) (node (lf 90671650296583557193433100) (lf 9371702681051725103134) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 59928820162573) (lf 963865983540953134) (lf 59928820162573) (lf 59928820162573)) (node (lf 1648378493627318318) (lf 137998105182220) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 25840603750407) (lf 3391869) (lf 9076861016248450646038) (lf 25840603750407)) (node (lf 99517816152213) (lf 1080976071358775326) (lf 99517816152213) (lf 99517816152213)) (node (lf 136354476007638) (lf 9372080995515052818484) (lf 136354476007638) (lf 136354476007638)) (node (lf 69826975031351) (lf 1130511268676403222) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 963870386419851410) (lf 810743601377476654) (lf 130856380121136) (lf 963870386419851410)) (node (lf 417835) (lf 8265042157312772997160) (lf 417835) (lf 417835)) (node (lf 1843423) (lf 9298167925027583557696) (lf 1843423) (lf 1843423)) (node (lf 16980549821) (lf 138004682096688) (lf 16980549821) (lf 16980549821))) (node (node (lf 30239724199943) (lf 109956800512035) (lf 30239724199943) (lf 30239724199943)) (node (lf 175926223011888) (lf 9371846803936382615596) (lf 175926223011888) (lf 175926223011888)) (node (lf 13282128667113555558440) (lf 9298167937122211463254) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3244303) (lf 1108016360619688046) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1543626759) (lf 3440987) (lf 9076861011850404134926) (lf 1543626759)) (node (lf 61026184060967) (lf 7084333437505344225310) (lf 61026184060967) (lf 61026184060967)) (node (lf 1062970472097464460) (lf 1144046258425413678) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507192107241) (lf 747682759824424974) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10671480967) (lf 819744752982736926) (lf 101166076264484) (lf 10671480967)) (node (lf 9002857884217955877012) (lf 9298167906335885885470) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810587) (lf 7896125297933001785398) (lf 1810587) (lf 1810587)) (node (lf 140204310192311) (lf 138001058660388) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1279072875734794252) (lf 864790088998453300) (lf 1099008063799459948) (lf 1279072875734794252)) (node (lf 2056347) (lf 9150593959243499175976) (lf 2056347) (lf 2056347)) (node (lf 1990891) (lf 1144024264971288648) (lf 1990891) (lf 1990891)) (node (lf 17114833137) (lf 138004682702958) (lf 17114833137) (lf 17114833137))) (node (node (lf 8486285992611741450374) (lf 117653516222499) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125907840344261) (lf 9150593961442522431532) (lf 125907840344261) (lf 125907840344261)) (node (lf 136904835670185) (lf 1144052859924365436) (lf 136904835670185) (lf 136904835670185)) (node (lf 3522847) (lf 882806691161735176) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4899020805) (lf 3342691) (lf 972885281584218132) (lf 4899020805)) (node (lf 1071961176664260774) (lf 1080962877219045406) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5839167571) (lf 9150449850652492824628) (lf 5839167571) (lf 5839167571)) (node (lf 68727597867109) (lf 1130534357884059662) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 7748434236364146507923) (lf 783718705078321192) (lf 91264834207782) (lf 7748434236364146507923)) (node (lf 135802102669463) (lf 6641611585233067819048) (lf 135802102669463) (lf 135802102669463)) (node (lf 8389369941) (lf 9150593966940080570422) (lf 8389369941) (lf 8389369941)) (node (lf 136905775554745) (lf 137999849750566) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 319523) (lf 100066497560630) (lf 1099005866923688040) (lf 319523)) (node (lf 12685058221) (lf 9297942734051098345516) (lf 12685058221) (lf 12685058221)) (node (lf 16443580645) (lf 1144026463994544204) (lf 16443580645) (lf 16443580645)) (node (lf 16712081601) (lf 1130538759554515012) (lf 16712081601) (lf 16712081601))) (node (node (lf 92919941079177) (lf 1117010366271782998) (lf 92919941079177) (lf 92919941079177)) (node (lf 126458200129670) (lf 9150395804158429397038) (lf 126458200129670) (lf 126458200129670)) (node (lf 68726792478797) (lf 138001058430984) (lf 68726792478797) (lf 68726792478797)) (node (lf 3506477) (lf 828743704692031500) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1335443) (lf 3440961) (lf 1062968268711362572) (lf 1335443)) (node (lf 15772000427) (lf 1135043453861691459) (lf 15772000427) (lf 15772000427)) (node (lf 13758980235) (lf 9371810776238875213870) (lf 13758980235) (lf 13758980235)) (node (lf 139104127590573) (lf 698140415009931276) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5167489029) (lf 3309941) (lf 9076545764274534137878) (lf 5167489029)) (node (lf 16308936883) (lf 9150449838557864919070) (lf 16308936883) (lf 16308936883)) (node (lf 14967054551) (lf 1080981570393391156) (lf 14967054551) (lf 14967054551)) (node (lf 1135043461982748852) (lf 1130533258775068692) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 3691175943) (lf 918828892922937388) (lf 127555697705008) (lf 3691175943)) (node (lf 136902151184565) (lf 9371765736944066543656) (lf 136902151184565) (lf 136902151184565)) (node (lf 17114587351) (lf 1008911876090396736) (lf 17114587351) (lf 17114587351)) (node (lf 1040507) (lf 16845832240) (lf 1040507) (lf 1040507))) (node (node (lf 125905424130181) (lf 1008911876090257472) (lf 125905424130181) (lf 125905424130181)) (node (lf 12819292319) (lf 7527136367765052981292) (lf 12819292319) (lf 12819292319)) (node (lf 15638257831) (lf 1144031961552699476) (lf 15638257831) (lf 15638257831)) (node (lf 3547567) (lf 1130533264412213352) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 3342675) (lf 101164599607310) (lf 13221568645)) (node (lf 130303739125925) (lf 7084324430306089467934) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114947140) (lf 1135002771931168814) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507192058031) (lf 1130531059214909452) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10671480971) (lf 3539325) (lf 972868789983297572) (lf 10671480971)) (node (lf 103916265447573) (lf 963857187447930910) (lf 103916265447573) (lf 103916265447573)) (node (lf 778333) (lf 7896071254737473241142) (lf 778333) (lf 778333)) (node (lf 140204444672243) (lf 118757323137046) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1543675913) (lf 900815593925050414) (lf 107764488208452) (lf 1543675913)) (node (lf 1548459) (lf 9371846801737359360040) (lf 1548459) (lf 1548459)) (node (lf 843877) (lf 1144046259633373248) (lf 843877) (lf 843877)) (node (lf 69826975227999) (lf 138005219033136) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 88859811084653856798556166) (lf 1144024267454660680) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1581245) (lf 9150503889449974857772) (lf 1581245) (lf 1581245)) (node (lf 136905372803303) (lf 1144046261109768278) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490073) (lf 972858892499451912) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10134560903) (lf 3318163) (lf 972867689397911572) (lf 10134560903)) (node (lf 61026049810471) (lf 7895990176750040891422) (lf 61026049810471) (lf 61026049810471)) (node (lf 1663119) (lf 7084369478396991160372) (lf 1663119) (lf 1663119)) (node (lf 132507124990184) (lf 138001058480142) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1171597) (lf 89620801552414) (lf 8560172045895129923620) (lf 1171597)) (node (lf 65424633258007) (lf 1144046257351671838) (lf 65424633258007) (lf 65424633258007)) (node (lf 1826971) (lf 9298077847537477845046) (lf 1826971) (lf 1826971)) (node (lf 9372063017957968232630) (lf 138003206144036) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1288081174635470870) (lf 963869282075574307) (lf 1062968272469459012) (lf 1288081174635470870)) (node (lf 4362575917) (lf 1135039058768003112) (lf 4362575917) (lf 4362575917)) (node (lf 1876069) (lf 9298167929425630068808) (lf 1876069) (lf 1876069)) (node (lf 17114800353) (lf 138001863278660) (lf 17114800353) (lf 17114800353))) (node (node (lf 26940786663461) (lf 123151745450051) (lf 26940786663461) (lf 26940786663461)) (node (lf 112163609419908) (lf 1135039059036438572) (lf 112163609419908) (lf 112163609419908)) (node (lf 9150634525732254580904) (lf 698136016694919176) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3260709) (lf 1062950676256882696) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13490004103) (lf 3309929) (lf 1098997066267262996) (lf 13490004103)) (node (lf 8781505959233624260750) (lf 7084369466302363254814) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134419) (lf 1080973873811882036) (lf 14430134419) (lf 14430134419)) (node (lf 66528305913909) (lf 1130493676355878932) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 172037) (lf 864783491928686632) (lf 1098969576328527910) (lf 172037)) (node (lf 135802505322663) (lf 7527055300772736909352) (lf 135802505322663) (lf 135802505322663)) (node (lf 1024093) (lf 1144046258962284598) (lf 1024093) (lf 1024093)) (node (lf 136905775456473) (lf 1130511269750145062) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1368227) (lf 1116992774085738550) (lf 9076897092324469669996) (lf 1368227)) (node (lf 1564735) (lf 7527082324569524437036) (lf 1564735) (lf 1564735)) (node (lf 15906676933) (lf 9298122895628379537484) (lf 15906676933) (lf 15906676933)) (node (lf 1144052860462170304) (lf 138004279394384) (lf 1144052860462170304) (lf 1144052860462170304))) (node (node (lf 128104447402121) (lf 1144031961552699459) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259970569) (lf 7379517380278345973806) (lf 57729259970569) (lf 57729259970569)) (node (lf 59930162339885) (lf 137997836746760) (lf 59930162339885) (lf 59930162339885)) (node (lf 3244337) (lf 738667307924226060) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 90119) (lf 3424565) (lf 101164465389580) (lf 90119)) (node (lf 828755251310133384) (lf 1135030259721961507) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 13490495625) (lf 1080963977804431406) (lf 13490495625) (lf 13490495625)) (node (lf 132507057873069) (lf 1062934733338279944) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1138699) (lf 3309933) (lf 738672805482364950) (lf 1138699)) (node (lf 11215908654132681343016) (lf 8264961087021922041886) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 12544200348022960848916) (lf 8265060178308352278580) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 136905641320629) (lf 101165002874900) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 98966046916740) (lf 1134999476013858856) (lf 1062950678270148646) (lf 98966046916740)) (node (lf 9076653869361651925142) (lf 9150368779262130241576) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 9150485886046581620800) (lf 1826911) (lf 1826911)) (node (lf 16712114361) (lf 1044926383417786406) (lf 16712114361) (lf 16712114361))) (node (node (lf 29140078338053) (lf 900825489529700416) (lf 29140078338053) (lf 29140078338053)) (node (lf 4228309039) (lf 9150395803058917769260) (lf 4228309039) (lf 4228309039)) (node (lf 9003074085041038983332) (lf 9371954907919625748556) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3162371) (lf 138005084799056) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483101701) (lf 3178821) (lf 972859992413749262) (lf 2483101701)) (node (lf 26941055131685) (lf 6715371534432717832222) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921869) (lf 9371846805035894243374) (lf 44535388921869) (lf 44535388921869)) (node (lf 8855504637150434525356) (lf 85221546786828) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 11610988677) (lf 3408249) (lf 101165136740374) (lf 11610988677)) (node (lf 1482805) (lf 1080973872335487006) (lf 1482805) (lf 1482805)) (node (lf 14430134423) (lf 9150593965840568942644) (lf 14430134423) (lf 14430134423)) (node (lf 69827109511223) (lf 1107970730417373204) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 118209782145171) (lf 1008900880973979692) (lf 118760409694256) (lf 118209782145171)) (node (lf 1116998273120780456) (lf 1080969474959999016) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1843297) (lf 8265105220901695832128) (lf 1843297) (lf 1843297)) (node (lf 2072701) (lf 14496784432) (lf 2072701) (lf 2072701))) (node (node (lf 8412526040113757855906) (lf 1116998268757762112) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 9371810785588483047582) (lf 9150449846254446313516) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16577781927) (lf 136355548954708) (lf 16577781927) (lf 16577781927)) (node (lf 3293449) (lf 1130534364192292972) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221666949) (lf 3359063) (lf 882783597659455502) (lf 13221666949)) (node (lf 1062952877763674276) (lf 8264916051025648255006) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 112713566560397) (lf 9371909855430677545006) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203773485231) (lf 1098963530625744908) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1171591) (lf 3506559) (lf 118758262046756) (lf 1171591)) (node (lf 103915996881045) (lf 1144001175227105310) (lf 103915996881045) (lf 103915996881045)) (node (lf 1007711) (lf 9371810780636921724982) (lf 1007711) (lf 1007711)) (node (lf 136905775440055) (lf 1071941933532561430) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1302683) (lf 131953073610798) (lf 127557845844072) (lf 1302683)) (node (lf 1564827) (lf 9371864816135868874792) (lf 1564827) (lf 1564827)) (node (lf 1892581) (lf 8265060189303468556360) (lf 1892581) (lf 1892581)) (node (lf 14093884496544365527102) (lf 14497022107) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 127005338443943) (lf 1008918473160097827) (lf 127005338443943) (lf 127005338443943)) (node (lf 1613893) (lf 1144008871808499756) (lf 1613893) (lf 1613893)) (node (lf 132506789388457) (lf 1135039062526099552) (lf 132506789388457) (lf 132506789388457)) (node (lf 3473693) (lf 747672308155727880) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1171591) (lf 3514795) (lf 1044916484390125588) (lf 1171591)) (node (lf 91277957943850287122169870) (lf 9371729702649489375262) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53331750395977) (lf 9371765743541136310324) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443662547) (lf 118757658837006) (lf 16443662547) (lf 16443662547))) (node (node (lf 3422724115) (lf 1116982328389730334) (lf 1062968270321975332) (lf 3422724115)) (node (lf 11437512780695877238806) (lf 7084324435803647606824) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1663131) (lf 1135007169977679926) (lf 1663131) (lf 1663131)) (node (lf 66528440393833) (lf 1071946881670430756) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 8191210140077751713934) (lf 1135006073083625524) (lf 129756868477008) (lf 8191210140077751713934)) (node (lf 8389107765) (lf 7084333445201925619756) (lf 8389107765) (lf 8389107765)) (node (lf 7852630117) (lf 9372062992111659581512) (lf 7852630117) (lf 7852630117)) (node (lf 16980582641) (lf 1062957274601717828) (lf 16980582641) (lf 16980582641))) (node (node (lf 57727112241161) (lf 138549404860500) (lf 57727112241161) (lf 57727112241161)) (node (lf 1892553) (lf 6715425586424339398702) (lf 1892553) (lf 1892553)) (node (lf 7449960491) (lf 738675560167014408) (lf 7449960491) (lf 7449960491)) (node (lf 3227943) (lf 1062968268442927112) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 1107962482066325516) (lf 1204357)) (node (lf 1044936279962468488) (lf 1144037459110920259) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128107668906181) (lf 7527136368864564609070) (lf 128107668906181) (lf 128107668906181)) (node (lf 139104396091621) (lf 1098963530357309448) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11476770955) (lf 3244399) (lf 8560027923010472411158) (lf 11476770955)) (node (lf 1466419) (lf 9371765731446508404766) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 963869282075836468) (lf 1761367) (lf 1761367)) (node (lf 136905641205941) (lf 85222083919892) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12080816260) (lf 810742501865848876) (lf 1044953871946678310) (lf 12080816260)) (node (lf 106115288719541) (lf 7379508369780556333096) (lf 106115288719541) (lf 106115288719541)) (node (lf 8523604055) (lf 7896125303430559924288) (lf 8523604055) (lf 8523604055)) (node (lf 16712016089) (lf 1071947981182058534) (lf 16712016089) (lf 16712016089))) (node (node (lf 88255274414891845003001860) (lf 918839882200670272) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341871) (lf 7379517379178834346028) (lf 8523341871) (lf 8523341871)) (node (lf 7047274535) (lf 9298276018015710412876) (lf 7047274535) (lf 7047274535)) (node (lf 3227907) (lf 129756868862060) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630618117) (lf 3342661) (lf 972867688995258382) (lf 4630618117)) (node (lf 59926672416805) (lf 1080956280149180446) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162629) (lf 9150503890549486485550) (lf 59928820162629) (lf 59928820162629)) (node (lf 1957999) (lf 882790748511567884) (lf 1957999) (lf 1957999))) (node (node (lf 918828891447050372) (lf 3187075) (lf 972885281718435862) (lf 918828891447050372)) (node (lf 11363716799950764785684) (lf 918821191039942686) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 9076798002144061571222) (lf 1135039059573309492) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69826975260727) (lf 85222217875478) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 118209782145159) (lf 1116987276527599660) (lf 134148203872304) (lf 118209782145159)) (node (lf 1007677) (lf 7527172394363048755240) (lf 1007677) (lf 1007677)) (node (lf 1585320401457348688) (lf 9371909865326282195008) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 114852565098911132447113276) (lf 129752774836272) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1368103) (lf 1144019869408149568) (lf 1368103) (lf 1368103)) (node (lf 175926223028284) (lf 1080973873275011116) (lf 175926223028284) (lf 175926223028284)) (node (lf 66527500509225) (lf 1144052852273938516) (lf 66527500509225) (lf 66527500509225)) (node (lf 3293453) (lf 1130538762238869612) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1006706695) (lf 3539287) (lf 1044953870336065550) (lf 1006706695)) (node (lf 1062952877763625100) (lf 9371720695450234617886) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1062970472097464516) (lf 9371954891426951331886) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040911023) (lf 698140415144149006) (lf 16040911023) (lf 16040911023))) (node (node (lf 96217938911371) (lf 774708756708950046) (lf 1098968476816900132) (lf 96217938911371)) (node (lf 9002857885867424759972) (lf 9371909846634584522782) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810643) (lf 9298059833138968330294) (lf 1810643) (lf 1810643)) (node (lf 135805995245751) (lf 90170355744804) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 156136825323532) (lf 1144009973803499566) (lf 1062977067757174888) (lf 156136825323532)) (node (lf 2056371) (lf 1080981569588084776) (lf 2056371) (lf 2056371)) (node (lf 1925351) (lf 131954817794120) (lf 1925351) (lf 1925351)) (node (lf 17114718399) (lf 129754721378412) (lf 17114718399) (lf 17114718399))) (node (node (lf 127005875364007) (lf 1117004865827602467) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681079912863791333380) (lf 9298122878036193493036) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136905372803273) (lf 9372081019704308629600) (lf 136905372803273) (lf 136905372803273)) (node (lf 3408159) (lf 101164196954120) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1122313) (lf 3228003) (lf 101165002522644) (lf 1122313)) (node (lf 131404458746023) (lf 810734799982854174) (lf 131404458746023) (lf 131404458746023)) (node (lf 184724396580936) (lf 7896071253637961613364) (lf 184724396580936) (lf 184724396580936)) (node (lf 2007157) (lf 1062934733740933134) (lf 2007157) (lf 2007157))) (node (node (lf 14161191059) (lf 1144003926154002462) (lf 9076843009546522525732) (lf 14161191059)) (node (lf 135802505339063) (lf 8264916056523206393896) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510321741) (lf 9298122883533751631926) (lf 6510321741) (lf 6510321741)) (node (lf 206716307144808) (lf 1107975678689460260) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 15033958558) (lf 864791194952532022) (lf 1108015258624950352) (lf 15033958558)) (node (lf 12953559221) (lf 8264925065921484406828) (lf 12953559221) (lf 12953559221)) (node (lf 7852564517) (lf 131955086229580) (lf 7852564517) (lf 7852564517)) (node (lf 16980517057) (lf 1098986071620747332) (lf 16980517057) (lf 16980517057))) (node (node (lf 57727649128457) (lf 139646433132611) (lf 57727649128457) (lf 57727649128457)) (node (lf 1892567) (lf 7896017207143898185774) (lf 1892567) (lf 1892567)) (node (lf 16040943787) (lf 85221278351368) (lf 16040943787) (lf 16040943787)) (node (lf 3244331) (lf 9076861008551869251592) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 972885281047347212) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 138554572243011) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 1080969475362652206) (lf 1663051) (lf 1663051)) (node (lf 139104396091565) (lf 698136016963354636) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3020005387) (lf 3178869) (lf 747680004737122326) (lf 3020005387)) (node (lf 92487031301390908245950482) (lf 7896071241543333707806) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1540295949585891350) (lf 1135006070466052148) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 1135043461982863540) (lf 138003206012948) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 2080563207) (lf 864785690951942188) (lf 107764488110128) (lf 2080563207)) (node (lf 136902151184567) (lf 7379517376979811090472) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843423) (lf 9298077853035035983936) (lf 1843423) (lf 1843423)) (node (lf 9187586568371679461560) (lf 1107976778201088038) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 125905692598437) (lf 963875884313002048) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575583) (lf 1080963977670213676) (lf 12953575583) (lf 12953575583)) (node (lf 16040927463) (lf 131955757334612) (lf 16040927463) (lf 16040927463)) (node (lf 3416479) (lf 138005085618292) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9463472261) (lf 3211601) (lf 9076536752677232869390) (lf 9463472261)) (node (lf 90673421238059478307651596) (lf 6420241643651337650206) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59929625468997) (lf 1008901980485746734) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194347) (lf 118757658820620) (lf 16175194347) (lf 16175194347))) (node (node (lf 1215988393071165446) (lf 3416479) (lf 747687701318516772) (lf 1215988393071165446)) (node (lf 134702322573477) (lf 9150503881753393463326) (lf 134702322573477) (lf 134702322573477)) (node (lf 136354006221000) (lf 7379562420672666271798) (lf 136354006221000) (lf 136354006221000)) (node (lf 65427854778423) (lf 85222218137622) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 963870385950048390) (lf 819750793317302307) (lf 1062977062656868400) (lf 963870385950048390)) (node (lf 11585104751533025017898) (lf 1080973873006575656) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 15101305049) (lf 9371954901322555981888) (lf 15101305049) (lf 15101305049)) (node (lf 16980484285) (lf 134150821412912) (lf 16980484285) (lf 16980484285))) (node (node (lf 56628540203047) (lf 1008916274136809507) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953575609) (lf 918828887621337132) (lf 12953575609) (lf 12953575609)) (node (lf 108807751456828358694338600) (lf 9371954913417183887446) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3375385) (lf 1130538762373087342) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2617368583) (lf 3473755) (lf 972859992816402452) (lf 2617368583)) (node (lf 34637904994319) (lf 7379481342685233922078) (lf 34637904994319) (lf 34637904994319)) (node (lf 8707854107422429315212) (lf 9298276001523035996206) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194349) (lf 1130494775464869902) (lf 16175194349) (lf 16175194349))) (node (node (lf 11745222791) (lf 864780749256523806) (lf 1044936279626416164) (lf 11745222791)) (node (lf 9002857885867424645268) (lf 9371954882630858309662) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1827027) (lf 8265060179407863906358) (lf 1827027) (lf 1827027)) (node (lf 135805189939383) (lf 882795697320525860) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1302559) (lf 918833290969448500) (lf 1108015263054217324) (lf 1302559)) (node (lf 9224227824150015983770) (lf 9298167911833444024360) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925283) (lf 8265105225299742343240) (lf 1925283) (lf 1925283)) (node (lf 17114833121) (lf 138005085356148) (lf 17114833121) (lf 17114833121))) (node (node (lf 8486322021408760414342) (lf 117658683621460) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 112713432342661) (lf 9298167914032467279916) (lf 112713432342661) (lf 112713432342661)) (node (lf 9150666052579048063176) (lf 9372081032898448162936) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3178789) (lf 101164197216264) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4899282953) (lf 3178857) (lf 118757188567060) (lf 4899282953)) (node (lf 1071952929991475342) (lf 9150395795362336374814) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7718232147) (lf 9298023803242437673012) (lf 7718232147) (lf 7718232147)) (node (lf 68727597867093) (lf 1107970730014720014) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1220629) (lf 810740302842593320) (lf 118758396264486) (lf 1220629)) (node (lf 100617327796375) (lf 6715398561528040243240) (lf 100617327796375) (lf 100617327796375)) (node (lf 761941) (lf 9298167919530025418806) (lf 761941) (lf 761941)) (node (lf 16712130793) (lf 101166211096614) (lf 16712130793) (lf 16712130793))) (node (node (lf 352291) (lf 963870386754863158) (lf 1108015265201700972) (lf 352291)) (node (lf 16980091061) (lf 9371729710346070769708) (lf 16980091061) (lf 16980091061)) (node (lf 15638241477) (lf 8265105227498765598796) (lf 15638241477) (lf 15638241477)) (node (lf 16711950529) (lf 14496784464) (lf 16711950529) (lf 16711950529))) (node (node (lf 128104447402149) (lf 1135024764781297750) (lf 128104447402149) (lf 128104447402149)) (node (lf 1646665) (lf 9297969756748374245422) (lf 1646665) (lf 1646665)) (node (lf 68726792478765) (lf 882790748243132424) (lf 68726792478765) (lf 68726792478765)) (node (lf 3359023) (lf 972858892767887372) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 729663413244969092) (lf 3473729) (lf 9076861010750892507148) (lf 729663413244969092)) (node (lf 11745452171) (lf 1144050655733727352) (lf 11745452171) (lf 11745452171)) (node (lf 1925323) (lf 7527172397661583638574) (lf 1925323) (lf 1925323)) (node (lf 130307497500845) (lf 738675560435449868) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5167751181) (lf 3162487) (lf 101165136478230) (lf 5167751181)) (node (lf 12282388627) (lf 9298023791147809767454) (lf 12282388627) (lf 12282388627)) (node (lf 16577667287) (lf 9150548929844295155764) (lf 16577667287) (lf 16577667287)) (node (lf 2023543) (lf 1071941933398343700) (lf 2023543) (lf 2023543))) (node (node (lf 5838921751) (lf 94568939421740) (lf 129754720993328) (lf 5838921751)) (node (lf 136901614280873) (lf 7379562412976084877352) (lf 136901614280873) (lf 136901614280873)) (node (lf 14967038111) (lf 131954280923200) (lf 14967038111) (lf 14967038111)) (node (lf 2072827) (lf 107762541953072) (lf 2072827) (lf 2072827))) (node (node (lf 99517413499013) (lf 131954281570368) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325175) (lf 864785692092792876) (lf 17114325175) (lf 17114325175)) (node (lf 16577847527) (lf 131956428505172) (lf 16577847527) (lf 16577847527)) (node (lf 3383707) (lf 1071984265065775208) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000375941) (lf 3375445) (lf 78070694674446) (lf 10000375941)) (node (lf 130303739125901) (lf 7379472335485979164702) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344237589254090412032012) (lf 1144009971320127534) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17114734831) (lf 1062934733606715404) (lf 17114734831) (lf 17114734831))) (node (node (lf 11745222795) (lf 3359103) (lf 8560036937906308562980) (lf 11745222795)) (node (lf 134702859493557) (lf 1008893184392724510) (lf 134702859493557) (lf 134702859493557)) (node (lf 761939) (lf 8265006136212335362102) (lf 761939) (lf 761939)) (node (lf 136905775538391) (lf 138003206029334) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 153933104447496) (lf 918829992434565166) (lf 118760410644548) (lf 153933104447496)) (node (lf 1548443) (lf 8265060171711282511912) (lf 1548443) (lf 1548443)) (node (lf 876645) (lf 9298276011418640646208) (lf 876645) (lf 876645)) (node (lf 69826975227967) (lf 107764488822852) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 88859811120682653817520134) (lf 112161125466188) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1581241) (lf 9298077842039919706156) (lf 1581241) (lf 1581241)) (node (lf 132506789404873) (lf 9298276023513268551766) (lf 132506789404873) (lf 132506789404873)) (node (lf 3522841) (lf 972859992011096072) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11208302727) (lf 3375457) (lf 747678905225494548) (lf 11208302727)) (node (lf 61026049810447) (lf 8264925058224903012382) (lf 61026049810447) (lf 61026049810447)) (node (lf 1958111) (lf 7379517383576880857140) (lf 1958111) (lf 1958111)) (node (lf 7986913395) (lf 882790748645785614) (lf 7986913395) (lf 7986913395))) (node (node (lf 1171593) (lf 86867056287774) (lf 8781532974780047196196) (lf 1171593)) (node (lf 65424633159703) (lf 9298275992726942973982) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728715) (lf 9371864823832450269238) (lf 1728715) (lf 1728715)) (node (lf 9150697582724241866934) (lf 1044925283906158628) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1288081174635470862) (lf 963869287243235380) (lf 1071975471724216388) (lf 1288081174635470862)) (node (lf 532541) (lf 1144046258022760488) (lf 532541) (lf 532541)) (node (lf 7315726437) (lf 9371954905720602493000) (lf 7315726437) (lf 7315726437)) (node (lf 17114800321) (lf 118760410406980) (lf 17114800321) (lf 17114800321))) (node (node (lf 22542605918217) (lf 16107462740) (lf 22542605918217) (lf 22542605918217)) (node (lf 1026932878649892996) (lf 1144046258291195948) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9150666052579047833768) (lf 1130481580922486792) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3309861) (lf 882780299124572168) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11342520453) (lf 3342697) (lf 9003056024455457079316) (lf 11342520453)) (node (lf 26941189365801) (lf 7379517371482252951582) (lf 26941189365801) (lf 26941189365801)) (node (lf 16309182611) (lf 9150485879449511854132) (lf 16309182611) (lf 16309182611)) (node (lf 68727329169461) (lf 747682760227078164) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 434197) (lf 918826693899681832) (lf 882806693175001126) (lf 434197)) (node (lf 135802505322647) (lf 783718699776720936) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101305037) (lf 9372080996614564446262) (lf 15101305037) (lf 15101305037)) (node (lf 136905775456441) (lf 91269867634726) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1400995) (lf 1135007172595253302) (lf 1400995) (lf 1400995)) (node (lf 4362592311) (lf 810742496564248620) (lf 4362592311) (lf 4362592311)) (node (lf 15906676901) (lf 9371909871923351961676) (lf 15906676901) (lf 15906676901)) (node (lf 1144052860462039232) (lf 129752774836304) (lf 1144052860462039232) (lf 1144052860462039232))) (node (node (lf 101716168319113) (lf 131956428505155) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874249) (lf 7527091332868290822190) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792233005) (lf 118757658787848) (lf 68726792233005) (lf 68726792233005)) (node (lf 3277107) (lf 828752500785184780) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359031) (lf 118756651433996) (lf 77978150488493595035746308)) (node (lf 1044936279962468516) (lf 1135030262339436640) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15638143177) (lf 9150404811357684154414) (lf 15638143177) (lf 15638143177)) (node (lf 139104127639757) (lf 1130533257969762312) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1006739467) (lf 3342701) (lf 828752501456273430) (lf 1006739467)) (node (lf 1369121227842879528) (lf 1080963976730689566) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 12544308438262509879316) (lf 1080976072835170356) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 139104664576181) (lf 138001058529300) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10000416900) (lf 1144006675268616232) (lf 972885282792177702) (lf 10000416900)) (node (lf 9076626847213796245654) (lf 9297942731852075089960) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510338135) (lf 9298059838636526469184) (lf 6510338135) (lf 6510338135)) (node (lf 136905641238745) (lf 1130531060959739942) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 88253503491431971867082756) (lf 900825483422752832) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228309023) (lf 9297969755648862617644) (lf 4228309023) (lf 4228309023)) (node (lf 1892455) (lf 1117024662674407500) (lf 1892455) (lf 1892455)) (node (lf 3187075) (lf 138005219033168) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 3195205) (lf 6125057700878335901710) (lf 4630585349)) (node (lf 24741897609229) (lf 7379454321087469649950) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551710789) (lf 7896125293534955274286) (lf 59928551710789) (lf 59928551710789)) (node (lf 9298240007368015970476) (lf 137998104920076) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 13758472325) (lf 3424633) (lf 118759605059606) (lf 13758472325)) (node (lf 64324987412517) (lf 9150485867354883948574) (lf 64324987412517) (lf 64324987412517)) (node (lf 16577716439) (lf 9298167918430513791028) (lf 16577716439) (lf 16577716439)) (node (lf 66528440279127) (lf 738675561106538518) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 100615985488007) (lf 131952939393068) (lf 14496170032) (lf 100615985488007)) (node (lf 1116998273120764072) (lf 9150449844055423057960) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1585320401457348688) (lf 1080981571198697536) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 68727329366077) (lf 16846094384) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8412490009117514285188) (lf 1135012670153392192) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1581121) (lf 9298023798844391161900) (lf 1581121) (lf 1581121)) (node (lf 1892519) (lf 138554572243028) (lf 1892519) (lf 1892519)) (node (lf 3326217) (lf 1130537662727225452) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221798021) (lf 3408215) (lf 972885281181564942) (lf 13221798021)) (node (lf 1062944631225090188) (lf 1080958479172468766) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306960629957) (lf 1080987067548958766) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943791) (lf 1130537656284774412) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745353871) (lf 3539327) (lf 1044925280483147812) (lf 11745353871)) (node (lf 134702859460757) (lf 1080981568916996126) (lf 134702859460757) (lf 134702859460757)) (node (lf 680011) (lf 900819986669961270) (lf 680011) (lf 680011)) (node (lf 136905775308983) (lf 1130534358420930582) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1269907) (lf 1116988376039227438) (lf 129756869099628) (lf 1269907)) (node (lf 2056383) (lf 1008898681950863400) (lf 2056383) (lf 2056383)) (node (lf 1925349) (lf 1080976074177347656) (lf 1925349) (lf 1925349)) (node (lf 115457101795695841518534718) (lf 16846094520) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 100616656707719) (lf 1008918477656555596) (lf 100616656707719) (lf 100616656707719)) (node (lf 46734412161093) (lf 8265105209906579554348) (lf 46734412161093) (lf 46734412161093)) (node (lf 136904835899593) (lf 1144046261780856928) (lf 136904835899593) (lf 136904835899593)) (node (lf 3490077) (lf 828753600028393480) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208417415) (lf 3539297) (lf 1062930883168043028) (lf 11208417415)) (node (lf 96218744414351) (lf 7084360459103108497438) (lf 96218744414351) (lf 96218744414351)) (node (lf 1513262256791060552) (lf 7379562419573154644020) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16577880275) (lf 138003205963790) (lf 16577880275) (lf 16577880275))) (node (node (lf 3422740499) (lf 1116979577060089886) (lf 1071975469576732708) (lf 3422740499)) (node (lf 11437512784544503480342) (lf 7379472340983537303592) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9224371956932425629850) (lf 1144014369366638646) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 206716307161204) (lf 1130534359360454692) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1581215) (lf 1135006070465912884) (lf 130856380121168) (lf 1581215)) (node (lf 499757) (lf 7527055302971760164908) (lf 499757) (lf 499757)) (node (lf 7315693637) (lf 9372081006510169096264) (lf 7315693637) (lf 7315693637)) (node (lf 16980582625) (lf 1130533261996294212) (lf 16980582625) (lf 16980582625))) (node (node (lf 26940786647049) (lf 138546787287107) (lf 26940786647049) (lf 26940786647049)) (node (lf 1646727) (lf 7084360467899201519662) (lf 1646727) (lf 1646727)) (node (lf 16040960235) (lf 1130493675550572552) (lf 16040960235) (lf 16040960235)) (node (lf 3309863) (lf 1071975467697684488) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 882806691430170636) (lf 1335429)) (node (lf 1044936279962452104) (lf 136355549307000) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 119310502109321) (lf 864786791604420654) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507057823949) (lf 1130537656016338952) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11476787339) (lf 3285391) (lf 8781388851895389683734) (lf 11476787339)) (node (lf 3691421747) (lf 7379562407478526738462) (lf 3691421747) (lf 3691421747)) (node (lf 1540295950055694418) (lf 1008905279020630068) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 139104664461493) (lf 137998642053140) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1237015) (lf 819749701120606252) (lf 1071975469710950438) (lf 1237015)) (node (lf 101717107974313) (lf 810740297540993064) (lf 101717107974313) (lf 101717107974313)) (node (lf 6376054815) (lf 8265060184905422045248) (lf 6376054815) (lf 6376054815)) (node (lf 16712016057) (lf 1130534359494672422) (lf 16712016057) (lf 16712016057))) (node (node (lf 88255274414894044026257412) (lf 105564055699520) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341855) (lf 7527091331768779194412) (lf 8523341855) (lf 8523341855)) (node (lf 7986864231) (lf 9372062994310682837068) (lf 7986864231) (lf 7986864231)) (node (lf 3293443) (lf 138004548747372) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483200005) (lf 3408201) (lf 8560027918612425900046) (lf 2483200005)) (node (lf 59926672416781) (lf 9150341752166807830558) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535388872717) (lf 9298077843139431333934) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438324271) (lf 1130511268005314572) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1171471) (lf 3219847) (lf 118757322784790) (lf 1171471)) (node (lf 11363716799950764670996) (lf 7896125284738862252062) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 123709622509769) (lf 1144046258828066868) (lf 123709622509769) (lf 123709622509769)) (node (lf 69826975162455) (lf 138001058545686) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 819742003734659206) (lf 1135001675037114412) (lf 127557845188656) (lf 819742003734659206)) (node (lf 516147) (lf 900812290088566824) (lf 516147) (lf 516147)) (node (lf 193520556818512) (lf 1080987068756918336) (lf 193520556818512) (lf 193520556818512)) (node (lf 16980549869) (lf 138004547862576) (lf 16980549869) (lf 16980549869))) (node (node (lf 30239724216359) (lf 1144019866924638272) (lf 30239724216359) (lf 30239724216359)) (node (lf 1441187619047702576) (lf 9150485875051465343020) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 13282196222757368004680) (lf 1080987070233313366) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3162383) (lf 1099009161364930670) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1543577607) (lf 3359067) (lf 1071975468100337678) (lf 1543577607)) (node (lf 1433647) (lf 6641611579735509680158) (lf 1433647) (lf 1433647)) (node (lf 990904631520952460) (lf 1117024660661141550) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114718383) (lf 738675560569667598) (lf 17114718383) (lf 17114718383))) (node (node (lf 11745222795) (lf 783715955963707422) (lf 1107975676205858852) (lf 11745222795)) (node (lf 9002857885867424759956) (lf 1080987066475216926) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810635) (lf 9371846809433940754486) (lf 1810635) (lf 1810635)) (node (lf 140204310323415) (lf 137999715532836) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 156136825651220) (lf 819754099167117364) (lf 1099005864776204392) (lf 156136825651220)) (node (lf 1400987) (lf 9371909852132142661672) (lf 1400987) (lf 1400987)) (node (lf 1990887) (lf 1117002666804412488) (lf 1990887) (lf 1990887)) (node (lf 9408965512754617893054) (lf 138004548485228) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6715398561535624495238) (lf 1117004865827602499) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 97926681115941660810297348) (lf 9371909854331165917228) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136905372803241) (lf 1135043461646352504) (lf 136905372803241) (lf 136905372803241)) (node (lf 3440927) (lf 118756382998536) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2751537159) (lf 3260771) (lf 118759605043220) (lf 2751537159)) (node (lf 131403384938639) (lf 7896017198347805163550) (lf 131403384938639) (lf 131403384938639)) (node (lf 1513262256791060552) (lf 8265006135112823734324) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 68727597867123) (lf 1130533258372415502) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12013723795) (lf 1144001175226966046) (lf 9076861023945032040484) (lf 12013723795)) (node (lf 101717107859607) (lf 1080958479843557416) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389402717) (lf 9371909859828724056118) (lf 8389402717) (lf 8389402717)) (node (lf 16712130805) (lf 1130538757407031332) (lf 16712130805) (lf 16712130805))) (node (node (lf 1335331) (lf 900819991971561526) (lf 1062977069904658536) (lf 1335331)) (node (lf 12953559213) (lf 1080959579623637036) (lf 12953559213) (lf 12953559213)) (node (lf 6778560549) (lf 1117004865827668044) (lf 6778560549) (lf 6778560549)) (node (lf 16980385985) (lf 1130537660042870852) (lf 16980385985) (lf 16980385985))) (node (node (lf 10920940892388331929636) (lf 1008923970718318659) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1761415) (lf 8264952088618760306734) (lf 1761415) (lf 1761415)) (node (lf 9224444023324234301610) (lf 137997836484616) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375405) (lf 6051171644292049518604) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204363) (lf 3375425) (lf 118756651696140) (lf 1204363)) (node (lf 11745468587) (lf 139654084190334) (lf 11745468587) (lf 11745468587)) (node (lf 1679563) (lf 9150449847353957941294) (lf 1679563) (lf 1679563)) (node (lf 132507057627309) (lf 698139315498287116) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5167489035) (lf 3195253) (lf 828753600967917590) (lf 5167489035)) (node (lf 12282405043) (lf 8265006123018195828766) (lf 12282405043) (lf 12282405043)) (node (lf 1540295950055694358) (lf 1144013269855010868) (lf 1540295950055694358) (lf 1540295950055694358)) (node (lf 1117027414004498612) (lf 1044920335634071572) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 3691241495) (lf 900814494413422636) (lf 12348686384) (lf 3691241495)) (node (lf 136901614297257) (lf 8264961092519480180776) (lf 136901614297257) (lf 136901614297257)) (node (lf 17114603743) (lf 9371864829330008408128) (lf 17114603743) (lf 17114603743)) (node (lf 2056315) (lf 1130538757541249062) (lf 2056315) (lf 2056315))) (node (node (lf 99517145063557) (lf 963875879145463872) (lf 99517145063557) (lf 99517145063557)) (node (lf 17114341567) (lf 9297978762848117375020) (lf 17114341567) (lf 17114341567)) (node (lf 16577798375) (lf 1117010363385823316) (lf 16577798375) (lf 16577798375)) (node (lf 3449251) (lf 138005219836022) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000343173) (lf 3244369) (lf 747675608838094862) (lf 10000343173)) (node (lf 90673421238057828838834188) (lf 6641602572536254922782) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 51132458639373) (lf 131953072963630) (lf 51132458639373) (lf 51132458639373)) (node (lf 132507192090799) (lf 138003205947404) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1215997189164187654) (lf 3441021) (lf 828753601907441700) (lf 1215997189164187654)) (node (lf 134702322573461) (lf 9298077834343338311710) (lf 134702322573461) (lf 134702322573461)) (node (lf 1117015867454570696) (lf 7527136373262611120182) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 113039213253971786519593014) (lf 137998776270870) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 963870386419851398) (lf 819750800632234030) (lf 1099005860212703280) (lf 963870386419851398)) (node (lf 1564861) (lf 9150485872852442087464) (lf 1564861) (lf 1564861)) (node (lf 1843421) (lf 1117024661869101120) (lf 1843421) (lf 1843421)) (node (lf 9335178535360133824700) (lf 138005084799024) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88858040197222780681601030) (lf 131954818441288) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1581247) (lf 8265060173910305767468) (lf 1581247) (lf 1581247)) (node (lf 13282196222757367775272) (lf 1117024663345496150) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3408153) (lf 972854494452875272) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2617434119) (lf 3490139) (lf 738671705970737172) (lf 2617434119)) (node (lf 61026184060943) (lf 7527055295275178770462) (lf 61026184060943) (lf 61026184060943)) (node (lf 1062970472097415308) (lf 9372062977818008420398) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175194345) (lf 85221681004558) (lf 16175194345) (lf 16175194345))) (node (node (lf 11745353871) (lf 864777994370547742) (lf 1062950678135930916) (lf 11745353871)) (node (lf 1499191) (lf 1117024659587399710) (lf 1499191) (lf 1499191)) (node (lf 1827019) (lf 1080976072969388086) (lf 1827019) (lf 1827019)) (node (lf 9372063017957968363734) (lf 1130511269615927332) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1288063580368977934) (lf 98966985932852) (lf 118760409792580) (lf 1288063580368977934)) (node (lf 1548349) (lf 9371954888128416448552) (lf 1548349) (lf 1548349)) (node (lf 1990819) (lf 1080987069293789256) (lf 1990819) (lf 1990819)) (node (lf 17114833089) (lf 138005219573878) (lf 17114833089) (lf 17114833089))) (node (node (lf 8486322024707295297670) (lf 117653516222531) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125907840311429) (lf 9371954890327439704108) (lf 125907840311429) (lf 125907840311429)) (node (lf 9150666052579048063144) (lf 698134917183275016) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3195173) (lf 118759604944904) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9740205152082650513412) (lf 3211625) (lf 1098959680724140052) (lf 9740205152082650513412)) (node (lf 1071961176664260750) (lf 9297969747952281223198) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102158438002440724053245970) (lf 9371810779537410097204) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727597867061) (lf 698140415546802196) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 172051) (lf 819747502097350696) (lf 1044926379994775590) (lf 172051)) (node (lf 135801968418983) (lf 7084333443002902364200) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369933) (lf 9371954895824997842998) (lf 8389369933) (lf 8389369933)) (node (lf 16712130777) (lf 138001058676774) (lf 16712130777) (lf 16712130777))) (node (node (lf 417827) (lf 1008906383028650038) (lf 9076861061328427384936) (lf 417827)) (node (lf 16980091053) (lf 6715425585324827770924) (lf 16980091053) (lf 16980091053)) (node (lf 15638241445) (lf 1080981572004003916) (lf 15638241445) (lf 15638241445)) (node (lf 16175079617) (lf 16846094416) (lf 16175079617) (lf 16175079617))) (node (node (lf 101716168335497) (lf 1135024762163740739) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729796874309) (lf 9371756733043346669614) (lf 57729796874309) (lf 57729796874309)) (node (lf 68726792429645) (lf 1130511267736879112) (lf 68726792429645) (lf 68726792429645)) (node (lf 3178801) (lf 828744804203675660) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1089541) (lf 3506497) (lf 828743704826249230) (lf 1089541)) (node (lf 15772016811) (lf 1144050653250650179) (lf 15772016811) (lf 15772016811)) (node (lf 1663115) (lf 8265042160611307880494) (lf 1663115) (lf 1663115)) (node (lf 139104127393965) (lf 1130493675819008012) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9887797121270128132100) (lf 3252619) (lf 118757322522646) (lf 9887797121270128132100)) (node (lf 16308953267) (lf 9371810767442782191646) (lf 16308953267) (lf 16308953267)) (node (lf 14564384919) (lf 9298122882434240004148) (lf 14564384919) (lf 14564384919)) (node (lf 69827109511283) (lf 1130534358286712852) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 47832447049751) (lf 963864884028997667) (lf 130854232637488) (lf 47832447049751)) (node (lf 136902151184553) (lf 7527136365566029725736) (lf 136902151184553) (lf 136902151184553)) (node (lf 2089183) (lf 1116998268757901376) (lf 2089183) (lf 2089183)) (node (lf 2089211) (lf 138001863180336) (lf 2089211) (lf 2089211))) (node (node (lf 125906229502117) (lf 131954280783936) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819226783) (lf 7896071249239915102252) (lf 12819226783) (lf 12819226783)) (node (lf 1958119) (lf 1117015860944044116) (lf 1958119) (lf 1958119)) (node (lf 3178761) (lf 1130534363923857512) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074117765) (lf 3391829) (lf 118756785651726) (lf 11074117765)) (node (lf 130304812884133) (lf 7527046288075924013086) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114947084) (lf 1080981569990737966) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203907735727) (lf 1130533258238197772) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1171595) (lf 3383707) (lf 8781397866791225835556) (lf 1171595)) (node (lf 101716973625493) (lf 131951999221790) (lf 101716973625493) (lf 101716973625493)) (node (lf 761931) (lf 1080969475899523126) (lf 761931) (lf 761931)) (node (lf 136905775538359) (lf 1044920335768289302) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 18790662164) (lf 963865988708352046) (lf 1062957276547874884) (lf 18790662164)) (node (lf 2056381) (lf 1080976072029863976) (lf 2056381) (lf 2056381)) (node (lf 876647) (lf 9372062987713613070400) (lf 876647) (lf 876647)) (node (lf 14093884496544902529118) (lf 138001864130628) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88859811120685952352403462) (lf 112155823800387) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 565315) (lf 9371864818334892130348) (lf 565315) (lf 565315)) (node (lf 132506789404841) (lf 9372062999808240975958) (lf 132506789404841) (lf 132506789404841)) (node (lf 3375389) (lf 738665108900970504) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1122439) (lf 3408225) (lf 9002758786880050085908) (lf 1122439)) (node (lf 34637770711055) (lf 1080959578684112926) (lf 34637770711055) (lf 34637770711055)) (node (lf 1826959) (lf 7527091336166825705524) (lf 1826959) (lf 1826959)) (node (lf 7852679219) (lf 1130511268139532302) (lf 7852679219) (lf 7852679219))) (node (node (lf 1155209) (lf 963859941058854942) (lf 9076680879959936892964) (lf 1155209)) (node (lf 11437260579116744491030) (lf 9372062969021915398174) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 2056403) (lf 1008906378532257846) (lf 2056403) (lf 2056403)) (node (lf 9372063017957162926262) (lf 1130531060825522212) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10671546511) (lf 1008905283517022260) (lf 1098997069488488516) (lf 10671546511)) (node (lf 8389140541) (lf 9372080988917983051816) (lf 8389140541) (lf 8389140541)) (node (lf 7852597349) (lf 1135039060915486792) (lf 7852597349) (lf 7852597349)) (node (lf 17114734817) (lf 138003206406212) (lf 17114734817) (lf 17114734817))) (node (node (lf 57727112241189) (lf 16106815555) (lf 57727112241189) (lf 57727112241189)) (node (lf 125357748953220) (lf 9298276000423524368428) (lf 125357748953220) (lf 125357748953220)) (node (lf 9150666052578913616040) (lf 698139315229851656) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3326245) (lf 972885280778911752) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13490004101) (lf 3178861) (lf 9003074038853966594068) (lf 13490004101)) (node (lf 35737416622125) (lf 7527091324072197799966) (lf 35737416622125) (lf 35737416622125)) (node (lf 133055269986450) (lf 9298059832039456702516) (lf 133055269986450) (lf 133055269986450)) (node (lf 112434676557187077582389332) (lf 1130494775867523092) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 696341) (lf 92369916166184) (lf 101166210482214) (lf 696341)) (node (lf 135801968320663) (lf 7895990182247599030312) (lf 135801968320663) (lf 135801968320663)) (node (lf 16980386013) (lf 900825484228100160) (lf 16980386013) (lf 16980386013)) (node (lf 136905775325369) (lf 137999850012710) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1466531) (lf 1135007169977540662) (lf 1466531) (lf 1466531)) (node (lf 4362592303) (lf 7896017206044386557996) (lf 4362592303) (lf 4362592303)) (node (lf 16443547845) (lf 1080987069562224716) (lf 16443547845) (lf 16443547845)) (node (lf 1144052859925168320) (lf 138004547862608) (lf 1144052859925168320) (lf 1144052859925168320))) (node (node (lf 128105521160357) (lf 1117015860944044067) (lf 128105521160357) (lf 128105521160357)) (node (lf 1477224663142137864) (lf 819750795330633774) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 13429788191944845590572) (lf 138003205914632) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3309875) (lf 7231862344203410636812) (lf 3309875) (lf 3309875)))))) (node (node (node (node (node (lf 1106053) (lf 3424567) (lf 1044912086343614476) (lf 1106053)) (node (lf 1044928033423917192) (lf 1135030259721961539) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14564270217) (lf 9297978763947629002798) (lf 14564270217) (lf 14564270217)) (node (lf 139104127639725) (lf 1071941932593037320) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 2885804043) (lf 3162479) (lf 7231862349700968775702) (lf 2885804043)) (node (lf 1369129474381430824) (lf 9150404802561591132190) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 12544308434414017740820) (lf 9150503893848021368884) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 139104933028069) (lf 882790749048438804) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12080816274) (lf 783720904101576748) (lf 118758396526630) (lf 12080816274)) (node (lf 9076653869361651826838) (lf 9371729708147047514152) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8523620447) (lf 9371846814931498893376) (lf 8523620447) (lf 8523620447)) (node (lf 136905641238713) (lf 1062940781927301158) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 88255274414894044227608610) (lf 918839882200645667) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8523341879) (lf 9371756731943835041836) (lf 8523341879) (lf 8523341879)) (node (lf 7449944167) (lf 1135039061183922252) (lf 7449944167) (lf 7449944167)) (node (lf 3195139) (lf 127557845606504) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409392645) (lf 3227973) (lf 738668407435853838) (lf 1409392645)) (node (lf 59926403964941) (lf 756691604454309918) (lf 59926403964941) (lf 59926403964941)) (node (lf 42336231399437) (lf 8265060175009817395246) (lf 42336231399437) (lf 42336231399437)) (node (lf 9298226494919463764140) (lf 101165472776204) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13758734477) (lf 3449251) (lf 1062950677196406806) (lf 13758734477)) (node (lf 64324987297813) (lf 9298059819944828796958) (lf 64324987297813) (lf 64324987297813)) (node (lf 14967038103) (lf 9371954894725486215220) (lf 14967038103) (lf 14967038103)) (node (lf 66528440148023) (lf 747682760361295894) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 118208171532423) (lf 131952938606636) (lf 129749620490288) (lf 118208171532423)) (node (lf 516157) (lf 9298023796645367906344) (lf 516157) (lf 516157)) (node (lf 1585320401457348688) (lf 9150548936441364922432) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14020088513050675216444) (lf 127553751547952) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 8412526037914533249156) (lf 1135012667535679552) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1441187619047702576) (lf 9371810775139363586092) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1908841) (lf 139654083887188) (lf 1908841) (lf 1908841)) (node (lf 3178765) (lf 1108015261108060268) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7231862348606289805445) (lf 3424599) (lf 118756785913870) (lf 7231862348606289805445)) (node (lf 1062952877763674252) (lf 9150359766565317345310) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 121509793800333) (lf 9150593962542034059310) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114718439) (lf 1107970729880502284) (lf 17114718439) (lf 17114718439))) (node (node (lf 1302671) (lf 136350381572163) (lf 1062939679261065252) (lf 1302671)) (node (lf 134702322458773) (lf 9150548917749667250206) (lf 134702322458773) (lf 134702322458773)) (node (lf 12765696389844770111562) (lf 8265042165009354391606) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 140204310421719) (lf 747687708499165220) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1269899) (lf 1135002774548742190) (lf 134154915610740) (lf 1269899)) (node (lf 1466539) (lf 1134999473396285480) (lf 1466539) (lf 1466539)) (node (lf 1990885) (lf 9150503904843137646664) (lf 1990885) (lf 1990885)) (node (lf 17114783983) (lf 127555698122856) (lf 17114783983) (lf 17114783983))) (node (node (lf 127005875314855) (lf 1008918473160097859) (lf 127005875314855) (lf 127005875314855)) (node (lf 42336097181701) (lf 1080981569856520236) (lf 42336097181701) (lf 42336097181701)) (node (lf 136904835899561) (lf 9298276029010826690656) (lf 136904835899561) (lf 136904835899561)) (node (lf 3522845) (lf 972868788104249352) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1237127) (lf 3162467) (lf 1098959680723877908) (lf 1237127)) (node (lf 131403384971431) (lf 7379508364282998194206) (lf 131403384971431) (lf 131403384971431)) (node (lf 184723389907016) (lf 7527136372163099492404) (lf 184723389907016) (lf 184723389907016)) (node (lf 16577880243) (lf 1044920335231418382) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659219) (lf 1134996726899245086) (lf 8707908128071660404772) (lf 10134659219)) (node (lf 135802102669491) (lf 7527046293573482151976) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810525) (lf 1080981570527608886) (lf 1810525) (lf 1810525)) (node (lf 1693419988264583272) (lf 1098968479434702884) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1843359) (lf 1144013272338382900) (lf 134154915053648) (lf 1843359)) (node (lf 8389107757) (lf 783720898799976492) (lf 8389107757) (lf 8389107757)) (node (lf 7315693605) (lf 963882476215369804) (lf 7315693605) (lf 7315693605)) (node (lf 16980582593) (lf 1071964473856475204) (lf 16980582593) (lf 16980582593))) (node (node (lf 57727649128485) (lf 139646433132579) (lf 57727649128485) (lf 57727649128485)) (node (lf 15503909065) (lf 7527082325669036064814) (lf 15503909065) (lf 15503909065)) (node (lf 15906726091) (lf 747682759421771784) (lf 15906726091) (lf 15906726091)) (node (lf 3326247) (lf 1098997065461956616) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138823) (lf 3506491) (lf 101164465651724) (lf 1138823)) (node (lf 1400875) (lf 136355548954691) (lf 1400875) (lf 1400875)) (node (lf 128107668906121) (lf 7896071250339426730030) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507057823917) (lf 1107970729612066824) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7453250302387237781643) (lf 3342703) (lf 9002749780780306956310) (lf 7453250302387237781643)) (node (lf 3557187603) (lf 7527136360068471586846) (lf 3557187603) (lf 3557187603)) (node (lf 1540282755446358038) (lf 131953475616820) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 1135043461982863588) (lf 118757658886164) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 2080563219) (lf 864785690750451747) (lf 8707908129171172032550) (lf 2080563219)) (node (lf 136901614297269) (lf 8264952085320225423400) (lf 136901614297269) (lf 136901614297269)) (node (lf 8523603999) (lf 1080976073640476736) (lf 8523603999) (lf 8523603999)) (node (lf 16711884985) (lf 1098969578946330662) (lf 16711884985) (lf 16711884985))) (node (node (lf 99517413531813) (lf 105558753960000) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575607) (lf 819749695819005996) (lf 12953575607) (lf 12953575607)) (node (lf 7449927719) (lf 9372081008709192351820) (lf 7449927719) (lf 7449927719)) (node (lf 3318163) (lf 130856380489838) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 3457357) (lf 8781388847497343172622) (lf 4630683653)) (node (lf 59926403915789) (lf 9297915704756752678942) (lf 59926403915789) (lf 59926403915789)) (node (lf 51132727140365) (lf 9371864819434403758126) (lf 51132727140365) (lf 51132727140365)) (node (lf 69826438291503) (lf 85221547048972) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 25840603750411) (lf 3375485) (lf 1044953870872936470) (lf 25840603750411)) (node (lf 101716973740197) (lf 8265060166213724373022) (lf 101716973740197) (lf 101716973740197)) (node (lf 123159866687688) (lf 9372062981116543303732) (lf 123159866687688) (lf 123159866687688)) (node (lf 69826975162423) (lf 882790749182656534) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 963857191810515078) (lf 1144008874291871788) (lf 129756868476976) (lf 963857191810515078)) (node (lf 1007679) (lf 7896107275837910876200) (lf 1007679) (lf 1007679)) (node (lf 193520556802128) (lf 9150593972437638709312) (lf 193520556802128) (lf 193520556802128)) (node (lf 16980549853) (lf 130852286480432) (lf 16980549853) (lf 16980549853))) (node (node (lf 56628003282983) (lf 918844286085726280) (lf 56628003282983) (lf 56628003282983)) (node (lf 175926223028272) (lf 9298059827641410191404) (lf 175926223028272) (lf 175926223028272)) (node (lf 13282196222757368004648) (lf 9150593984532266614870) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3211535) (lf 1130537662861443182) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2617319431) (lf 3391835) (lf 1108004265119367182) (lf 2617319431)) (node (lf 26941189316623) (lf 6715398556030482104350) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062962225558880396) (lf 1135039059170656302) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9372026984762366017710) (lf 1130493675953225742) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 96217938911367) (lf 810737553727979550) (lf 882806693040783396) (lf 96217938911367)) (node (lf 9002839869819446395028) (lf 9150593953745941037086) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056413) (lf 918834385179476022) (lf 2056413) (lf 2056413)) (node (lf 140204310323383) (lf 101166076878884) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 156136825651212) (lf 864790095440904244) (lf 1108013064030961768) (lf 156136825651212)) (node (lf 2056363) (lf 1080987067146305576) (lf 2056363) (lf 2056363)) (node (lf 1892515) (lf 1135017065582329928) (lf 1892515) (lf 1892515)) (node (lf 17114833145) (lf 130854233006190) (lf 17114833145) (lf 17114833145))) (node (node (lf 8486322024707362447522) (lf 1135019267223158860) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 97926681115943859833552900) (lf 1080987067414741036) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 132506789159081) (lf 1144050660901109880) (lf 132506789159081) (lf 132506789159081)) (node (lf 3490079) (lf 1044909887320358920) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4899020807) (lf 3309923) (lf 1062950677062189076) (lf 4899020807)) (node (lf 855780147877691534) (lf 8264952079822667284510) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1728595) (lf 1080969475765305396) (lf 1728595) (lf 1728595)) (node (lf 66528306159669) (lf 1071941932995690510) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 14161207443) (lf 774711505823563816) (lf 101166210220070) (lf 14161207443)) (node (lf 135802102669479) (lf 9371720700947792756776) (lf 135802102669479) (lf 135802102669479)) (node (lf 794717) (lf 1080987068085829686) (lf 794717) (lf 794717)) (node (lf 136905775554793) (lf 91269867372582) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 303139) (lf 918834384642424867) (lf 1071984269159415912) (lf 303139)) (node (lf 16980123837) (lf 9150368781461153497132) (lf 16980123837) (lf 16980123837)) (node (lf 15906709733) (lf 1135019264605585484) (lf 15906709733) (lf 15906709733)) (node (lf 16712081633) (lf 1107993270875504708) (lf 16712081633) (lf 16712081633))) (node (node (lf 101716168335525) (lf 131955757965398) (lf 101716168335525) (lf 101716168335525)) (node (lf 1892487) (lf 1080962878292787246) (lf 1892487) (lf 1892487)) (node (lf 1941613) (lf 101165472743432) (lf 1941613) (lf 1941613)) (node (lf 3457325) (lf 666609713886167052) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335435) (lf 3408193) (lf 1044953870201847820) (lf 1335435)) (node (lf 11611234443) (lf 1135043456478969976) (lf 11611234443) (lf 11611234443)) (node (lf 15772262603) (lf 9298023799943902789678) (lf 15772262603) (lf 15772262603)) (node (lf 139104127590605) (lf 1130484879725854732) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3020005381) (lf 3277173) (lf 972868789043773462) (lf 3020005381)) (node (lf 12148170899) (lf 1080969474288910366) (lf 12148170899) (lf 12148170899)) (node (lf 14564384979) (lf 8265105214304626065460) (lf 14564384979) (lf 14564384979)) (node (lf 1135041812513980596) (lf 1062934734143586324) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5838725143) (lf 900814488306475052) (lf 14497022000) (lf 5838725143)) (node (lf 106115288703145) (lf 1080963977401778216) (lf 106115288703145) (lf 106115288703145)) (node (lf 1827031) (lf 963875879145603136) (lf 1827031) (lf 1827031)) (node (lf 1024123) (lf 12349300784) (lf 1024123) (lf 1024123))) (node (node (lf 125906229469349) (lf 1008911880586788928) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819292335) (lf 9371765739143089799212) (lf 12819292335) (lf 12819292335)) (node (lf 1908967) (lf 1135024762163740756) (lf 1908967) (lf 1908967)) (node (lf 3514795) (lf 1062977065811017832) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074084997) (lf 3227987) (lf 972868788506902542) (lf 11074084997)) (node (lf 95119232770189) (lf 6715389548831227346974) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551661581) (lf 1116988373153251374) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194343) (lf 1044920335097200652) (lf 16175194343) (lf 16175194343))) (node (node (lf 1215997190170861574) (lf 3506557) (lf 7231871364596804927524) (lf 1215997190170861574)) (node (lf 103916265447589) (lf 9371864810638310735902) (lf 103916265447589) (lf 103916265447589)) (node (lf 136354476007624) (lf 864791189650931766) (lf 136354476007624) (lf 136354476007624)) (node (lf 113038991888536552793096246) (lf 118757658902550) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 7896026205551422750854) (lf 864786796906020910) (lf 1108015258624950320) (lf 7896026205551422750854)) (node (lf 1548467) (lf 9298059825442386935848) (lf 1548467) (lf 1548467)) (node (lf 1843417) (lf 1135039060378615872) (lf 1843417) (lf 1843417)) (node (lf 2089087) (lf 135250333057072) (lf 2089087) (lf 2089087))) (node (node (lf 88859811120685952419553314) (lf 1117002669690388552) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953559225) (lf 1080976072298299436) (lf 12953559225) (lf 12953559225)) (node (lf 13282196222757233557544) (lf 1135039061855010902) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3424537) (lf 972855593964519432) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9597689991) (lf 3539291) (lf 828752501322055700) (lf 9597689991)) (node (lf 25841409253391) (lf 783713202218582046) (lf 25841409253391) (lf 25841409253391)) (node (lf 1958091) (lf 9372080992216517935150) (lf 1958091) (lf 1958091)) (node (lf 16175177961) (lf 137998239137806) (lf 16175177961) (lf 16175177961))) (node (node (lf 9597722761) (lf 900809546275553310) (lf 972885282657959972) (lf 9597722761)) (node (lf 65424633258023) (lf 1135039058096914462) (lf 65424633258023) (lf 65424633258023)) (node (lf 2056415) (lf 9150503894947532996662) (lf 2056415) (lf 2056415)) (node (lf 9372063017957968363702) (lf 118758262923300) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1288081172555022350) (lf 98961684193332) (lf 1044953873959944260) (lf 1288081172555022350)) (node (lf 4362575925) (lf 1117024660258488360) (lf 4362575925) (lf 4362575925)) (node (lf 1089999768121016482) (lf 9150593976835685220424) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 17114800369) (lf 107762542051396) (lf 17114800369) (lf 17114800369))) (node (node (lf 1384489) (lf 123156241842260) (lf 1384489) (lf 1384489)) (node (lf 125358017413317) (lf 1117024660526923820) (lf 125358017413317) (lf 125358017413317)) (node (lf 8855486620552901755048) (lf 1130480481410842632) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3227941) (lf 1044936277747367944) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11342520455) (lf 3228009) (lf 1044953870738718740) (lf 11342520455)) (node (lf 1071961176664227982) (lf 9371756724247253647390) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309215443) (lf 8265042163909842763828) (lf 16309215443) (lf 16309215443)) (node (lf 66528306044981) (lf 738675560972320788) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 3556941843) (lf 864783498371137576) (lf 1062940778772693030) (lf 3556941843)) (node (lf 105015642742935) (lf 7379481348182792060968) (lf 105015642742935) (lf 105015642742935)) (node (lf 761933) (lf 1135039059707527222) (lf 761933) (lf 761933)) (node (lf 16712130745) (lf 882796796832153638) (lf 16712130745) (lf 16712130745))) (node (node (lf 1351843) (lf 131953610481718) (lf 9076870070726705397868) (lf 1351843)) (node (lf 1135012671898681516) (lf 7084360466799689891884) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 16443613413) (lf 9150548943038434689100) (lf 16443613413) (lf 16443613413)) (node (lf 1144052860462170336) (lf 127553751547984) (lf 1144052860462170336) (lf 1144052860462170336))) (node (node (lf 128105521160359) (lf 1144031964036055126) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535120437257) (lf 7084369475098456277038) (lf 44535120437257) (lf 44535120437257)) (node (lf 68726792429613) (lf 85221278613512) (lf 68726792429613) (lf 68726792429613)) (node (lf 3211569) (lf 6125057699778824273932) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 872488965) (lf 3522881) (lf 666610815545278478) (lf 872488965)) (node (lf 8633859947400709554314) (lf 1144052854756982908) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679437) (lf 1080973873409228846) (lf 1679437) (lf 1679437)) (node (lf 9298240007368016167116) (lf 747682759690207244) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 11610988683) (lf 3342711) (lf 1044917583901753366) (lf 11610988683)) (node (lf 16308920467) (lf 900806792530427934) (lf 16308920467) (lf 16308920467)) (node (lf 135804250415255) (lf 9371909858729212428340) (lf 135804250415255) (lf 135804250415255)) (node (lf 69827109511271) (lf 1098963531162615828) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 100615985488019) (lf 963864889196724268) (lf 135252279214128) (lf 100615985488019)) (node (lf 864792845495992488) (lf 864783493069537320) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1826975) (lf 1135012667535818816) (lf 1826975) (lf 1826975)) (node (lf 2056435) (lf 10402529328) (lf 2056435) (lf 2056435))) (node (node (lf 125905692565637) (lf 1116998268757737507) (lf 125905692565637) (lf 125905692565637)) (node (lf 17114325167) (lf 8265006130714777223212) (lf 17114325167) (lf 17114325167)) (node (lf 16040911015) (lf 1135030259721961556) (lf 16040911015) (lf 16040911015)) (node (lf 3211529) (lf 1130537662458789992) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221601413) (lf 3424597) (lf 101164599869454) (lf 13221601413)) (node (lf 130303739076749) (lf 774706002963824670) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939107644646129676) (lf 9150548926545760272430) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175194287) (lf 1071941932861472780) (lf 16175194287) (lf 16175194287))) (node (node (lf 10671480967) (lf 3408255) (lf 101166076002340) (lf 10671480967)) (node (lf 134702591025317) (lf 1116979577060229150) (lf 134702591025317) (lf 134702591025317)) (node (lf 778323) (lf 9150449851752004452406) (lf 778323) (lf 778323)) (node (lf 140204444672215) (lf 1130531059885998102) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 18790662152) (lf 1008901984982138926) (lf 14497022032) (lf 18790662152)) (node (lf 1564851) (lf 9150503887250951602216) (lf 1564851) (lf 1564851)) (node (lf 942183) (lf 9372081002112122585152) (lf 942183) (lf 942183)) (node (lf 14093884496544902529086) (lf 12349300816) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 100617059377319) (lf 963882481382768716) (lf 100617059377319) (lf 100617059377319)) (node (lf 614467) (lf 1008900880974118956) (lf 614467) (lf 614467)) (node (lf 136905372803301) (lf 9372081014206750490710) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391773) (lf 828752500516749320) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10134610055) (lf 3440993) (lf 101165002260500) (lf 10134610055)) (node (lf 61026049777679) (lf 9150368773764572102686) (lf 61026049777679) (lf 61026049777679)) (node (lf 1958031) (lf 8264961099116549947444) (lf 1958031) (lf 1958031)) (node (lf 7986896947) (lf 85221681266702) (lf 7986896947) (lf 7986896947))) (node (node (lf 9530605704) (lf 1008893184392585246) (lf 118758262308900) (lf 9530605704)) (node (lf 11437512784544503578662) (lf 9372080983420424912926) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728667) (lf 131953609834550) (lf 1728667) (lf 1728667)) (node (lf 9372058511608756486326) (lf 1062939682415673380) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12819095703) (lf 131953476263988) (lf 9076861041537218084932) (lf 12819095703)) (node (lf 4094074925) (lf 6641611587432091074604) (lf 4094074925) (lf 4094074925)) (node (lf 7047258181) (lf 1144046260170244168) (lf 7047258181) (lf 7047258181)) (node (lf 17114734785) (lf 1044942876092203076) (lf 17114734785) (lf 17114734785))) (node (node (lf 26940786663433) (lf 136350381572180) (lf 26940786663433) (lf 26940786663433)) (node (lf 125358017388676) (lf 9372062976718496792620) (lf 125358017388676) (lf 125358017388676)) (node (lf 1925227) (lf 698140414741495816) (lf 1925227) (lf 1925227)) (node (lf 3162407) (lf 118756383260680) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13490266249) (lf 3195245) (lf 9076861015148939018260) (lf 13490266249)) (node (lf 35737416622121) (lf 819741999237611550) (lf 35737416622121) (lf 35737416622121)) (node (lf 64327135043605) (lf 9371846808334429126708) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434528969722038816768052) (lf 85222083657748) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5704687637) (lf 1008898686447255592) (lf 118759605190694) (lf 5704687637)) (node (lf 7010591510958326464662) (lf 8264925063722461151272) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353229) (lf 8265042170506912530496) (lf 16980353229) (lf 16980353229)) (node (lf 16712114409) (lf 118758397141030) (lf 16712114409) (lf 16712114409))) (node (node (lf 1351717) (lf 1144014371850010678) (lf 1351717) (lf 1351717)) (node (lf 4362592287) (lf 8264952087519248678956) (lf 4362592287) (lf 4362592287)) (node (lf 16443547813) (lf 9150593979034708475980) (lf 16443547813) (lf 16443547813)) (node (lf 1144050660901912768) (lf 130852286480464) (lf 1144050660901912768) (lf 1144050660901912768))) (node (node (lf 128104447385737) (lf 1117015863829921888) (lf 128104447385737) (lf 128104447385737)) (node (lf 14564270277) (lf 7896026214343152943150) (lf 14564270277) (lf 14564270277)) (node (lf 13429720636300764741676) (lf 1044920334828765192) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3326259) (lf 972867688861040652) (lf 3326259) (lf 3326259)))))))
set_option maxRecDepth 524288 in
private def p38614 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ace2d192b2a5df008403a52ed8a6e4a3a92ec7a524ba16c2975d25d0f494b9e3269206a3fb13ec97344a5894a47f293bc06724ed22b622e84e49113019c25483f090d318c42a08889115a21a2974c04307b9482e283920a90ff22b443f52e7882a1392972c56908fe19fa971c0b50f5b22ac3d6488b913a222a970c22d0aca10dc96152df8fbe0a12919c17124654b7601a8080911f18c43f38813111d4b6e0ae812e901722f44058332a56b165c95a52d986e20b42950c17103be4a8296bc6610da94b562b785e50ca2188a969c17923954b4693c80b4913f1adc44f87e6a59f1b1418252cd86da0902919c1b9050e1f7e91987dea59715c42ec52c98a8e1b5295ec03f25794b1e1788322a58b105423052c38bc217fa93bc59724ed4b0629984b6a4ef101493b52bf8ade00fc20092bd88920f6a95dc4470886139295ac573256947f625084e485f3165420291fc85eb0bd417c8352a57310042eb489f9026227a414c8ad10d215020e9c17903a51e3e3c78828913722ac44d52b78b2e10042b985d8a54b15cc95252b58802174a959c2ef03a54ac61de802507994abe32b85d4a55b1984396868ea55715cc1ee52a98f7e1f2a91ec21d06a5209691e8824a54f05c42c882db03754a9602192a2a407166490152a388160f72950c24f03714a7e01d921690f721ec3f3529d8a6e12da94dc53709694a66003801102094a5e2a8864ea52b09440dc52938c424a462a8868ea457100c915528f896e0f84258528d8afa48b2945c2db0de121ee409887b0b5d1e8e42c87a2a513016404052878b420c1e02e83f0860b0c1419f8306a50b15c438285d8a50715c438385d8a5031a3c14c86288de305c4378527f806e49f602e8080a4f7031c09852798fc61ec644e87b0a4ef12741f852758016001c0965273800e04ba378c58b00aa06ea169c6610de21b6a167c2d3066e0b3a938c7190a0e0e343a0926fa30205628e5c069239504d609a8c7306ce2dda09ac35d06ae0d645c24131826a004409846b58b12157432d85ad10e622ac44d86b48d3305dc01e81a08d270dfc284920e8c531a642a386928c4b18a42a286248fdf22443f7526d8cea19e468f526b8422098a934c5810351499e330857d0d2107561cc839d03a949961cb82fea4c7155400d526181ce04ba92fc5430a8a193a92ec81310f5496e2bc91b8831305bc014822f031149660738108a4af1c7438d877a8dbb198434a46d98db2153436e525582f2494e2d181d4a4a30e448ec481186662084408524f85c22304403c8a7100d49362cd87470dad492e2c083de912b22b444a524982f6085c00d52478026155a3ecc7d9112f223444b5245852a0d4a921c043020949060bc859f0aad48fe40f879c8fab01d43ea923d915a1e7a91dc8770ff322743fc52398b6248de0dc9235903e21ca919c8ab0fe948c610a826ea45f120445a883f914e20fa916c40d245700e41ee46658aae1c7c33284e4a453164c2ea52278666205445e880a91630df41d4479391621e4c912c85d0a51488e1ad83aa914b22d437287958f2a22921e5c3bd0795488626884e30899487e0b78188a4331c7c90c521d877a157c1fa83caa4371ea43eb52198cc6139290bc0e70209483e9078528a42b0e1408a8158a3eb0df48fa52138e321a8439e521186ce17ec394520f875a042e43088631039041e083800b021548360bb80370afe0afc0fd81a68f13010c1ec4787800a1e243c3520b8a561d0c904c8bb10b51ede45387b6a40f0e7c3a652058ae60f5a901c17905da07dc0e952018b0e16d28ffc561031147f624d83f0a3f715c42ea51f9853a0d4a8fbc295060147d61ae83ac8e9b1c743a651f382ee011400d48998af211141eb48879156221a3c7c78f113139be7388e6f09c947c62c0804507b547be42c8828a3db22b43ea47dd85460c823c8c7910fb9023e0a3808ea3d713ec8eec41508991f268ee87c8a3d318ac13a479b8f921e6c42d852aa3cf1c740ea859f0b461d328f2c17903a9478e076812ca3c3039c09651df81aa09d28eec8bd10b5476e0c88240a3b3085413a51d7a38a14aa8eac1790b4a07528e9c8270f5322743d451d1a3a21d4c3ae8d86a3a335f43a88d809103227444051cf8cc21a3a8e6c8ad1049472e2d281d2a393216c421c8bd1085471e3df885ca38b461c42e484990c62122423c795108d470e41488590fb547061b691a6a37f200c45387c0a37b20944568874a37719d41b18726a373179431051b79006229c45a51b5842a09c22eec5430dad176e2ed85430bb946ce1d888b6a36302442f791a6a35f166c36b51ad871a29ea8d5c8bb115d468e1b091a2a35305ec0be8352a34f085412351a58e360dd430e8734a3131c5c8c451a38e2e13e433a8726a34346341d5519f902e1efe45987bea33b46341d4519b831e46661b88240900322cc4005197855e464a8cac295232708541b88352a32313e40a6518f81e604f28c6d187102d462e3cd884309212fe61be837b17f1462627c872690cf15f41ee481f91561f7a3ccc799103d1e163c288670a811fce45e87f2a30f22cc4585185902a460e45e87c8a303230c3e7c8630f9d22ee45e88baa2ff024412347c586e2090a3cbc8bb117a20521d8c7970f890ebe1d88327075d45f6277835b029914be284837f02b114b629784b90a5945ee2f6834d09c9) (ReplayFast.packedGroup 6 0x48022dbc569079906f6995887b037a22f48109025205a01542c5902703c222cc5978a250236059c0dd902b096a207c37085b6916722f40de902510f640b4813902100ee07842c58055250e49e4819902f2516094444887e30a7622ca45ec87b037a017493c83f10b0a421c45e90db266e4a6c84550dba1b64234512508ba186420687081e1217122f68459081117a07848414a25965e045c51250db965e046c5895087a10e4a6c1025087a1a206f443d805d24f20fc42c281d7117a421c06e91e721b642ec7fb90b7264a4a8401591bd2439436e02892d0a11b147c1cc8162a10f43440de887b00ba49e41f88585117a01442a1803907b6107c06e91e708ce20c440f90b92063093c0dc48bda1164204846805304be06e43f1881f111621cc976863090f722f443d932f204921ee0de88bd20424bd4868932b205a48e402e92870b1600e49469033010240c416d86e303ae157443d86f0917b4cbc45e4005800a02d27fec085211d22f697a81bd21a2017494388a724f20fc42c2908700a2484404080390066484c7fe808521b6097c45e90eb07ea437286dd0e907ea436a908d0d1037a4bd402e9287114e49e41f88585210e01442a181d701ba48b49088ffd010a484c847c24f2375421e843908b210242448468039251a014c12f8081211e075c2ae86e310f606e297ad2f5265f016c45552f5a5ea434245ec2db11794bd6997803900ba0fc4040858503ae037497a533f8caa174a99ec5950dde4b5a99dc17900354ce614d80f0a66f434c85a81e1217d4cd623f8d40a66714e41e540058f620012843d08b07ea421a998c835104d4cbe02e88a721ae0fd487045b790e616d62db85390b694cb62bc9306a657017445353298a42058a993c419011d4c8e21683ca837b016445381bca633209c85ec83508cd06f68689319001600e40199323037a01641f888ab24f21614097813302a60e6428f846104ee105485e902d1fda40a48129027085a078459550bda64e4ca499290bd2166095460d5329a656078412790d926524002995d0c921823fe412f9329885a306a993d1e7165602dc99241bd80b248e47fe808507e222ac2c2921300a604bc099815305aa02cc90887b1049e1f8c0de53259fee10b485b532380f64c62990d1bd254148d691a92a0a63f433c2168ffa9ffb40041fa8ffca63b4a842af802f10ea47341e651e7a04e42cc8648ff900a6479a98dc41d08c14c6602c80dd0102075c45583f10b0a4bd429b84aea5eb430c81590b900a64b4612781b90fc61ec405a80851ffd4ab6029824f0b1606e2950c55f0b6149e62ce83f0a4971b8c2d75239a05a0fd48145213a1760fd485b5211a18a0fd486040b780a6093c0dc9279016d4806216921c8e0b15e41ed46f98b8e1be438286690aad47fe1cb8300a3cf021412f91bb816a49e40dc517b8b3e074245ed2d1037922ce4458630915716941f848a78b2e0fc244ec4ef0a5122462c59238911b162c9004871808a492a35ac6e30d6921be0bc91e690db1c848bd486b80964bd2431c04f25412186371914290b305bc8ff48578e2e4842429c50b24251cae38b872a830f05bc0c3418d82de06320c2c16f0309062e0b7818a87930ef41e443cf877a0f3a0dec171037906d60b881b4837305c40dc41b782e206da39fc7190e7d1d1638c87448e831c643a0473d8e321cf2428c71723751c9e38b87268e531c5c39447438e321d0a410c6ed25591f4641087d08f8f20843e347bb90421eea409c86310c11ee643187b88fd7204c3f547a590261e923c6c8590f191eae42c87aa905f224441747e991221fa2401c8a710051ffe45987fe8ff722cc3fd480d917a2032402c8bd10091e2e446878a842722741094835913a20d23c1c8ab0f0515064388540909f21bc2a0484d90da150241cc86b0a81131e42b84c6906f2144263480f90a6131a406c84d098d1ffe42784c688eb20e423a47fd906e11d2199c80f06651fee406833285271ff414947eb8ffe0a4a3c5c7fb0525084e3f58212800b1e2c00247838f0600123c6c78d00094a4e3968577252507560bc81d4a4d305dc93441898ace0622078c14501e119a638f8668843f05ec10f41d182f207420e7c179039d06a60bb81a8834f05dc0d341a382ee068a0d2c177034907360bc81cc8bdb1c842f642a182fa0a820d0c1770341058e0a181628e6b1c6c39a518986d24622973c51d25cd22262d08888a407019490151d580d247528d2c4ff23494c5e1a38341060102e605c801aa62b14ec318531383ea472a15ac2b506a5092e1518106848b091419c824aa623133423053098c7e196242ac4c706664c2442a530f810a02d291cc1e124714bfe2c492ff25154c36203849b250d4c2e2f2861ea57b15e495e5195872e4652984c863101d48de02d81f525651f9e40987e6a40307840b8920104a248da983c41508a14bde2cd92f6a47305c41289238a60b48d42d853038072103494453018a32481a97fd2350b654bf617786fd06454ace0bc92b2a5371c3c94d483d916620f297dd19f074d0b4e2d182ef05a54be60b8825f03710f361de83cc837705c40dd52f78e8e1b52929c06502f20bf492952ad8aee4ab2976c53b0b61472e0bc91caa1bf033400d50d1a1be4bb438790d0a52b05c494a52eda5da437a8e5c2ed23954bd62c592a0a5e7157c978c5870b61)) (q (ReplayFast.packedGroup 6 0x1d29bfd37f0f3a207c8bb93030f4e3fac9c09111009e02d489b5381a6fe1e8c43c936922ee020c8ba858726064a842d8915f0ab21574022917922a60afc0f781a6a39707bc8e5537fa6e642c49b4853b203645dc04191750b0e4c0c3d38feb26f34de4024804f222245ac816915f22e64df624e83ff11554de69b487a71fd614ec80d801f260601d29b9d3690f4e3fac29d901b003e4c0c026807522a64de4876808322ea1e7c8e6853b203645ac43d915f008a1e9c7f5917726064da402693730aba45e42ac879d103e0afc0d381ef226e02d4888537b8b0201141ee53798f4e3fac02693690a76406c8bb808322ea4c0c2b09372a6ef21e49bac7a300e94dce00f858724bb497403a5369810645d424cc7a726ba3faa24bc499092e139229dc08322ea1e9c7f5853b26bb0fec8b552ff883e0f2a29dd2ff26061e9c7f580d920a2012c03a80d920a245dc04191750b0e4c0c3ce87a3110e21e489b853b0b614d6e0f79152a6ab097c22a52ffa2d6020c8ba801d0f4e3fac01190ed004a457c010907f25fe45e42ae91770b0e4c0c2d88877106a119c20f91f126970ffc8b952ff8b020b1c1ef80a703514bb6021886681071e9c7f58083009a013c97f90b08107020c9ad48ad84520a12041d16b0f4e3fac4568083003a008c01290ed22be15d420083dc915b1e9c7f583f726e5020e8b593030f4e3fac03a879f0f42473441a88ad0106406a456c8ad0082010c876932322bd22b64568466a52b07cc97648ad883e10b48af87ad8ae64d2a174c459115902d62c792948107036489b930322ee1e9c7f59051009609548a9936f26ea207c3d69369222216640fb80b50106021480d806925a607441748275042a4d5401d80ab083e45ac9ae807508ce20d43d05355a0a2454c3d38feb22ee44dc9ba881f26d244449019354a6eb454c9b787a71fd6012c981879d00ea4d4483f934f26e7457c9b8d2a522e54d3e3d3934f1fd54dbe3d38feb003a008c01090ed20fe4db60fe857526d70af40d353698b1e218a9b3c5710dfe174a9b2c41f26c715b41e553578b1e007c9ab53238ada4c8a9b0c4170bd94d7e14a8302a6bb1e9c7f583f307ee457c01f92aaa6b74d4483f53598b1e013c9abc25f00ea4d3691f81b8a6074c0c9a691750f4e3fac89b81df03ca44448a990ed240601049aad0e921614d4e2cb8711080a17629a8c7a71fd604e4858927722e54d3e1fb916aa69b1e9c7f581eb226d4d2e20083daa63f16940e853038f4e3fac98190ed03ca44da981c7a71fd6454c981911103be44da981c1d70f4e3fac89b81eb22ea15d490181a721620af4874c13920fd1e9e06e87a703ae454c0fa9111226e4c0c8588055040245d42c581fb21da406c014822910b21f4c40f903120a243a40dc47a78f4e45aa93ec40701011e9e8b987a70072103493e47a7a0364c0c858915f077a00ac216931f01b64144042805100ba4c0c858901b226e4b74040907f006e0384876816f04521e0c3d3809ca63f101c8b95303a03645cc9a5930322be4c7c1f9840f22d640948ba531fa03645cc9a5930322be44dc944803721da091498f822922d610b42278ae6a697454c89b81d703f608040fa90ed22ea44442b0822926921f4c3eb881f0ff24ab482890e9050946f61e591bd0b613ff60298ffca69300a4114921e906f20fc41b53478afe069a91dc285247616d29a2c03701014d0e1b891a6a683029c227533f80b60202997c57503494c968f688750b614c86415879103154c7e0f381d922ea4bfe888920322a54bd62c9933ea1d3094487452ed8b3215d4971c1d303a2069c8ca81a4a5a316040d3529b8682091a949c5810349484e01b81a0a3cf145c962517ba3da062a874c45f22ed22ce2c588b288ab162c0f181b8889f113c2668454a1b3169406481d0a19f185432c508f84da167c8f2508b84da45ea816d32110f540a61cc830288cb11ec33380f0837b11940de902a9fdb054c0b541bd88ca06f42069029081e40b486883f301ba40947f6446588ca06f42d3908ea11317a485b50018a521ffc42e453b8a76484a7fbc579117b11241ef4833852a0b22418c5a303a111960de8407037a43447fb846503ea016c06e85a523960744126908b211e3ffc844808510f60144971882288cb3fdc45e92d300b616940e88397049a06f4201817907e6434403e80dd219e3b7476d90d9218a4004015842d23a6439c418845704ce1914326863f011e006c14d835307721ccc3be852323d6119430f88330ab247341e54831a1d2119c4198831239a221c1e5853b0a7218c2867c1bd07e64344867931f23ce3fea91cc21d0aad134e26984db08c148d60ea9200a45b21d42d6521384aa18c2908c54b0c3d480628f8162876f0aec1db8324a17717ac85bc08b043d423e203840921c1409643d842d26313fde7fb902521a206f481383f30812100c81690290b1607849508875239a21ec06e8fec9fef06f41f990d1211e102420190bb01ba42dc9928ff723cf119c998887aa3a71594042802b045a02748e983caa11f06f40298407081203747ff90e1218602142c581e1211d43ae291816aa1bb164c2b786510ba9436e215921ca117101c20190d6a10f1bfc9495033882a112a817c39b06a540863df917c965f156c2d64a258abe4bfa45ec07f037922ce91a92ac837b4cbc0de487b8056) (q (ReplayFast.packedGroup 6 0x6c0bb85491dbe08a40ec88ef285e0f6c7b1543389c6134422843db89c61344a19845107b550ce2018401040d50be19d834d048e05dc76f8e3b0452138c26883c308a650bc48c5431828a051c99d542f885a3dea992c1e7264a2162a16c145028e241c00d542b8456386aa14c147028a47cc71580370082375470a83f9263a11fc721857f1c4e07bc0d15427822e055a0d1c2bf0345509604d814ea84718043068556a84313b48d08728a83f0dec16e83ab283b201c40c541b82f605e4137541989de4e22a0bc121024e006aa0ac5070e3213bc3ff5413843609d2a08c6850d1a155aa07c50726964824294540d8a0a141c695534b870e4d2aa05d1c70a51502626d84d50955501e0ad94058f9214a2a01c39307421dfaa00c1bf04e54ff62388484898b0d6413e93fc88431314210848284ef1934139c277068209ca9ffc0c90c7e09d28ebc6bf25cd215e27591d710ad4ff61088232a7f706fc9fcd31704e14fde3cc84c6a7eb1a8c65953f38f2e1d029f8c6750cf2353a9f7c62b03560e4413853ed89da21429f5c47901e14fa644488ab06014f569ea88b4a7cf0e342878742a7cb0a3416e53e386be060415653e1883a023a9ccc0f327314a5e2a692968447088c15453df914a46228f4c0ad23d14f762bd81a2a7b706fc13847f18fe20ec40a8534b8a0e4d2a9ecc4f510ad46de33d91b6a7af18fc0648460a7ab20fc24253d3883a02f404753d1839249929e7c78d109d4f3630786030aad4e9e28593a6a7970e043a053c991724d729e3c3630cf61c9a9e2d17909214efe05193bea7870854064864d073e09d29e0c18f05914efe04f801aa77b063c10153bb852a0b329dcc4d508a14ede2bc83dc8dcf1a6c2d386e6a33b467439353b58d36043418241c5838a0bfa9a7c50f269d4ae627886e525721c9a1d4c3a9231a1ca29d9c4db08a146de1b191b70e4d4ec640387cc839f167c0e753af91761d0a87ac1db21e94eb60e480c104dd4eae3e38840a7531e6445453a78d421d029d2c2410af6069a9d1c36909f217bc39453a1831e4e7c3968242a73f063c165539d8cf21b929cdc3eb0aad4e6633582cca72f03cc167539580c2006a9a2c1fb26894e4e30a80a7048d4e460649250a71f0b04314538d80ce47829c5d18102b54e2607d814ca36f46dc155537985a24dc61a38242a6df02440a8536d89e219cc393535d8ce64622460c79511814d6e3588740a6a3046c170534f870e4d2e3518740854b0a9411a532b8202054295cc795116904ee8b9813aa2f3212446151758afe068a8b9c7bf0f6945ae12082190c3d457e0218704a2a701040d05137821a1a6c181511181362912876c1bf04dd43a62ba81a2a11f15b49a4508b8aea41fe01b81a4a0a310249954feb8ae64ae2397c5710e5d215623888549f531f549a448678a7206e2431c061211d097601187d52709020e12e845f01051fb62c587a78ac216c2397c5930caa1bfc2ea45b788fe16da24cc061211509763d38feb0932444483f825d03b6219c02090ec84bb1cbc3d38feb20a2012c12e915f004a01d43ce881f093244443f69031226d1fb68a9872f0f4e3fac828804b04ba457c01280750f3e47b483f8499222214e42c5917522d6092c876472f84ba4d3c8af425da0fe126488887a71fd641440258fa90086218c4339173254a45d487490ed00461cbc2b080230b16012c3cf879d23da207c42c818b10d611540dd828d06be095c12e880b0fda08ca874d07f008645cc2c0901a90cf41fc24c91110f4e3fac0ed81e321da454c9b6917490c743a48ba907f0086218c43391790aba126488887a71fd6078c828801f00960f742c090ed26961e7c397534b8f4e3fac00f91ed0495218e1f9849922221e9c7f5905121d245d42c581e327021e7440f8863226d43a69b8907ea16300f40d2507fa0fe4d448ba9137093244443d38feb03c60084828804b255a1f943d1872fa6ba01d224cc7a71fd612648ba9153240642c4874849922ea454c89b87a71fd645ac87681e50e5d45ae020936c8e5f12648ba915303ee4dbc39787a71fd64144025916b0fb61e8c03a83f30bb61c448b9516b81061cbc24c917522a645ac8bc856b26de092e125818aa45300f406f516b8ae207dc38392289f57019417681d29f4f01042bf82c7034d126624c87a71fd64144025913703d63e9c8af802500ea1e8c43c916b0b6a1b843d0883508d6148c94791729f4f020c03487a71f563e9c8b983ff1156115c24b80df088e497601f83d8a0370ffc1ee472f8f4e3fac828804b24ba4de4397935b203600fc9a5917307fe0f629bfc57d07bd4d2e9ad901b0e5e110c223934b00d23eac7d3937f11554d6e24c91370f4e3fac00f81d700ea1e7c8f6935b270b15849a4472f83ae1e9c7f5915f07f200942af80750f3e1e8c8e691ed10f20f342da915f0abe169c397935ba6b643b2397c6e10f4e3fac8af802503ae062c151867922f218a43978769270a4e1e9478410a70b01a40418fab1f4e22ac22b937f892e45ca9bcc0830caa45d29b9c63f03a14976041863f24b94da640b83aaa6071fe4142525d8106167c03481d0a2ef158492e453b8bd6087a041d1772606020c8ba936926fe43b429d856125e114ee9b990b126d214ec80d9177010645d42c393030f4e3fac43c87a326f14e0e2b08587264a4d229c0c01f0096) (ReplayFast.packedGroup 6 0x22141ed8ec11ec638ec00e94291dbe01049428f9703d60fe4735845f1f42161c8168f7a9cd722141ed8ec11ec6007471d94291dbe01049428f9707f207ac73593810f3e473443d8f7aa50b3a5c09c92851f1550a60f2908f0fb647bca1493231ef550a61fb8f7a9d8300e40218e031d2e3e2c09c8ec126e705140a1932f893a04ba942d2771d8122161ed833b069a091c4429455250a515c2688039006a138c2299429045a4cbc21b8bb301fa3a3a997c0391eb54a1619d834d048e0f6c442945528a650a427184d10072114c9b9932f007200d4743822d287201ec57381e700fa4a147af537389a2138c01c8453006a00dc116843728b239dc5db807b15ce076473d859f26e5516607e8bb2a50b00dc01a945b0b265164942545b86760d24168944aa8b300d401b833b06920804164944aa85300746ea8039006e00d4715942b1c36516471b8593285238cc20792850402389aa14ce151c3638ac19d8349285151660f388590fb647bc86d8e2ea6334c641e55457a8a62212a2ac88500d6514e22f80dea8a30f2ca27c82500e9513623f8bb2a3a710dc8e9544780d6037a441c88323de0f2a442c34d06862214a19c0c904e950a672182d108fe0a9c5bd532fa65e011401c8de2a65f37cc01b8ed29d4b3abc79d8b6585da49d251ec0431cee249e0a2814302723b3c75282ed025922161ed833b069a091c997942b147a22144938de328522d943ef8ec696cb4cbc442892728522d9419d834d048e0f6c51e942b286616948f2944703ee3b3aa24c509280d511e00e8de3041a3b6c1768ea5009a511c03a83f902723b4c0218e76a88f156c2f0879f10fe17fc21890d0a867512457654299bc6075ca1b81eb03a2166476d4927910a4cbc49381d7286e07940f381d10b3237fa493c56716ca221419d834d048e0f6c9978a3d0bc250ac0c487d7110217fc2188df716ca0cec1a6824707b64cbc51e85e12856159c0c487d7110217fc21887f90fb60a141288efb287205bca1583db003a0cec1a6824700863a2c2d281d12852025449383f308024e0c7bb4927924e2eac07a806f0f1950a632c81f71e7d2d96442833b069a091c1ed932f147a50ac00e8e1b1baa159c0f2921f0fa6207c5b294291c3e013c05a54299c36159c00e81e5243e47b443a94291c6e07dc71354298b0e16c41fc8e2b1c66010c9be8e6f9c2a04e470c4b6586760d34123943315da512470f488586760d3412383db265e28f4a1588851c362d940eb81e703b238dc99d8e1e96cb159c01c85e1003a39bc90f488589a2138c1ed803908a60cec1a68247265e28f42f0942b110a2d942b381891cdf1f5c44094390bfd2d9601c8ed3086e01ec57348858072075c4428ed3086e2d945db825128923b1a442c1d70072079c0ec8885086e3d7c99d8ef6910b07642b381d7006a178400e85ff176e22143c89449031a03ec73d4a3da856138c2688e3f1dc639bc51e8e070072114c7b3843715ce079c0ec9428947b39bc71f801d09c613440f281890fae1ea451e8e9b0086114c7b3843715cd28f671f84e309a228f2737c5671c7e007427184d103ae06243eb87db0f5247bca2380390086381c74d8a3d88a23dfc21884e3028a136426884df02862d9451e809d015e39bc09c8f8f1d86127496d54479c7e00747b3843707960f3ca238e07006a03f474d544787ee3dfa997c3db06760d3412384e3028a13440a391f3006e0104229932f1ece38fc7038e9b086e08b4a238195289703ec5bc544795ce077c0f594299e163e6c99dc59903a14cbe26884e3028e05148f9845307b600dc00e833b069a091c2f0933b288e37549978e1f03a216142cc8e3703d650a2997c1df265d511e1169447086e15949708b65176e220c12891ef079651246f383f71df551260e885990cb1511e1168df328664c7c77b543384a2077c570533b808200dc0a3814523e600740eb8195267608b4a198df3288e3bdc3efc2510b1e013c14287df0371511e0a3814523e607bc79d543b89360c0aa19c22d086e15949708b6516f2220c12891ef07960f3c0808e7b1bba07cc1fc8e94a677075c2f080371baa4cbc70f81f31c6e161ca14532f84a2163c027888f03710f6ea2283da9e0f01d497592a087b70f6c19d834d048e05141a18147265e50cc783933b04e13c1ea158145028e50b4a23943b1f42094499d8f06a87750b4a1d8145028e10c47bf825126763beaa23d42d028a051c71f82512676387aa15d447285638eaa23c229045a3b7aa18d43104aa093c785543189c6136426884df1ca250be1288e6ea65f0cec1a6824709c61344795932f1c450f6e19d834d048e138c26883db1e56388ca22932f88a23b2c117943b08623c7a1edd44506860cec1a682472862117c137942f028a051c99783db0035510e77b824f1cb54cbe70f8e131c36093c115942c87b750bc116833b069a091ca179431265e23bc2a484e309a21144a1d83db28714cbea1884e309a24cbc2289442a88b05140a3943ea65f075c70f81d903c2386c9978e36a88705140a3822d287650e421891f31df607648685441a47e01d2a1fc177003550f61bf83aaa87705140a38919003550e6a1c8431085638aaa1cce2f086e3d5aa1bd43703b207946f354379d8e077c6f15435a86a079c0f08ec6a86b3b6c0ec8f02a85f0cec1a68247286205140a38e3b1e0e)))) (q (q (ReplayFast.packedGroup 6 0x13c03a879d0f42207c41a80b51efe3d9c21684669dbf3b7c0a3814502ee006c0208f639cf604e475392771dfd3b7e00f8edf1df63bdc763908f1e67470c9914edf803e013c03a879f0f3a47b440f80b51dc6423c7b340f784963b3c001834d028a0cec0a391f308020904a2980f7009e3b7a07bc147028a47cc07b8edf9d8e08a432b8baa81ef007c03a87a1106a1e7440f879f23da051c0a291f302e202d47718229030a245c48a801b00863a6c07b8787012a119c7bf4ecf84ba092c71b8dff1eee3c0c76794531f353b3e02781df003e05140a38251016a1f8c3f287f90f460a1403a822907ee3b6c8f98f5e9d872d9475e4eb3803e00947154e6b83ca3b3a70cd21b01393506011801f1c3528f60f2908e87b7164c1ed47a9883e0f5a12ed45304ba05140a387a923e626d64da83f907f63d5a4dacdf707ea37ca3d4c25d0496050c3d48dd51bc608a40f393850fae37ec3fc8289074a14dc0b547a9828a051c0f583f907f63d5c7b98e2f1efe434411493850fae1fe414282511df605e49be801b1d66010c09c8e8a8df33a6c09c8ec288a73e3c9798f5a84bb092c37c81eb04ba38cc70c8e1b0ac2008c3d487a310f216c42c394531c7d0976a2984e309a2051c0a2825d23e6113412586f908a6169c4da8a3d1eb610442168d44947b092c37c8f3304b926d60a3814523e63dcc76f8f5684bb092c37c89b51cd609724dac24b0df2114c0f585a7028a051c76b90d128a63b8c2c3902d1da60ffc4da8b33003628f410344538df2000c12584530b4e138c0a284d1028e3d8c7b9825d1dae05dc8f9801b1eb611342088041085a3504747425d83d609749c1804b1f1e117c7314f638006092c37c8453028639ac7b1853702d60eec7674f638006092c37c84530ca63cce0a2814702ee47cc00d80411dbe3a1c757d37302723aba795c5510c4d3b7e0f58f2b10ea473476f887b02724dcc7594f2ba5e640947bf4edf828a051c0bb91f300360104745887b1d0d39ae0f5825d2706012c02693731d86117c725445383d638cc70c8e1b0ac2008c3d487a310f239ac2d88e2b0b0e16241ff8e3f08a6126c93c4e6b83d64bcc3298e3e8f5301d402687a89c3305140a381770036010470a81390f534dcc70c46f98df237cc6ea90251bed1e0e0f393848df337541258003069a051419d814723e609046f1822903ce4e0c70385e50ca61be2169c49b05a51be62bc8145028e188c5d5892507a6006a229c1eb1c8e3bac12e938300963ec422f8e7288171794920424b849639ac2058f270df237ac0f484531d96010473f46f98496075c3c18e6b08163c9c00184e3069a0cec26c834309a200e401b82411d96077477785a503a203249ff86f908c1114e0f481e31d963c5c77791cb08a5092e2058f271cd6092c3d48deb07f63c7a3d4c0391e360fd478f424b88163c9c7358b0d003a388c1258039006e00d478d8ecb1cfe3c7c43d882b0f2203ec0c5424b88163c9c7358b0d0f0600747918deb0f5201d41258f16961b157c2b08f1b008a3b2a125c79f23da473400e8b0d1e6e1bf476f8f1b0496010473f85b71e66198415f869484970074765824b008d3b7e00e804500863b2c73f818b05460a9c36e8f32961b1e8c43c85890b61224e0cd82408f5305140a1804f009a3bbc755849d026e0bb478b47839cd600742058f271c46000c1a6833b0ab2150c2bc857b0aee3c6c12087831126011c7938deb07f23b2c3d487db04951ea68f787a891273ccc7658f1b06760d2401a8e7f05a211fc153807b16191e0e765816f1e360ef4799801d06760d240a181d703d2077478b8deb1dde00d491b8fab1cfe0b4479b8eab08fe0a9c32d86e301c22dec53592e50126044c3c188929cd739ac7914ec1828a051c9314e6b88163c9c0018145028e006c0bb81791d963bbc2c581dd1cd60ffc9db4e978a6e0eec0b54e6b9e3e388c78d8e3b87ea40b2701c87b104e20d421683f508cd102e0a281470816006c791833b069a05dc12085530816000c2b784e309a24a8c22686570c451ea69918f1e8817000c20581d71e4615bc3d44d4181fa35023d4d3531e2d103e2a5862688173c8c2cb840b1e360074711840f006a01046f58ecb0f523c7a442c7910a811ea61fb9323105649dc3d28eab0e23013403a46f98bca1134311440f9cfe103c01b8e031bd5103e20580030ade011c20783db0cae000a205c0030ade3c8c20585970cae0f6e38585d2879f00342b7834909be062632885e50ba61be42eb400387b622141e78f1b008a00e47658deb1e46000c0eb81e903b63c9c78b8eef0ae6102c38885990bb1000e1ed88851e56388c1e78f1b1e460114765822f007237ac00e81890fae1f6c3d487a31c763c9c78f843107f6027400180749c77102c27184d108a24812701d27708a704e475543cf910a388c79583db079e08bc7658f23008239fc01b8deb028a050c09c932f1d550f3e26884e30786114c4428e231e5610dc1ed833b069a091c1e780411e2e380c73f82bf2895380e73f944d1e650f3e26884e30786114c4428e231e5610dc2b283db06760d3412383cf008e3c5c08382c117661cd47998bbb0ce62ee43878f22879f3b2c00e80351cfe03ec0c687db23de03f41e74885910a0cec1a6824707b63b047b18e6b1c0600dc01a8e972856134427184531c763dec21694589cd7) (ReplayFast.packedGroup 6 0x409636883088f1f1e3c9724feb8af608fc0d24fa1820a0b427cdc05d1f2f03740014f8b806a04127bdc145028e05e4034801a9e971c3495a4e979e963e2c0a18e968fab15b401887d5243d3cfe2c783f503ba40b2799c25f0b1e46ea783c1db07f6162c8bb4ef38a1e056a767d33107953ace02094449cdf156c0f185b09c8f26d47838f569c873c7c7bf80b51df538de27c83690e5138ae8c283aa9c4f01a498f4e1b8006386c02e80de9c37030c0014e159c2a3bbc0f58f029c2b077c0f18f269c27138c26c84609bef143c9a791812429375606180de9a83093c5704ae9800622b40618dd8947b094496f80b4831315bc009834909be164c0c448ad815a037a443c42710191bee2b785d6849700c42b68df7211d03de2c58ffc800703dc00188ad1c2635041258f7703f2221a125c0f7115a05e40a28147147a350412588ad1c2a03dc0bc8eb31eae138c268844d069a0cec1208dd521a2079c37d8ae700fa2b941e28ae89c2b03dc4568d4103ea3cfa6a0c0f7115a05e40a281471cde35026fbd1c3079535061258e1b000622b407b81791d66384c2cf888703a238541a681450676051c00d80370482389c81280371a8237dc03e8ae49c4f0fd431f8d411bee2bb270dc003115a138c26880f702f23acc2268e13110e092c70a834d028a0cec0a38f5f085a006c01b803504823b6c74a822928b138564568e1300063b3c70a88871c6d385612588ad1c263b3c2cf81d1049a03dc0bc8145028e28f40bc8eb31c560fd40a281470036386c0f381791d6638ac018855f006a385471392b31c8e1624950931d10ea21dc23f91ed0ff2390c719818b050e1c2415183a506493b3e07b88ad03ea389a709c0f7115a384c0bc8145028e39be03d801a9c5f1e0c70fd3030fad384e456834d06861fd26fbcf5f03ce3b4a6eace2f045243426a0cdf71c5522b66ea833b069a350412088ad01ee092c0018e131c3e50c47378ebd04523b3c3c187db23de3bcc43d94429de73acc32989249d9f399c1278f029d7b3b1c1278e4c9cdf15bc73792d49c3f384c1a1834d04de0cec6a0824101ee387c2a48907013624ec737d22b2441387e456824b1c260d0c1a6826f0676350412080f70006138c0a284d1028e3acc2268e1f003639bca1a8ebd04523b4c1fa8eda9d7b01ec5704e6f89c613647374eb3828a051c01c801a9c3f092c1a1834d04de0cec6a0824101ee000c271814509b213440a3844d0036387ca1a8e6fa5aa118270fc07d00f62bda709c34d0676350412088ad01ee092c00184e3028a136426881471c3e384c70d81d908c23acc00d8039089a38ac73792d5116638da759c00309b2138c07b88ad06860d341378d411c36092c70f81d91c26093c230833b04821524478807f127248ac737c4e309a2113471592d507ea38da71fc63f04e137de1148ed29a8303dc0a281471a81375606d80f6915b03dc0a28147115a35060bb8a3d806e006a456cefb1c5e03dc125834d06760d0c12090d10452076406d826f1cbe093c570807b28591bee0a2814711de006a340c0c901bd0f6e2e985d70e1a080a12ec56f0ca20f6a07bc25d01ee1a046ff86fb028e05140bc801b00863a5409c8ebd26fa3e1a37dc24b04ba1a047bb8dff1c6e051c0a280f702f2006c00e8f5f0df63b6c0208e95115a04e475e48ad828e05140bc801b003a38dc7bb86fb1db6472c7a346fb87ee3ccc51e4681828e051407b81790036000c1a6833b0692137c2b786fb0bca1944920888703e60904311862124420f4c95a88ab0d761a0433448878ade179492086510b4a138c268834909be4b4c7f590dd0d7a113433486810c3d177e0bc81f70bbd1fd698f90d904e91ea67ad83f71ee51c1e12086248df3169437c80c923c91bee07b84d909c6118406491d5263e07dc7a186f986860d2417c9277060503de125834d028a0d0c0a38ecf01ee37546f386f928a609c470382510b1e1bec8f98de3005208a414287f70fea47b44439315243d1bee6f38df71baa138c1a184d1069211346f9842d1bf60be493b8e0f0612377c16d8bfa8df303dc76780030ade075c6f793531bf5177e2b7834909be179486e85570e0e1bec33440f780063b3c2b7824b01ee075c0ef8ef326a63bfa07bc24b1d9e165c27184d101ee387c02785df0df2113475980750f3a207c05a8e3f1ef6101471946f98bbe03dc70f804f049605140a391f328a6350471f8075247e02d22efc0f71c5e3b3c1fb8e2b1c664a9493b8e6e81ef3b3c2cb80f70bbe1be477f92a524ee39ec09c8ea68df303dc76785970bbe514c001856f0f523e3c95292770df11ea6027833b069a051c0a291f304820fcc00f824b0686050c31582510b1e02d413887e10fc647b441a88ad24660e940b585230f5211a2456c147028a47cc8688229030a50b407d80431d15177e1f9824b0006138c268844d1ef63e5c7cd804f04a202d43f087e323da1fe42ef88ad07ee28f486848ad915a3b4a2efc04f016a1f8c445858f04a205140a381770036195c1f9856f0bae064431185df0c613e6e77d83f71ded3e5e7bf83f71ecd3dee001856f069a051419d81470bca194431185d71dbf09040c8943e81ef092c7678597000615bc271834d028a0cec268834909be051c07b844d1dbe179432886230c3e09040bb801b0aae064486e86810de619a276fc01f1dbe)) (q (ReplayFast.packedGroup 6 0x22f43fa8f571c860094a2048bd828e3b8c7b380230faa01d4110879f015647349b247f5828e1fd411080ab083e21ac05a90bd0fc521ae7638ef70046513c9b147f5947a3b1c3ea8ef68d730d2426f86b926ce19a23d8c3cb2386487a17ccf2310d60fcc17c80631caa177c7bd8eef009e0b4c70a8e9703123cbc785825f0fc61ec43fa930f1c451fd695f87f51e3521ae17c80631caa177c7bd8eef009e0b4c70a8e971e4610140c48f2f26ae3c2c71187e524364dd217cc5df1ef60b4c74b8145028e000c00d92bf1e361fd417c8f228df3107c91f42f99dde0d0c1a482f924ee101479b83091d560b6c4b645df800e000c01f85df1e361be43fac3f71e3d1be62ef82d31d2e1be43fa8f168df3177c0038003003a0b4c70a8e971dde1be4797935901b2395237cc597000e000c1a683430df2117c13747f58b3207dc84747dd81b2000a36ec0c904dd0f3e2c983ce8bbf001c00182d31d2e138c26c85970bbe1b7420283cf0fb51b762cb803b007e001c36e803f0f52013c01e801d1c2a3a5c03a879f0f3a473440f80b50fba0f2c76b8f8f083e1f5411092d48fbb00f470a8e970a7215b40dc8ee3049a1be6006856f0bca19442ab91770c3e02a431045df9d2e0b4c3ee86f90bbe3d0a3d2c657210d177e00385971d2e0d341a181f70bbe1fd237cc597000e15bc27184d9080a0f3c3d286f908c11f761698007000600ec7b147db81b211823d2c1f726a51b767438eaf1eb50b4e0358e971c360b4c1f992bd136a0b4c70d8e9707e64af47af83f71eed0b4e16987db1e06013c70d8f270dba3d7c0128e151d2e051c3ee800700c61e9473380751db61e7c3ce823f239a207c0559031083e4cca3eec2d31c3605140a387dd1db620ae0bb803d00351f7670d87db05a63c0c70a804f0dba3d7c01280750f3e47b48e6856d0f4a0f340c5803b01fe3a523edc2d302863dec3ed8f47009a3b0a3edc2d31c361b747af8f7b007a3b6c2b6803b1d2a01a40128e1500ea1e7c8e691ed124e0f323d2c6dd1ebe15b40128e15028e01d43ea879f0442473497f80aa8dbb3a5c229c579007e22f2169ce1b1d2e051c1698453003a00940119221015608fc868445385a6386c22986dd10563dec01f8f568dbb386c22986dd1ef600fc01d87a48dbb0b4c3ed8e15028a051c36e91f321a23dfc78f8efb0ac21e423edce15009201a40318f1f0fba3bea229c45305a61f6c415cefb009e3c7c70a845f0fbb397ca20886a8fb7114c1e182d31c2a1b723c8c04f11211b760358f7f0b0e3bec0278e4688a7386c7bd803b05a63a2c70a8e1b0abe0b4c229879f239a47b41e680691ef600f42af892688a73dec01d803d0abe2d9403a845308be4bcc7bf44538096397a169ce1b1c2a3fdc3ed8007007e00ec01e8e6b161a1b7422f87a50abe2d9497992a10b6a3b8c74d85890dc23ec47a782ef24aa0934169882710561fe43c8828703160e943ee42d3a5e616dc7d682d308a52d96003814310ea21e48e691ed0f460f3403a804d124e39d45b28e80924f4a1449347a582863a1c09c8ea48dbb00fc01e803b1c2a3a5c36e8ed31d0e396c2b0804b00ea1e7c3d191ed10f2062c2d882a70b12161c7b58f6f1cf63d9a36ec007007a00ec70a86dd028620ac8e687a510ea01d4950804b009a16247258e7305fa49d236ece150dba1e7c03a804b009a392c9b98e628dbb157c1e68e1523da1b7443c87a300ea012c72692851c911b768f6855f079a385474b92a10b6a16243708e7f1cee3a8c0c582a30cf23a7c2bb86dc9cff3854950858925e647b42af83cd1d2e16dc9428ee31dd63b9c73dc5e50cc215dc9204b0d9c363fdc3ed803f007a00ec70a8ecb1e362c3473f80d91caa012c03a879f239a47b494283cc9cd71f6c0038ff71c2a39ac03a804f009a3a9c9b98efe9cd7386c3ed803d007600fc0068ff71c2a1e8c43c92631cd6013c7834e6b8f4621e43cf91cd1c2a3a5c77b8e6b1cf617942ce85b725423c3c2c485771e2619842ab52639da63b1c8f7c55f0fdb162c2d847db9fee386c70a8e97028a051c7bd87db083e11243f692a300ea1e7c3ce91cd103e498c90e8ed31dee05dc435801b00c647ba951c145028e0124027801b02ee3b1a3f6ce1b1fee1f6c7bd8e15254a3a5c224841f1c2a1e7c3d191cd10f248743f68ef68fb73dec7fb8e1b1c2a051c0558221254621643ed87a3254b01d4027804b01b23942951ce97028e02ac11f82211ef638547658ec7009e162c51e80751dc61e743d1881f10f221ac95092a49fef386c0358e97003a009401180211ef63fdc95152a588be47ba951ced31d0e15ec7f5823f03520af4105528581fe062a931c41f08923c7c90e8f1aa437051c90d523f844202aa910c4491ead47be0a38e5b23de393290dc01d004a008c78d8ecb23df112411f80aaa2ef45dc8ddc34909be1cb433451778bca1d1c329864e9e17163c05a81b904be3952735cf031e164bcc77b4e1b80d637540014e159d2e075c70d8e6b1c2a45dc7f58069000545de8bb8f2703d23b2a8bbc1eb03ca3b6a735ce1b1f36075c5748deb1bfe3fac0f38de29c37075c7358feb1c35437634186689fd700f47f54e6b9f36075c81685991cd6423c6f74e6b9f3640b40eb90dd1d9639ac2cc908f8ade423a86ec5990ade075c0f28f17211f1c34957502da86e3bbc76581db1bd5) (q (ReplayFast.packedGroup 6 0x1e02069c0d321bd49960a282972325495627c836924aa0532846c0cf2119498e33992b8a4ab46cc8c444c5898a48fe3f787c289ab135476d523987a2113a910c68f0595486e03281d0a4171a3c1664f339e6621aa8e1c37f1c5621aa8d6c47f2639465e2f28242a2ef0dc41a382b1048121be929886f00c213628a4c86310de01940b15147823604f2876c0910df13b1e30d8ec69f1f0d1c19c834d1f1d43661a3833905954236065801aa1170a64334478f8f1e16da843c2cb059a01040d250319242155a3dcc7b9103940a61cf901b81aa47627fbc6bf260117b620d85ec9f630a5c00d4fad8cd60b427d4c7b7027d3c0e3678f02882f105c20c821e9f3700fc2084f8fa35248e41a94f5f86fa3d7a7bfd19f075d3dde3dd88a89edf4ec41714f6b86463d9e0c782069ec70f7c2084f5f86f630027abc39f23b13d3e14c83529e8f151c2a186da849309241684f4386a646a410c85569e270dc47894f3b80ca21ba79bc19d04893cce8c283a69e5f00fc1ef4f27802a04ca791c21506e200748cb82409e37023410f4f1783360912789c243055f0abc1a94f0f8a420e843a64f0b8cfe225c4264f078c92155a781c6c90aad3bfe10c93609df71b049734ef78f320eaa777c63d0b9e1962775c37f02b53b9e1cc83529dc7063c3d282c89db708642f64ed7823a14340ac4ed386e2063c3d282d09d97065c1064ec787a2160a361c5570d7a072c1804249868e09222f4c5e906a51af635e86c30aad3b0e14582cc9d7b18cc31b85569d5f0a548144eab82fe0832753c18f04193a9628b84609d470dc40ce8e9f842a090a74dc6350c72155a74ac1e51f513a2e38c920a9cdf014c79944bd8b1639ba210c4bd08413a1e1ae94209bbb10546ee4e818b0e2cba12ec55d04b939fe28694269cf70d849c44e7786e24e7a73ac1e7270539ce03490d89cd7017c96d4e67809e4d521dbc703076d398e02990308ffb0f043fe4475878211d2149c17505251fae0ba87ea8f1705d43c5421382e6084a70ac3651c29381e2878e069bd70e1c6f54e5f8a264b1237cc3690df1396e27d93069cab00c49b141a38afe068a728c4f1278d16de01785b69c9b010c80d4e4b83c24ab2724d1490dc6451a6f1c51f1bc511162bd84449c8f15f42024e43808a4a4a719c1ff211522ae03488aa9c4701149344e1b871a460c45d850f1c0e056434d810d0955385627b94249c2713dc1d5919f2849383e2778e0b86c214a48e394189c0f0e343a04dff86d213e43df9187029a4e648c44df389e203f41b4814c9bdf06fc9324deb8a164d6a6f3c6bd0d86508a6f1c39d01aa058a6efc5070a513776996844c9bb30a5c3cf4b658a3a0e84063874d11121362586d1d70f012ba6282889c936b38d471984e4924f04a484648bd91761cfc16b880a91670d0419a824290d7143408b815890cf105427f861d08a11fd61c391ac8fab14a43d8d2090e811ea61cb90ec8f4b0d1c19b818f04851e7e138827501124e523cec37126e20b2a3cdc35d26d91be627c814e8d73053c3e388b90e51177e02193b68ad31e6c0ad44d987424ca2222c03d047e06a2220c441088a1392172c57708150b8e172832d05c511560278454880b010c1ef43cf828a051c41542d389361b6212ec5890dc616ca0dcd30503710076169801d1f3637ea0c4c56d0bbd00767cd801c826f029c30f401d9d2e0b4c70a818907e60ffc6f984051bfe157c09b8f7b003a2ba401d8ddd007a378c2b48e0b04ba381c979887523da062c6f782a30e121cb4314425d85a62ba470a8189026e3dec052814500d205e49df8e9707e60ffc6f984051bfe157c00e803b1bba00f46f185691c1615dc2f286530c4504de1ff8df3080a37fc2af8deb07e6379c2c588b325423764439881f08be018c6f3858b07e637ac0a281431c0e22441288055036e0f846ef82d5026d06261698ae901b20b4c74b81891bfe138c26c825d08c106261698ae91d2e4af44da82d315d23a5c35c8dff01b2138c26c8189079e11820c4cdd91bd6138c1a6814509b20d0c0a38f7b1bce09bc12789390036062423046b985a63a5c57492bd1be637ac70a86b91ef6379c06c88b31bb11ae62af80070d7221d497985b11c0e162493c849b1c1d1ae68f691cd0abe007401d803d079a37749428de28bbf00c43d845698b6e0a9c99043db81ba080a17cc0310ada487a169c5df05a63a5c271834d09b20d0c7bd82f90006018c13786b908c10be606c82f907e63a5c95e82d30b2e15bc70986510ba61c2c3d442f99c3603642ef8f7b05f2013c0258e5085f30d0c2ef8f7b069a09bc17c8147028a15a400d81771d82386c1698e97257e38543fa865107b6396c77b8ed3049e008c49c88f100ea0f842e8879d103e4bdc81885911edd0f6e0bb82d31d2e4afc2ef8f7b05f2385401280750f3e1e748e6881f0df20f6c20f936307963af443343db9c2a177c7bd82d31d2e4afc0bb86f9004a01d43ce881f06860d34137859705f215bc0358147015608841ed87d507c23af447881b9036a17442c882d50db63baa37cc1471d8e21ac37c87d48ad3386c1698e97257e177c7bd82f91c2a0d341a181470092018c13786b928621fd47f5823f03fa02ac20f8f3b004a01d43cf879d239a207c3d28025079614e42b481b91e1d1ae600985970ade1794328864f0aae0f9435c85d28feb) (ReplayFast.packedGroup 6 0x33d2991c117027909e631582788cef0e6c991466f8cde19dc2a05521820219e4155551f8b2e155aa8ec4ff0c224c1aa8dc10720bd52a61a394a8aa33174410553f9872e06fc18895190f9e230c70393e70d3618ac9fc551986220e342878ef302b202b408695178f520d1c6f754898c7e5002134d4890f810236134808caa2b1ef43e0880b1006088aa89c30103560982a7fd4ff29f9493e1c386b1249e37aaa88c0fb0555543e19c931eaa0f09042bd9506aa1b0724137550b85e609baa84c29b06a53d5e3268f56aa0f00dc0d35505a30622ec89b834723d1540e10a91b1117e1f2c8f4413b81f604eaa80d2d1048953fe3e388b9234553f627c8e7aa9f70d842798101029946de27c8101236d53e640b9330a3630da427c87bf230e46c28f4c38d23d153de3de8e7aa9eb39445df4ed7870a3b5a8d8c6f923621ca2a51c39d294553ce3df814ca5a3011496854f18f82200c15454ef8ae21a42a76c20f101553ae12d880aa9d346fc15554e7a31213e4a72c8b7076239ea395c4f906d21cac37c54e3848e090c01e9346a9c3079c0f28fd6a9bf00f401d82c89e0f4f3c40a46438c863c1aa6ec5cf0419536e1b994750e69536690b94aca9af0dcca0894d5859a010416554d3806a080aa68c50f071a0562779c38d1de5533e01c844e8f731ee409f5185875646149a754cd8c7e4b12a65cf0f05e21362a64c5fb1af9531e29080d5298b10543268460a72f19ac9cb54c38aea15c416754bf81aa52faa60c62b015a09caa5fc63f04e552f69698272a97715442a586daa97315dc31054859976521469954b7a5b61d0aa54c74729514f8610d93e0a96b05ec0bc8270a7a307249e8805f04e55276069949ca96714643a654b1a23642fc1179002a7634ec416e538ba7ce0e34287938aa95f07a47e554ad859252040d254ab838609ca361c2950d161a0c361523d8e4248f2a54c2670601529e322864b0aad526e07382cca85b22eca168719070a460c45d8ef3293602b4405820f04e95296092811f0035528e06a8de30a765286032826ea93f0b2c0209216a93b09cca0981c90035526e1c3850f1c0e0b640ac4f4f8e3e3d3aa4cc03b007a0b3a29dc27504de167c0e9408d811a14eaa4bc4a909b1525620a863b08c14d463539350a92711e42725491845e42faa47c797291b0d641d6548b8f9a52263db813ca90f4864347539b88c2106c9cd535587324d524e2c9c50035521668c8d230a161ac46f5847102364f12858d48121620b22a41c41708a144de287838d230622ec89b5481859215fc166547f87320c02a3ec41b08c151ee0338132a8ab1054230863328a907161cc81c49dcf0a547735479a30639faa25c415289551de43a85aea8eb0b2c2bd9086a8e70b2c166804128e303ac082546f89fe184439a546d802a0412a35d3a711861f3c43553cf9176381a91fd23f046506ce1c083ac836306cc0d893ce84b30e0c45d880504b2202aa34c51b02c5519e3608302a8cb0eb48cf8fcea8c746348c45353852a4d4aa30c4f301fa1222a2fc0fd2729517634586831d79516e28f92c4a8b30e0c1c58cf4846348fc118472b8f8e1caaa2bc38907162b4aa2ac4610c6e155ca11944b8afa112a9e3c593278d50de8cf83aaa2e71904a1b50f5a2e605027e7c4f328953f0e7e190c521ea3f3a7e1cfc303c607a4859544f824a047c924544d89e60d6ca25c0fd02990ace1a382b30485511635186e49e271c6c1b88f130486134415f87349f873ef40ee8fc2a88703f49fe5441821a378a9bec37103364df2a1fc59f0c9d50de3239410a86b16642ea543183d6077c880542d8c564f9a7d4cfa90f9946461b491908d7711dc35d8683211550ae9e694298bda155a937c38d0a1e49bc9f35181871a4602957c369255d509e14a82fea65f0da49975425a3064d3a35cc36909f21ae2395c8b90e55508602c812ca79316f42ab53c78b2a1d329dcc7bf0df14e7e1a38240a7330414164539586d246443e393c8823b14341c68deb023a49ba9c4d3ab27f94e161c593a682770da409d919085630ac41a95383916e0ec46f95381a65a0164099537d806609028c0c21504de46d4056862b23023bca9bac19d0f394dce02d81d2a6e30fcc2d953658e3e155a9b1c0f305a146068c093e6838b04940e2535b842a4c7a9acc39d23253a8e3078ea2a63f0e7498f5357821a058a9aac6c526a704a418142e1822a0b82990c51707361b44990534f8a1e4852999c4f508621ca298ac2952546465438f9314a6630dec1d5532fa32246247d6c0f31f591f663ec867e90df14841d0886ea65b0a5c07382c8a6530d7439353238da21d32990c63b0e994c7e31f91dea5cb18ac972531d8c261e9212cc2590e7d4c5614a9195072e1c84361530f8a2e22aa982c18f048919263249206a6071a2c0cb82cea2931854122486f90de45247875301a56e113a97fc51d25894b9605692c4a5bf06fc18052db9dee23126ecc33f068e376289bce07226e056296ac51f0c7e035496252bf82fa3ec28f4d3e723d23bca89cc43722714ae60868302a55f461c3df84f90df21ca404885ef26854ab626493b8a053193481452a58e4208641a952a386e2067434582caa52718ac05691e6a50b18ac32c52778bde1e92068c19d0d160b3a05cc0d1017149a627c8728a1bf0a2c40542598662096416f4efb9df6))))) (q (q (q (ReplayFast.packedGroup 6 0x588e57e811b15e5133630983710b2e1184af984cd08365722aecd5d91fc207847e35621a94a4802b0fc54307e13e3e98f834f1f1d58761b987348f631ec429553afa75e216a8e4c5292392123ab0dc33f066a0b2ab0cc1cf03a20e640929200ac2f0a6475e5615a3aa249c455561386b60eb2a25c3730c6618dc20a84ff28de4d94a2595cb07b9584600c847cac1f09cc8988fcd224644b481e90f307f2097c0f18af6ac1b042c1d755f382ee57cab05cfc3055e3ca46f681e31de128b61c08e8a944728b4511940f146157eeafd8f18ac130da45d25607ab82445ab02ca4b146e503c5234e7587f639d2b01c3f922a9580639086269dcf050c7734e1386ca384aaffc105059d57f60548249089d57ee6f881eb1e9156ce6ff885c9faf3f5cad955f98a0e14aaafbc35b029d57d67ef90ad027241caaf9c17b048557c627584e91a1157be6818cb3281e341a0d9c35d036557b62bd8626abd74dec22755e98416196420791e4abcf16e42df86ff0cae421c0be8347285157962f7801cabc71694a115281a9864a02af0cfd503d6450aaefc295284e0c0c0f991cf05955776ade8658a52315dc9488626abb715c42ba82caabb3077c0f5910aabaf0c6c18b877aabab010c16755d3a38a1c9aae8c37328de21c41654249808a09223eac5070faa14a41c5838710ba37fc60355cf960e563c51855cd8a12501c1c2838918110ace1b882b2ab970034ae4c37328221cd2ae3c5070fa94a060d29280ab8b430c87981db1f993f5ea188fd703c23f127ebd4311fad4d9627f844a9e57151c795486d90da4d92ae0d5c11f8e07647e055c183ca077c85c558da24a44bc87990c322463f340ed958ca50352b494082cea8f31424a248529071a0e1442d947919d956fe1c482b6ab7305dc0bc8208ab6f0cfc16855ab82ee5702a02d4df01554e1e74389032b7e251a980ce1514714b1e052801aa0ff15ec83f440f8a86103a0abc509280a055a89cc37105993d0e1b88f429f6311dc36384aa9e5f4c0432c44e38c76147427195b92589208689c91408e931efc0a746c99a2238545d144e389c618ec5b295b689c718ecadc87570a46138c03f85cf01be1964797938689c7148c31d95b90ebe138c787816a89c718ec3ab875f0ea2147423084e3083610741f183e507c24a3c36484090cb201f438e874910423ec40b584d9258e485c16746c981be05ac1d08f0f09b24b1c94f86c90db6198411b82ce8d930a54364958b2b560dc42e08f9b0155570e063816aab8305e410154398b9e564c20891d510e20c341064e97a8723a5a7d8c1770af63ec431355bf84fe3f0a9bcc37126f108de2aa803d0156006c1b882372a6d3ec61b8823903363ec2adec57907ad3cbe2bc8f2eab770a5c16855b9818e56de291875f02d51f263e48158856f1424a028158855f0adc157502f8e3a0a5481741e9ab6e56e40ee81e91f8d56e67e081e3217156de8708fe103b6442aadac57d0d1d09261b8803f00860922ad9d0ef1f96078c88c55b18032003408255af8cb2113c2e792b6ab5b0fc42a6847cab57155c3478177059d128625082e880bf017c0309426ab53118c42b55a789da4ca2ad2c4ed09d6344aad1d183242956868d48fb19f620d4a886c255049e4432acfd4df29324a042bb85710cb1567612f9130ab3715342a1868ea44305dc0be9220ab3306b487e519d86ba4672910c5550a924882acbc359075556563cd835d2341564e2e7820710e21042ac8d005045e430aac7c389289156362158188ab170b34330920aa13b42747e6813920c15626409852cab0f141490755858b4e1962ac1c27d222d482ea40920a9e4f003c7935581831e4cb28f4c8bb230608541cb91e882ab0e240aa557f9c2a467ca46557d87020dfc569551582025454a7d557b871221aaabbc27b2aed55e60d59180aaef084413051aba356468aabace4327ba1a6422755498396192c1394257871a045412b5057820e415a934c3690f7e461c37c926901225522ab9c0fb2917045ca45886aa9d319e4a74557181fa04f2ab7c4f71cf5095e9d8934e82ab460c402880b02aa095c16e556d837e1b72ab5d1ab0e5146e62b791b8aa8b15fc3485543aa8a550c65255458cea5512981c31b260555a60d380110a8e0a82ab3c17d0032004c0978308a6570d84279932a918323043745505872e5412ab2cb4f03022f3aa7ad4f517a5558e1ab82aaaaab0a6caaa55618252378aaafc58f0b221cfaaaec35d0e5119962d08664aab703fc9fe42e1a69e1a8c3e6880705c155661c2838d19e9555e108835f0ff50b8614682e0aaab0c546f7546b871a51aaaa9d1b90bca54a2a64cdc329922f3aaa8cf7f1cf55076998941d05c5553e1ba8352a793170c9e4554d8af6187aa74c36129d253eaaa5c6c10e9955262f78244aa8f03ec15655458ce63232a78c36101f653c473d55438cf2367aaa0c51d0aae3c0c323874caa7f46c440b550387220db4a815185871a4612a9ec29d06014c462649310a96f0e04a5b553b88f619a2a0fc28d283d54e61ce80d5283554de38f829f06a554d68c188bb23d154ce1ab952684b30a3412c5531a9f646cc728552fa86e39eaa96c17702f20812a89c3310516544aa74c10129d154ae0c880a9048954a62a1864ea49f046c92742598e321a8c12c552787020eaaa92c81511764e9aa91c37b0702) (ReplayFast.packedGroup 6 0x195caf98449046e02f406180c9015a05943b884e3003650ac0ab91f7284e1984a4d415788f60dc40ab82cd211603cc34d87d52b9a2b7c56e93951585055e23d82c701e204340ab874915be2b74511d45f15851eb622485970bb11d26283852910ba58ec56d940f1511180611b84ef01b2023432c860f1d4e030c06480ad0e92389c0468fd7076a196430790cf1d4e05943b884e32ca63d8c30094068e93023475381650ee20dc427185230336090486c928f239e566c0e893171cd508de3b8808d06e2135406f9251076a028c04f81d50cb2165c224962f046e173c9de95df23a908de04684d501be0ed4051809f03aa19642cb83712be61124a1580a70f5a13bc92881650ee2088427185231c4e4a3c2ec83f307ca0f849df8ec1046e4cb4ac694272b8239ac511910d2c4d11262b8937483ab0dc42f786030c1e08ec00e95a0811b02343b585232b8602343b583730ec61c6c224863f0caa18ac271852301be05ac85d8ee7251e475410581d488b7115c32983730e3618cc31b944b09fe51bc1f0961083ab3f5c2779117210e2ca4577827d160d0236224865508b6082c76581d5011a031c291816b10c6030c319836b071e03640018f4f24810756224863f01be42ec048845b0caa08340ca8ecb041656e431986370ca618ac2718523233e1dec0b581432c2a01a48ea83e128ba3af40ea92350d7a422c7a7810d294a4a7c277846f06aa028494091c90e9214146cc8d7b18862f346df80fd0bf609f483247498a521d2442e51c9a81a472469552818a0e2c742948381071621749dc8c16a33f18fc85d836b076a3decb16445b8a46116cae184490a46138c22d80df0c7e024431b86550c5605acb0c8fd7211313bc7399087963a3cbe1c0838b15e939ce5948aef16ba2c1c37c827d233e47d258ec507275e14a258dc49d2c65116e224845f16360ed43b8836b089218fc32a80df2176116c22b83e52ca6104401f8e43163a02ac95f83d1088e0b2c9108ebd1d82486258ec015002e051c7a78ebd0afa57fa58dc3b502ca1dc4224863f0caa18ac2718e271fae18042778b19ac9e288cb2685291632568c42d4ae3ac1a14a2300d1f71112509a2f6c38106fa0dec604445d88ba584a2e0cb29164e2b8c58d8b1d0a0e56a222ed021102d1126224852308ba05ac28f80c701be1184b2b841b001a5264a08872d0b73165c32c445d8892148c22e816b0a03147c06392c488bb148c22484e30ef611740b5851f018e118406f841b2cae17b4313445d82d6147c06392c50b71112622e85ef003a195c22480c3019202b40b287710ed60dacb2c84e3076a14043008f1b1e9e18347eb820b09de02b41b585c11ce6573a306c1792bc5140620784ef0a02567c1f8860d1ce747dc436c4a9284d140671385011d965802306d1d52bd23f5ca0345e99fba0fd47f045c1841602b4af0860d284e501a280c40f0bde00740e891e51d960a542f4862688bb11243b8845d0a020364ad7450188ba19642cb84490ee20dac06c86591e5e113cad585c325d250a49bd82c888bb19642cb8449015a05943b8876b06d6138c22e85cf0b820f84739962f210e4cf41b583b5060213bcb2194790a525814a43885c88bb19642cb844901860fc422e8459017a032405681650ee21dac1b5965909c6148c06c8003211256ac2e194292502065400d84790a0221b417454878f7e37fcb2d528185961404a4350898b2e0dac71385d90aea576c14a8e6bac0e573a306ce6b01ce002c14b94ac88930dacb2c84d501be0ed494085ef0cae0074ace841501420294300860d08923a94ad08411115609cc844559da502195c06f87710ed60dacb2c959d2b3f5754208559d801e103c1f88ea52b3e5952940c0df26221dc43b5836b0cb2165c94085cf0b8658bca6f83dd2066003ca02962907e141368869037209a094481e510da21a5674879546d86ce1c9a940c659256e40ccacf80ab28da4a02b2cc5232cb2570c3b8928eab9f13bca03d64f2b9e288c1c69406acbb1c2c947565b9c2a2ad2b2cc0df0a46594c3b887012932595e0b5851f258a1184b2ac41d0155594e291928eaca30d940a7561786e657cc31986372c2d593e283850914615936511852924124f9ab0bd4112c2d58261b29608ac97029c8678615089e09142e5937aabcf173475355a1ab423d3c1f79246a1f7135487d94bc801f003c00380aa8bdb1a2ca4c45b98cb21bfc37985bf0b72134c06f95e72116526419c80ab0bda005c2ab56499c2a2e22b23d437029d591626686130cb143ee14a8273072e3dec8c9941301553f4687d81df1fa1590e28385090a0a2b2ab20d1b327b158fe1bf886aac7b0194930563b8f7e1be40488371048e0d1c6ff517f9bfe1be41a3917eac731424a05563786fe488ab13cafd160e047457944cd86e2195c26995f30b2e589c266877aac4f16fc37986ff2c4d135626b84e108c1133632a93110b2e195c26684d52b9158d61b895f328ba585ab19c06707e11f263e4852aac6316942ab55d58af221c41ef92912ba958be0be9428abcf173437986ff2116579ab16cf4f1d7958ae75283f0abbf4884aef806727d2048c00d9629883a3a92a14c347053250a2b08c4e52b921a14b08561786e257cc3ce82cd033a585aaf0d5e1222d58963459624ac4f422ca15424984920f62b12c19d0b0550ae2ab82192855)) (q (ReplayFast.packedGroup 6 0xeec92b446ba5c24e8499d81fd00b23804782804f1e52075c7bc8f9f08d6117c7ce446b8e361c742c78251016a48cc3f183a5106a11ac9eac5230ef53e7e99d81fd1e523c147bc93a10e420d3c38f8345099e1c6c0bb826f1cd21354127859d2502155c7b0857b0afe065c7cc90331f3e10ac6158c2d0cea2f9a970d33b03fa016470092e1275e3d829d0d33b03fa4e829d7c3f71ef14e863878f88a72b4a042ce8f9d0442013c51e8f28a70f1c8438f951ea6eb117c70453618e4213841a884d7099e19947b84e17803e008470b533b8e421c7c0bb933b1e9215d4a8f533b80b2169c105532d886e0f2a96dc49b0dbd3ab69bd8df49c9b0b6c75641fb8e361c7429b877680b307ec7268058a46b3d741fa8f749c9b4c347a2405980b248d41f984d709ba017472684ab24f2036c26a4e4d80b24b6c91a81fb03e2075c02e8037069e13841a584dd02ee037406d808f003603c4726927b1ee23be478e8e2d1cba16247fe527b87ea3d02726c5811c99016691a83f303f607c41a2834b00b22224180932d093a49ec93c84d4a65b07ec7a24c4d97ae313413e8d34a5c30fcc9bd52db83fe07ec7a4523583f607fc7a480db03e207ec91a8f19103e3bd47258e58a4f7127493d523590e607ec0f881ff03ae48d47a452818e421c7c0bb85810aad48d639084e106a2135c267817723de16043329234a3df3bd48f78f3ca46b3d147aa928d04ba3d4a767c55f0aba3db2236c42b0aca3b3c23651c98456487a0dcc05303c2093c0dc519f84563ffa2c9c5930b3e081a8a2c58b0b6543ee2c986550bad06e62c581b8a19f0d1ca8550979bbe042c998508981fa09a47e74e6b870213b4735508786da46c2827c0fd232206368e38ae8805b00b42b5818ca06f007c81b5041809e40de0ef8074910710dc015888325c106ce1c0850b27e606ca811d2db2795406eab28ca08f63141c3d84f8f80b60742293c14b238e149a7b1c115070a0ada797d1912552056277bce7b255221aa765c28d249d39ce1c08dd90a5539ae1ae8e479bbe376677b8864968f22949944b198532529c6ec4aef8d125872544c3ab2b122072512c60526c122f61c693a68fab0d5c1d547ad8a0a14a23cfce510cf64f523a4c0612675180e1c595c68b8313a42768b468b770e7480d445b86b658221f7c36128310d3606693e086770a7ca9d4237869a00742f7833b048d07a601190d083ab52d43cf41cf870e22f205bc3712741023603393e881170234271852307de022c1b882370146027c05b830f0ef6184caf980d902d60e64b1040b78a460fbc11b80d909c602341f7808b0a4608dc048816b26b616ec05b862b0caa029c0ea8763063613bc0e7928108b607a2266d0f303c644b20f4c603165107562dd935b0646063ca1c9615040d02de29184e3011a0fbc045816b0a3e16ec9ad8153046e027c0519645099a134c26a84610ef619640ea841b0dc21c0c18d86f70c1e08fc1bc815f211612ac2f791d503d217042ab858507c64af4b0780b71f6e412c8239045206e408c82783fb144917069c388f68b771c3c9474449a9e6205a045c3ef011a138c291823701221124063808b0ec60c6c187870f0e1a16ec3298feb0a02595ca5e8e27007e104427781e91ce6170479786008b770234045870d0e1e0c3c18d87630a460fbc11b809109c64c2432c862b039e16ea305c38717ed180e2f686008b77422422dd5d9225a3f340f190f281171124063851f0a460fbc11b808d09c61dec92b837308b60e64773920101160bb4a5f821f217651f222dc52307de138c3bd8449018e147c11b808d0646116c32a86570b7a118498896570836572a22dc3ef011a0c8c29184e30ef60dcc22480c7046e116c329872d0c16595c01d803d05a2081c19f82990b4a3e3c8ea445b87de0234191852324ae138c3bd8449018e147c0a1823701224c2432c862b21764a3c8ea845b040e564c8f882bd055e0de40af84ef163a427430095ef1a2a16ec23190468c030d6cb2345bbabde306468a8d21049e0f1488244498a4605ac1f7c3bb01190b1e0a2953682af5704ae2408d82ae194c0468523058e1dac11b80a307de0044082961687df02340ab86550c7e3a9c31b81d11fae0b1c291876b046e029c277809f01461d8c1b886532be618cc31584e3210e2d0ca0892bf2ba24a3c89f913b08564512163c08d02ae194c2718523058e08dc3bd80a307de0044082963487df02341638523046e13bc04881570caa3a9c31b863f03a23f5c27186530c7e18ac9408b2916ba2c1c1ae963b06fa4da2163c08d02ae195475386530c56138c3b8816509de0ed41638fd72c9e2c6429491f710b6217434d88bb2c761cf45ae42c78caa3a9c31f8e2682af02340ab852309c61dacb2280d9046d055e04684e30a46055c3bd95e7011a148c0ab823709c60b1c06c84cc858f02342918157046e027c05184e30ef6592c1b886590bde180c307823f047600741638013018613541f795a1279a1a0cb0d42c7803a148c11b877b01b2148c11b84d309aa43ec71395a102d6057c95f8fd70732586c0a9851f05921c043768e47095610441f885852c1e410405bd10d016e588c84b4237ab86037a0abc08d046e180432b815701b24c120abc23701b21dc404686010cae0dc41238347076a091411b80c301924cec3d686010b7613bc046819b06e2) (q (ReplayFast.packedGroup 6 0x220c6a284070d6e035c71a46b7967a18ac1a7834504ea389c61482551f3d1a5e2ad862b069e0d1434b80d704ea397471381b91df11a5e2f7834f067a091c7168431045a2eda2fec53900021c2431585ef1e3a19642158d45080e3c922dbc0010bde3d84215862b0e1214e432c8d450a7f101c7c444338e1a1752212c2bd22a506de12682511c4e37a20d1c825208100ae0ef804f269a4102000c53900b21c841a784e10e3e0d4426b8345099e1c6c38e81770e123d640f98f79034600047be857b0c3e4f346f086651e4216142ce8efd04e23e147c081e104a24bcc5838af710e60f9c40f8afd0d6206da000cf4103e63de429f8f83206e068c1108f590abe14e402c871500563bf4969806923960b541778eb51f0a196c2c480011f0212647908e6100a216b4439887911361e8c35b848b24f23dd42038df9004a07ac03a40018b12196c2af83bd0bc23a0435a887510e61cec39c887f239a20a444d92c30bfa05cc00081750d6e1094219872510aa0f32015c1f31ef214fc7c190371eb207cc7bc855f0a7216dc43a91cd005638c479081b901b239822dbc58b0b5914fe38f871b0afe1a5c7a041a383e63de4384853f1c621e3c7be85b703463e0a2dbc5b71e811e3e390871b2bd916de81b8f59086e16dc3878f748b6f2ee41168f208a7f07cc7bc8f590a72016401e8699034a0a8c2bf8f83206e3d0415e8e8d0abe16dc3c791cd0a7e48b281bc6e31f0a3d043888f74834701640d18f409f5f1c3c3bc4f9f9cd2395c0f08e529e2b1c8438d954c9ce33e347f589b4805700ac996489588e220dc9fe47e38afe3c5233ec70f0fc511ae38f871d0b460bbc36b43c98abe196c37185ad10ea473444a8e71079a0f2433e846b1c093db6020936a9e2b1c7c38d868e9d7f094457b470980b21384267844d1fd6112a29cc3f30a721c24725c05924fd14e629c81f307e6392c9bd8f609d6307cc0bb85811bc23c1402c8e431e52077c9ca4e4b8a720fcc1fd8e4a8fdb1b843718f3d0fda3db2756d37b1ed1392e9bd8f588e1314e41f98eac8a7314e41fa83f907e6016493f8df88a7301640f993af1c020fcc93f41f382ee15d49c341998e3e1c742d092da81134b4ca1d88aa80b3016404481f30332169494085390e124ebc700470987f240da29ccdf51ec20fec7ac4199811206640f78f40833302240bb81990afe37820ccc709011207bc0f981d702ee14e472585a51bc24a042ac8199032e3c5475885b110ea47347548f3c9d633d8475f802508560134a284e898b6221d48e68ea91d1204e47584f1583ae49647a48f3d1ea646b47424ea9804a436a725c08903de392c2bd8f4c9c9702240bb8de18e421c7cb184539811207bc3848585250205dc29c87210e3e3d342bd85568a733cf429c87e5804a10ac98c4709811207bc02c8df088d717c40008828811301640eb933b08d602246f487e51df2039e1fc8f010e123c443888f1504ba21d443c91cd0f46039a388c71f0e3a1bf47d7410990ea16d2073c0250b6e39f402082bd0212039c3888ea88fcb01640448de9267611ac0eb8efd0de3135c0bb8581099e1c8427083510cca3c541fd8f010e120ffc78891f104ba107c169d0bd10ed0226044805926760b4c2d9c70f1bf90b4e02c80891bfa11ac02c80892676075c2c58ded0b6621cc40f8e4b1bb61f9437882d31c224a2c6f0849d08be37b41a783450e3a09c4704825118aa1ac461f47e5836e09449ba46f18b6621cc40f80592676022423581d70dc21fb470686e31c2237f4169c2d305aa0bc43788de085a71c7416945b380b24cec044846b0e4213841a884d7099e05dc2d98df50b021f9437087ed1c1a1b8c3328e108fdb1c7c38d8f9e8fcb022402c933b08d6162c0eb85af0aba1f9470645b380b20224235858b03ae157c3f68e0d1f6616cc81bc3f51bf13ece6fe871f0e3a1b843718e111f5f168424d86d48fdb022499d80590fcb1c246fe40898112207c439846b0b164cec0eb871f0e361f943f685810d2e3b3e2c081771f5e15747c947ed9cce1fb2738c55f07f24ac23f2c089103e21cc3f287a308d6162c99d81d702ee1c2476785811f5e013c2ad855d1ce23cd47d283fb206e0ffc95e8e449f5f3ebc1fd85b09f5f1c84270835109ae133c7c1866524963e12767d33b0e12022440f887308d6075c3f6cecf0fda0fec1fc8f588113013c23581d701120fec762cf211c9602d474ecf8108be3982738c55d1f051c2638f871b057e1c24aa24089a676399c0eb933b08d602247388e9d10f21e8c762804f03ae4cec23580891ce202d47258f6908be3972762c02520813a7676781d70fd939c62c5804f03760b5438e8f1d0abe399c79a8e710b6609743708f3905a63c92738c02526ed399e38f871b1ce10226235933b03ae1c84270871f06a2135c267871b02ee16040448e670cca3ce412e8f351ce30afc38195448d2f0afc34b4e67a502399c2ce8f309ccf399c72b88790f46013c03a801f01b23892044c04f08d6162c99d81d7016a48cc04482bf057a3ebc74e855d004211162d892eb2081022602780b50b021c84270835109ae133c0bb80890cca3eca044c04f016a392c738871f0e364a2c76280630112390481b87a310f209742da8faf0dc25512044c04f088a02247d191f3097a039c43c8e9d0f464bba919c59d25013e7e15f95448fc7) (ReplayFast.packedGroup 6 0x50f243fc38110fd21561b5885491371a24448c3730599223614a839b28cd220e339919c90ff0d5ca92952690e746ac7034855852a0c2c166482986ba4cc2413c295061620961c782fe8fdb0c6c0c782ce8fcb377c1c08dd88fc70e2c58e47a183ea074a3c8c3812b8d149e07e85268a4b482429241a783fe069a3c7c28d236d1cee0f381d922151ce61c892308e4b1c342ec47158ace4722384c0dd04891bc611490188d6f14642724697a70638da236c46d232119f614a837127811996b208e148bff05cc0ba87fa8b5b21743df8df28b570dac2c0c295061637fa2aec7bf10ba14b22a5c7c1107e120a29fc4f90a5114f61b485398f7e461c25ed3330df111b68d98e36888b19ac0799254884b024435c43cd9fa2444a1e5c0331f350f2606e901521a208a489243518a86152c31142d39cc614f42ff407580b64b72025c04b07f601d2125c42d049507ce32c8245175507561168a3c837715ac1148e1f269106de2f295290c3d06666e08b4f0b563552073c0310799000607380011ee9039e14380011e8101661b491a11c6d008678c81e11de9000601080010806392a010c001036e3ac40bb80010b0237842d381b70376016496881990de20004940859d00b24b440db81770b0237842d3819903760afc07385851c8608841e18539009e008403a87a310f23b3c2d883ff0aba3ab451e8f34836f016400092d103760afc72182212502160429c81771c1a07cc6f0859d1bda38046f48e091f6607840db923a837737c400092810b4a039c02c8f4d1fd6000494085850a7216740ea8f191ea206ec77a42878a6e19f2010c0010b02016401081d51fd63a647b68f4c83ab00042c08059003e385c7b68e288347013c0ef8a3c833301ac1a78351068a57ec0f5960a81cf01640008e4310e2138426785ef014e1142000c17701ce37842ac819903e60754000853903461f947b041a382ee039c6f0857f0ab20164713824d25a606640f981d500d6000438485390e361c740d1842b1d52473443a82871e6a0b4cafd82ef1e72162437185ac85a72cac12e84111e721c4478c42879d52209c3fc842b004a07ac1438b43168239ac23641a39e7a00040ea8f1d03d606640bb80e71bc2156402c8e27049a4b4c29c91cb05de3dc43f6858924763a24110842481cf06640f981d5000214e40d1855b01ce3c7477c81b9009e3974448845f1ed1039e00081990a7207540f981a31d52473443a84bd1de207ac07391ee83473d847948f05004a159421581a3079506660f981d50a7206647b28f99004a157c1698f091e5a078e0f1858b08890b4e0cc81770e3e1c841e48fa30b3a155c2bf8fa503aa3d9401281f31f3214e402c8e27093209341698f2d1cda012c03a87a10f461fe443c828704ba3e341d2808325fa3d321e4c19900b20d3c1a2862b07923c24a198e26879306647b281f31f32157c0ea8539009e22447964199833207cc0ea80010e1214e402c871f02ee3fac2bd8f150f1e4f346f0859d079210b471c8e411c4a38842af8790879305dc2bd8de103e6075429c8f610cca4d8478e8ef90fda013c44641998e1201641a7834502ee06647b286650af618ac6f08f1d05a609c477c825115f106660f981d50e1214e438f8177004a06647cc857b1e2a1e3c9e68de11e5216142ce8f051f3a06ee128802a83330754012806b03e600041e484110e1214e402c871d0abe487441191cd103e21d41698b4303324bc435b41998abe0b4c0ea85390a7e3c242c5804f228a06ec16a86a30332020a29fc2d30a7205dc6f0857f1f4a097404187111e990f26384853900b22cac169c2d303e607540bb8f291e5a078c2bd8de11de10b4e0f981d50e121c7c0bb81eb03be3e647828f150f1e16949e641d583e6000402c817703aa0b4c1e48e051bea3fac2bd86b71bae37846f685870d2e37a21e4c53f0cca0f247c686b780020164390871f02ee3fac2bd8de10aae16142ce8e411e623c3434bc1e11c751996390871f02ee3d947b4857b0bfb16742ab453f8e1214e40bb853f1eca15ec3c78de126c23c741108ef90fda0784128923a8a7f161c00085390abe0f2429f85ad10ea473443d805909c2135c26784dd1ce114fe37087e30e4213841a884d7099e05dc7c68f930af61b8c3328f948793017401b805924f90b4e0ea80010e1214e402c8721069e1c7c1a281771f323d847008feb0af638e46f085571e5210b4782859d1f3a09c4128853f1835075629c81d507920b4c7b080db1cd2037479491d31c710b4e02e803700b20b4c93e8f5c85a700dc02c85b705a63e4429c805909c2135c26784dd09323c9473291d301ba26d2169c001085600dc2f787090a720164390871f02ee17f42ce85570afe0b4c7808f1100ba101c96e93351cf90b4e02e82d303c249f479242d38b1610ac2ad82d30b6117f67868f310cb2078459e45b780ba49f21e4c1d500021c2429c80590e421c7c0bb8e011c1237d42ce842b0aae15fc7068fb307920b4c59743c99c02162c2c48de91c2201a495995fb16562cfc37a841083ab16dc6f680010b6e37d421583bd1c02161c2ad862b0bde1c2429c8059069e0d1438d834b09ba06dc44186591852375c59e8d870d6e09c401e95fb00c6472c95981d51cce03c47088e0d057a0f2433d8c848b6f000431585ef0e1214e402c85b70ab617f432c86970856)))) (q (q (ReplayFast.packedGroup 6 0x92e12e81099eea1c3c74e4083810600041a784e1067a133c38d824a81cf00bc000834f09c20cf4267871b0896042407386530106092e226870681070d3c26b834509ba00cc04180d704de22ac0fa9237262616dc25540838e361c74041955281cf0fd400080e71dca079c06e874881cf039c00082871db1039e2c383f50e421c6c0f3824b1d5a1e9c20f887523da0be411086270aee039c0f1c0d709a9039e2af803123da062c8e680e709c2135c267871b09ba391490e8679122e26d2084c02f08960fd42af80010e420d3c270833d099e1c6c084844d0482103c31386250aee194c2c2802503d6078c3a4858725e638ec43a8e1d1c8a38848f680690e2222140c5474980023b941258e408b0b26bc7044109837600bc22583f50abe000438f871b0b0a1d246f281e7135e382432982e51aba383490e8fb3021126be0008de503ce00c42af87210e36161c9798ead10ea107c8e691ed01ce0be40c582210c4e15dc706921d0cf237f448bc70f1ac11d26017844b03d606ec2c283f50bde1c841a783450e361c7448b8b331aba357c3a4943f2ada33241dd838700b2340248bc6530e9122168e680e709c2135c38d921d0cf235849eb87db862a47923a4c4e109ae1f6a388c4e109ae4f5c713458587ea000427084d7040e161476481e71666194c3ed458587ea157c000834f068a0784599865304e22bdc1288ee51c1200c40f1456587f6008c0f1444b850e3d7203ac033069613740bc81f500ea016c94480f1277d020e38d871d014e06da017c1bb00020d3c270833d099e1c6c38e8243089600bc7ac8ed51ec23d940b785670456079c2b285830e0616145d78bb11752245c5728bad0be210c47168083040e37d423580231ee221642c4869d1109020e0fa80828b0b16147b045659ec215942c2c287246915967b080011daa079c7b2822b0ace3d6426784e108960d3c19e82430e421c7c5d48bab122a2b9421886590aae164c71692410107035c77c81b91cb900be26784e1089606ec00080830aca00bc2c185850e221d248688f831e9a00c40f3885923da40dca3b47498e220004390871f08560fd46a28749135e196477485570b363b64776870f0dc6351a388c001069e0cf412187210e3e3b747bc822b08562edc48c85fd0cb1161626784e1089600041a7833d04861c8438f85850aae1c4476e8f79045610ac48c471182f216242c587111dfa10ac4d7402f8376020c26784e1089600041a7833d04861c0c73c802f0b12162c3888e9d08562ea41158eed08d63b2274ecf8508d63bf2388c3f5246a1c447c24e79837638d61438f88805f159426784e1089600041a7833d048600bc1fa83f921a23d346fc803103ce216402e87d30fae207c4408e35086e38c406b80331cc2020473181f51df938d67a68ae7258607d474e8e631df900be2b280010e9243442158ba9045a387401781eb01ba3792017c0010e3646f4017938f1cf11d262b2803104564c92041c0010e363df47708f99006215b40f383f50e921c0c04192a110ea47b40c582a30c51020e2c4858b010611ac78447499f320004390871f0b063e943a485850b16155c0bc8f088e930004770856d00621c6c95088751f1a47348f6921d0e1e039c0c586791ac106ee38681bb03ee176c71a874909c2135c9eb4ebf845a387271ac1bb03ee1c342ed865509a906ee390834f068a1c740dd859708be1954137864e8377165c3868287245a423c9418f250b2e138495b8ebf00ba58ac06b80011f223b647808f931c6a076412881ba9d7f0d3c1a2827100020cf41218f691f223afc7ba83f71bf93afe9198f51045648c475f8f08a4672b949188f50a45b0a1c38d871d040248b47928f9100023b647808dfd24663e327b4c0011df23d946fa8ed51ed248ce11581a2a46307640f28de89bdb00047788ecd03b637b2916c70d0cae0eec3bc521d806247348f680e70cf6062a904c5770d1d47ce1288e2ea3df03f40a5405f872e085414a919524ca051c11b94df0036017ca8651df872a52ca8e9c34706720b22717c1e7045238ba7d7c71b0e3a3eba8e5c0a1258d47262bd840aa3670f3c00151ad801649ca8d5c6612a79406680c91ab202a10ac80951ab886210dc8aa5019a2c640642169158a34303140b5518d85020eba8a2c35b2661446614a9136a2272054a1e4e6d8702141c2768e6ca21713bc880cddf0217042c8205021a042217286dc35d075542f6385877aa16b0e748ef504186b6549a7cfc38f1f3d3fae18591f69fa3141c7074fc9872246d2292c52526953e8e1b28fce9f3f0c2c9af4f9b871a21aa7cac3bb22313c5699b8f1503ce07648804f6d819209ca7a8c0011db11e4e3c987289e9b0004868822b1e413a061a78e809e7307940ec81e71f913cd600082409e3b42d485f81df1f7d3c5687781dd22313c4623880fd08422032767c3810c013ad61c38e8a9d6315741f74ead8abe00c40f391bc9d5302b49c54e99aad64f9a746c4ef2b1d3a269048ae89d0300041214e7d871a2c72738c365045a053a736c35d241d399e1ab93309ccb0d5c99888171c971efc1f74e2986b6422270bc3a502d538467e780fd21e9306e08b82b695fb0e7c57e4b43a38e0fba5a0c00125c52cfe0c08281217d2cf6a7d93ab09092cbe0a087b710320eaa595c69b26bd2bf631e827495f3184c74f4a3da31a) (q (ReplayFast.packedGroup 6 0x190423040898afa1cd202bc30f23ed008e01b81a68043393477a401f8042015c00f81b701b637c41fd8f408043082402b808904ba06dc2d3801f00020d3c38f8345040a09bc073802100463bc4729825504f23c32011c71f0046395c12f82791e61008e38f802304f3126c97b40218d36007c0db808900420974000833d0e361c741a58b07160a2c0c13c845505962bc433a846684f3007c0db827900ad119e233853715fd119e27685072b8e14a419395d284f349ec79e40e7869e0d1413780010b4e0814010871b0e3a0d2c180827901ce3bd478c853708ce2bfc5838b0516062bcc276940e88cf093c72e83f51cc109e61a2834f04de00042d382050042133c5818f191dea093c72c4209803e06dc044802104ba169c000834f067a0d1438d871d06961bd438083010596081413782091dea396478c8537049e2c1c5828aff15e22bcc57a84ed06c6425a104c34f068a09bc00085a7040a00843b88ef51cb23c641278b0080af02240db85a7003e0004102801f036e0224010825d09ba1c7400f81b70112008459c871b166e0974000833d068a0d2c27685070a5221748c380570d360c04589940f166a1c04165846680af1c7400f81b70112008459c85070e362cdc276852910b622ec02b834f068a180c39e827915ed015e38e801f036e022401085a70002015c1048b390e362cdc12e834f067a03641208ae503120d9c2f780d709bb14dc59840d789da141c3c94057803e06dc044802104ba169c000834f0e3e0cf438d834b00ae081496e82c9161606ec38086910aee090c57280d70311133e7a986e31ea911ae23881fb89e21e7a044c1b7003e09740bc85a700020d3c19e8345099e1c6c1a585a51bc222ac58d849b01120c0c8ea81fb08d618fc10680dd1bba0904312858309ab00e41ec446b8b4a22ac1a583451636126c18191d5069e0d14a1941fb82f23784380857708d619640fd446b869622ac24d83450b4a2c6c18191d50c7e07ea234c83106060732233cb0b1ca22cb222ad2ed0592499a225c8b707620fba1fcc54307b90b4e0008ed0850f56ac9e4425d803e3d12125cdf10002079476841f38dfe53ba0ddc0011da23d4c1538e84831300040c48ecd1c4a08bc79641b7836e007c0dd8f4483c7359463f95311aa106ee385929c8373076477a41b7803e3d22084c00103ce078476440e78e3e1c6cada4075aaae205a017cdfd07f63dd200fc01f050e3c9200fc02f003e00e49db8074810713e43004075805e007c01c84e1099e037422883d88057079c0ec8f048047138426b84cf09ba093ca17401f805e06ec000801f004601d40158edd04563e6203ac0011bca08ac702402b837600bc00f802300560a1c7c6402b80560fec0f580010ab608ac03a82071d922ccc0dc865908be393a03ac02b00021c6c0bc80690b4a37842be8ee900ea1b84371846b1dd901d62da8877106a119c2fd8d5d166e358498487da80573d347be40238002020c03a90d11bf2079c2b0802310b21f4c8f6881f10ea00ac77e81791bc215f47c190370b5e162408440758106000403a801f01ce37940f381b700c6117c32c8aed040e37f42d28faf01920c448f241b78106000403a801f01ce37940f381e31156169403481b683c7376c000834f068a081c1378d411bd106de26a87210e3e49042be8e0d1f66078c8f281b71c4d078e98485b317ad06de26b84dd062a0bbc176831124ae14dc25540e78002135c26e83fb03d62b945d582070cb201a445585a50c7e479414382ef05da12aa041c083003e000476e8f791f3238042b381e50046487c3e987d7103e22043fc883505120a141d2824d24ba107c9618f9d08be167473482d308d23c1429180691c4e479418a92568107007c03a84e1099e11440c480831ef23e6471c8431176e514c32c4083803e062426784e108a201d40008083036e079c0738e051bae10c40f18ae7123215f46f0820681cf0fec07341e38312133c27084510002039c1fd8e051c1a37f42188fb30e1e2ee20dbc0011dc2379470e843107f62ea20c4c00103123afc7704189845608a471e40e7a8a607ca041c00121a23df46fc8e310ace079c3c18e2f0fa647b4126881f10ea00ac77e817900d2169471391e51bc20c542be8e9d1f061624925402b809e3b1200fc07500021c8438f871b0af24af431086270ca618341038083003e43447188f8123e63bf200fc34f068a09c401581e1003d00ae0008de91d923c3473a8e20803f00042c580e7031237947728e1d07f6094400f802a8313158411485651bad039e5728ae107f60944704408380023b747008e391f3a3c1479c82290fbd01d6000834f067a090495e8e80805f06ec71a802f00021c8438d80e721a23d64018856d03ce020c7c0858700ea06249798ead10ea107c8f68627031615dc7c193f1243a245c7ba4189800243440f380831f02161c7ac923507f21c3c6fc81890f06078c7184189800243442b6871f0e3647b443a85af206e48247c14075800243440f38f5900620d3c19e8221048221643eb91ed0ff221d497983f91bf201d477e82510509020e7ac800121a21c8438d871d0ca6020c6fc83f90312088431295532972107c1268f831caa208c8e6881f10ea1154125418987f2194c00090d100621c8438d871d0312216420f87d323da06dc30f881f10ea09342bb84551f06) (ReplayFast.packedGroup 6 0x25143748f77027d1ee61ac810d2b56004c06d80dd00d654b40bc817b003205f4097812d0f521ee4180849f0da226d4466958312952336ac188cc8f73153c2a483f30ba605dc1cd87b9119a09f432b94b08f730de41ac87b904fa252e4a5850f0fb51ee61bc83590f720e9a471c1b9021a56ac00983f300d654b40bc801902fa238c09688d311120c041cd89ab1f525342471c9a107e6153c2a485d302ce057c4cb84ef111205e40be830112d6503c4d587df8caa3c3a0dcd5ab01b60374035952d02f205dc3ef8305037226844b58b37022a234c0b384d9132e26ac460c4ef281d06e60bc830507e6169c0bb835911822cdc0dc88e30a9e15242e9875d02d5238e0bb89b511c60eac597881901e61e54375866b059e03ec4a648e3822a23ac35189fe837305e4182817b02ce136447a81b904fa238c1ce826e91eb25fc885897491c724fc885894a918305e4182817b02ee25e40dc827d166e251408a826f073a238a3efd5ab01b60374a9685a702f205ec0be869b168e1ea417f87df0da20de41cc88c11752286c47188f512892ea61ac894392860eaa460c69b0b4e26844d588d31182381a5a3c69b0a9e15540bb86d709b22d1c4b58ba911a52d1e0bb8b4711c625e45d4c115166d2d1e1ac89fe966f426c84282291fe927fe37488a90f324cc4a1e88d092874ea437448f584fa523c70345d19e0e4102268d5ab2a5a00840bc817b02ee173437f88f509a2036c2e848f5aa5a209638591168ba309bc1ce961b122e05aa268c943124a09f44cd41b9a23e426c16d90ee8213392c45f4021876a05a4010810909a21c6c38e85d10372287c7e8896283731344084802102d206e22e8c019001a040c2a485550e361a444ae89ff01f63a820dcc019001a040c0b285490aaa1c6c348871d077606ec4b0895d12ce233c276838d1bee0adc4a6810d104900861dd810909a21dc4010802b2a5a2402010c5530a921c6c310801f02f200342aa817d03e61bcc2e883010372062478c8b3711e623d40dd8f5524b2008259bc0dd049506e60bc817711de3c640dc8ed091fb153c2a485d902f210246f6410989a20cf447e8108966b0b2c22282c882130cf438d83bb244100ae0bc817700563ca476681dd1de100ae0bc8177021200ac76e48fd801a00640be817706324e62268c17b02fa2cd41b7835309a200742f7876d0e6a1d9c3b58b4717522cdc00980030122050c0bc8177205a081c46488fd11fe23bc28484f30a52471cb284ba98a9e15242ea9367062e01fcad54b47966a05ec0be836f06a6134400e85ef0ece1cd459ec5490aaa1a5259acb3507722cde0bd801302fa3e5c1a94b3582f605f41dc83530776004c001809102ee05e481681432b5605a446489030df223fc28484f928152cc658c8a1712c619e44f14b1996322554339896083c3417483381e120f52cb60bc817721ce443c0ec91329637435488d82292021076e7e581db21dd2c6633a867b13bd2c4e07d90f51cf52c2e27c94e51c6d2bde0bd817d06da57ccaf2835293ff27fc4ae867514092bce30e83752be50e4e1c9836f23512bc60bc8013003205f4097947f02652bb60bc817d23fd2b9e93494f895cb205c570c7bf230e0d12512c5ef075120960bc817d104926d61bf838111d526be0bc817d073204a43628308906b20d47284917922e03f448b891981f6255248bc16902ce245c3b28955131a059c48c88e70bfa1d64475491986fe216427c89e2922f1d943ac84f3122e253c2248966922f0d84a7d95310f7e2694473881728792216237848290ef53ec4c6485986c254ba41ac8b90f321f52411c00d003205f40bb93988fbf153c0bc855502fa0bfc182839b0da9138636892e6879f064410143498c7a1d3211fc1bf23ed03360a2814700361f74a0d406187220dac10a87df00c20d2411b82c910460f3a030c4e1072208541b591a92326018411f80cc8817428c83581391fa508fe1c8836b0fbe018411f82cf042a3d3c2bb80d904eb09d4205826e819b1f140ce803d1631018627091950722464c10a836b233609040cd8061257e033429d406186d60854120839109c24d0c2bd8f4f2352529c92880611f911f7e10a84e106d60e443ef9177046e0d4a411c06300d209ba3efc39109c200ec93281048e031c047ca94af217d1c06a7090d303d63efa270c36b02d213841a5800105961c7c38d868f0e023d12270c34b00020b2c27084d70e361c7434593d70eed017e14a805f0e3e000474082e505951f6e71581588f9307c49b947a786fa09f4abf479f843a28923a4c38106fa33e43a48c028f2f09f445847938ae2473a3c1c479024212aa363c6cd0d8e155a3a4c0c502ca136465e810d06b6422466f473da92e4b9a388c3810e0f4e9c3cb90408db713bc6ef43a986ba0ea22b6d3fd0ada21aa306c2150c19199e10a91d90c1b09bc8d391c9048111261ad8449208117f61c085b786ae16d627c952e8b670d6ca1b8fce8b5f19d45a3458589e6040459e456d907e1f322b3c6470c82155a2b2c239047a0d4a2adc5950cce155a05ac1df01691376721907f089d133e2f285fc88cf13a429444558a1e09721a7c7bd115e0d1213cc4f90c0209e402c43458df238dc13cc0910bde396a12ec38d230622ec7798743015a18ac72f420988e2141424741b78a121f220d3c6610dda1b6a073c51d0836))) (q (ReplayFast.packedGroup 6 0x27a216bc16d122e089418d830506b60b5c0b389b5118e24bc482870711d5231e1d58815117637ac8e188d08e0f0a0479943a786b605f40bb84f90d2a3eb422442d782da245c182835b12e627dc8c2816711b9089600c801302da245c182813306b605dc4118371044a27cc4b989f709f20dec34a9397089108961ad817902ee1c1c50f897f125e1c5c27c837b023642a4842909505ae08941d3828102be2412112c815102e202c3df82252ca11c1e1c0835b0756205445d8deb0ede25da182c179061e0c120b6c35b02da246449683810e0e231c50b89f10a1616cc2fe904100b21a5440a856311761d0c9e585e10d5a1aa4785430595e20c12383c92d070224c438389f2926324b41c085550a9e1b541ad817902fa05dc27c87110d2a1124335867501e6256c168833502ce559a496ca1f1243286c1ad892d102e50f4490492da30e4d744f44919923227dc4bf9145102a460c76b892182ce23aa48cc35b02fa05dc1c09041102a205c45d87bf230e24649d389f300b21a548c886f9234617bc33580f30122256c1688e5b06e226fc04d891e923327c46f58978919b0e947f648ad902a460c45d890a90ef0d74a1e483589da0d7451e88508e631bfc381952c8dcf20d419691b689bf142490a4345919614fc496415f868a057c01084df119a268459e830d12f2277c36dc37b0b651a56a3183aa89bf0d142a485550dc2137c347456d8d4e1b92268c14309a1137e370834502be15242aa84df061a1a5226fc4df0db615b4456835b0b6623648e189d289bf00842b6815f068a1b840b585110db61c6c2a78179002600642aa87310ea614dc4da86e7061a04b436b84ab09be46a41d1835b0756205440b918311761efc48c890b10ed2466a2689e892173bcca6093e691eb24344658df7125d1b9e1a286e116791b6e2b6834502be0084488836511a61b842a485550d2a0c344a1456d8dc20d14335815f004205e40be817702ce15b44cb8919061a0e644a783ef01f61f043db8795027a0504086806b06121b9c103456d82860d142b6873109a115b6010815f068a059c2b681430e3605ec0be88f507321cc41a9456d82861b8416a8321057613448a28817103a1efc409944d13ae1b6c4f44345868a242c2b681672a72248449f827d075e205c3df944d13ad242e49a890b06e605f40bb95b105a1242e466815f00420c842b6890b068a54e449884ef127a254e0638926927b1eb449e493190ba21943df879907560df41f7893092970e640bc817d0252409249ec95b123e24f413e9550926b148c1a28143119a008449a837709a21dea49ac8cd004224d24a2c5b313c524d6291878109c61dea456c37f06f623421a2c021068a15b4465816b06b222b440b83ab136a1d7447048ad8f7e21dea2688d88a7f142429f43458ada00840b58877001a00640be8177020a0b441aa8373287a205c3df9187289a246c1bf8e13289a26ec1a289e290ef127c2b6890b06fe2cbc035943d102e1efc40a918306fe0524048814d097222b40ad456d919a057c010800d00322684488893511a643ac4cb8365128a0c344a7810301f6263443b94e909e6384433c87c1065a41e42b6883f1326518483a84ad07ee260a4a2c36511a6250e4b581152112263249cc25f04aa43c249ac9a102f205f40bb8167132e24641868399129e0fbc07d87c10f6e1e540a0813d00d6043410383090b4e1a6c374491989de26840a1896b0642503c4d584d106e6269448ad45f131923360af802106360c5448b88cd1222253c4b5899706be0a3448a88d307de0ec4a9c893704220e0c19987190e2e26ac3a789a4922b25ac4cb8509242a460c42d850908ce2632466c8cd02be0c6c48b802102d5242e1ab8359121523360af831b122e0c54466890d1216399449048d789de2162466c8cd02be1d3c18d8917062a1d8c46b48e38a0e1d0a46bc35911ae54e44ae89751412548c49f87d5051a1c64108922691af0d64a9c85ed0756205c3df83ef12bd23360af831b0286245c010837709a21df40a1802102be0c6c1bb84d1122e235c0bc817b02fa05dc2e6820701ba01fc00f835306f2233246bc95d140a17f450448cd86b20eac40b87bf119a0fbc4b148cd86b20eac40b91870f7e15240068e8727b217bc3ef83dd089d1f7e1f789528f73045409e44d18e3a0e848d444b5a0aa3fbc1179064893f03f448c41b9873e05e40bd8e3e82bf56ac010815f037201fc4c141b9893e13440af81b92b5654b40eb854f0a9205e40bd807f01ba036c2e989b7096a09f449c827315da09bc31e896d073a26e46fb88d6896b05e40bb90ef200652c481c80850ca239bc88e449f89a2057c0dc95ab2a5a153c2a4817902ee01fc06e80db0ba6127c49c827d21de52c481c825f0ca2447224fc17902f6155413987a90c7a46ba0dcd5ab00fe24520afc4d12b5601aca9685a70042153c2a4817902f60fcc2e980db02be244449581b90d360d6c4a1837906fa09bc48341b98372232c24f813f0f66460ca68852f125e1d74490449f82f2043408a8305121906e60b3892122161f7c497415fab56036c06e806b2a5a05e40bd817d0372043447183590f72059c0af826f093e0c0409f87b710320ebc13e93311269127e086854f0a920fcc2e985a702f205dc34d88cd04fa127c8619005207a08bc8868651225d127e24f84b4919b) (q (ReplayFast.packedGroup 6 0xdc2bf8b4085e70bdc1798352800b014404280048baf0a6c9f54023804638cc2ba817720a2165c20485d70bb21aec49a40b580d202d2206c039081a4cfa4b8c7150456387a452c4ed0cea229442842bf857e4d1a4a5c00b000e04ca4a3c037267d199e0a293bf046d0cf628394b6831b06341f742d3848a0a0e968844e80bf251c390839723b20854137871f248215bc19e866700be0374afd405f872e506c19e871f0cce476410a826f128e0b942f7805f12da1ea414182d28d7352946f142d38122135c16981bb1296058c35c8a2e85070cf41cb871f0cce02444a3872123b2085413792410af20b942f7871d2836017c0e489710c5625b43d4828305a60d5c0dd80f312960c0c34d89730d722d724b9c37f0a1e1d1445f87bf02910b4e35c8b10850708841268f191e7a0a0c3fb91ed05f20b4a4b8c397066e0a6c14e93bf0ccd25b61cb821504de072438d837512da4efc0a2950892db0dd438d8397042a08dc8fc866680bf0dc402f496786b6483a4b1d06d02723f524b0c39b295124f61cb893c8d870c3c3614565800215924afc4f323dd25760a1935892b70cfc86740b580024a52027c04f0169156e0be855a92ab19448dc47838a361e0a1a4c39f069125361c78fea929700ec92c488d861e2232016c2a70059008e2ba8022928f0cf474049458c123bfa4a1c3652a2906c60b881b0927f0cb4a89493da96a5272361c3970d8524ee28b939a839f1c640e74249ab7a092249acebd285524be1ab941e85c30e14170492b87365502492c00d29ad247e1879314923700a474a42af80020aba486c29d0cd1237628b94cc91a3541440a48cb9bb214a241ac37511b91b7e05391488897232c0bd817d11a2112c1b695f30bde007436f83b50b691b7e0bd817706da090404895f30bde20d436f86b9128d1b7e1b695f30bde05ec0bb824101221ae436f48e782f605f438e839506a51b7e0bd817706da090404880a7139e13dc48d814f02960c9c19480f30dbe0c5c185890311ce2024409890c91cf25ec0d682dd022a05944734835906a258c1b0817b02ee0db41208091014e273c27b814f12371efc42e890d921a05a4502490d82ca2434473483582f605dc3efc36d04820244af985ef0d71112e465817b02ee112caf987c506ea1c1c1d3891f1349112e46888cb02f605dc2f78925106a0cd41bc824101221f7c2258af312351f7e0bd8177048202442f786130c2a24643ef48358bde00740bd817d0b6a20d422545b58e36553a225c13706aa0dc4383844b06fa16d4508444b82da251c49f844b1c6d20d62f7817b02ee184c30a816d0fbe20d44a3893f0d7238dc04888b704820ec41b8892e906b184c0bd835b06fa09fc4958835120624641d58091102e466c3df892f87de1c1a495c37d11f717bc02c47df82f605b400680130032005c4e7893b138a1ae471b827f012222dc47d83b123361f7a492c5ef11962494048892b0d722692495c613133524962f788cb02f605dc120837506e22694585894e91a32344465817902f605dc492836d11eb23d439c4925aa72234c4958925134924ae469817b02fa1c6c1ba95f30bde00741a98397073e25ac4d5816b1bee1d944d0492582f205dc93488bf0f96242c4d581b91335247ea98898c91a32344465490d8a1214a2470c3972ad923461ad953902ee234447088d90372239c4da8907a4d24da247ac0d9048123469e188d102ee2854a1e88d9102e49a450f48d182f222b2465c0211222057c477827f124a241ca9c88ca915b22b4a1e427182f205ec13848cb804224440dc89b5125e232c0bc817b11a224ac47a839704e309c4137862b1d512346498891f0a1e05e40be835b230a1f6c486810d0d8a2342498c35b238524b6779825527cd04de2a9854902f605dc12081372be524860148e19243d246e4e4891989ee1802219c54f0a9210ca0ecc17902ee3c740ec81e51f8923ae57b802091bb184caf948d986ea2be2468c39706110e4e0a1871b0725233e3df88c786b613dc0a6483582da2812383c3a7129d1b7e0be817706e20b221d3c16d06b61c1c59883a712ba258c4aa84ef2b4e22dc45c8e6b10261e644b387ad08ce4cc44ad8509129a252c46743a78e0e05b436f83a714091b7e598835b09de1b7c41a94e9065a54ba41ac4ef06b6278c8d188350d2a22dc46c838106f6204c4f489710f5a252c4e9470786b61c1c27788c713c6258ca7d87bf10ba2ba44f988dd2a5d231e4638955093e45f482787bf12b6205c42e882908ce253428489af119d231ea9884ef093e45f442c87bf06fe0dec42e88d912e22ba44d789d28e0f05b4502895d074f54c44eb416d82da0c163ac876f118d05b60b6830507021c1c3ae8920860b0d6c1d58695102e19ac3df919101e60e9c1828df304f223420b6c16d128a23761bf838106f6239c50f894b12f523464dd86651235231e50a8381104716cc4ed4707941a517c4ed46df942e2584a9889de82db05b40b3875d06b627bc8e188e0874f2c6424f9254860b05f40bb92d8847f0c3411f4225829a4f3c3de416d82da245c2a78179002600642aa817d044a1b7c1878823066a0bfc16bc167025d08960b68917044a0c6c00c8013060a04cc0bc817705ae0dc41d3897b13e6287c48186b10236424484c81d921410e9e48b8167136a0e9c4fb897f11d6046c2868f2f01fa) (ReplayFast.packedGroup 6 0x42320bec00d123d05ee0068f0282f300346f34177801a4f320b6c00d1d35057e00686bc826f0034a0b4055801a508a015c00d2821008600693be803700342ab4019801a006a00bc5650349004e02a92a6801b04dc00b80210766057c0eb817b001a10cc3868655064a23f4009816b1dce0dcc063898280270034010815f03ae10cc3b483b30e1a00aa006c00d00261da401083b3003200ae0b689a5122a2682009c15f005600841d9800d02fa04dc009817702f23f0c06e800323520de4411899a82fb00840af81d707660064192837302da266a00cc01700420c3c48b400d8026057c0068177026e05e47e1802b002e00841d9801902fa0374001816b073246a40dc830f0206127c1d341b980420ecc0af81d7136e1e020bec021076605f40dc81370e060ed43b18017061e057c0bb81791f86003400c80db0e0e040c0b583a7135e0a9c0de41d98bde4a120dcc15f02ee04dc0bc8fc300420ecc0eb832501b603740dc81d9075e24420ecc02102be075c1d9832502ee04dc0bc8fc3005603740dc85530a9215542a7903100d6206440e87b7102604fc08681d906e61dec26c834483b300840af81d707660c9400b817b1dce05aa0dcc17b02ee46620bec15f02ee04dc0bc8fc300420ecc0be80db02d6057c0bb813702f23f0c009802103ae00ac1d9832501ba003404083f3002e0b540bd8ee7124e0edc1b981bd076a1dec4c187370e8e194c0ec822f200e1ad4805417d8ec6005c010830f0442057c0bb813702f23f0c01583b300260374001817d07320dda0bec021076605aa09bc01700420ecc1c982b9026e0e5c0dc9539135609c4469401782be075c01083b30646005c3b1876f02fa0e4c15c896b134a265ca9c84ed1ec6234a0bec0210766057c0eb8323002e1dbc3868179001a004c00c81771f86020406d817d066a05ac1ed920082fb057c0bb802103ae0ecc191800d0e060c7c00c817d1f41005e0af81d7001a05dc01083b306461c0c18f801902fa005c19a8fa083b3057c0bc8177165a431c0ee90f6802f04dc0af802103ae0ecc1918017060a076200bc15f03ae00841d983230e1a005c01586f7063e050c78791a906e6059c3be40178042057c0eb83b306461c340bc8177002e112c7e184092a7213440ec40178042057c0eb83b306461c340bc8177026e3f0c00b84092a72134601083b3060b0c140b544098026057c0eb800d010200841d983230aa6153c00c864f0eb205ac06d84d907b70f84099401782be075c0bb802107660c8c3868179026e3f0c11085530a9e0764a9c864f0e9e005c06e862083b300841d9896b02be075c191870d02f2004c00c8177025a234c08a90832126077484f413780420ecc09b402182be05e40bb8f1503b2195401084d1026f0e4c4cd402182f2057c0bb8f1503b2195420480210ece0db409b41d983b20f6c268c17902be05dc78a8825081107660bc815f04e6036c0ec440982f2057c0bb8f1503ae153c2a485d9081207621edc44b0572088401042b987260ae21d9c15f03ae153c010836d076657cc847802a876b057c0bc8177219643e40ee913487670ecc47543a782be05e40bb905520b60774831439382be0a0422542b982be24dc13d844a802f154c2a4800d002e189c055899312222624804415f8b820e4c0af817902f605f40bb83a705720db4af985ef003a239c1da83bb0b6a081432b8776857317040b583a7001a006435f87810ef61a441ed84d10572040a35fc1430b820e4c0af817b02fa20d4a0185b48d2317040b583a70d7e0e4c0af85490aaa1dec26883710d22127c598906687b70e4c0af817902ee081410186570e110e9e0bb839307b6003400c817b02be1f7c8cd810304820dd438386bf0e62127c1d39067134a19ec4c647df872605e40bb80dd04061c3410343db872605e40bb89b9063a0f6a2e0c39302be17041ba95f30a6e1cb40bb86bf001a00640be810505a2127c83045c182d215242aa87df122e1a4435f816d134a253c2e0800d0032040c07d90668fbf05f41c9815f06e205dcad882d10cd605ec3e287df062e466c04885ef02da1cac4d247df872605ec0af919b02f205dc1ed46bf8726057c110844a8d271afc78745c1934219d44a74393872623dc34987df02da23fc2e088ad120a54e4478837d10b223cc2718900915b1f7c349839311ee05b447f8903070226fc4778e6c8fbf0e4c47b86932a720d6c0b388f111fe0df4277885911e60dcc2688e471209109607d905e872705dc010836d02f6090c2f786930726240c21289b88d271f7c34988f7004220d44804693919205e41ad89c5120a1a4c225827d115a23c2349c8c90fbe0d6c48087690d25271646487df06b627143a9869391fe13bc34949c5889609f447881b912011f7e3ef88f702da05aa3efc90302f605dc3ef8020937f0d740bb8221089626ee1d69269102d23be47788f704fa54e447849b982f605dc9668020931326942fd8988936f0dcc19244c58136131470a4921810a24824dac37f0b6518862a486212456113a310c5530a92188427f922b23b9264e488809b13110dde1bb91a893071deca65832292ff18ec97f497b86e240ba4bcd183117653449da8e0683b70e742da41d982f205dc78e81d903b525de0c98e9e819f13fc39a40cb819e032c00d94a52aa925d62e68973841600dc10242f780b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f647874761877e0f043b0875113391d863b083bf0ea227721dfc3c1077e20aa256c3c1077e12b4415c82b135912b63ab89dd0eae1d3c2568a12905b1ef442d88af0df24ccc29544c78782131c4d347d988be136235cc39b0da21ffa246c8ef0783059435c87d9091a0f0446d945f10591f663aa86b987820efc0b288ec891b12341e0c27909de142447586b90fb214a438b832f10b6217415b91830f7e04341e089a7022e39ec90a89f512ca25f444ec6d11f3d1ae647582790a120efc2778a210e2e1ae442e889c91df09740b548eb84f213bc475832b0fb123ae13c84ef0a1214a442e87bf02a60efc12e816b0eaa3f3c4f543c182a6097470b43bf84f2141c27783c1077e1c6480043bd8d8a3e7a13cc25d13b20ef44cc8279141623a61c085b291a7086c1c94891812254721dec25d13b203f427983bd0782224441d84829123097413c8a0b1122234a13cc25d04f2281c4748755133123a612e876113b1237e23b908a91ab0a34a7448258c321cd213cc25d11be09e44e380c712fe27ea13cc8df04ba09e44a090290cca248a13cc25d04f22354500427984ba09e44cc837d11d227b412e88df07421c8c13c86e10ffe1a6c4cc83690782031c26c810d104a0eaa474c25d11be0e8439182790dc2239e3ff88e5818e525a46fc25d04f2266446f837f11ca2804aca89d891cb097446ac75713f509e612e82790eb6280213cc25d04f22762469c16511bd1ffe28e87fe91230f041df87191121232628d813702c522b6a048ea4905b1d6c47248238e5a1962407c3a10da24d4a3ffc74d0c761e023efc3490f011f661e083bf0a12400239bc85f0a591c2633591a48d7b0174b0f922a897b0c3c35e448d82ca23a2243c10d0877031c26c443981fe121a1fec0f310a909e61de83c109e21f6212ec27902d209744d6898f04f20ef41e080fd09e6120c42087c71be61d4c4d3425d84f205a41e083bf0e3209744c584bd02d209e412e898b0e3212344c283bd07820efc0b388d509ee143c3ff880f101a20b441787bd087210ec70a8e7b0bde02444898951260a23e403983fc897b26740b388d509ee143c40687bd115e1da44d383690979097613c8169077a0f040b388d50a1e09744c7883b0e11121e33c848684f3208c39b827911590d3e22a834e84f309e41ad837f0ec20eac40a845513d61d4c4f242798fbe0dfc39882790e6e26f23efc7d10eb220ac41187df0eca131a3efc50f09f21f7a45ec7bd289922b63b089bc909313dc42c47df86ba0efc1e087190fbd209641284928e6f212439b87610eba27aa448c50f1019212e50789dd0e62284a41bc83709051cde39b882382ce208a424c76113b91cde287871907820efc39b48458702216241ac35b25f639ea415c76113d512360b3848c904b212440e44c78ec22792246c48d098e208e3b088da8fa31d844f045858cf216123b0c3bd07821cee27980fd0a965132383c29526a9131e0b4848d02ce2352256c4f90e0d1236256848d098e1d4c3b689ac898f12b43a98823091b12b43b2876d098e268c38c83e1091a2652263c4ad0eca131c1f0873b139a1c444e0473b88aa205482044c7895a1db41f084c70a1e1c641e083bf132a1cde82084f727ed131e287838d0e32045c27b84c68e0f0ef41e080fd0a9637ca263c3c1077e131c3e88158895b12b439b8a210e32143c1f089f5091a28643b98707134d1cde2568761134e0dfc2d989e48e0f58fc3e688470e0d12b639d84ad0a1e20943b98736904b1cec256850f135a208e1bf85b313d51cde50e945f13d512362468736895b1cec25647db86ba1e6e1bf87da895b1c5c25683c1077e13e41b4880d0ffe1ef440a88af0f9646447e78e7b0e4e4854335879b287a263a3cdc0f30f3653444b4885513011e6e09c83bb077a44ec2018fd48e771d743cd873a8fbf2034889479b86fe16cc4ee473b8eb21d844d1945f131d1cde1e083bf0a1a1ffc42287068e630ef41e0867309e248bc3cd448d891a45e445e44ad877a0f0439b883d095a1c262798708895b12b439b883d0e621434383884b0fa258fc08b898f0ec253444f5473193aa13cc3984737895a211439b84b90e0e13cc4ea4737895a1cdc287850d13f21cec4ea47d98ce6120441f88b526b91cee3988761108226543e3944c8e6f21141e083bf0e0e2754398883b108220343e3871913f21d84a2689948e630ef41e0870981fa120a383c3c1022e123a244c36b2489121e24384bb09111c0e39d9080834b06940b146c7842a0cdc14d82431056469a361c2ed05de502235fd183117624b235ec29511211ae61df83c10ffd123625d84b90d4212320a4c35701f650dc0a446b58c0a006a0fdce5103f622dc25f881308cd1a4603188a68ccf13f439a4643aa86328c6ce867b1b8d18861cb831127f5170697d814e8acf15746f94557852a44e22aac39f2369154e0b38aa88a9f031413941b5849e014c0da418b8fb2062a2a4c5950de6174a268c1f1128d032e2bb85e70035003600680ca899f00344b6449f801a199a225c00d0d7110ce00685668813003436343db801a133a1dbc00d23950ed600693868767003449a43a7801a57221c9c00d29490dde006892a868b0034361431f801a529a182c00d0c850ae6006917284e30034a2a422f801a24ea0dcc00d1d79034e00680d28173003405c41a5801a) (ReplayFast.packedGroup 6 0x445412982551d160b4a205c009018e249c2058763197a0e0c296885d0f7e1cdc08c81111a1e1a1eaf886bb018e1a1c0a989a91a4203f44af809501321e1c3d780b3203e0f843c48d07078a410a39bc52d10ca1eec3b195711a351a1e745862b26221a1c117440b8012031c493840b1a22345465a84ef0a49102e063892706ea13ac57c86130a5a217442f87bf0f6e102c08687371425102e063920106821f1412383230122037420580f302951cde0638927021a1cdcab88cb695f3148c3bf4737a81e55c469040098012302c296885d0f7e1cdc57bce1516c51cde758873717c92bce42e87bf15e3385473d8b7680130024296885d15e21efc5cc8fa31a112bc6004885d10be1efc3db80c709b228560868a1502792bb626c810d14b3511c09f4a159c2a03f45cd400987421d3c28d8a15018e136449381371e761cdc19080090a5a21743df83ef18b256645844737818e13640868a59231e1edc39b4a59942a0e840638137033628f2004c07b001128f61ba8241048a0d1c39682d0945f0dc44a84a2184fe0eba50fc85d0f7e0d6c4e2ce7b13892876a268bc29437513473d8be894330d6c4654a1788b638547e78b9a942b0e84051809f01b22322293c09b0a4d284eab88d1c8f2f0d643cb45258a0e1492345c6bb0d16006a508d4c30ba90f6e92f83da941f33f468281fb18c90a7610a829c941b55a429d4951a30e25424cec36d052a12249529249025626749af4a0b806e00d48e9937c92a34e8c4a84a09821a2272369d10d208d0b9e36586d305cd1b1e10c9196853b072414e91b306a50a86005819105410a7614e81cb0d8d281e33c8ac093bf0abc12042e785ce277a502c6d112991ade38e86b6826f480409088c9083a04da078c34701e24922500c29912ad19de28c867693ff2adc7b18cda93f711dc22045dd8a8e17724fcc217011d27de28b84ab07d61b2c1d943cf94c229349f68a5e801300241e79274921b11dc48643cf919221bc1e745d78246175a486c6cb12191c0e55f88511581077638190c321e6077489645e58bca08ba4fac21506da4e948e049f39c6e2b5a4f8c543242127be163801893db45ac12249eb8bce3a924f4c18f21b2466a4f2c2470af609024f1c9370c1126be94b864f0c1226ba4f0c4ed09d630b24efd2a500352776146951093b73484a2f8d3c93b314b442e87bf1a3637cc69b45ad8b5a119a44dc689293e226a2bec3711dc509261eb857d0491275e0ce83b293ab0e041bd8a8a93a712fc23349cf8c8e10cc3048f36939b0dec5fe49c981fa35c22e2c19d0d16171476349c789fe0e9a4e2cfcf19291f6665894fb1b55126e24d87d883b708540ed49c18b861962169ceb118e902a6054952b05a526fe8c188bb137b3bcc97293e6937300e438249b788ae125a4a2c6090152117c227894507aa006a412c14529251a1e1ba8687104926be10c8246935b3f4c87e81df222915a62848568930b261455f49ab8256048c00c47c5831e1f124d3c499134126964d28c711a7619ec68e49a5a4da31cc3398c6885430a842a681d29347510409e4707861e1c1a4d0c2950611182630d86090035267636986cb248d266e22685df08a11216339848493331bb437b82cc8563000415849978702182e1c5860a826f049c09b9249011d265663a8d3d27da34fa0d2c39d034907ee07f81fa8cd311dc3344993a51e22b24c7c613234d263614d85b4931705dc1d985bf2c49262610a8240930b19ec3398a72930718f47fb498187de326a4bec18f2336091439690d892db3dfca26496b861a1b624b4c0ed04dd09c620a921904e117061ad85c092cb03bca3d49578c32181c00d484f8cf203fcab1425d8ac60974961478d8f1a213a4a8c7bf22fd20e61098838929f2f2c7d18d96911716cc6cb46318cb618c44458838928f0e041bd8cec9283158c49dc67f112e213249bc71f23f122061c0837f159511f623e927884bb220441c400584ba0012337c25d0cdd06c612e81b09073097441c484f84ba213a2a0c25d0a81213612e884c8f0b09743c2478d84ba1e323c3c25d0f0d24d66de86731b3124b61bf837d14b124ae72d93b723d5248e07d80fd1915247e341868b0371221620a903309ca0f0c4424917870a045407e8f2e922b517c68b4913a2c656f48aa49118dce3662482cea71ece0c344374133a4ca4654099490386fa2162480cbc90cca35da47fc3fd232123f61f78c9891df23e442e88ee91f31efc6f98d9290d309741b3885b10ba22ec8c393e71c0e51b4394865b0b1a158c2f9886891ef0a546ff45af861616ba479cbeb29fe30fa478c0f306160a541669481239e3e7a477c4671b2523b6185950510b523ae7cf963d12991b1e0bb86c6898b17ec26248db8c3a4c1a425c371031e0a5459a40ed81da212a0ecc4ed01ae076458e48a5a6da4714233484b80ca04ca3e8c31900c11d8614a8731861656ca2d7c36b052a37fc1e044c789f21ef44578e711c6d11f6008847c895b1a6c7cf448d866a44da1e0c7cb117e381ca6883bf8d3604347cf4279871e0c2c88c425d84ba12b41e087d11345097624683bf074212b41e0827904ba1d843ff869b098e269c2d784e3114a25422d7c3c10ec212b412e8780898f09741df8761095a0f0424683a10ffe09e4277869b098e16bc398895709c6212a263c761098d20ae1bd88588fb3)) (q (ReplayFast.packedGroup 6 0x1443b8816514b915a60048df900a21dc43ad8c51001237e4028877109d6054c4e040e586322542028c0091bf2267402880e50eb6059456c40e59bf20024072831900a22674296824910ba0dac0b28ad712a237b2072c051133a002412481651c5901464ce87d9001237e43ad824900a20c641b5852d10ba13ac70c836b02a614b442e84eb1ec623044a88cf680a313ac0288f631c11014627583890ad256fc028852d10ba461c3df8603163a38ac317817505b203945888cf6933b00243b88df88fb300241248df902ca1dc4296885d0f7e007c3ec8e2d0d8a0c4c1c7935f024604ac14a836b02ca1d6c4ea92a3093e00844f6819b133938b656b8a7103f62af23eccdf900120e3c362831309d656fc086830305164b3c7cf83890ad214b4124877110ba1efc3ad8e2b0fb20c0c14d8347066e14b442e918727b22f6c034ce2700d200849e98ede9c5714b442d8719163a096c40583691d6232aa712c60f1e6d38861dd89509c33386470ecf6319f5386627587bf12a23d8c7064e1789d60e242b48b1d0c56285a02dc38f06160a54a13846900b6022a702c517011601ec06d931b003138068c38c5718aa4f649f68b7312a22fd24eacded1be124e64ea89392076094481a4147828e5014001424980121dac004876704912306296885d0f7e13ac6f68f631c0109261f084eb00120594460824908c6307c5968aa29c0338545c9424989d62304004816504922702292c02112ae091c12282192492067c00d424989d623041f08523096e141c294885d107a1efc42d800902ca092435f9124849313ac5518ad5157a379c1e2852508722a145388249061644ea460c8c107c238147004e0d9c2a2e5a704ceb118c538162318d5e9c030f846fcc523096e00241dd913e9beb497c97a49c18a5a216c45d918314ba270475894d11c0e0efc5f74df19c2a292a6f6c4eb0a0e14ac6f4c85d0f7e379e70a8a44975300ac8454a55a2ca449412a904693bb30247b18a6293ab44a4884824f2091270652e898f9ec6300a460c7550013263c46080091751263e52a85230a4e05aa150c0070541005e2bd80168e030eec3804009883e00221edd29707b5126e30789c08913127424d42c386c22772158c2c305610bde1c7848883e307c417b479386fe2752377c375131d1af620186bc8d2b08543d4440d8dde1e4a05acf7b016908fe0fa840c83ff0e5c11f402383fe008a1a1c35b0d2903361a180cc9bcb02b42698e1a9bc30dd4309873497532ea48858dd694ab23040048de114aa2ac42848b5c9bc3002446080c7124e376c6efc37d06f62fea6edc5b31ad537668858ab694ab0df41bf8a549baf16cc6b84d4789d644026a0c07f011532de1be838106fe298a004c523001205aa5fcc37d06fe2972004c00908c6230465b8d410a4e031c1f0892717f2118c1ad84eb11960eac28388170a7a35926a0ccb70012118c46083e10ea2031c4938bf91a8135161ad90969a83442c664c5b31aa132de004846311820f8460f837d193716cc6a5474986f61d225e4c62b16392ebe276835d11952ea61be8381185d2d762778a18968f14f440b48c1918256945a38ba91a262a3c5ae8b8897532d1c00483e1118256942318d05151a14f45c4c50924492d1e4608b471a1e149c68a8b77ab4a344c283852910ba2d763df8df31a112d1e00483e11182118c68284631a02149c68385070a7a21742338cfc967b34dc69a945f1a352cde07d8f2e966314fc29cc3690a722172596c38b0a462c74a2482b70c0618ac056810d132523068758b2d0ec62cc459b8d151a22031c49388c119692cde0048b31165a118c2758763018e249c59ac3e12bdd2cc63a88b2d8012343c58cc46307c23402588d1890cb62c2637c8e37013202542f885f50f1910e61e2843893271a6c4c94af79c2a2e9a50bc0ad23aa24e450b49e186ba3762369ccc127b22e222b3c37124d22c444a84009801243aa129ce7b14c9002636980c7124e094c00489e115ee2c242b38bfd0ace20a440e88130a56141c61d4b11831e0c8a584c9cd18ad2bde0638b090a4e249c57b837b18052c264938c0706f616cc61c4af997be19946c64af786ba2a22129c2530da5285e8249129049e475488449d98b663692369c0090da6305c2b38c0c8da7002457c86d30221262e5d386651a290446ad281111612141c295885d0f7e159c50b8d088223344c69f8d1f174a141c08846d393b22be4063892715ee0024ad2852313162c241c58e8b0c56475436990bd06d20762584c5671a41262e75883e118e60fac35d82491315276600489d895f32bdc004875713b12bde00485230ef6002429187810a4f18ec1f08b6482330a5c05181048013149c00480c7124e17b408c49cd8a0e042c295460b8f324102293c5270c160022343c37b1c25182e06384d9021a249c1ad8a8921122732293c00904a70df408cc35b151104462758526801300241298c0b183213ac283852b10ba1efc57b8c0b09d63064283852b10be1edc42e87bf10b622ec06389271cf62fdc3058be52696305460680fd027a0464088868684a7094c0048af90ec613bc5d08d0f1c2a1efc69c885d2bf12be6063892704a60024509c4ef0a5a216c42e88bb0f7e1b242058d150e6f503c65a440b9c2a59249a58ba684a7002406389270816094c3b18eb118dd094e19084ef207e) (q (ReplayFast.packedGroup 6 0x390a509c009028e0e7406294690242049c7228e4702ca249c2758b351425391e01086ee9c8b051c485c16527a91f963f2890a8a5b2a24296837b10ba1efc7064af995f2374a721c37b15112cd62318b349c8318e4a554b7589c62dd271fc3bb2a0938f61cb92449c770324a5e4e3987022b7271acbaf149138ce18a81bf00fe546214ec0010539051e0a390ea9c631d8c42e88651c621e643c992229c631efc54d92af04a538b6284885b10ba21948c18799242a58dc10a8cc3198254d419a91b09c3b1efc69f8e7b23620dc463a4de990ba21943df879926020d6c9988e15146d287670a8a1d174d1f460649488836f29fca078abe828f051c0db80091bd21f443b38ad68fa31d6c3e887671ba11f463b3850907221f448c19535242a0d1c6b08cf68fa313ac3de8e7b1c2a32ac3e88bd89bd31dc40a34b8381922e0631f94bc940b216c42e91830f7e4854706490b87c22ec2270ce7b1c2a2e0a0a3c1b70012242c0a384e115ae1d5456c44e189d6138456a940f1509138628384eb09c237a429444e18cbe386413ace0f14e9051e284890b036e00242758b8104ea051c2708f630a5221743df87551c1913862758f6319ed051e28484eb028e1d54294885d0f7e38545ed41478a1213ac715852910ba1efc70a8be1170a1c7433b889d140a0dac14a830b00ca099c0a382f284eb1424004839109d60db410a84e11c3a1c6c29487550ffa01849328f130bde186400e8f231e9e008406082749c3b002427084eb27863872715c5091c1d138632f84e11c33032426744e18a1213847078cb0970314241c884eb1c32216c42e9183117654d43df921529a2381c10a8e7b1c2a043434d8b811f3e2e4a70cc5091c11242e004875f036e242c70c876b15bd38662838c2f1c1221743df8e15146b1dac52449939cf6385451a490b80121d7c0db8509185e242c704885d0f7e264a704c4eb0a51264e70a876b17c1242e00483910a4638248c188bb2a6a3bcca68890b1c0e02b408682671325382628484eb18fb216c2944475899e036437741b788ea06dc0048c7d0eb638242838ad89c1331f46f6c5ad157931f61b486650eb60e442848c7d17b620b4a9a942d068e2e4c6b0c313226d20b61b484eb105931f628485ad0eb6540c6d34bd79cf638545c34bad822a0e1459b47fd90b621748c187bf242a39ec63144758ee206de00481b708ea1ff49e189298cca2914484d4ff0cca13ac29f8f6310ba2e042d58b928ffb4f0c3984475836e0024126848b08ea1ff442e87bf210e1be410991108ffb13ac294852d0a0e37b223ac4750e6319945eb447595aa540c6e741b78ebe00241c8824d091606dc61793ff068e0ce4275866529fe084c5258a350a0e503c2948731146d084ea7f86650a7e084c42d885d170e24248c188bb0f7e461ca6893e71c0e044c087858d1621084ea7f945f06d2199438b84eb0a1214fc7b1885b10ba1efc8c386f9029a462471b8095085203cc07a866b0cda17c480087fd08ea215410987eb172e0e34405465f861601820dbc009072230bc57c93ff07c2083c38b84eb0cca0da45238929175a0e345c481b72b8e2c743fd87bf230e044c087858d0cbe2c22617c391185b08549ff4c29870606b4abb4c21904a0062395ce15013648fa152c3670bf61c5c70a809b0f7a1f0c395880b0fde0a925fdc0fb021a3cba0dbc463036d2cb673d8b7880b7119c028d1c71f450026028800900b630a2004c4ef17f600240b28051165a2adc6108755156930865968051001205945fd8ab702ca1d6c559945f15552cb6004805100b62fec2848d890eb636142948f632b7e217466a810d230e1d543688b2d1b0d2fee277800902ca016c0288ab100b60144004838b0a0e35ac23395c71ec656fc42e869b19aa04343df8f9f16630fbc6424b2d9f3e4fb4642405b80a200243af8b2d185e1dc4283805b0ed630b2596c00902ca1d7c0288b2d0ee227fe2778d8d156e14244ff852910ba215c8c393ed0b563222596c0090ee22cc4004805109de0594596876b15692f9e7078a6896630024028877109da141c0b28b311566503c2948a7d10ba461c9f685ab14d12cc62768b2c90af1dac3af8d8e849339ec5f3405b89da1c8c6158529281e216c42e8bfb230622ec8c3885729a2381c9f6810d0d363e7c5f3405180a20924004805b1842313c0b28b3114b9308602d805104920024610875f02ca315c5988a629843002402d805104921dc40b2846309d631f459883e1184131f62838a5f281e14a4527885710b9016e02884630012016c63e875b1ac20f846af4c7d80b601442318249001231f40b28b3115aa37e6a2f8abc9bdb2cc456c4d6180b6014423182491a8231f61f08d5c80b7014412480090ee2118c2758ded18fa05943af8d6515be142470e95bf1c1e043402d8cb098fb05946b0940f18fa0f845534c7d8a0e14a442e87bf0c061a6c1f095bf199604341f78f9f18f935861f08d609bdb35040b28ded0ebe2cc45114ded89d614f442e85290a121d7c56e4d418a0e13ac29cc5390a512fbe62993d916dd275656f93d91495270662b93d916e526761f78bee918313ac4c74857a30e05941e7836b02ca0c2c14a8dff14c101461f080508fb3036c045456989d614ac42e918718ae315442b89dd10a22dcc5fa836d0616380202dcd4100b501462b480091bf2) (ReplayFast.packedGroup 6 0x385a4c8c99115d2216c8c188bb1bd63e6c543499199d22b1c6dd8569a42a460c41644e1801215a4275891d09c226444e087ad10ba1efc0b28af6938336fc3328bcc932313ac2838e0f0a52216c42e88bb0f7e38544c8938516e22d7c2d58b62932305945ce44e189d62404574885d0f7e385427086c90b562f7248ec4eb2c862474294885b10ba460c3df91871be238544e0957b1799247627589910a52216c42e88bb0f7e461c70a891d28d64e14519491d9c2a13ac5208bcb16d224741c69449056e381c058810f0d3e2c424c8c90115d2216c42e91830f7e3e6c70a8a46920324046dd4569921615a24c1c1651303276c69f496182ca34f229cc4eb02ca14e469d495982ca1dea355c6a10c0515a6004964309d61aac2b48adf153a383c294836d14ee1ec442e45698012590c35584eb0ad214a442e853d1b7e315c476c389183515a600496430d5613ac295885b230615a4695957b183115a627596430a5621743df8e7b06da15a41c48c1b193e1ec46df46ab89d61aac294885b10ba22ec3df91871cf625644b0938514a2298447683ce92c32a4c56488ed14d9256654c8adb11da29ca3d8c30b12a11aae275838d18361ec44ac8b1d1c1e14a4ae382b70b1a217434d869d021a043c08987bf230e14f43558f9f1a512566275838d1836256491247b189d60e3460d852b0f623a2c42d885d0d3616348c187bf230e534473d810d021e044c4ac869d0d563e7c4c88b111a5125663df89811a4e36ec476c30b145d1aae64e8959161114b640a84c72919051e1bd837f14f904aead288ec801300242968147022204ac8eb8d888257442c095453b86b613bc284837f119504ae0a38009022204ac355874f1a2a2584547839d018a249ca348121024e14ec02d49618e9e13bc064805b099e23b67b18cb48d5704ac088852d0a4600245bb8b0d1a29157673d8c668a5b051c3b1852c80b734545cc8d090a0e016a296c009028e260c088812b0a5a0314493855d1a2a336c1bd8dd68abb13bc8808b768a7732d41c38507042a4764010853b0c56466c3a1810918cd0b4e7168e30828f0024088812b0a5a0e740629469021a15740a382d30256044468a835b211235c20a3c0c5124e051c355455d8aba148c09587808e6f1cdc688455d80120444095855d0a5a0e740628527124e51a468a8cdb021a13bc1bd91450c02206404887b714b11f9655b8cdb0e7b13bc7b1455d80120444095855d0a5a031449386ab89de141c29488650f321aaca07904119691aae432879910ba1efc82086c88d0f376454740b5819218fc98480b504e51576004935b0a5b43ac095c165022204ac3ad852d156e1d6c284855d08ce35c22aec50910b621748c187bf242a0fbc66d8c890ece0c4c1b582951bfe363a296c111025614b42838767156a16b4555452d8256141c004852d0222157442d84671ad515761c891832a6a48541a38d6119a904ae29681111562044434380090a5a13bc7b1850919aa13bc294885d1c1e321432f87bf09de04ac3aa8bbd1f4635c2095c65f06160dac3df85230eee157433b889d2ca225840958091000640ba343c52d02222ac429681110d0e1aac6fb8cd48d5714b408880090a0e13bc707852911da3212343c1111b0914b63b88165022214b43af89fe8a5b05943b58009022214b42778391049a285450796390e7a0a8c3f286871b1637dc66c4687849a1aac6fb86870a7d1aae1b389cb19ae3e8ca168115115e49c471b946d0d5e1aac2b185f312751f965dc8df717191cf627785070fca2cb46fb873d0a512856559940f14f9283e10a84ef0a0e0e44a9a8c7c8a5b1dac2778507141e14b42944a0f8a0e2f9c277850712df14a471f885a90d339ec53447e59cf6321a39eccd90d0f25bc434455da30e2eec5dc93ed11ee2de2296c85d10b60c2ca8285ab1569118e06a8b80828f0e740629469024e04844938215004204dc1ba91db29450446088814700120b4e062873c841b11bc40641e3832a0832088c14700120e74062892728d2043408882d303c61d242318a2d1b4e0d64844446389d6384c6a28b92854351a409081270042249c0a182a085a704440a381651632051c08881651a7200240a3811105a613ac283852b10ba1efc42f87b702ca0e740628a1528d10b4e1ce80c528d2049c0908165124e08548ec80210a7618ac8cd82d308c6037c03f8d0085a7249c27587e505a5078e1ce80c5124e51a4093821503c614ea150c3750b6a0904150813683c751a409081270042037c03d8136822314b43b1855d08c604440048147018a249c1ce94690242049c9ad86870c7e0f8471d8e0503c51a1e1c08e13028e00241ad80c5124e13ac84b83e1171515760888009028e0314493839d28d24d6c5078a2d0d0e15747064a2d972e1b6c5e14a0f821a13ac2838381145a14ac315885b10ba21942a788050f7e1e640d58b352b2e283a59ac38105ba0ca4a934a0fa89a2e3a088c52d0222118c3b1814700120e740629469024e04840b289270c7e0f8471d8e05141d0446004814702ca14b49ad87630221284e03f80de8fcb141c75a852b16863162296c14700120e740629469024e048449384eb1c8a391c509852d08c61f944e68b3506f60f846644b3587c233324e6c3811c251f961ad87e48a5b13ac4e683590a5a0d6427585071ce527364e68b9706b6)))) (q (q (ReplayFast.packedGroup 6 0x221e1be8a18905b0a5456f8a31101b0c346ff44d7852a14ec5658399101a310c10a895d018a42d43d4826f09ae017c0b1859f1f5520361be87fd8b6636622b4c2950732050c2da821706e24a942b447af8ffa13ac3d785050a5221743df880d10b6460cb1f882d1cf629da416d35b07de32b2406c3ef17e91ebe27587af188622049ad8db88ffb13ac1be87af0a0a287c29447af90b2327a3c3c78b10991b965b4866518811b4ea278eae8d67351c034400d862a06fc4ba800d0f52234ca8b44bd8d1212f2195c4830656221a2fac4311f6916ae35893c489c33e7c4a691ad00ca4984a5644218f0e1eba034c0690842138469c4569861e1a2495194d502be0e4c9af44e1801213ac0b296430a5221743df84e10ad216ac2fa8a051be117d61dd80608b5721743df8e7b0ffa29da2b4c16509d636e44ee88ed15b1138627596430a5221743df8e7b1c2a1384656865f17b513862758db915b223b4628442180d213ac00485230a0e10840b58d250a52216c45d8deb197a13ac283852910ba1efc70a8e7b09c203146378ba106e2133c8d88d3689c313ac283852910ba1efc73d84eb0a0e14a442e87bf1c2a0e6442d88bb0286304c6378ba1270a0dc414a8d35018e4804187811f024a37fc69b85b50d12535492444218a0e13ac0b2842101ca14a442d88bb1bd62a1427585070a5221743df885b1176039473d87bf1bce29c41b6865f061629744a8938515ae1d9c56a442182ca10840b284e102ca141c275896f158913862758ac509c230f22abd3e7051653aa270c5070a5256fc301885d021a1a6c3df8f9f11f904cea50813288e7339c90a9183105a36da210c4eb19ce3d8c562440b9b6e19945e342d39cf629b2109cdeb149e4e14543406d818601e406f4069801201a410984eb0ee25034169840b00da2ba442d885d11761efc5788af71bd6592418782950ec61efc70a8ba52a1e37fa205d35b05a70b4c2058ae910b621748c187bf26023e6c57b440ba81a01b65ce8e150f7e217403642d389d61d8c2058ae910b6217416984e123d23872205d40d1a562a4c694882d230647a49a78cb8842701a427580090426050c1ce80c508425034294885d0f7e39ec2058af718ea08542ab91d8881713aca06852910ba1efc70a8e7b10be1e5442d88bb018a0e740a184730ad21b24578840b0d424e9c4298295064e18ac0a6814f216a5004079809106721ba437285a70cd60b4432c907f01bd15a610a91d90c56214c63885579d460dc47a7816c88e7349c6358b9d281e3a8c1b8821523b232e449b816c88430594109c0690a4605ac004964304262ba4210876b10ba1efc70a918709d630bc4ea8bd717c216ac502442195d221743df8e1510b622ec27580e51bd630bc51b8993052a0dac1858dff1469084e004876b2c8609342758c2f120214a442e87bf1c2a29041098bca81cb0e3460d406988421d8c034406d88ce345a034c0090842039427580690aae272c2828ae910b6217442f88050f7e461c3db8e7b02ca30644d48cc31a7e2bdc63a811b0e2e0da437c91910e5249a40c780f508522ca440681ad08e604fc171806d0d662c222abc0090842039403484eb0aae2ba442d885d11761efc8c38deb1cf605944cb86d31982316458e836901ae0dc431585ef12a21c3432c45578a0e0024210856901c901a6275816500d234ac69f8ae906d2262c42e87bf230e39ec8c8872718ea03cc335830f0aad01a60b286e109d62474574885b10ba22ec3df91871cf638540348ba508b6243c5b1904f01ae1c9c30185f10bea109e35481d98d5a24ea034c16500d2305c2138be480d3141c0b2839909d60e2c30187430d3607641878371052a3abc8fb811f024a031c0108069011a037c03e944e83b318ac1c5852318e60da429e80c714aa42f40ec491d8a0e15a60b28d290b5a345a072c7632c8613ac072891d0ad227744768771153915a6b218ced1b7e15a4565491d89d62474574885d09c223b43b88c18923b1dc469540e589d60394574885b10ba460c45d8f9b1bd613843b88a7889c31efc70a8771153628e4213825281cb13840728a931a5232e4a12882c81cb13ac294885d0f7e39ec70a891d01ca290248ec4eb0a52216c8c19215123a2ffa072c36d15920394536491d89d60e2c58e862b0a52216c8c192152b1e33ac6a08a1689c313ac294885d0f7e39ec70a87711a522e746358427861e28ba210c4e109d6002429c8165281a14a442d885d10be22ec3df883d0f6e108448e8d2b1a4211c407e8fcf12be120c1958427200124762758165281e258465c8399123925869c293a7064e3f3c606491d82ca345c28f80c726ae55c2210c4eb0012138429c8165281a14a442e883d0a46349c60a8d3d07162c742588d1d0c56031c52a847101fa1084a0a45398a4614ae3b5816a89c3002427084eb0a722474295896113821eb442d885d11761efc0b2840a8a5724742958af88a7313ac4c8853912c2272c3d6885d230e059469f85671329272e0b28d2a92c3141ca07852910b622ec4b0938502ca2fda4b0c165197114e64b0852b89d6141c29c852b10b622ec4e58deb02ca32fa4e5c1651a4d264627596431322383c29489dd10ba272c4768a7715be2a741b88e20939733b47b18aca932313ac4c8940f0a52216c42e88bb139651ac9c28a4e93972ffc6758a810a7a) (q (ReplayFast.packedGroup 6 0x156c81485a9065626722d4c505110d156e275835b11964f0c5fc453fa7861d4461e83cf86fa16cc6c9427586ea09d2195c32b186a0b4e1d081430e3a156a13ac295254a1b3a068c133009213ac004827505a636dc282852910b621748c187bf107a58fc1e784cd01a214fc8148ad68a7f1414275853e81a313ac282852910ca1e6451083710a5221743df8b592bee45f418d818f012203cc06889ec8a7f0cac61c448789d6221a1e7c4eb0a5221743df882c85a70024024813304ea13ac16985050a52216c42e88652306461c3cc963f2b4e20a433583cf06e21334243853f20521cc4601453fa3622972266c3a512010f3e27585050a522174432879910b6460cb1f883d0f7e16a4814899d06fa1f541958c8e85a70024024813304ea4f0c61e82d311f2205a169c37d21b509d627582d3079e138c27585050a52216c8c1963f04ea40a427585050a5221743df8e7b0d4a0df45f943cfa786138c620890319390b4e169875709c64f0c27585050a52216c8c1963f10ba461c31d83cf1e1e1a6c27585050a5221748c3955d0bde217c3ca87bf1cf613345f895850dd10f3e1e7837d175d0b4e31d93c30eae138c27582d31e1e031c26c925311e60df449c8e8708621802169c35d125a0eac40b881d0f7e204c29f82d28e63050c4bd830f02f64362359c37d0fa91a962758505143115b61d290ea899b1414243c52906fa2782239c53b158910ee29d8ac888531a9468d41a7861620ca099c133009200240d384290f5e13ac282852910ba1efc70a84eb0a0a14a442e883d0f7e216c1958b9a88530594024813308761d5402488c10eb613ac282852910b6210c2438117085213ac47685050a5221748c387bf17de2424239448795ae24a439844739c2a2dc221dc13300921d5402480090ebe102a214d2e704a71a6c24a41df819206fc13b41a7826601242758009034e0594129842903bd069e29181a702d5077e27581df04a71414579852883bf2e743328d28834f04cc02480090ebe069c27585050a52217441e87bf10b638541958e7b16f5069e3aa840a82671acc12984730092002487588fd034e10ec1d081430e3a077c10a80c50265077e1b8886f03be063c18d88d283bf21bc2758d250a0a14a442f87b7090e2c8c09f806b099a3f5c385911703be43fa266c06b0e1e1c34aec84cc834f012487583a102861c7400481a70ab70854062813309b1069e00488fd009243ac29083a106e213ac437890f1a4a1414294885f0f6e15b40c78487027e04f403580f3120a4f1c0d386c7005624449bc41a7874214849e38f0f034e52ec7a3855b05a115b627585050a52217c3ca87b710b620141918cbd0236203457a8b250706451c2b6935101e619ac761480d827e04f403580f31019244650082d0921f23f4480c5230f0123f6271804891a74e04101480d9fae4f1c508447382ca01249e180490eaa11cc27585050a5221748c388c1101a2a1408d800910be1edc1dd88d3031e0dc409e80f3059249dc4f948d3826228ac09f909b03be475484a48c18ebe0122239c165009200243af875508e62b12416c3ef1955203627588ed118111ce28484728d67012438e852304a60a54359865f12ba05aa359c6b304a6012400487af09d61414294885d107a1efc42d804909c60cac68d46cf852a0e6c18686ce8ffb461c3df932e82f7063c38e83711dce085c1cd829502864a940ce819b02f60e4c78789a709b11ebe2718d248d9f39dc01586cf038e47da359c2530d660c2c02487550ebe05943d784eb0a0a14a442e883d0f7e216c1b8895106562b023d7c4eb0a0a14a442e88ed06160dc44a88c4e8d67094c185804900121d543af81650d6638242848ac48d67002442e837112a236da129c2532786012226bc0d909b1094e024800904a6135c12984eb0a0a14a442d885d02ca20f43df86b318d20cae2388fcf12be03f419546b389d6141470546a58cf2556a26bc16518d6135c3ab8d2489af349ca7f8d2908531d44692425389d610a426b85050a52217c3db885d0f7e094c476932301f62f9226bc4eb0a0a14a442e87bf09ae1d7c2d4ce7b14e1135e2758c1b064e23b427585050a5221743df8e7b1f9e2fa2214c4291c121424549875f158910a6275885d0f7e10a43af88fc885339ec63542af8a0a232a034c9111b7d0126359806900120124157835b08522ba442e88650f7e1e649988e0c8853251c7098bcc865f0c347209517124a0e4a157c6b300d2002402482af09d61414294885d0f7e0e9450e42af979a14ec3d38acb1886031470a87bf102e1e9c621918d169a52246dc404989d6012415785050a5221743df835b1f9e28641bd8ce4855f251c3fe404989d61ebc26b85050a52216c42e91830f7e58fc44380490e360a541ad814f1f9e0244157895d18750abe53182372329012627585050a52216c8c1963f110e21743df829506e20d6c0a78091009220b4157829518ae2034583404986b613ac282852910ba1efc0a7809110b6460cb1f8887052a0dc446982af18ae01241878dfe855f0dc410a8f3512b901261b884eb0a0a14a442e885b230658fc44388650f32234c1ad87bf029e024411b83ab065e0de48be80f501e6217c3ca918718ae25247008c552b4e1ca4934866d0852066c1579001042e11bc1c980f100922c2435285a90dd1234e56f91b114c5) (ReplayFast.packedGroup 6 0x86401544bb852a0b42159c2b329c509ae10a81c104d60b1c010440b86ea18642b88734877f0dd430c8976868708541cb898c85a7063c0e393bd040a03742ca9317233509a633a8342849309a473d40498256016c3a7824905a6051c024855a869312ec8c5424985a6051c1248049196a0d6c574885d0f7e3f3c66742d38816051e1df812b89d613bc1a4814700921eb4432879902560b4c8a28d1285a71eb4432879900b6012441487571a1d04ae0248249069213ac27787ad10b6460c4328799025621748c387bf0a0a336465a955d04ee092402d804900122d7416983ae825704ac2a7853f0a5e20a453e44eb8692102e124804900123344685837b08150d260a3875b00b5051e13b805b009200241a484eb028e156e08d84ef0f5a216c42185050ada156c68841478092092427783490012016c13b84eb028e1eb442e91870f7e141466c8cb52aba2d7457182d39bbe39c41698b8c828f1eb442d91830a0a14fc095835d028e232a1a4c16509de0024024805b04920d243d6885b108614142a7855d1ec62acc2b6c6a7092915763af8cd4869333447b1834884ef0924024800904ee05942b68505031a15722b6ccd109de32044158d0a8abb3174633855b86f62d7213bc2490012012413b850517ce383c39e8c5c8a9f046c08b8a7c825704ac54744878d3624fa124c05b0092002412484870ea213ac574885d0f7e153ca268d6a8a9f1d543a88d0e890f092402d8487009200241df84ef0a9e1eb442e87bf1cf61d44642454f89de342c640885907de03ec1be87c1184a1edc4d144878492148c0b583bf8eaa016a13bcaad0a12383c640424989de0024024805b04ee121c3d6854f049215746c3885d0ab6343c42e91871c6e1efc37c88650f320efc5db455d8492138c02d455b852a05ec1b887fc849313bc004804900b609dc24387ad10ba1efc73d8c8509de0024024805b04ee121c3d6885d0f7e39ec633835b0a9e1414465837d065609222a7c27721d514fe55a963f1a25121e2778487190213ae2718d74897b0c3c14a81430e6225ec10c92a30d060dda243cd0b1af2148c42c94ff06fa35dc61287571df509de0b284ef0012012413b8487052a0c2c1b587ad10ba1efc0248dff156a306c1938fcf1add121e27780090092016c13b87ad10ba1efc3af8b3084ef35e413b834982ca2ab213bc5090691016e02d80490216362202dc27700b6012400484870562442c65a42b18a0e0e1c35882b10976571a243cd0b0702102e2d98d6680b7121c27582770816012425e83990a7e0dcc14a830f0ad2016c277889b16561e4229fc04909de1eb442e88650f7e1e64820855c897b14fc25e80f309de03943d69021151d14fe27780e5151e211453444eb84ee042c0248d0f0e223612243c277009200248858d0a84ef0594205810b009209dc558847389de039213bc0490a0e00242778aad04ee1d9c6bb440b8092042c205910b1a1d102e0b284ef0216012420580e51561102e283804900120d246bc42b19bd6046c2d5410b89de002402482b108161eb442e87bf22fa042c4e4440b9af6141c6b3810b08cd0efe11683ae869316b46b342b189de102c3b183490f5a21748c387bf10b622ec432840b056201241df82a302ca261c68a8d131bd60da48c886f91c6e462465a80f50ac619ac1cc843b01aa0ce45cc82270be611cc9ff8c0a88e71c641c5860310221aa43568786877f0d243d6885d0f7e0ac402483be8817012415883490816242c38d87ad10b622ec0b28d151a221cdc9c282951816257402d440b8f5a21743df83bf82ca15721a4c2b1009200240b28d0a85630ac402483490ec613bc3d6885b10ba460c45d87bf1cf60efc2058a8f156e2ad41b5843b1bd629f221dc30f11ed102e3d6885b23063e6c3b88d14877f21a47cd8c88869313bc1a482b100921dac20543498562012427783490fca039450a434980920024b2184ef077e0d22205cd1501ca1a1a1dfc2950f5a2174291877b06d60c2c6ff885701ca2ad21a4c7ad10ba1efc42d918317ce3e6c73d8c8885630024b2180491af613bc685800900922ab413b87711aed09de1c6940f1c1e571c15b8cd1077e3202099c13312be10b4211883682671ef409987c084d303ec13442538c7e24f2099c83f1e2103561b8814307320c3c14a93bb29aa0b2c95292a30562057c36940d1861a509a024c0d500921d3c09980d501a2012400482770a0a2ba442d885d10861efc70a944d090e15b45b38de325ce0434129427786b609dc3a880c709b20d245e38e150f821efc3db8795102e4cc461e92e70d3604346da8ce70dd2077c17e82f1027e0ebc2d3943116950d263d38bc684ef1d4423940d581aa03440998049001209dc574885d0f7e3854a268757178109de3ab840a81ab0344099804900120e94291834907421ffc1ad84eb08761414574885d10ca1efc3cc8e151cf64cc4243853f01aa378c13b878105fa2dd229fcb6d09c62d7a21dc3a50a460d241d087ff06b610ec372864d0f020cac7a394bb1c762d943138eee88770df43d383ab15122d1c5e5434986920e9427585230a7610ec574885d1bd21efc4c98e1509c63bec519443b8a7610ec3328a4086930df429d87a71482141471a432b8a420d2431e80c50a9e0bf426c40d18266012400480d10a7e13ac282852910b6217441e87bf0ea2))) (q (ReplayFast.packedGroup 6 0xe2407d84f7291639ec69187c1107e346421c83e119fd104e6e08413084a254c52d845115751096240843f084912066468bed08a30df42d9443f89ee2164196837d29d230ca21ecd831092329a209c37f0f3e0dfc4da884919190cbe0538866846b029c46d42238ab61dac3a882230d5a2e7a111c55b04460dcc11a946f0cd613fc3088aef0ed60cbc209843d1a5e346465d83870d46511445088a3117620f43a084b9097e12041e19032887b088c11a84ff0ab618445778413065e0dcca37866b06b20e042d983ab1b3a337440c87952889104e19787190ab6088c1b9823528de19ac30884ff0ed61c6c21e8d1909820a04691836501fa13cc28593fd112a210420987c726de114221ec32f0ab6088c1b9823528de19ac27f861115de1c6c2608281087e367421e8dae898314ac2ad443f87021c442d98d90865f156c3a8876b1b4234cc19795230b650cbe2ad823504460dcc3a886111b4251bc33584ff0e360cbc1408db3087b3e8c07e84f327110cbe2ad876b0ea234cc6d0957d0b650a06773892701b20314a4142358ab61dac11a8bbf046a156c5cf875111d22f5211ac55b0ec608d43b5855a846b0a042ad816b0ea234cc6868d2f046a32ec1c386a3290a385411184f70b521ef43e187c1117620bc3ca87410e7e130431580c707c23a949888cff08360fac1d386e90bde10f41fa843e846b05ac4a982810ab605ac111871b06e63b9c1078d0d0b521d446998d231a5e1a841b28e150f7a1f0c3e088bb0fde1e5442993850c563044062940116421ba42d386590bde1cac0f38234850305ac140835907021ff41d542818ab61d440a1822306e61c6c2fc855d06f2548c1be87bf052a3b9c6258817247a086c06283af05020cbc5aa45f98ea2384c6c141838c7e3db2058c0bb282502be108835f0e5608c477985f9030602c4057878c8d0f20b467a45cf8a2e15b641283b6884b35a42b68d72855b4aa4a6842238ab61dac1118b9f084a1a1a111c42504460ab2229c45301bd0ab66368c5f0db63232111c55b0ec6088c2128cbb1a5e235468c42238ab610943b18321020e03ec74182ad06f60a343a8905f0446205c4a195331b410ab607d810706be33c466e867929f653a44228e1120da1f04443806b096e200c2e78eab0559088e1af880104461fea2aece151b0510962ad876b0ab61d8c3d9855b0aba1d442128bd50fa21d8c1c08b7f06ae0c9442b86832ac2290a212c55b0ec6156c2ae8751084a329c651816b0e2203144938c96884b1f44192855b0aba1d440b580c5124e23041408b3f22a61092460cb5116aa1c445a447b3973e31b43e88b210f6634ba3fec7fd102d21fe140827d15fd1f462ae87d10ab5215e5bf8bd110fe2f1235fc517137915762ad876302d60e6435f855d1a5e254c6368d230a161a841a48835821a1f960639200869303ec09e8349049115761c0855d188e328c5e8827d106a13cc6ce455d86b605ac1c083ab102a22ec9d388170f7e254c2ae46bf8ab61d446998c4b17aa1e5c40b87bf289a36822adc8c11b8a2f3c2ad8d2d0d7e33bc0b28acd269e1f943e547d59bee370235fc6bf118237142ad8d2d179e059456687e507811afe2ad8d2d0d7e1d9c6e046bf8d7e2d3c6508bcf108a366a35fc55b1a5a2f3c65088c11b8a215c4658165159a4fe462286bf0f7a1f5242bc55b1a5a32844608dc510ae232e67782e102ca2b3242bc55b1a5a328418888569183156c3aa8d2c913710549b24887961e0a3458a47af8192145c3d7459586160a54aed85d5286a16544a6487786ca4222434cc4b19ea06b45aa486589fe1b4a31dc39d0286147c6f184150c7618123d9c8451a310d261a487b290bf0434408485781f6546a422c679020253ec8df93e2906f235455d44878e3222ec3f9880b090e1cfa416c8d51b41204627b8248901b30045f682e1188d1ff63df8fa31c2a35a22adc55b1b8a0e042d98d9a8ab71ff42ad851d1af91ff65e78c450f2e205c3f2c7bf0fab3e8c6cd47af882a479c2728477063d1e7e2d98d688da71b4c3c8c0c70a3e0f6c962474d818e1cda225c0c5124e147c6f1841508c2049408f83b724f20d348ee83d30895105e27f8417018e254c23090bb23ba1af406f473d830228a2369caef0efd113620a844c8c77128c27246058a3e050c20a80c724022594272444d904a10268f383db07da1b4a061c3730a3213fc38d84150e6e209405e80c3076e0064983844d1bba010c30280450c7610243a6872d2b6d1cde28c84ff0e361054962882501ce0fb41db84511bba10cc204847723761ada28ec51d0e630324a6246e58f3e006a369c3b7260d1b3e30b89c68d0f2e441bd86868ab7156c36789cd1b891b3e2ad86ad97aa0e0434346a994b638f4537455b919a0e945e78acd06b2156c06284d9021a42246cd46a586fe384a343c5b3177d1a0e46883aa8c9b030c00c46418e5a51d22e0c4f70b8118f61b095208aab0e6caa54305842a0e7c1ba84cf01b203043ee91a713ca24dc4ab830503961552261c4c302b118ee32082b90866102446f45ab842e4f4a2d4c09b173d15b6238858482e705cc0ba880a8abb3644a7d8c968ab731143d38d2c890b11c4242454f8d221182106c50f0e32083470d453faa7e21da222c18f233627a422291d28a5f1afc3de4231813608c470a407586fa0a3403a879689d7) (q (ReplayFast.packedGroup 6 0x8441af8e150f7a460c45d880b29a23bcc1458291051e0434181869b0e8a18bc3168255015d055686f913682330d7c27b8231066253c2078c1af04c2161c0f640bf8bd23f7a05bca430e7a29ba043c07d00f2006201ec223065e088c1ba871b007a02dc0a18087042a42d4062839d03b63d3c306826f24ca028c010859f038201944ab81a505661324b0e4087816e0594111803d010e02fc05b85690ec6071c3a7827528b203c413581ad23aa43bc38790f281e30a8459040ed81463c5a05fc223007a046430980bf0d0a1a3421240bf844602dc043803d02321d4415580bf04d60c8c30983751bc21e7426484e7033603c4166833f068e0a5c12380b90122027c0b188c9043203b4a4290ef04fe2302078c03d0446021c08c8751055602fc19186130f3a066ca2c826b06ea03cc0829217002207340aa834101e2091a10cc869035a3b3c59040f1807a088c309879d10e23784273875101ba03c20aac03d0446184c3ce88711bc2139c2648751016e058c06d80f182aa343459081ad135a0f342159102817f02dc0a1803d04460dd438d829507323b9c9528217017e00ac078819b057e0e4c9af85a305fd03c601e80b70732088c0a18375052a4a9405f802b0e363b9c10b8613048a028c1c980f104ae086441942ab9822312c4748c3284af16642cf8822843300f43468685016e0e6411187510c26050c1ba89a105ce4bdc99e865881e30a54160810526be086417f40bf8e360dd4773821707320a543098de10996132412b819b0726058c05f80f1057a11a417f4257848a4de405182568233021c05b81c70efe0464191886f21de09d413581ad164225b45a24119816e1dfca018143007a088c1ba829502f64a94155811905a10aae0798087038e34b41d782ab102e233c61342ab86fa0ebc2d98817119e35a2150c5b316890466342868d06ed021e111803d031e021c344831b21b20462043c223007a063c05b814306ea021c309931d260a22cc95282a1005616f406e859310450a8630993050146063c4598de11da6132412bd21701b2058a043c223016e00f4043826b04ea1dfc2909403031e050c1ba8257260a1e9405192a505420b4401593c701ba2412150d21709ad095e396825684eb30446198f5f0b65095e111803d031e0dd41c182751a3235a48a28919102e02443df825684eb16cc696426b99763d7c135408782860e6413a80870efd02de0b580b70ece1dac3aa8cef159a1f546e24119a3360c6c3f681191ced09ae2d98cdc84af466c463834726c503062b5891a816f05ac3b58755159a00f411180c106161d9c3b580b706ea16546e283c10f7e095c396826b1f4e21c46be82a112be366a150c2a101fa366a150d06f086e41a2135c223048a024406e895f0e022d1212bc30b052a2154a6a9217020a209c7cf8219802220c205bc29505a602dc2758e7681831c6c26791950182127a0e3cd2d188a09fc5a740878c26021c3e241558b6611246d0408784320d043099305031e0c34051857d21b2485c01581c701a100f601e81650ece00f4150808718be328c5378df70eaa329a043c223007a0a840438391042a0554135828d04ae20dc5674257aaf2095a135ccd3150613dca9a94f682ab0a841358154854300f404383910446085412683750e36133c18280c1093e0d0c49b852503960a843549181194d0a86111803d010e0c141c88215099e030424f85b505160dd41a18021048205fc15589370a4a072c8c082a1155d0aae6c182a189ee53c2043c03d0ece00f43b5808682ab1a1c6e440879942021c01e815502ca0aac1508dc08557203452d42a199de0d8412c82e10f7a55bc5574155810e09ac01e8c4b1b0633d4a2c84f702ca0a341b08ad31cf604543de918309860552043c03d0ed600f40b28ca1044600f413582210542360c557808709e635a2150cacd044600f427b82210542021e73d87bd1176460c1c7871929a24f9c1c68ef31c0e043434d8087051644dc18483111c4d021e2c68e7b0f82200c1d880fb06c253c4155833302de15ac32d80870bc6096c41c42a19b8a09ae3aa803d86ae00f46368223042a10e465d84131a6605ac76580c5073a348c150826e807b088c1ab843d02d61bbc46c803d08ea08541ba8143216a03141ce81db0c6a09bc506826b077e490221ec357087a1d3c21c9523087e16cc646443f84460d5c21e874f087210fc10a816b018a0e7413781ab288224ba21fd523087d10f621e877e887f317c4248cd2887b104c1ab443984464684267442181920c7c1394413a786088a1abc41306ae3044686842109ee31b465d82230c260a341c183750ea234cc38c80fb06c253c40a6817f0f7a53b412144219a5a0d5e1ab84808167014c21080b286af0d5c3b18438884b0ecc0dc85b886af10e4209832102d63d7c07d810720be10941ab843d018e407412a94b70972216221cc4131ebe10e2209c2230826184c1ba8fed087e130454a443f88263fb4111861306ea10fc22884c114dd11461c082230c260dd422884c18732031c3f28125023e0084122824701be00dc924445190922aba21fc41308a20df421f44518ea2312a21fc413087b1d4421e44139a5a104c1c08438884b109461344399afa2124650441388261d3c6e2442590922fb2209c4131a6630446368d0d0736109454a885f0fc910966868c6d1a5e) (ReplayFast.packedGroup 6 0x1460458051019d030e73e9293289101460288a5f09de030c62a85091ec614a4602827910b5030e2778a5f0a120dac7b185290eaa301442e858118a501460a38523018607043bb814709fe08d42848051071e0a5418584ef0a52216c42e91370f7e2dcc7d18c3a80a314242778f630a52039c0288bfc8383051c06187550a120dac0e08f630a52217411182310f62517c5fe42318a120704294885d0f7e3d8c61c8c071f9e0c9c60d82b714123102111c509038214a442e87bf1ec60dac6018295061637fc61c8fa316e1030e11180c314c1088e277875514c6141c294885d0f7e295c4af8fa30122219c51941ad90b606b20e0c4ed038108662348826819f022c87540c3a8be295a045c08b0186033c0b28c12842f305ca2f8c0c819f033c3af80cf0186022c2718be4819f0594061808b17ca016c10c8c0f09de306428387ad10ba20f410b8c1706e61844067866b2886303210cc2230432305a111c4ef1832050c38d83730ec6184427f80cf182a1a34342940f17ee0e6414a82811e860f9c08542199832141c10bc5ad1819054e2d68be881cf2dcc5b7940f16c1030e0b280e7011631bc06181530091030e0b280e7011631bc0b280e7011631d410b8c71018631ac74493848187039c0458c750a0e016c0618208842f141c3b1820998d216b463941eda8be323a0bccf1524263f5a09bc4e918d1039e0bc808b02ca148c02484e301ce04dc1188780826f0e843a688e681cf012429080c7258a191c1d087e500ce039c38e81ed06e2029c10b84bd026e58cc302894b0b8a132c90b92bf1332437421941378d761a2c09b41ed8e9e138c0b281ed1a6e34948278d1a83db012429080c7258a191c1d087e500ce039c271816504ae1aec1f08121093a1a2c4378433076e09ac98180df09ba020416794cf211e077459141cd82361a9c24841af8f7e065c0d2cdab1f462f820cbc5ad1b4d05e60bc80490a46059427f83730286031c28f82230da505e602d808b02f20e2c2778bc90a0105e62778983034a059469f80c70a0218ac31b891f043234840bc904f0b5a03f46f98d2b097e1ef43e087070d761fcc41f8cc3037201542418c290b7e0f0c59481970b0506960b28d3882f305945d340b38a0e13bc294885d230e2c7438c836901ae1c9c2ff825c811713bc04580b3018e05e45f58ae9238e286a0bcc92717c61b6c5f4415f8c561402059c08b016609da0a9c521018e5252059c0b30116031c4bf837d025716cc64740b380b602cc1ad84ef0116031c28f92c50c5604ac64f87ad238e2712095c35b067902ce05980c389fe1c6c28d80c7082a20941f68409076e5472059c51b0116054c06383e1258a18ac05980c3014e042c3c8925f03da113a085c0a70c2a57ac36f40c396f62e145c385070b59022e061808b0092057c08582310dc20e94291812b0f01057e08582710257138c085c3a50dc2148c3bf910b0216073462b410ba8be30ea045c049018604ac045810b07421f940868c3d15d2216c42182091869042e271808b8116042c1cc80c70a3e1e443f292c50b3a019c08f96330c9e0edc2f5844f27a60f4c1c9410b818e147c08592c48117022c61f8ae910ba1efca268c3681171d8c063945b011618ac0d2408b818e516c319891f07320a5418787e5011a047c09285cb076e057c38984070115057e0bc923902bd069627785ed163a315c60481a5188504ae06181af025609c612b886f0742146c1d285230e9a031c96288e50fca039c1f583ed09121ffc3c1868b0d760edc219826b260604dc06f84dd059e1c340ee8b00826f0fac304813684d7485c01a80de835f030c293812b818e516c4a9810b8c5617b42778b1d0b6630ea061c12b0092042c0d780c3046313fc1b9852107421c740a180c7258a181415c902f234a105a061c1af0186042a0d7c1af0dc213320d7c4e30217016c0d7826b021606bc0e6c373046106be37083a527a904ae0e6804902560cbc024812b0e9e0d6c3a881af06fa13bc1d28c4d2b0e36d20d7c0c3025704ac0d784e3074a148c3c08275097a029c1418271051e09fc5a581a5162d0a3e1be845d23ea03f440e881315d2364a141c31b088904de05380c72bfa04da13ac27106b613bc1be82af1b6d09c635d8693014e0e8406381370866186c1ea9340835f138c0958271050606bc28283ce835f0df42d68275035d0a0e1be828306b60eb440b87bf035e14144a7428384fa2f6213ac27d178109c61be83a10fca049c09083b7018e0d6c1d588190f6e2bb212bc3a1124e19dc40786d1025226841868498839b095c0e6426b874a148c432425784ae0e9429188650091095e1b98049046313fca378143018e147c138422389fe09c4a3741cd8092088c0e64217842e4c9a111c0a706e2031c28f92c50b3a26bc10cc0a70c2a113c71281eda456037a0edc35b018e07b2059c4ef06fa09f4108879708ba205440b87f301ea1efc93595f7010a009c05941cd86b6031c0e681db17be04ac0f6c33d0c56516a0edc049018e0734063945b0c560d6c19e8be103b62f348278bc283b71c1c51641cd89de0df40a9827d04221e5c22e8815102e1fcc3df95f7004e024c07a80b30c56516c02440b384c2098c0b880b2838f22945f441c189d230e20d7c4ef12cd06b62338c38834b14141bd8bae82c7029c30a82830dbd02be28787190712))))) (q (q (q (ReplayFast.packedGroup 6 0x54d4a6893e71c0e083c087858d0bfe1e1c405414781ce03443b88291028e0a543af830b02b2097456e415989da0dac1488a230a0e09c20a3c0d10ee20a4427181b728be088c2d640e781a21d7c07380d10ed60a8c004814706161424277852910b62174a8287bf0349051e07380d10ed609aa073c0d10ed60a4406880e709c62b7a073c29109de141c0d7852881a30a44291816b052203443ad836b0386051cb2180e702b213b40cb8db915d23d8c42e843b19f1065e27680e511dd05666db84731ba1039e56b8ac515d2039c1094147852203443ad81c3046214240a381971ba1051e14880d103861d6c118838d02b20a443ad823104f20dac0a342798a1216b42768f6319bd05662848bd902b21f2c3df8fa31b49070e0688767032b0a4487540d181a20122093c4ef024d023e10d80bb0832028404740d18546002428e827905220a8c00485230efe1ddc1b58391077613fc06481c3057a552447081bf03fe034496b8195242e4eea0e1c0c9057213fc36c8283038615342a882988387108418f81c30dc90a0e9698282857b0a541b594db0d0a0af436a81cb104e46b4a6c42bd852a0dac270429980560a64a398ba884f30a8c004851d0a4609e415180090eee13fc15c87af028a0fb41db8002836f13bc0db8ac28573150c2a286ce850709cc137864b0c8a0d1c14142b7852a38f400082ca856353cc42e429185220122157c7c901bd0a46151800925aa0a42155c4cb27650a8691e8344824f14a442e87bf0295033e062839d28d2049c09088c9076e033a0f1c07b03c50a5e1a3833929a90a461518009298e0a8c00481650a4607343be428f806e48a2141c641074d0a061b284ef0299073638d81cc832b0654a6991d284f31c7438d877684ef0d1c4b44275842a0dc444941cd89fe0706225863a819f086c99340098012014408880cf0116014400481cd04ea1dc414a876706320dac0e087ad2b662b5a13ac0cf0116014400481cd04ea1dc410942758eb6073608881cc84272a141588ad8839b0dac109876b03821eb442e8275039a0a541858dff15be1aac56d42758ebe084e1b58275039a0a54185821309da56cc3d6421384ea012427787ad15ae2b5442d885d11761efc41e938515863e8ca218709149507360e68ac3056229fa0e6c50515d211c442d88bb1086084c56e81cd151509d61b5827509da1eb442e85810916148c2588131209e29fc08d83bb214909d63aa8ad6835f21743df8ac11f462922088c4ef11d902ce4df885a8013014404580cf001202cc088876b0ebe01243b881ae84e337fc91241af87121424277852910b621743df9187035e1be471b9189012217bc49a92ad137d06be15b810d1b7e3d8cae384ad19d504463b58ac90ebe590c2d68ab88167022c00480b3035e044456241af865e0122059c08b00a2033c0048ac50166044628488ef1b6d02ce5e3876709de0e2428483650a523d8c42d8ce7071e0a541858755226e13bc2848529056e3d8c42e810d19da1efc1c7829505fe3e7c0a685a325ae0ff2004c009083e0442004c0b3019e06bc02883890ebe00243b584ef0a2e142429482b710b604341f089bf02161dc428484ef0a5221743df8f63034a0dac2d6919111e233920d7c1af00a105660ac9215021a0ef467b41af86d609c400485091d1a02b40a991e709de18ac1f585290fc621740d780a7135d09c61c4827109de0adc086889d0a123d8c2d68cde84e3002428b875509de1d6c1c4852328920adc056810d23ce0f8444e84b704d6029c7d889ce84d71424277852910ba1efc7b18ce31f462e52059c0cf011602cc3b8875b0ece08c656b8ad90a0e37b2059c0cf00a2022c118876b0ebe02cc56e8adb04bb141c2d68abe816708c43af825d14460e2c28384ef0c061f8ca0785290d3e1a74316885d0f7e461c059836728da229433588ff14fd0976004876b09de2b7c3f1862b0fb2479a118c231046b2b546fc8ad68463002427f8231046a2912118c75515b2141c277852910ba1efc7d18abc8447141c56e41c784f6445a0e0c4ed09d22b020d6c0a70b56479c1f6801907d625120a9c5170e3613fc39b844c828f10ec1e04051835a051c028808b149a054c5f581c117e613b4072875b17e907060d68767028d06b60288bf101162934284815317d606b45f984ed18360c9c0e341ad80a2022c526946b17ea1d540a3415380a2022c5268509035a054c5f941ad80a209dc0a3808b149a1d545fa838d09de030a0a3c0510116293429d8be480a3022c02880cf035a0c643b182230382051c11884ed0a1214a47b1885b04d6460c5ff8f9b181108c662b82311882216c5744147844606b40a3876304ba13b4284852904d609c212ec50904b909c628485291ec6216c8c188bb0d7e30220e0c08b00a2033c3af81ad8ece1d6c1118319035a13b42848529038209ae42e836b087506b628481ac84bb0c640d6cc57035a08c68c184df180e0e3c88c42238eb6298c283876714c216b452b41c189da263a073c43b10b9014604580cf00a21dac0738a5f18a614242d68c3681cf1dac1b5875f09de039c2848f630a52216c42e918311761efc8c381c1071e0a541858dff226e315a0e0cc09180e24cc77994d127ce381c37c9191231238dc0428113021e178434e869f004e19c43c640e789de0dac5308a630a0e503c2948761149d) (ReplayFast.packedGroup 6 0x59403480050092016c04581db18e5022e0028049039a0022034c009000a012402d8137039a32c2002c05b14e2022c283805b000a16b46474005811600142778068800b13bc04580e50a0e012402d8009049a327415a8b7d000a119c645408b80b604dc53b850905c204dc02d8009009232c415a8b8706ca13bc11180fd1929016e7e88e2b00b6030c0598165011502ce27783ef0f7e205c00480b303f604241248e67021a0402084c13719c9030e715805b0092002409b871b09fe13bc1f787c10f7e200c40b885d0a52030c12482c31cce0434335810106de059439a96430bde185c00e87ae820304dc6f18a9c81870704545405b9fa2016a034c38d0186012202dc10106c213bc0048137031a03ec111808b02ca5584034805a8203012427f800906c213bc09b83ef01f61efc111885d0a520404ab0819715b1040602481370896590a059c4ef026e34fc4158cfa811704dc18a405b826e34840d78c7480a308541cb893702da08541cb8937236a072c14e817704850026004816500a204dc02d80b30202002404584ef022204244a98997060a2164104411180a204dc02d80b302020af41828c42816700240b280b28213303c1c088d68167040409b805b0212141c004851f0116050c02880c70a021e4431580b306c252dc10440b3826e016c20a871b09fe139423780b3113630c460783c30e750426080813718a1040609b805b02020e2c004808b0a0218ac08488e2820300240b28009011604040fd84ed026e240c69041018012059409b805b0012022c0a1805109de0fbc07d87c10f7e20fc40b86b31a7e3484695871b09fe146c1828791110902ce182815280a30b4c004c137016600240288a630a0e0fbc3df885d08ce295a004c1010a0e02cc0048111058a13b4283940b29f9044608085070166002402484ef022229d453580fd024e224453841118716141c1f788590f7e21742338abd15221dac56041018166002409b8a77062a02cc09b8ac30166002409b8a7709d20cc40db876715b902ce0598e2b00a102ce00480b30202012428485ad09da03940888c8b0a2e26fc63e411189da0da40f641018166002428485ad06d213b409b81ed192902ce08081110012084c02485090a7238ac64e80b319250446277800902220ccc5c487bf1cf632aa199c04900120d0c4918c9909de0d84111410180120d5c109813706660404182804886af0024088813706660d5c080ccb1020236aa1abc0490687054c0568e8c866704dc64f81011b310cc6004813714ee2a7465b8858862b2b7c0fd8ac2857b04dc15e40b388ce145c059420980a2305c0fd8c0c83db03ec111413780c20c5409b8331011504de024851d026e0c54028820903da1d5c53941ed862a0144104833314ea07b41be959514d5082628481ed06fa2ebc104433d935612aa104c1ed06660c5410441ed866604dc109831503da29946398c6b09da04dc18a81ed1ec64c8462c43338ea204da184c9571d3d04de1848136841314ec53a4137862a00240458a710a760c5404581ed026e002453285090e9e082209bc31500a2022c0f68523009200245328389026e23b4a248f6318d602b462c81530d7104de18a81ed026d0cc6a638048862b0c541d084ef106a092218ad0eb03db07b4184c51d009109ae10a836d238208dc4f141ed8eaa0024135875b0ebe32ac0f68ca884d71d6c13581652a620d8c27683ef0f8e22e407d82230e0509ae3ad816507de1f1c45c8e2b09de09ac38141bd81b606f2182c4ff0e36547420a83ed0b9d0bfe06488dc85cf22ac0c142d3831a022a15ac0a70c3a0dd48d34213856a1d5c173818d0426141416984ed0a5221748c382b50ea2018417f8c1b064e1c9c3af89a485ff1d7c53242e7831a084c28282d309da14a442d918300c258fc16242d3856a1d440c6821300c229d4030853b0ebe31ca15ac18d0a0a0ad403082d305c316b464a42d3831a084c28284ed00c20394162c5ad14d50ad60c6821300c20ad43b58a7508e632c215ac18d0426018415a8a6508e631d215ac18d0426018415a853b0ec629d215ac0610a7629dc3888a72842701240c68212855f03141ce85bb042a029c36f82b50d2a18e4157826e858314842aa8780857f389c4bc42bd80a230eca988c568573265c60c838319850ad630a86df0522029c9a142b3813e19320bcc1d702f10ac61a382b2854b13c424240e1862a0382019c033299d0a6627994428523058caba42838a9a2ea213ac0a304e90a060288bec80130a8c004409f813e16aa13cc4f11105062e2b5818a84e322bc71b410186c20402135c1b715b504062748101044508c6118825dab2208b48cf4231a1c61bc489742238a120ac429440e1873e1b0496f409787b6134a002c85b2306534442e87bf09de0d941409651012e03848c18719071a05cc002415982b2279a109d2d50115070e10882a4836f53ec3df885d13a616120d7cd3f08d634aa0d2c48d0875065e2818195882a4f5a0acc7190bfd051e19c958a800b53440028ef281cf14843ef40d1858a0ad2030c0490a460a8c004829101a205ac1b8821507220184053823713bd03460ca814701ce034415180090a1213b4294885d06d61dc415185810a1213b4294885d230e216c7b1871707220da42d68e37231233845c785f70be619b40ac875f19c9056645d9183071a)) (q (ReplayFast.packedGroup 6 0x12ee192837109750c8e16882950645101643882d10af210122d1d45f0075166689e9141085a40422c9cd930b26368a169c2d30a0605a468745038a0636241c08dda8a0735ac16985030eb23612281c59915620dfcaca85028b33059c169459581e611b22c9c931054b164c0b38abd0e22513407e8ad90f8220fc3a982a515ad164e01e82c506b613ac14cd36d0ce622d441f82988b0b00f427544b98d420d261c0902284930d2425c82488b0754c42c1841f09d61d9c15e45838b0634d43b28d368b071dcc3b68dcc8b0317f409745698b6612f22aec03d074d06961878295102a069440b4365871a3bda150c39106d60a5415082ca84670d943f882328ab713ec819434ba14e41bc09c8fd8816f02dc03042c9869600041644555874e19cc1b742a9851a03ec154454d8896152615a94ff087914ee21985398cca0e0a295c03d0a4e05943c04529874e0e0c41483ae8a4b0f8c2ea45238cb207f42ba8724866f0cdc9cf43cf855e0f14242412b825629c40b383ce8257148c637837f0255148e0b483ce800b001443f403d800a00f2290c0050c85066600281988a3f001480d451b800a5562286c0052991142600295228a0f0014a2b4505800a3d7a281c00523a113fe0028a0289e300145b544ef800a296a276c005189113ae0028dc289d300144fe44e7800a371a271c0051b0113860028d7e89bf00144e144d7800a3642267c00518bd13360028cd28997001466344c9800a32ea261c00519e113060028cf2897b00146a444ad800a35a224cc0051575125e0028cdc8923001468c448d800a30ca244c0051b3912160028d9e890300146d04475800a2f12239c0051aa511be0028d7288d700146914469800a36b2233c0051b6111760028aa088a30014557444d800a2a0a225c00514dd10fe0028a94887b0014567443b800a2b3221cc0051a6110ce0028d0c884b001467f441f800a34b220cc0051a5d105e0028b7e882700146414409800a32321fec005192d0fbe0028c6c879f001465043cd800a328a1dfc00519490ef60028ca6875f00145c843a7800a2f4a1d0c00514850e6e0028bb4870700145cf4377800a2f3a1b9c005177d0dbe0028bd086cf00145754357800a2c821a1c00516a50cf60028b3a866700145a74331800a309a18ac00518890c160028c1085c3001462342d3800a35f2162c0051b350b0e0028cee857b00146e042b5800a2b42157c0051ab10a760028d32851300145694223800a3712109c0051b0508260028dca83f700146e441ed800a312a0edc00517a907360028d54838300146ad41af800a26ca09ac0051a8504ce0028d56825f001463b4111800a3072052c5dd0a910266287837f022a461490a83292761020e1c0808280a317bc307801d00a100ee002803b0a6e34c201dc03b0132347a01dc005007634a46988167022e2a6a04cc0fd014a001401d8d3102ce04d407e80991536144c69481111d6e3ae48298ebb0266344c27d84151336139407583b68223001407e8a9b1a62144c6949261025e3a4c7478e9101de04cc8fe8d12814b4a640339052813342b409b9072807700146988511026a34140b38a9b0222347c07e803b014a344c1e2901320e2026c04c8107174a06bc90b9471215612ac08a85a119821b2c80c81771a6d06be15181351a0a347c68983c5006a01047ee90d700e606143eb87f90512448a052c005007634c408891ea807700146988d1f01fa04d468284f30222059c54d809101ba257c04587bd0f821edc41f803b014a02840d7846f28e2120c83983f71f7106be0028d310a22386c69f81970f7233020cbc6d1067900ee68f809112be1f0441f87bd230603f42798d13078a3f7483884831a6e01cc94f803b08de12fc5938105242a170c00a8cc113ee02aa088cd1f000a34c428881351a0a03f49bd8111003e06bc0db8e8f1fe641648308197045256f42208ba508ee0fac30441b78f12010c49541af81ba497401f844307ba20942b9924320ee41cc1fd8fb8832f08c41228ba4831b1b343244135826a34da0a9c11701fa522c1939088826703f427984710a1a04ca09bd29924c104d60028d3102ce2a6c0028d310ede1d7469d8d3f28d60f846944111800a34c427d88710786344c1f983d924ba4814ade8039048a2e9404d90171f6a0fec08841278ade4c2a088d15524ba4052084c71f0e42006a080c35b28c9039619a929a81af2c6c115822d1ff5033e22c8496818719943d38c52817f0014a7a8b7e816f02dc535867314e902de33a8a06816702cc724914c816719ac4308e49229d022e05f808b22c20fdc8ab408b87f6580a034c005016d01864c28ada80b7144c27240498a164f2a004c39b0ffd001603080090092001417f805b0116141c03485ad000a084c645408b80120124002821300b604dc17f8c9e80d30024024800500d21dac109805b05fe3272034c049001243ac062806906d2022c05980cf014a037c01985ef01ad02ce045850700d216b4002821300b6322a045c069001243ac0628049000a084c02d8137193e31d40679561014a318c06f837b1d0e17bc0194069800a002402490eb055e031410984ef00b604dc034808b019e558405280df006618446398135212e3182045c213221631aa034c0c51962327c30880cf014a00cc06f4005800a059409b80690e46148c3be4069800a) (q (ReplayFast.packedGroup 6 0x23e1cb93ac806705a401e80470162023c00580b5006606ec06981bf019a040c09b863f0a1904de88d914b03ce07ac86a80371fb1040e06681bb01a2195439790e90a1a43548a88181054e11b41d340d3872e011c36e40cd86860d9c332833c808f099c98b4033811e002c1db8003016a0e5c49b80470f520e5c137893702d200f405883a501be00cc03e865312aa0b9406686e10256160c16240cd8a4212dc0cc9170808f023c00583b7016a05a401e80b101b609b40668203008e113c1e983d521f605b40bc8332808f080c2f7865312aa496c0bc80470b2a0d0a066d5751c46082c4aa844e816b0e5c10a849f004224dc8d3824113ca4724210408f816202d41a3829b02060064069808f12b61ea4066802113e903360b4803d034203440dd80cd026e0622066c1bb0696033432a850c826f037409b41bb8ca618920c4c3a72a620dca09bc0fb01ae12d2068c3bf082e199420940cd8e020d2c1a183670bf60cf205ac0cd02d200f40b2862b072e02c41808303037e09b4133810d24b20d4c49b871d0002017c06881bb0cd607cc05a80dd0e0203ec19c40d1889649bc1de40b58cd60b940c483a729ce105a058c36b061605a401e81f101e602d44a68f9f03fe02c413382650cd63e9c39783390e0200d490b40b1816a25340e581c902ca07c44758f9f02d200f4185829506d60e5c05891df01a226ac3bb94df0082000c15040b583e203cc0b4803d02ca197c09b82fd016a0e9c1d092550b5e076c3ad855506e509960e4829505963acc15b413783e205941858397284e04dc1cb886c83e30dac14a81f113320c2c0b4803d075d07c61b5830b052a0b3441982c902d200f40b2865f072e25347cf81ff0392072ca5691b3235a48f417b834504ce477c3bb80d182d200f414a830b27a20dac32f877101a20b2441982cd075e46cc4a6862105ee07c4858826501bd03460b4803d052a0c2c9e8816506d60e5c05880f324c226aca6f94d5008200d4001866b0952253431083390e02576c06f810904ca034219cd255068502d60b4803d052a0c2c1b58f9f06720d043b883af01e611b492a85ef0cd60b2ca6a80b4875f0a54ac5434182d2059421d816906821d6c2d7822286830c2c0b4803d0eee227423481170962429219cc169007a13ac0b4803d02ca0ad43af820905ff0f043df8fa30909090ea7d848483db4814aee40a58bba02941eb808a839f163c97c41b181f604aa044c3d72b7a02220cecd0327ea341a0bbc175060a0e2c14e417587020df40f641218266070435184ca81db0fac02a40e3a8be1022049c0fd081101d6049803d018e0594493812101da038c2c284c1077e149c2198075012b2124271407585fe02542768075074d038e07681650242031c49380930b6e038a076c1650242031c49387490a4e1422071c4cf06f616d2049c03d02ca03b404982570bc62c3428280e281db149c049c0c702ca048449385090126027c0ba82230b0a020c02c80910bde039407688c882eb024c0b281750d760fac04f8371018e0ecc0bb819d048603b41a088c882eb00f43bd409587c2042a049c093018e249c0b281210a12025407192d50b661232071c5b305890256063892702ca0484284803d012a16ac2c240958126031c49381650242142404a8b8309e20cc4002957e812b024c063892702ca0484284803d01c6037c03d817509da13c4198809500b208b4abf4175873a0d3446440e38126059409080c7007a024404a839d27fe18fca0983470672575ca02409583da020c2764093807a05940908433018e249c28482a30a7214f42df8175007a0d6c0b28529102a205c45d880b0f7e461caaf817123221be471b918901c603e42b1865d01260ebc3f585f30a81024e0b881cf0c5a1e140d8887d0126025496145bf82ca048406389270a1208442df453d807a157413e85ac8a7314240ed827d020212020bac1650242031c4938539007a0d6c2848529102e461c2e784f926521ca42b1865d007a14a440b87bf102a1fcc45d81750a120a8c6f9853d0c5e18b442688970cfe1b843bd453d849a1cfc130827f04fa0ebc1b3839b0d4614f48ea836f063643f22e7c03d02ca048406389270a52205c3df88150fe61404315826104fa173a29cc03d06b610cc284816510162054294c7970a5110ce38c871704110cfe30b86b485b30fbc248953108710aa689d913f07ea450a090c0c7124e132401e803b0bc60a742f48305086604841c182110c560da424883870e323f3c3de88bb10161cfc16c908882430fb404f841f0866031c09080210032037c01b86530489048604f841f086618dc315803d00760da42f1829d018e249c264838700160484464833f066a0d049f580f308da464492a85ef0f7a1f0433582431176200c0bf873f05521a6c1f7866913ad10ce06389270baa17a4182841f007a00ec2808ea507da10748ea84330a721f9419f8335068217ac9f580f308da17bc32c870b0de61e0a2f5c0210032037c01b82408a7312748264433886600f429c803a8bd3107c01e803b0c7e16ec96a853a8bab106401e803b06d2178c14e80c7124e132435185d48bc7149c20f45d5a4c612422e7cdf306e51716186867c8b7f16cc1b9415d82ba036c84e45bd8b6612122dcc2e128be12322dac5b3081116b608084848b57143402c45a98ea632da2d3c37d0201) (ReplayFast.packedGroup 6 0x534409087cd0636201c9f2812e827b0eec8a28a8c827711740e084cb0a1e3dbc90a40ef82620bb4032851923aa06343d0813105da04ec0328519031a074c18d80ef02ce14aa077c13b05da01940988519027a49d409680ef0286218c254920682871c741cf9265028a00540b5871d01be016c055413d8a320bb41ca83171e7606347d5413b87760bb419081378eae1d64000413185da04c498992031156104417691d500024c2406484528263059c0984119a656126207fc295071e0862070c6a3070e1c6414688bb100a0964405873f05be13bc10793ee81af0dac0d340d38cb61784357894080c314840b4852101a6059c03040d3934a0dfc2d98c90806704ac0198dcd0cf6368a05dc50f0f3502c627683a709c60d0c13d81810231023e29d843880d30da44dd4009807a01a400482b50002023c104852700d2130421c846706b6046c8448484811f130421c807508ce142c358924f06520d22034c009007a059415a4049877a37dc1e640099fda00043af876b0ee208242608df709cd00062c28009000201a41614009825600241b5858500020b0c0b6831902ca10ec1b480490f964d3c3ad82228093161427c91870e521efc37c800105860e1438b8dff05161fec1138a2f06ed002600484691fda01d421d40098b0a107c1ae80010586046c84482c480030124095800101ae107a000c0090876023c111850f00020c541c480490b0a04ac5fd80ba8013034c004808f8eb605b2004c08f062a0124095841f0d6620643ca87b7102e20040698399001202c43a782bd058a213c9ce80ff05161a6c95c813c8163107c02480b10255023e06980490256011c20f803d0b0a031405d808f12b6043415e85b709f2038409d832d2aa253c40f2833281a7088c0248165083e05e42c240498092066421d40498b0a034c20f82950012050c09b82bd26aa11a4024831502fa0ddc332850302b60e0428e822282b7034c20f8585028604dc15e829500124d542348049062a05f41bb86650a06056c28e829500124d5423482230a16057c3a1404981a6107c14a800906fa056c0d0869b0d82012411141a181a609341cc803d00123abc8fb81a12436167c160877c834300241cc91f703563abc092811f01a6107c1be858503420ddc332852d04fa084428187f302be09820d0c0210889056e2c288bf1176056a0ccc0d31fd9056e6ff852d06e20dda069c03d01a61d6c04782bc81a7088c2c281650b5e10ea05dc5850e2e00f4004812b06c6066421d80d3071e011c0478315057a53f41c4875b0f7a088c05d91831176143c362815b0aae0c0a069c5850256034c20f41998256059420f858529fa17f43df8223102e136435980c5062905e62fe812a801305e4004803d0ef90026004841f02f30c4c0b6c2bd026f00f404740b181a613aa004c03d0b0a02c41788009061e034c0954009874a0022058c0b10256035e2c280d38dce0b12058c03d074a22343c0408f89d6517c16240698f1e0b1202fc67327bd014603a846a808f05a400040338cea19e46d24001808e1dc40588051079a000405880330d3605942258199077a381c45f918726ba1022028c165008e014400080b106c6017c0b1808f087a01a433a91a3116a200caa3408f8332000406980330d36381c45f87bf29fa000202fc16503320004019869b00be1144109887309c1017e00084f902ca0664047805f10a207eca81843c811f011c1c88c2d115e22ec0b2819900661a6c04781db1c0e0e82047c6650001017e27a93d910a20dba023c0d7042a023c24f836d0332000401983910192011c137805f05e9035e02880d7066502ee111843b025602ec23440d7816200cc02880d706261bcc0bc82fd0d8a04dc01e93dd22a6484c0b6834a833300cc3af86c101af000405880d682db55d428641378e02147c0de40d7857a53fc095405183be0c440df803d006602c402880d70eee38cc37986f5040a388c15481cc81af0c441c88033026e0d1c6f7821b043a00f40df805102ca02c43b880d72802036c1058203050e170c36591ad0351035e2cd80d7040a25cc0d489ab259104de0df803d0f524f6c06d820b01af1bcc32a8776817713e41b24001807a00041a180b1077e00cc34d8165056a4fe410486d108ce045c1244001807a02c41df803303ae03ec06b800100a20e9c8ba90e922a604dc0f083130a410146019839106da085439c91b501b202ec2cd91c113ca09ac028930a800300040e482ef236604dc1d3836d042a0bd209bc1d704424f7487491530d32068409b8ff1045a417a06bc0b1007a0efc07d803301ae0bbc0b683a70302415a0b6c03305de07241b682150482127c17a80dd04963c6206bc03d01ae0e9c1b6821511e9035e01e84eb016200f41df818102da3c5478e90bf01b6037406b865104e505b6058803d077e0c4c2738845090902d627e803c808f0c4c391877680670eec05880470256011c0b4803d02ca00cc05893910c420e5c275851f087613e4a7e94f10f7a0a2c1969183060621ac086846929a2477c1114047806618843b8875f008e05a401e80b502070824069d4ff03f502d60b28169007a1dc401986210ebe011c2a495050f7a53eca7e8484808f05a401e816501620efc22583bd09f2540ca82841701a21ef445784c705225944a488e368067011c04783b90065016e27d841500b5)))) (q (q (ReplayFast.packedGroup 6 0x57a0b6c06502c31cb4122920d0551057e16988110255056e04b831f09a5054629b803c828f00f43b28146829b346c6c98da70e22368a0a4ca97022e34920a3c03d05660324056802b02ce08dc05a871b028611e41744143807a05a4197876902861efc07580fd028b164c68d41438ed21f2c40b813b152e39fc692413b8b52488a075c2d309ee231c0a68a971a4a0c9ca4540e988622082052c03d0eca1da405a840b026900ae01e8375014a1d94333809102621da406e853701d20f841f1841123f603ac015818f08361b1c76d40eb865e00f43b2875302d21da40a182d281d300f43b28769016a01940a3840b0289029606e803d0eca029430c8131013e1da40a4814707ca006407580e90275052601e87650c3204c43b483e1028f019409a8144814b00f43b481310c321d94052802107ca019409a80dd028b14dc04541358b2e174a052c03d065e18643a987650e5a08ec3b483750022029409e895707c6019425980dd026902961f080a4828704ac0d884f706c205443e08803107e050c0a48449065a373c31e8da6828734d42148d24827b0cec163846505f61b62052c5d700ca037406c85370116029497a833b045d04ee01e86190c0e1da43a987650e5a14dc20883e30a4a041c4ab8e7712d60a0a09ac8a7011504c619781310c320f7a098c375007a0cbc9bf8666825f001c00582d68227136c23c89f900310446a7f84ec81cf13e427b876b09c5038e07183cc819b0dfc59740cb819636a433d8cae819719cc33a8c94818b2b043328a3e80fb144c0ca405593f60152006c16700ea00346f1407380e60192006c16700fa12bc073816700fa12bc00084b10b9605840b2803d018a047c00692d50c7e16ec984931f04a61184a5f9549019a3cac065828f05da0a5c16c80d1167e062203ec16700020b9c03e80e79e4e252c0b38001018a4b5431f85bb08c602ac509407d82ce000407385cb022201f41e586808223059c000811f04a5039e0b3800101ce0cac0b3803d12b1039e0b28167007a0004062839d04ee252c90b81110ef641b40738afd028e024a088c167000200bc0c1410f8b324034215900e82030f140324099892a12fc24940658202026408780650132040421287691a01043e04c8101084a1dbc680409982d200043b8875f0ed604c40e082af29fe04bc08787bf230e46448c480f30cd6215404c8df70221043e000876b055e1dc409894ff025e1d7c0e0810f0223059422e410f9bee0f0404c4101828604d408881130202308c2d38d50820304043a9810e820304d409d810f022604043ae8d50820304041be8144827704c409a8111183e35741be82791a9504d6088813d028604c409a8c1f1aba0df413e827f06ba2eac09d8b32828b0444087837f02ce294a09ac10f0eba04c40888113184635941be827d04fe0d745d88b3904d204d463f4143821e1dbc08781130eb2357a09ec10f0ed2044c08787531abd04ee09d81358266063c57380988223043c088813d0eba145439882d2822304d43528110827b044c09a837f199104d608981350aa6043a09ac10f0eba04d4551413b9aba09a463c41118222044c087813b17622aa409e8d650ed2357a09ec37f022604f42db8c7e827b0dc429f413b821e1d749e18baa826b378c44492e682670c344254113822604cc3b4810e826704cc09a810f022604ec3b7813082770e042d989b1004d04d61c085b31a9d04ce0878167070216cc54f41138702326a088c167021f12f408781c1022200f415781130eae0002089c45d06fe565409841118226043c0e081cd065604441be8757026200f409d82ae822702641bd8568821f043c03a810f026600f4157838106ba11cc28583490d6202641cc803d055e1f942db808d052a04ba087c03d055e0d7422e810f238611ca087c45d0a1e00f4157838106ba06bc1d5879b069252dc40a8817021e044c315858d23061efc8c38ef3015a479c58881348277565425e4133826602648a28815117637ac03a8472826700f4157813302620c3c2c041338e22254c2394131826604c40b48d02826304c46a689b5154904c60b38132804f0d741c083ab102a22ec9f3850f23063bac3cd8817230e1efc8c88e3723121be42b1866d004e1744089810f010a1a7c2f0878c8243059c01e409381f6024a077c05d001e375205dc50b0971026604c8cb30996059c53d837f0b66331204cc169099501966818cfd28be3412017c13107c21694176806523ca4c4c09892030132022c98784a3017601d493a8f7b005e0f6495d8680805f00bc7c440bba626480c04c81310946022c176816724ea3dec1ec801f00b502662d282ed00ca074c0778131035604340908167021a06ac176813101de01942d281d323ca07bc8f191e10132333405d831b063a31fc4978d06817702ec18b8d071c52354205dcd63199a31fc14694e91aa1026609087f5017604ec04c813d29a21f3440382e305ba1a8c1468c7a827b299c55288d5153d026618b8099151a2a94351941d06aa0d741ac82d1154e28ec3428308813353443e6880705c602640ce413b8fea29ec28794d12306205409d8317208232ca09dc32118b62cdc3b68cca81771fd43b2831b063a02ec53d8cb31996143c3ed40bb81760b7440488070f9e2064a68813c81770ca41468a6701763192090c07508ba0704265813b0a36) (q (ReplayFast.packedGroup 6 0x51c04a414d873201a404f800d0fca031c0ba8125023e0e4c010828f11f609120a3c04d014e031c0858a1302c503d6198957f09e101a607a8069007a10e40a884ec80d3051c3ab8069029a056e1f794ff083105360a38757029a53f4a7f87bf05c2205c359414d828e1d5c0348281079a0df4aca8408828f00f40a3406980021d5c0a6815b02d6057c03484f106de0df4aca837280d3057c3ab85b906fa13140ae806909c105763cb88170f7e1be4048919101e609f41be82570962445c186815d00b2037c26e825c82bf00f41d384ed04fa0df42d6415b82d605343ab803d0872116c12b815b083105363ab803d029a10e420c83691fda10fc12b815b88d60a64248414d8eae00f40a685b909d905360a6803d02a30df42de414d86fa05ac1ad817b120d051e09b8780828718a4049810720f104462a890b71e9d03e628891831bca3bca067c0cf0d2103c658f8b250ce62c9a04ec989066a4762038cb050ce62c0a029c2e102220a02025c16f0b1e014c2f087e10fce19bc8bd40258bc2014c2c7825f111d004e8618537004a03c4860809d218a43440098875239a21ec06c8ff88027009407c809d218a03c4860855f0026117c864858700e1009607c80f12182004c2038fbd004a0274862855f21a2409c02587a310f242fc9478013013a431437086fd26e2162486640f98026101c04e81d71f86389c969804701eb00340b540f187fe004e04e90c500263ef407290d0802742fc04e90c521a203fc860928d007208fc986805d2196020485990cd0dc6196c0eb86bd013a43142c5848b093a420c00982db113d027629b965c80d301a4006833104fa051a042d45f010501a60a18069099a0decaca84ac80d3050c0a6806904d2104a034c0c502860544062814302be0cc40ad8371054613e40a682d506ba1c5c26f88b1233a0ea440a8817103619c433685ef0fe61efc3f480690c0246440bf809101f203d4123820f101603c4149878b0f56213404e85e1010a098a0afc4df27860034109802708a1056e13f815182660cf20a6c37f06fa11440068330828f09e42564143818a001c27140c585a60e6c062875d177903161c085b31765010e00b8043005502c605883be81072af403ec499018a2b0c03e8a3f0106051a03ec0c5158612640b48a91028601f4555414782d22a420a1c0c5139a2b0a062c75d093101f624c807d14ae053451f827d0ed20312041c00715820e040a180c51582182c45c8e370bde020c04893052686289c13f8a56818b2b040a38a3f018a2aac1c0849915ca52320a3cabd0932051c0a6c4fb014e18549834147958213e41c08aab0b820ea4218843700d221c489041438b6e29aa09ec03d007613b43d383a68277076c3328212826b0dc4123407187e616c2032c07100c9049e1fb806481ff0fd403240eb878e0192037c06f00c903961fd806481c30c2c07f40c18caa37d205ac519032d014e02981ce815b194409340a58bda0ae2051c7530079025e1c5848681170e34341408981ba4062002c00509e209fc1b3404986d213e4024843d089a0a24225885101c222ba024c049010f07eca7f83bc8093143c02484c329fe133a024cbad009101de7b58320809b059c00040458946129c22040358a66033a008c07b00ee0062005c00b00220202015c9632149005e045841100c9001e00b80a300560644122872d007a005c051802b06ea02d429b8007008601ec19781670322091404483e1235a42741f98337080a1da40d88fb91fe641e48299059009a0302003c03d002e028c01580b50eca064403d80df048a186400380030ed21c6c01a8135012d00d600b803d0146059c015819100f60dd43b280df015a26241f08142805700f400b80a30ed200ac3708045048a186405280350086021a052c03d0ed205a401586e1014a0c9429b81b120d9029600b80a3007a1da401586e1147a011601b819f008a021e29b80a500ca176c045402b86ea005c043802b007a1da403c8da2814b1494208409780ca001c005808b05d2033cad64087814609d48d382152a0e1a0203cc765007900ae01e816702d21da407287651a69005e01e876902d200ac0b3814701be05443a985130eca02d404b807f06ea0f8c052873507c2027c30c815b010e255c19d8079053e08dc36c82eb002e1c6c70c84e50a4a115c17780eb026341340ee8afa81d700f482681dd15ea03962d485b280f300f43b28753016a00ac0a380df012e01fc04f808700f20cbc0b3823702d21da41ba80a50e6a18644ab852506761b6470c81d101ca3c545ab8b4b16b61c4459140e586761b6414f82390aca04f41bc80f3029a03ac2d987bd152e0afc69c40a5846e0dd438d872d048a0394158857f268e1a147a14097814a0544032802b028e037c09881610056051c06f805d007a144c01580b50ed2027c0a380df02a21d4c04b961d0c32056c1ba8019010225f40c781f52b76262407992170276255c2d084ab007a0cbc015814701be01ac0b381690ed205043da87bf01d504ee01e87530056051c06f806b02ce05a43b49297209a05043db88190276304a0adc15b00ba11ec00c4097807a05443a980b50056051c06f81310ed20dd40b687350c32057c04b815b09a6192c23b830682bf0544032803d0056051c0838765065e037c0988169013e1da41548321064a01dc00c9339021a) (ReplayFast.packedGroup 6 0xad4006805700a2011c02985072ae60084233405f80ae01442f7803d000a38dc457918300be01b42258f9b00420ff2036c0510bde2c2a010c02101d9017e027808680af01442f7800d009e012c02b8005007a011c029850700da034202bc55d007a0efc1af804700a6084400282b509c6082404d84f701f6053c297823280a3013c002803d001a011c0298507071e012c028805700be01b415a84ff0aba138c0578311016101b601e80d529fe070c1b7405f800a141c01e820903b6070c109405780a200f4027810300a2001401e804b00ae0ad421e83a10cea468c45b83b10c52024c083811920ce08b483e4057807a017c028803d0a2e148401e89bf01261ef492a824280a300f407183be8097013c0288295000a00f4053804b071e0c2c02b818f026639dc36f807f056a0824242866b011a44dc41d946080af00f402b9299093e0c2c1c7829506e20384036929f29aa3894347959b03a246aa02bc30b071e0a541b880748097012c01e8056814f012c01e804700af015c01d407590aa482cac585c52b3646ac90d8f9e80db485c185838f052a0dc442a80d724161714a40959b168246aa028c051000a00f402380530a0e10cc0368087041101b601e836d00da18a403a406d807a1854053810b272602a4036924900be041c2eb4075807a00142a6804700a6039c03a83bf079a104ca3583fd121a03ac31581b927ce22fc9348193077603a2075c03d000a153402383bb01d2126c1f583b281d30da415f87bd115e053c3948091266617bca80882080eb0e3c1b08e7b0f7a460c45d8ef327ce096c1dd815480a3012c01e815b0075012e1d2800d82d600160b2804b001a05dc0748051000a16cc2404005800a012c006817701d2014403a85b3092d01d66f580750b66135a028c00509920a746f5805081d300140048369009600340bb88bf118a1efc3cc9191075603f4248404b8096000206ac4e329fe1382067c0cf0922059c0418d21069e347c3b48d1a819f12443ae8d1a818311c439d40bf8ede1d746e940b984624064062408f828e37ea046c3cf09c501362b08186804318a448640058002059400280c10e460b64027800d02ee001404980c109f21c8c42c919105021efc3e38817117200843cb80be800b05940608723000a0c3c02680578922517c20c400582ca00340028e27009e03043918165000a00343bd839900ae1bb437a804d01aa0d5c1c181c7060900161cc87e5061a0a540e280c10e461c5c02783990252047c3bd85cd03c602e408285c5011a12bc50983b7000a023a046c30d0b9a078c0829303011a03741db83df002d0236186829514260232060c12102ca10e4242804f11d2082204cc4710a16045c7cd87cd108e123a044c5b3010501a610f8f1b2635017e29084b10285013e3af816b009700343af875700d200242938369009614142d983ab09ae122424b88150d4e046c42180988097124420c84c908d61a9c02f4035888e15b2019c5c90b8e4a7401a8033227d00d601a8575006608042b9810f21a2012c0fb856f0b8e151c0eb8fdf220e458c38a87d3103e013c8b2845f208e06d473182d50b2249348b4404b806617242e38f1f224a3c8496080e9006615cc10085c9224a3c7c89085c703ae15d40098571225615642b781f721e24b0479080c1019e40ec893810f127244a4139804b011230aa074c9b7096503062b985c9006644942e3856f258240ca044c5c30b9203ac0fb8201006615d42b981d7011200048688537012a3f7c883822b12e2068c127916508be411a044c56f0b86000409280338ae615bc2e185c900020584169803308560224100815e81130004215815f01ba03a201ac5c30a6e0002019c5c302c20b4c00085730ade00cc29b80888067170c2b88573000200cc29b915c806717242e385c30ade15cc2ba816d00ca000401a85370002058c0eb813b21ae41147ad853512e2093412a824f027a4414060845703ee22ac8ea87530e8e1adc3a5803309464d7a01ac5c30ade15cc0b082d3006a036480c40358b921a442e1816105a6000400f85730ade036474b803482db000429b8fdc82c714dc89141618ade15cc2e1855b0001057e09385371fc503160628b9880ff01fca6e415181ca05420aecd8d1c362aca0a8d077027242ba0a6c3230649051e7b980e51f0d04f67f2916501ca049c8b792b522b504ee0939158821f43440f480311fb503a62cc80e9021d049629b916281eb405c8b6843122c1031e7ef85f51fc502eea6188330bb20cd40fc91f6812f005c9a281dc812b448c89281271f9901360b5802100d210cc1ad839900ea003400283a70412119c276813d017609f43cb821109c6139c40a8501061e18ac04b4005801a05d41cc87e5023e049427c809500b204ec1cc87e5024a047c27c8095001a01d415185ef01ea0014026866504fa0cc2026c04d07321f9409280c700ea0d6c23a850b01760dbc2e686590c561d0c45f92790f7e43b450940f589f20d6c1d6919d01ea205440b856302e61efc7e78147073611d42f880bb084e06ca0a3c35b075a205c3df8fcf102a05cc27c919d0ac619942f9821108de202c05d81b30cba076204ac00d018e01d428083b724f2037c5098403000a2894227402182d60e640348095013e1f940638125023e0e4c01080df14160c3c3bd409580d2053410483bf0702))) (q (ReplayFast.packedGroup 6 0x37406c80d7002a4b4c23086c301c100561398157209a01c457d401380ea10342b8807f0b2e000437f805f0d1e02fc31486630956019c0108013004601ec10092170afa02ec0968015015602e200ec06500623f72009c0950caa01fc03a840d0ae21bfc347866309560084033805f0c520a8c05f81d700da0004070802f03fa0c3415d8183017249d41d180d91d8241340888221050a1fdc8f6801305f206140328fdc802740ac87290b9004a438a008c27d018630aa005cfb51f8238bc7f0400180021cb400580130039002e056800d020a26e402e806b0016000439685770cd602b400685ef009e036c019865300ee08bc110809f0cc218a445682a3021a00449069313012e04fc08d81150f761fdc45491ed0dd6013407f90d6803b02b40068104802701741f889f10066566a005c0010e5a02b40298057001a007c00580330ca63dcc2bb95bd2b361a3c8e786292522005c331921900ba0ba420e83f1115a0044906931303ba0374030401186e2282c04095810031002e00680010aee02b40854001815a003401685590a8615e42bd801700ba0fc400080470052010c00583c9018a03ec5e0400b800202b401685590a8615e42bd800d002e01741f880290086189439980db01ba011c2a2805300ae007c009834d0016115c4128f8b0022040c075400b802e58ac005801d297a07d4075401d8d8603aa009c625014617bc00e801700ba0fc41ed80690016479417982f51159002e00581dd0116004c891912d22623cfc879408b8016029407f808b2209029606a91568087003400b80db01ba011c1108007013e1de47ab804303ba018400580a501fe44140459122814b455c870904b085a2482045c0ff0b163ff48224061a02a4584892904701ee441a021d1e51f1e01ec08980b480530034056802d0af2005c06d80dd0042011c000854300ba0fc403580e30af6156402986e1026e01e4312822100c2434480a804322aa45848929047005245a40f389210cb603ec21a8b13031501862f7800b00c2022c0809157208a448c86b8e2f049a09541ed915a811703f42368ab51b1e00ec07388bc80c3020c0308d71016235ba030c423085e36946d3820d04e1010e00686f7227d00060168543015a15e42bd85470bde194c30780008017404c07f9016800301d4019806d00be003400b805d07e201ac071802101b658ac00086d7115a043493a928928424e3400580b303ea0c8409f8273209a56ec3db80a506aa20641d582168017036c010811b013a4c4c3c982cf00c221240764001883a003400b80db004201d4019806d00be0174071804302361b0c04e800b06b63e2c00882cf1c4e02dc04580cb0001002e02f803300ea027406d84d3004201b4029800d0016175c091829b280203cc08388ad023203a4165869b07120d540578bb902ba14b46c540af80ea13dc23682250001027601d8ba30cca3442021c0170086002c2eb8107061a02ba021c41d002e0044021809d015f03ac89f409d802e48dc04b8273209a04c4a2f8b048087038c45680b3021a1b0c04b8273026238a4078402d815a0034087805f00da00cc03a8653008656f400b805d01b601dc00b80db01ba027c117890d005a134404e91d4805b243400b80db01ba00842f782730746046c0168037047a08e44f7402d8442038c0ee8337022a19a43fb869b23da03340168fff015e4382066c1dd002e01ac07782a306c249b406680b6823709cc826811881df005c035811502821fdc3dd91ed11521ba40268fff015f434470190d680ef103c31385e72c55010e021840f01de0fc2021c8ab0442046c00b91f122be1c1410380af008612ec03b411b915617bc02e89b901ba036c94380e304e6413408c80b3268a025c0de81150ad61fdc8f682f9243e00a4809411998a61a5c61b4115a09a0a14891912d01fe4492087c0ad001a042e0278105ab7a005a027c05d01b6013c1f88105000e188c2a885e4820b187c98589ea820701e4399814c815b014c02b800d003e165c2b7865726ce1bec00280790e1a189430f80ad0bce153c08180db1d49040e2a78ea507da1f7427284a3005603644f4810681f704048aa40f98cae113a05cc245017103b666b8d6d1b161e3c64340eba27603fc8a140e988da2b6a058c36909f238dc74c80b1115d039e45d93e7016318ac05840e3a2ce45c407f915c81c344fc89d81271fa9035e8b38fe7024e457206ad017085a0b4a05fd59b2595000605f800081a7156c00040d182be0002058c0f9000102be097800080b7016c00040a9836e0002053c92b0001026e570800081271154000408d9cbe0002043ce5b000101fe288800080eb1da4000406d8eba000202fc7750001015e29a800080a714c4000405189f60002027c351000e27c2024c0dd002d011e0b48000807b000472f840101b247aa019c76f000100860b38000801b14dc0004009a3d60002002c5db0066174a000c001001a1dc40278005004207ec0238008800b0084004800500a6143c010800d0012001402482a3007a13a4261934f022a245c3e587cf24de461c46191891c6e034c703404b8c5e18b449d403d801237dca2f84968043001401e804b009e00340108051056a082417f855c80a30034010830b06d60a540028dff00a20f04029c0850879014602781fb008f517c2404021807a017c1df804f000a) (q (ReplayFast.packedGroup 6 0x231c6d58bc30122325407980590ace49a42eb85ef03360fa49248134800f00240368005008e003c0068009008e001c03a803a800f011c002800728d6003c48a4007801e0024019806d000a000c02380211a22267c69e8d2709ee0e3408b8ef71f3600a49378c710f961f3c00383710f7e461c461803b236237cc8c48e371c0e30542b1865b009500260048003008e0b4c0088d3900262e8433280a30075004e0048047002234e409b80071679004600182d309ee0024002804700420e3400781491a4a5344a35811d1dee1f2c69a8cbd02561efc03c830f1c2a00ec5178ba0801b34ac0a98d2080130024009800506fe011c09b8014801300041f08009001e00141ad91c300060b4c002837f06b621248c2812b19ce01e46db81a50755001600680110042020c00284f301fa112409b8ad8802300ac0028021010613cc0018007001a0b4c8888ecf01462b62006c02100210016010804700222a5a001c003008e003401d80050bde38dc45b83b11be6033a006c00107c2001c0018047014600345ce8d171f461ef400180471a5600840498a92801b00340518003008e005c00c8153003d0066051800700060144023802100022a4451c8a9d01fa13cc2388fa30f7a1f0445d883f10a6120c31583c323ba00f402440178006011c010801700f22a6200bc003008e005c03c8d1c802f045c05180070006011c04c8877174d000e001807900060014308801380020f840044003800a17bc001806d026e00ac1bf805913b1002e1bf89311115000e00780050bde004c1ad80470042008c8e1800b00062b62009c00f06b6011c0108033002e0042007c3e1000100160068051260e00140698013003203f400e84f30122052c3de8443014200041e883d30786014402380210036003c54980931a550076279809102961f1c45c8047026e028c01d801d26da34d200cc013008e033a009c02101a60f0c0098005008e009409b80190045004e1ad91c30025009600280090032028c0124019800a008400c808311d22b6200cc07f06b6000406983d3000a011c1bf943d002a16cc40a91851c36337c15594710031009600280250057008411a402586b60dfca1e85b3102e026c6d24009808e00840a289b50011006600083e90bae0eda002c0d3000200ac32c807508060f840108011004a00cc036804708be037c0488005003a00b41d58019102e4ee46cb402d808e00748e1402b88020002012c03300da011c1c6837f1301005e8e18017004900a654c81170051004603a80470056004401d402b80560e04044402b80da2b7c008c085008e00cc54c806d00220222014c6c91a7a0ab454c40178032168c00b40258106345c6cb8d9913a2009c6ca40239a4a00646c94005807600140418d171a3a007ea358d20800b257ca2f87bd1a4e460c002401d86d20d6c01d401b80fe0f9c1f481091841006644085b2802f36f45638d27071a16ca00acda70b6634e2009c0c1010500461bf8e38801f11c407e895f09e6152a005cdd11b4a026456b4009958a0a9456a4001801a0002002cd3d1f362a62000c001000a00e426a80dd014d0006002800101be007c01f925d07ba4aac0468547011e016c23e844300a60fb401a400387020162000c0031f9a0364002845f1fca000445586910015000600180d900120004043807f000a03640018fcd08be00240008fb51bfa37ec0108047088211dc23c937b1f8208a42f780c907d606b419f8ba117b22fe402c400185a60004063400988be000c06c800503da01fc7e68fe51bfa37ec00280090cb201542d2800b9f8e4dec128800a8007003c01080d900220394001845f000a07b400486590bbe0542004c0510cae4c1a001c0630006117c002801300fe128c00a86570011005600286591f1211040004013802a0012008c021000a003c072801100260056b1991ad07f1004e06c80630006001425180130ae60ed402d9204802703640318003000a3e24174805b113203d41694011801e036400280a900563d2c0a8400f80e601bc06c845f000a449480a9165001e441c0ea91630af2004497495f4802303640318003004200148b18f750786244c9db80452359003e05495f5005e44fa004c08724090016004800f01c2005c2cb870d0009002600780dd00120b4c0009018801f003c06e8018801f007400a80110042025406f801b0b2e004c453963311560b9c0079299044200ac01181271f6e3f1c7dd8fb9049e009494180d708fe01f408b8c30804b075c0fe8fc11c3e0be2011d0711fba04e4855401d8022014432b9032803700442cb8013114e58cc94c95f48033004407c801501be004c82840158022004c3484011802e017400a805300ea037400180db008e007c000803300ae1964984859d08ae49e431984e5094a11dc00d80b9203215fc01b9345022602cc88b80c50022027200ac01701ba0022009c05f0002004c01180dd0171004e00a81d700ae007c02f86550002004c03f859701ae00a4016801d209a036403187dd017202f422c82e90a4620942518019008200aa00ec095003a010c01891051fba456c037802503aa411406c90128087434429180e08063158c0938dfb1f8e3f940b8858f004a17847db84a10c623fa200ec01d12e100b68ac80d122c500a600a81f701c1005603a803300be1954000801300fe165c2ec85750172) (ReplayFast.packedGroup 2 0x5000e0dfc004803306b600042d991c3001e3652000c00900ea0014003963700020dfc2d9835b001201b440b8159004e003c0054001800a001c0019637102e1efc1ad91c306fe16cc0008009006601b40238d991ae201d470989191092)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38614 : (runProg 6 (evenMask 217) (s38614,get4 s38614 0) p38614).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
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
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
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
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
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
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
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
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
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
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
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
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h14 h28 h44 h56 h64 h72 h76 h80 h88 h99 h103 h104 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s38614 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3564,Z6953,(R u1 Z6 1)⟩,⟨Z1035,Z4699,Z1035,Z1035⟩,⟨(R u99 Z1847 99),Z5527,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2763,Z6008,Z2763,Z2763⟩⟩,⟨⟨(R Z191 u76 76),Z3813,Z7307,(R Z191 u76 76)⟩,⟨Z1212,Z5252,Z1212,Z1212⟩,⟨(R Z2157 u44 44),Z5619,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2973,(R Z6190 u28 28),Z2973,Z2973⟩⟩,⟨⟨(R u14 Z478 14),(R Z4298 u56 56),(R Z7582 u28 28),(R u14 Z478 14)⟩,⟨Z1408,(R Z5336 u56 56),Z1408,Z1408⟩,⟨(R (R Z2381 u78 78) u106 106),(R Z5713 u56 56),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨(R u128 Z3090 128),(R Z6424 u44 44),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨Z894,Z4511,Z894,Z894⟩,⟨(R u29 Z1557 29),(R Z5439 u56 56),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2558 113),Z5809,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R u128 Z3316 128),(R Z6616 u104 104),(R u128 Z3316 128),(R u128 Z3316 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,Z7054,(R u1 Z37 1)⟩,⟨Z1095,Z4731,Z1095,Z1095⟩,⟨Z1925,Z5549,Z1925,Z1925⟩,⟨Z2782,Z6052,Z2782,Z2782⟩⟩,⟨⟨(R u72 Z277 72),Z3858,(R Z7341 u88 88),(R u72 Z277 72)⟩,⟨Z1304,Z5272,Z1304,Z1304⟩,⟨(R u99 Z2229 99),(R Z5643 u56 56),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3005,Z6224,Z3005,Z3005⟩⟩,⟨⟨Z551,Z4350,(R (R Z7644 u88 88) u104 104),Z551⟩,⟨(R Z1462 u76 76),Z5368,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2424 109),(R Z5737 u106 106),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6464 u88 88) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z930,Z4542,Z930,Z930⟩,⟨(R u93 Z1595 93),(R Z5460 u56 56),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 (R u99 Z2615 99) 113),(R Z5846 u106 106),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,⟨Z3353,Z6674,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3715,(R (R Z7121 u28 28) u44 44),(R u65 Z69 65)⟩,⟨(R Z1142 u88 88),Z5216,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1956,Z5575,Z1956,Z1956⟩,⟨(R u103 Z2827 103),Z6088,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u72 Z332 72),Z3883,(R Z7502 u88 88),(R u72 Z332 72)⟩,⟨Z1349,(R Z5296 u106 106),Z1349,Z1349⟩,⟨(R u45 Z2303 45),Z5661,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3032,Z6274,Z3032,Z3032⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4403,(R (R Z7707 u28 28) u104 104),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1490 93),Z5388,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2505 49),(R Z5754 u106 106),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3234 u64 64),(R (R Z6504 u28 28) u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z968,Z4599,Z968,Z968⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5490 u56 56) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2666,(R Z5863 u56 56),Z2666,Z2666⟩,⟨Z3454,(R Z6799 u44 44),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3762,(R (R Z7231 u44 44) u88 88),(R u65 Z126 65)⟩,⟨Z1170,Z5233,Z1170,Z1170⟩,⟨(R (R u103 Z2027 103) u104 104),Z5596,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u113 Z2921 113),(R Z6140 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4238 u56 56),(R Z7546 u44 44),(R u1 Z408 1)⟩,⟨(R Z1383 u28 28),Z5313,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2325 109),(R Z5690 u106 106),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3052,Z6384,Z3052,Z3052⟩⟩,⟨⟨(R u80 Z757 80),Z4458,(R (R Z7797 u44 44) u104 104),(R u80 Z757 80)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5419,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2526 49),Z5786,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u128 Z3300 128),Z6548,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨Z996,(R Z4663 u106 106),Z996,Z996⟩,⟨(R u103 (R u99 Z1796 99) 103),Z5508,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u49 Z2682 49),Z5968,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3500,(R Z6863 u44 44),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3578,(R Z6977 u88 88),(R u65 Z20 65)⟩,⟨Z1039,Z4706,Z1039,Z1039⟩,⟨(R u99 Z1854 99),Z5531,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2770,Z6016,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z221 65),Z3820,(R Z7313 u44 44),(R u65 Z221 65)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5256,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R Z2162 u44 44),Z5624,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2985,Z6196,Z2985,Z2985⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4317,(R Z7608 u104 104),(R (R Z509 u76 76) u106 106)⟩,⟨Z1412,Z5341,Z1412,Z1412⟩,⟨(R u45 Z2386 45),(R Z5718 u106 106),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3094,Z6432,Z3094,Z3094⟩⟩,⟨⟨Z906,Z4518,Z906,Z906⟩,⟨(R u29 Z1567 29),Z5443,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2577 49),(R Z5813 u56 56),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3320,(R Z6632 u44 44),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3639,Z7085,(R u1 Z41 1)⟩,⟨Z1107,Z5203,Z1107,Z1107⟩,⟨Z1934,(R Z5555 u56 56),Z1934,Z1934⟩,⟨Z2786,(R Z6060 u28 28),Z2786,Z2786⟩⟩,⟨⟨Z292,Z3864,(R Z7351 u28 28),Z292⟩,⟨(R Z1328 u28 28),Z5276,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u99 Z2235 99),(R Z5647 u56 56),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3011,Z6244,Z3011,Z3011⟩⟩,⟨⟨Z557,Z4357,(R (R Z7663 u88 88) u104 104),Z557⟩,⟨(R u29 Z1469 29),Z5372,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z5741,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R Z3182 u64 64),(R Z6472 u88 88),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z934,Z4549,Z934,Z934⟩,⟨(R (R Z1628 u28 28) u64 64),Z5464,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2637,(R Z5851 u106 106),Z2637,Z2637⟩,⟨Z3375,Z6683,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z88,Z3722,(R Z7148 u104 104),Z88⟩,⟨Z1146,Z5220,Z1146,Z1146⟩,⟨Z1969,Z5579,Z1969,Z1969⟩,⟨Z2831,Z6102,Z2831,Z2831⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4190,(R Z7508 u88 88),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1354,Z5301,Z1354,Z1354⟩,⟨(R u109 Z2313 109),(R Z5668 u56 56),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3038,Z6352,Z3038,Z3038⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4417,(R (R Z7716 u28 28) u44 44),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1494 93),Z5403,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2510 113),(R Z5769 u106 106),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u128 Z3244 128),(R Z6512 u28 28),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z979,(R Z4606 u56 56),Z979,Z979⟩,⟨Z1733,Z5496,Z1733,Z1733⟩,⟨Z2670,Z5867,Z2670,Z2670⟩,⟨Z3460,Z6812,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3767,(R Z7238 u28 28),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1190,Z5238,Z1190,Z1190⟩,⟨(R (R (R Z2054 u8 8) u39 39) u56 56),(R Z5601 u106 106),(R (R (R Z2054 u8 8) u39 39) u56 56),(R (R (R Z2054 u8 8) u39 39) u56 56)⟩,⟨Z2942,Z6148,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z440 65),Z4247,Z7553,(R u65 Z440 65)⟩,⟨Z1391,(R Z5320 u106 106),Z1391,Z1391⟩,⟨(R u45 Z2330 45),Z5695,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),Z6392,(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4467,(R (R Z7801 u44 44) u104 104),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5425,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2530 49),(R Z5797 u106 106),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u128 Z3304 128),Z6556,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨Z1005,(R Z4670 u106 106),Z1005,Z1005⟩,⟨(R u99 Z1800 99),(R Z5514 u106 106),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u113 Z2714 113),Z5980,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3512,(R Z6867 u44 44),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3596,(R Z6987 u28 28),(R u65 Z25 65)⟩,⟨(R u29 Z1044 29),(R Z4714 u56 56),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1870 u104 104),Z5537,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2774,Z6024,Z2774,Z2774⟩⟩,⟨⟨Z247,Z3830,Z7318,Z247⟩,⟨(R u29 Z1261 29),(R Z5261 u106 106),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2212 u44 44),(R Z5635 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2994,(R Z6207 u44 44),Z2994,Z2994⟩⟩,⟨⟨(R u12 Z515 12),Z4326,Z7625,(R u12 Z515 12)⟩,⟨Z1444,Z5350,Z1444,Z1444⟩,⟨(R u109 Z2409 109),Z5722,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3098,Z6440,Z3098,Z3098⟩⟩,⟨⟨Z921,Z4529,Z921,Z921⟩,⟨(R u93 Z1581 93),Z5449,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2590 49),(R Z5838 u106 106),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3328,(R Z6640 u44 44),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3689,Z7092,(R u1 Z45 1)⟩,⟨Z1116,Z5207,Z1116,Z1116⟩,⟨Z1940,(R Z5566 u106 106),Z1940,Z1940⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z6072 u104 104),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z317,Z3874,Z7390,Z317⟩,⟨Z1341,(R Z5281 u56 56),Z1341,Z1341⟩,⟨(R (R Z2291 u76 76) u106 106),Z5652,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3018,Z6256,Z3018,Z3018⟩⟩,⟨⟨(R Z561 u76 76),Z4370,(R (R Z7669 u44 44) u88 88),(R Z561 u76 76)⟩,⟨(R u29 Z1477 29),Z5377,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z5745,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨(R u128 Z3197 128),(R Z6480 u88 88),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z953,(R Z4561 u106 106),Z953,Z953⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5472,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R Z2651 u56 56),Z5855,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3385,Z6694,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3737,Z7165,(R u1 Z99 1)⟩,⟨Z1155,Z5224,Z1155,Z1155⟩,⟨(R Z1974 u104 104),(R Z5583 u56 56),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2867,Z6118,Z2867,Z2867⟩⟩,⟨⟨(R u103 Z344 103),Z4206,(R (R Z7514 u28 28) u104 104),(R u103 Z344 103)⟩,⟨Z1358,Z5305,Z1358,Z1358⟩,⟨(R u109 Z2317 109),Z5674,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3044,(R Z6360 u28 28),Z3044,Z3044⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4427,(R Z7724 u28 28),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1498 93),Z5409,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2515 113),(R Z5773 u106 106),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u128 Z3292 128),(R Z6520 u28 28),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨Z985,(R Z4649 u106 106),Z985,Z985⟩,⟨Z1750,Z5500,Z1750,Z1750⟩,⟨Z2674,(R Z5871 u56 56),Z2674,Z2674⟩,⟨Z3467,(R Z6829 u28 28),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3774,(R Z7250 u44 44),(R u12 Z156 12)⟩,⟨(R Z1196 u88 88),(R Z5243 u56 56),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z2084 45),Z5605,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2957,Z6156,Z2957,Z2957⟩⟩,⟨⟨Z455,Z4258,(R (R Z7570 u88 88) u104 104),Z455⟩,⟨Z1396,Z5327,Z1396,Z1396⟩,⟨(R u45 Z2335 45),Z5699,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3082,(R Z6404 u88 88),Z3082,Z3082⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4486 u106 106),(R Z7820 u44 44),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1531 93),Z5429,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2550 113),(R Z5801 u106 106),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R u128 Z3308 128),Z6564,(R u128 Z3308 128),(R u128 Z3308 128)⟩⟩,⟨⟨Z1018,Z4682,Z1018,Z1018⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5518,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2742,(R Z5988 u28 28),Z2742,Z2742⟩,⟨Z3533,(R Z6906 u28 28),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3616,(R Z7017 u44 44),(R u65 Z31 65)⟩,⟨(R u93 Z1077 93),Z4723,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1906 109),Z5541,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2778,Z6038,Z2778,Z2778⟩⟩,⟨⟨(R u14 Z265 14),Z3848,Z7330,(R u14 Z265 14)⟩,⟨(R u93 Z1287 93),Z5265,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u99 Z2220 99),(R Z5639 u56 56),(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R Z2998 u106 106),Z6216,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u12 Z520 12),Z4334,(R (R Z7637 u28 28) u88 88),(R u12 Z520 12)⟩,⟨Z1452,Z5362,Z1452,Z1452⟩,⟨(R u109 Z2420 109),(R Z5733 u106 106),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6452 u28 28) u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z925,Z4535,Z925,Z925⟩,⟨(R u93 Z1591 93),Z5455,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2605 113),(R Z5842 u106 106),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3339,Z6656,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3706,(R (R Z7107 u28 28) u88 88),(R u65 Z65 65)⟩,⟨Z1128,Z5211,Z1128,Z1128⟩,⟨Z1945,(R Z5570 u106 106),Z1945,Z1945⟩,⟨Z2820,Z6080,Z2820,Z2820⟩⟩,⟨⟨(R u72 Z328 72),Z3879,(R Z7494 u44 44),(R u72 Z328 72)⟩,⟨Z1345,(R Z5292 u106 106),Z1345,Z1345⟩,⟨(R u45 Z2297 45),Z5657,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3026,(R Z6267 u44 44),Z3026,Z3026⟩⟩,⟨⟨(R u12 Z567 12),Z4382,(R (R Z7689 u28 28) u104 104),(R u12 Z567 12)⟩,⟨(R u93 Z1486 93),Z5381,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2490 49),(R Z5749 u56 56),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3228,(R Z6488 u88 88),Z3228,Z3228⟩⟩,⟨⟨Z959,Z4586,Z959,Z959⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5478,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨Z2659,(R Z5859 u56 56),Z2659,Z2659⟩,⟨Z3437,(R Z6757 u44 44),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3756,(R Z7208 u44 44),(R u65 Z116 65)⟩,⟨Z1161,Z5229,Z1161,Z1161⟩,⟨(R u103 (R u99 Z2016 99) 103),Z5587,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6128 u28 28),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4226 u106 106),Z7525,(R u80 (R u72 Z381 72) 80)⟩,⟨Z1376,(R Z5309 u56 56),Z1376,Z1376⟩,⟨(R u109 Z2321 109),Z5678,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3048,(R Z6376 u44 44),Z3048,Z3048⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4445,(R Z7749 u44 44),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1502 29),(R Z5413 u56 56),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2522,Z5781,Z2522,Z2522⟩,⟨(R u128 Z3296 128),(R Z6540 u104 104),(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩,⟨⟨Z990,(R Z4655 u106 106),Z990,Z990⟩,⟨(R (R Z1760 u97 97) u106 106),(R Z5504 u56 56),(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,⟨Z2678,Z5958,Z2678,Z2678⟩,⟨Z3493,(R Z6834 u28 28),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3799,(R Z7275 u44 44),(R u72 Z174 72)⟩,⟨Z1200,Z5247,Z1200,Z1200⟩,⟨(R u109 Z2122 109),(R Z5613 u56 56),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2962,Z6180,Z2962,Z2962⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4271,(R Z7575 u88 88),(R u14 (R u12 Z470 12) 14)⟩,⟨Z1404,Z5331,Z1404,Z1404⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z5704 u56 56),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3086,Z6412,Z3086,Z3086⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4502,Z7846,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1553,Z5434,Z1553,Z1553⟩,⟨(R u113 Z2554 113),Z5805,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R u128 Z3312 128),(R Z6608 u104 104),(R u128 Z3312 128),(R u128 Z3312 128)⟩⟩,⟨⟨Z1025,Z4691,Z1025,Z1025⟩,⟨Z1834,Z5522,Z1834,Z1834⟩,⟨Z2753,(R Z6000 u104 104),Z2753,Z2753⟩,⟨Z3547,(R Z6947 u88 88),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3566,(R (R Z6971 u28 28) u88 88),(R u1 Z8 1)⟩,⟨(R Z1036 u88 88),Z4701,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u99 Z1848 99),(R Z5528 u56 56),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2764,Z6010,Z2764,Z2764⟩⟩,⟨⟨Z194,Z3816,(R Z7308 u88 88),Z194⟩,⟨(R Z1222 u8 8),Z5253,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2158 u44 44),Z5620,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2976,(R Z6191 u28 28),Z2976,Z2976⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4306,(R Z7583 u28 28),(R (R Z506 u76 76) u78 78)⟩,⟨Z1409,Z5337,Z1409,Z1409⟩,⟨Z2382,Z5714,Z2382,Z2382⟩,⟨(R u128 Z3091 128),Z6426,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨Z900,Z4514,Z900,Z900⟩,⟨(R u29 Z1564 29),Z5440,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2574,Z5810,Z2574,Z2574⟩,⟨Z3317,(R Z6620 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3632,(R Z7061 u44 44),(R u1 Z38 1)⟩,⟨Z1096,Z5196,Z1096,Z1096⟩,⟨Z1928,Z5550,Z1928,Z1928⟩,⟨Z2783,(R Z6054 u88 88),Z2783,Z2783⟩⟩,⟨⟨(R u72 Z285 72),Z3859,(R (R Z7345 u28 28) u104 104),(R u72 Z285 72)⟩,⟨Z1307,(R Z5273 u56 56),Z1307,Z1307⟩,⟨(R u99 Z2230 99),Z5644,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3006,Z6226,Z3006,Z3006⟩⟩,⟨⟨Z554,Z4351,(R (R Z7645 u44 44) u88 88),Z554⟩,⟨(R Z1464 u76 76),(R Z5369 u56 56),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨Z2435,Z5738,Z2435,Z2435⟩,⟨Z3158,(R (R Z6466 u44 44) u88 88),Z3158,Z3158⟩⟩,⟨⟨Z931,Z4543,Z931,Z931⟩,⟨Z1604,Z5461,Z1604,Z1604⟩,⟨(R u113 Z2616 113),(R (R Z5847 u56 56) u106 106),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3357,Z6676,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,(R Z7129 u104 104),(R u65 Z70 65)⟩,⟨(R Z1143 u88 88),Z5217,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1957,Z5576,Z1957,Z1957⟩,⟨Z2828,Z6090,Z2828,Z2828⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3885,(R (R Z7505 u44 44) u88 88),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1350,(R Z5297 u106 106),Z1350,Z1350⟩,⟨(R u45 Z2304 45),Z5662,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3034,Z6278,Z3034,Z3034⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4406 u56 56),(R (R Z7712 u28 28) u44 44),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1491 93),Z5389,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2506 113),Z5756,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3235 u64 64),(R (R Z6506 u28 28) u44 44),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z969,Z4601,Z969,Z969⟩,⟨Z1712,(R Z5493 u106 106),Z1712,Z1712⟩,⟨Z2667,(R Z5864 u56 56),Z2667,Z2667⟩,⟨Z3455,(R Z6806 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3763,(R Z7232 u88 88),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1172,Z5234,Z1172,Z1172⟩,⟨Z2041,Z5597,Z2041,Z2041⟩,⟨(R u113 Z2927 113),(R Z6142 u44 44),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4242,(R Z7547 u44 44),(R u1 Z414 1)⟩,⟨(R Z1384 u28 28),Z5316,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2326 109),(R Z5691 u106 106),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3054,Z6386,Z3054,Z3054⟩⟩,⟨⟨Z776,Z4462,(R (R Z7798 u44 44) u104 104),Z776⟩,⟨(R u29 Z1507 29),Z5420,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2527 49),Z5787,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u128 Z3301 128),Z6550,(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩,⟨⟨Z999,(R Z4666 u106 106),Z999,Z999⟩,⟨(R u103 (R u99 Z1797 99) 103),Z5509,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u49 Z2694 49),Z5974,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3501,(R Z6864 u44 44),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R Z6980 u88 88),(R u65 Z21 65)⟩,⟨(R Z1040 u88 88),Z4707,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1858,Z5533,Z1858,Z1858⟩,⟨Z2771,Z6018,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z226 65),Z3821,Z7314,(R u65 Z226 65)⟩,⟨Z1254,Z5257,Z1254,Z1254⟩,⟨Z2189,(R Z5632 u106 106),Z2189,Z2189⟩,⟨Z2987,(R Z6202 u104 104),Z2987,Z2987⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z4318,(R Z7612 u44 44),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨Z1440,Z5342,Z1440,Z1440⟩,⟨(R u45 Z2394 45),Z5719,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u128 Z3095 128),Z6434,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨Z907,Z4519,Z907,Z907⟩,⟨(R u29 Z1568 29),Z5444,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2579 49),Z5814,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3321,(R Z6634 u44 44),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,(R Z7088 u44 44),(R u1 Z42 1)⟩,⟨Z1108,(R Z5204 u56 56),Z1108,Z1108⟩,⟨Z1936,Z5556,Z1936,Z1936⟩,⟨Z2787,Z6062,Z2787,Z2787⟩⟩,⟨⟨(R Z298 u78 78),Z3866,(R Z7355 u44 44),(R Z298 u78 78)⟩,⟨(R Z1330 u28 28),(R Z5278 u106 106),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2238,(R Z5648 u56 56),Z2238,Z2238⟩,⟨Z3012,(R Z6246 u88 88),Z3012,Z3012⟩⟩,⟨⟨Z558,Z4358,(R (R Z7664 u88 88) u104 104),Z558⟩,⟨(R u29 Z1472 29),Z5373,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5742,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3183,(R Z6474 u88 88),Z3183,Z3183⟩⟩,⟨⟨Z936,Z4550,Z936,Z936⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5469 u56 56),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2648,(R Z5852 u106 106),Z2648,Z2648⟩,⟨Z3378,Z6684,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3724,(R Z7152 u44 44),(R u1 Z89 1)⟩,⟨(R Z1147 u88 88),Z5221,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1971 u104 104),Z5580,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u103 Z2832 103),Z6106,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z340,Z4194,(R Z7509 u88 88),Z340⟩,⟨Z1355,Z5302,Z1355,Z1355⟩,⟨(R u109 Z2314 109),Z5670,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3041,(R Z6354 u88 88),Z3041,Z3041⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4418,(R Z7718 u28 28),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1495 93),(R Z5404 u56 56),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2511 113),(R (R Z5770 u56 56) u106 106),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u128 Z3246 128),(R Z6514 u28 28),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z980,Z4609,Z980,Z980⟩,⟨Z1735,Z5497,Z1735,Z1735⟩,⟨Z2671,Z5868,Z2671,Z2671⟩,⟨Z3462,(R (R Z6818 u28 28) u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z141,Z3769,(R (R Z7240 u28 28) u104 104),Z141⟩,⟨Z1192,(R Z5240 u106 106),Z1192,Z1192⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),Z5602,(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,⟨Z2946,Z6150,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z441 65),Z4250,Z7555,(R u65 Z441 65)⟩,⟨Z1393,Z5322,Z1393,Z1393⟩,⟨(R u45 Z2331 45),Z5696,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),Z6394,(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4470,(R Z7810 u104 104),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u93 Z1527 93),Z5426,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2531 49),(R (R Z5798 u56 56) u106 106),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u128 Z3305 128),Z6558,(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩,⟨⟨Z1008,(R Z4671 u106 106),Z1008,Z1008⟩,⟨(R u103 (R u99 Z1808 99) 103),Z5515,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u113 Z2720 113),(R Z5982 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3521,Z6876,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R Z6994 u44 44),(R u65 Z26 65)⟩,⟨Z1065,(R Z4715 u56 56),Z1065,Z1065⟩,⟨Z1871,(R Z5538 u56 56),Z1871,Z1871⟩,⟨Z2775,Z6030,Z2775,Z2775⟩⟩,⟨⟨(R u14 Z255 14),Z3842,(R Z7320 u88 88),(R u14 Z255 14)⟩,⟨Z1278,Z5262,Z1278,Z1278⟩,⟨(R (R Z2213 u35 35) u44 44),(R Z5636 u106 106),(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,⟨(R Z2995 u106 106),(R Z6208 u44 44),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u12 Z517 12),Z4327,(R (R Z7633 u28 28) u88 88),(R u12 Z517 12)⟩,⟨Z1446,Z5353,Z1446,Z1446⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5723,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3102,Z6442,Z3102,Z3102⟩⟩,⟨⟨Z922,Z4530,Z922,Z922⟩,⟨(R u93 Z1582 93),(R Z5450 u56 56),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2602 113),(R (R Z5839 u56 56) u106 106),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3331,(R Z6644 u44 44),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3690,Z7093,(R u65 Z62 65)⟩,⟨Z1119,Z5208,Z1119,Z1119⟩,⟨Z1941,(R Z5567 u106 106),Z1941,Z1941⟩,⟨(R u103 Z2816 103),(R Z6074 u44 44),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3875,(R Z7489 u88 88),(R (R Z322 u8 8) u39 39)⟩,⟨Z1342,Z5282,Z1342,Z1342⟩,⟨(R (R Z2292 u76 76) u106 106),Z5653,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3019,(R Z6262 u104 104),Z3019,Z3019⟩⟩,⟨⟨(R Z562 u76 76),Z4373,(R Z7673 u88 88),(R Z562 u76 76)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5378 u56 56),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u80 Z2474 80),Z5746,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R u128 Z3199 128),(R Z6482 u88 88),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z954,Z4569,Z954,Z954⟩,⟨(R u128 Z1639 128),(R Z5474 u106 106),(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨Z2652,Z5856,Z2652,Z2652⟩,⟨Z3432,Z6696,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3738,(R Z7181 u44 44),(R u1 Z100 1)⟩,⟨Z1156,Z5225,Z1156,Z1156⟩,⟨Z1975,Z5584,Z1975,Z1975⟩,⟨(R u128 Z2868 128),Z6120,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u103 Z345 103),Z4210,(R Z7516 u28 28),(R u103 Z345 103)⟩,⟨Z1359,Z5306,Z1359,Z1359⟩,⟨(R u109 Z2318 109),Z5675,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3045,Z6362,Z3045,Z3045⟩⟩,⟨⟨Z724,Z4434,(R Z7725 u28 28),Z724⟩,⟨(R u93 Z1499 93),Z5410,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2517 113),Z5774,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u128 Z3293 128),(R Z6524 u28 28),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨Z986,(R Z4650 u106 106),Z986,Z986⟩,⟨Z1751,Z5501,Z1751,Z1751⟩,⟨Z2675,Z5872,Z2675,Z2675⟩,⟨Z3488,(R (R Z6831 u28 28) u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3793,(R (R Z7265 u44 44) u104 104),(R u12 Z161 12)⟩,⟨(R Z1197 u88 88),Z5244,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z2095 45),Z5606,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2958,Z6162,Z2958,Z2958⟩⟩,⟨⟨Z459,Z4262,(R (R Z7571 u44 44) u88 88),Z459⟩,⟨Z1400,Z5328,Z1400,Z1400⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5700,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u128 Z3083 128),(R Z6406 u28 28),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4490,(R Z7825 u44 44),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1533 93),Z5430,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2551 113),Z5802,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R u128 Z3309 128),(R (R Z6602 u44 44) u104 104),(R u128 Z3309 128),(R u128 Z3309 128)⟩⟩,⟨⟨Z1019,Z4686,Z1019,Z1019⟩,⟨Z1818,Z5519,Z1818,Z1818⟩,⟨Z2743,Z5990,Z2743,Z2743⟩,⟨Z3536,(R Z6910 u44 44),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3617,Z7029,(R (R u65 Z34 65) u97 97)⟩,⟨(R u93 Z1082 93),Z4726,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5542,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2779,Z6046,Z2779,Z2779⟩⟩,⟨⟨(R u14 Z267 14),Z3850,(R (R Z7332 u28 28) u88 88),(R u14 Z267 14)⟩,⟨(R u93 Z1292 93),Z5266,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u99 Z2223 99),Z5640,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z2999,Z6218,Z2999,Z2999⟩⟩,⟨⟨(R u12 Z522 12),(R Z4342 u106 106),(R (R Z7638 u28 28) u88 88),(R u12 Z522 12)⟩,⟨Z1454,Z5363,Z1454,Z1454⟩,⟨(R u109 Z2421 109),(R (R Z5734 u56 56) u106 106),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6454 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z926,(R Z4538 u56 56),Z926,Z926⟩,⟨(R u93 Z1592 93),(R Z5457 u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2612 113),(R (R Z5843 u56 56) u106 106),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3341,Z6658,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3707,(R (R Z7110 u88 88) u104 104),(R u65 Z66 65)⟩,⟨Z1131,Z5212,Z1131,Z1131⟩,⟨Z1946,(R Z5571 u106 106),Z1946,Z1946⟩,⟨(R u103 Z2821 103),Z6082,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u72 Z329 72),Z3880,Z7495,(R u72 Z329 72)⟩,⟨Z1346,(R Z5293 u106 106),Z1346,Z1346⟩,⟨(R u45 Z2298 45),Z5658,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3028,(R Z6268 u44 44),Z3028,Z3028⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4386,(R (R Z7690 u28 28) u44 44),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1487 93),Z5385,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2491 49),Z5750,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3229,(R Z6494 u28 28),Z3229,Z3229⟩⟩,⟨⟨Z960,(R Z4594 u106 106),Z960,Z960⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5479,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨Z2660,Z5860,Z2660,Z2660⟩,⟨Z3439,(R Z6772 u44 44),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3758,(R Z7215 u88 88),(R u65 Z117 65)⟩,⟨Z1164,Z5230,Z1164,Z1164⟩,⟨(R u103 (R u99 Z2020 99) 103),Z5588,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨(R u49 Z2895 49),Z6130,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4227 u106 106),Z7527,(R u80 (R u72 Z384 72) 80)⟩,⟨Z1380,Z5310,Z1380,Z1380⟩,⟨(R u109 Z2322 109),Z5679,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3049,Z6378,Z3049,Z3049⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4446,(R Z7750 u44 44),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5414 u56 56),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2523 49),Z5782,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u128 Z3297 128),(R Z6542 u44 44),(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩,⟨⟨Z992,(R (R Z4658 u56 56) u106 106),Z992,Z992⟩,⟨(R Z1761 u97 97),(R Z5505 u56 56),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2679,Z5960,Z2679,Z2679⟩,⟨Z3495,(R Z6840 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3800,Z7280,(R u72 Z179 72)⟩,⟨Z1202,Z5248,Z1202,Z1202⟩,⟨(R u109 Z2128 109),Z5614,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2965,Z6182,Z2965,Z2965⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4278,(R Z7578 u28 28),(R u14 (R u12 Z471 12) 14)⟩,⟨Z1405,(R Z5333 u106 106),Z1405,Z1405⟩,⟨(R u109 Z2357 109),Z5707,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3087,(R Z6418 u104 104),Z3087,Z3087⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4506,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1554 29),(R Z5436 u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2555 113),Z5806,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R u128 Z3313 128),(R Z6610 u104 104),(R u128 Z3313 128),(R u128 Z3313 128)⟩⟩,⟨⟨Z1029,(R Z4695 u56 56),Z1029,Z1029⟩,⟨Z1837,Z5523,Z1837,Z1837⟩,⟨Z2754,(R Z6002 u44 44),Z2754,Z2754⟩,⟨Z3559,(R Z6948 u28 28),Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3572,(R (R Z6975 u44 44) u88 88),(R u1 Z18 1)⟩,⟨(R Z1037 u88 88),Z4702,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u99 Z1852 99),Z5529,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2768,Z6012,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z195 1),Z3817,(R Z7309 u28 28),(R u1 Z195 1)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5254 u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2159 u44 44),(R Z5621 u56 56),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2979,(R Z6192 u28 28),Z2979,Z2979⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4310,(R Z7590 u44 44),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z1410,Z5338,Z1410,Z1410⟩,⟨(R u45 Z2383 45),Z5715,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3092,Z6428,Z3092,Z3092⟩⟩,⟨⟨Z904,Z4515,Z904,Z904⟩,⟨(R u29 Z1565 29),Z5441,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2575,(R Z5811 u56 56),Z2575,Z2575⟩,⟨Z3318,(R Z6624 u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,Z7082,(R u1 Z39 1)⟩,⟨Z1101,Z5198,Z1101,Z1101⟩,⟨Z1930,Z5553,Z1930,Z1930⟩,⟨Z2784,(R Z6056 u88 88),Z2784,Z2784⟩⟩,⟨⟨(R u72 Z286 72),Z3860,(R (R Z7346 u28 28) u44 44),(R u72 Z286 72)⟩,⟨Z1316,Z5274,Z1316,Z1316⟩,⟨(R u99 Z2232 99),Z5645,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3007,Z6238,Z3007,Z3007⟩⟩,⟨⟨Z555,(R Z4354 u56 56),(R (R (R Z7660 u44 44) u88 88) u104 104),Z555⟩,⟨(R Z1465 u76 76),Z5370,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z5739 u56 56),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3176,(R (R Z6468 u44 44) u88 88),Z3176,Z3176⟩⟩,⟨⟨Z932,Z4546,Z932,Z932⟩,⟨Z1606,Z5462,Z1606,Z1606⟩,⟨(R u113 (R u99 Z2617 99) 113),(R (R Z5848 u56 56) u106 106),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,⟨Z3359,Z6680,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3718,(R Z7130 u44 44),(R u65 Z71 65)⟩,⟨(R Z1144 u88 88),(R Z5218 u56 56),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1967,(R Z5577 u56 56),Z1967,Z1967⟩,⟨(R u103 Z2829 103),Z6092,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u72 Z334 72),Z3886,(R Z7506 u88 88),(R u72 Z334 72)⟩,⟨Z1352,(R Z5299 u56 56),Z1352,Z1352⟩,⟨(R u45 Z2306 45),(R Z5665 u106 106),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3035,Z6280,Z3035,Z3035⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4410,(R (R Z7713 u28 28) u44 44),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1492 93),(R Z5398 u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2507 113),(R Z5757 u56 56),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3237,(R (R Z6508 u28 28) u44 44),Z3237,Z3237⟩⟩,⟨⟨Z970,Z4602,Z970,Z970⟩,⟨Z1723,Z5494,Z1723,Z1723⟩,⟨Z2668,(R Z5865 u56 56),Z2668,Z2668⟩,⟨Z3456,(R Z6807 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3764,(R Z7233 u88 88),(R u65 Z128 65)⟩,⟨Z1186,Z5236,Z1186,Z1186⟩,⟨(R (R Z2052 u8 8) u39 39),Z5598,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u113 Z2933 113),(R Z6144 u44 44),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4243,(R Z7548 u44 44),(R u1 Z420 1)⟩,⟨(R Z1385 u28 28),Z5317,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2328 109),(R Z5692 u106 106),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),Z6388,(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4463,(R (R Z7799 u44 44) u104 104),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5422,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2528 49),Z5788,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u128 Z3302 128),Z6552,(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩,⟨⟨Z1001,(R Z4667 u106 106),Z1001,Z1001⟩,⟨(R u103 (R u99 Z1798 99) 103),Z5510,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u113 Z2708 113),Z5976,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3505,(R Z6865 u44 44),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R Z6982 u28 28),(R u65 Z22 65)⟩,⟨(R Z1041 u88 88),(R Z4710 u56 56),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1859,(R Z5535 u106 106),Z1859,Z1859⟩,⟨Z2772,Z6020,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z232 65),Z3823,Z7316,(R u65 Z232 65)⟩,⟨(R u29 Z1255 29),Z5258,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2210 u35 35) u44 44),(R Z5633 u106 106),(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,⟨Z2990,(R Z6204 u104 104),Z2990,Z2990⟩⟩,⟨⟨Z512,Z4322,(R Z7614 u44 44),Z512⟩,⟨Z1441,(R Z5345 u106 106),Z1441,Z1441⟩,⟨(R u45 Z2395 45),Z5720,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u128 Z3096 128),Z6436,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨Z908,(R Z4526 u106 106),Z908,Z908⟩,⟨(R u29 Z1569 29),Z5445,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2586 49),Z5815,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3325,(R Z6636 u44 44),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3653,Z7089,(R u1 Z43 1)⟩,⟨Z1111,Z5205,Z1111,Z1111⟩,⟨Z1937,Z5557,Z1937,Z1937⟩,⟨Z2802,Z6064,Z2802,Z2802⟩⟩,⟨⟨Z300,Z3868,(R (R Z7370 u44 44) u104 104),Z300⟩,⟨(R Z1333 u28 28),Z5279,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2273,(R Z5649 u56 56),Z2273,Z2273⟩,⟨Z3016,(R Z6252 u28 28),Z3016,Z3016⟩⟩,⟨⟨(R Z559 u76 76),Z4362,(R (R Z7667 u44 44) u88 88),(R Z559 u76 76)⟩,⟨(R u29 Z1473 29),(R Z5375 u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z5743 u56 56),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨(R u128 Z3195 128),(R Z6476 u88 88),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z941,Z4551,Z941,Z941⟩,⟨(R (R Z1630 u16 16) u64 64),Z5470,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R Z2649 u56 56),(R Z5853 u56 56),(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3382,Z6690,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3733,(R Z7154 u44 44),(R u1 Z90 1)⟩,⟨Z1148,Z5222,Z1148,Z1148⟩,⟨(R Z1972 u104 104),(R Z5581 u56 56),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u103 Z2833 103),Z6114,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u103 Z342 103),Z4198,(R Z7510 u88 88),(R u103 Z342 103)⟩,⟨Z1356,(R Z5303 u56 56),Z1356,Z1356⟩,⟨(R u109 Z2315 109),Z5671,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3042,(R Z6356 u88 88),Z3042,Z3042⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4422,(R Z7720 u28 28),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1496 93),Z5407,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2512 113),(R Z5771 u106 106),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3263,(R Z6516 u28 28),Z3263,Z3263⟩⟩,⟨⟨Z983,Z4611,Z983,Z983⟩,⟨Z1736,Z5498,Z1736,Z1736⟩,⟨Z2672,(R Z5869 u56 56),Z2672,Z2672⟩,⟨Z3463,(R (R Z6822 u44 44) u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3771,(R (R Z7241 u28 28) u44 44),(R u12 Z149 12)⟩,⟨Z1193,Z5241,Z1193,Z1193⟩,⟨(R (R Z2056 u8 8) u56 56),Z5603,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z2947,Z6152,Z2947,Z2947⟩⟩,⟨⟨(R u65 Z446 65),Z4251,Z7559,(R u65 Z446 65)⟩,⟨Z1394,(R Z5323 u56 56),Z1394,Z1394⟩,⟨(R u45 Z2332 45),Z5697,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 Z3079 128),Z6396,(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨Z830,Z4474,(R Z7818 u44 44),Z830⟩,⟨(R u93 Z1528 93),(R Z5427 u56 56),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2532 49),(R Z5799 u106 106),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u128 Z3306 128),Z6560,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨(R Z1011 u28 28),Z4675,(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨(R u103 (R u99 Z1809 99) 103),Z5516,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨Z2731,(R Z5984 u88 88),Z2731,Z2731⟩,⟨Z3527,Z6887,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3614,(R (R Z7009 u44 44) u104 104),(R u65 Z28 65)⟩,⟨(R u93 Z1070 93),(R Z4718 u56 56),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5539,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2776,Z6034,Z2776,Z2776⟩⟩,⟨⟨(R u14 Z256 14),Z3843,(R Z7321 u28 28),(R u14 Z256 14)⟩,⟨(R u93 Z1281 93),Z5263,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2214 u35 35) u44 44),(R Z5637 u106 106),(R (R Z2214 u35 35) u44 44),(R (R Z2214 u35 35) u44 44)⟩,⟨(R Z2996 u106 106),Z6210,(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u12 Z518 12),Z4330,(R (R (R Z7635 u28 28) u88 88) u104 104),(R u12 Z518 12)⟩,⟨Z1448,Z5358,Z1448,Z1448⟩,⟨(R u109 Z2411 109),Z5724,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3105,Z6444,Z3105,Z3105⟩⟩,⟨⟨Z923,Z4531,Z923,Z923⟩,⟨(R u93 Z1583 93),Z5452,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2603 113),(R Z5840 u106 106),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3333,(R Z6648 u44 44),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3691,(R Z7099 u104 104),(R u65 Z63 65)⟩,⟨Z1120,Z5209,Z1120,Z1120⟩,⟨Z1942,(R (R Z5568 u56 56) u106 106),Z1942,Z1942⟩,⟨Z2817,(R Z6076 u44 44),Z2817,Z2817⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3876,(R Z7490 u28 28),(R (R Z323 u8 8) u39 39)⟩,⟨Z1343,Z5283,Z1343,Z1343⟩,⟨(R Z2293 u76 76),Z5654,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3021,(R Z6264 u104 104),Z3021,Z3021⟩⟩,⟨⟨(R Z563 u76 76),Z4374,(R Z7675 u88 88),(R Z563 u76 76)⟩,⟨(R u93 Z1484 93),Z5379,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z5747 u56 56),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3209,(R Z6484 u88 88),Z3209,Z3209⟩⟩,⟨⟨Z957,(R Z4574 u56 56),Z957,Z957⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5476,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R Z2653 u56 56),(R Z5857 u56 56),(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3433,(R Z6724 u44 44),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3739,(R Z7203 u88 88),(R u1 Z102 1)⟩,⟨Z1158,Z5226,Z1158,Z1158⟩,⟨(R Z1976 u104 104),Z5585,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u128 Z2871 128),(R Z6122 u88 88),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u103 Z346 103),Z4211,(R Z7517 u28 28),(R u103 Z346 103)⟩,⟨Z1360,(R Z5307 u56 56),Z1360,Z1360⟩,⟨(R u109 Z2319 109),(R Z5676 u56 56),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3046,Z6364,Z3046,Z3046⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z4442 u106 106),(R (R Z7741 u44 44) u104 104),(R (R Z745 u13 13) u16 16)⟩,⟨Z1500,Z5411,Z1500,Z1500⟩,⟨(R u113 Z2519 113),(R Z5779 u56 56),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u128 Z3294 128),(R Z6528 u28 28),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨Z988,(R Z4651 u106 106),Z988,Z988⟩,⟨Z1757,Z5502,Z1757,Z1757⟩,⟨Z2676,Z5954,Z2676,Z2676⟩,⟨Z3489,(R (R Z6832 u28 28) u44 44),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3794,(R Z7269 u104 104),(R Z164 u8 8)⟩,⟨(R Z1198 u88 88),Z5245,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2107,Z5607,Z2107,Z2107⟩,⟨Z2959,Z6170,Z2959,Z2959⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4266,(R Z7572 u88 88),(R u14 (R u12 Z460 12) 14)⟩,⟨Z1401,Z5329,Z1401,Z1401⟩,⟨(R u45 Z2337 45),Z5701,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u128 Z3084 128),(R Z6408 u28 28),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4494,Z7835,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1535 93),Z5431,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2552 113),(R Z5803 u56 56),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R u128 Z3310 128),(R (R Z6604 u44 44) u104 104),(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩,⟨⟨Z1023,Z4687,Z1023,Z1023⟩,⟨Z1830,Z5520,Z1830,Z1830⟩,⟨Z2751,Z5992,Z2751,Z2751⟩,⟨Z3545,(R Z6921 u28 28),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3618,(R Z7042 u28 28),Z35⟩,⟨(R u93 Z1083 93),Z4727,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5546,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2780,Z6048,Z2780,Z2780⟩⟩,⟨⟨(R Z270 u8 8),Z3854,(R (R Z7336 u44 44) u88 88),(R Z270 u8 8)⟩,⟨(R u93 Z1293 93),Z5267,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u99 Z2224 99),Z5641,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3000,Z6220,Z3000,Z3000⟩⟩,⟨⟨Z531,Z4345,(R (R Z7639 u28 28) u88 88),Z531⟩,⟨Z1457,Z5364,Z1457,Z1457⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z5735 u106 106),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6456 u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z927,(R Z4539 u56 56),Z927,Z927⟩,⟨(R u93 Z1593 93),Z5458,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 (R u99 Z2613 99) 113),(R Z5844 u106 106),(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,⟨Z3351,Z6660,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3708,(R (R Z7111 u44 44) u88 88),(R u65 Z67 65)⟩,⟨Z1139,Z5213,Z1139,Z1139⟩,⟨Z1948,(R Z5573 u56 56),Z1948,Z1948⟩,⟨Z2822,Z6084,Z2822,Z2822⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3881,Z7497,(R u103 (R u72 Z330 72) 103)⟩,⟨Z1347,(R (R Z5294 u56 56) u106 106),Z1347,Z1347⟩,⟨(R u45 Z2299 45),(R Z5659 u56 56),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3029,Z6270,Z3029,Z3029⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z4398,(R Z7692 u28 28),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1488 93),(R Z5386 u56 56),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2495 49),Z5751,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3232 u64 64),(R Z6496 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z962,(R Z4595 u106 106),Z962,Z962⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5480,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2661,Z5861,Z2661,Z2661⟩,⟨Z3451,(R Z6794 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3759,Z7224,(R u99 (R u65 Z118 65) 99)⟩,⟨Z1165,(R Z5231 u56 56),Z1165,Z1165⟩,⟨(R u103 (R u99 Z2021 99) 103),Z5589,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨(R u49 Z2902 49),Z6132,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4230,Z7529,(R u80 (R u72 Z390 72) 80)⟩,⟨(R Z1381 u28 28),Z5311,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2323 109),(R Z5688 u106 106),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3050,Z6380,Z3050,Z3050⟩⟩,⟨⟨(R u80 Z755 80),Z4450,(R Z7751 u44 44),(R u80 Z755 80)⟩,⟨(R u29 Z1504 29),Z5417,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2524 49),(R Z5784 u56 56),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u128 Z3298 128),(R Z6544 u44 44),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨Z993,(R (R Z4659 u56 56) u106 106),Z993,Z993⟩,⟨(R (R Z1762 u97 97) u106 106),Z5506,(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨Z2680,Z5962,Z2680,Z2680⟩,⟨Z3496,(R Z6841 u44 44),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3810,Z7284,(R u72 Z180 72)⟩,⟨Z1203,Z5249,Z1203,Z1203⟩,⟨(R (R Z2133 u97 97) u106 106),Z5615,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨Z2967,Z6184,Z2967,Z2967⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R Z4286 u106 106),(R (R Z7580 u28 28) u104 104),(R u14 (R u12 Z472 12) 14)⟩,⟨Z1406,Z5334,Z1406,Z1406⟩,⟨(R u109 Z2358 109),(R Z5710 u106 106),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3088,(R Z6420 u104 104),Z3088,Z3088⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4507,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1555 29),Z5437,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2556 113),(R Z5807 u56 56),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R u128 Z3314 128),(R Z6612 u104 104),(R u128 Z3314 128),(R u128 Z3314 128)⟩⟩,⟨⟨Z1030,Z4697,Z1030,Z1030⟩,⟨(R (R Z1840 u35 35) u44 44),(R Z5525 u106 106),(R (R Z1840 u35 35) u44 44),(R (R Z1840 u35 35) u44 44)⟩,⟨(R Z2756 u56 56),(R Z6004 u44 44),(R Z2756 u56 56),(R Z2756 u56 56)⟩,⟨Z3560,Z6949,Z3560,Z3560⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3575,(R Z6976 u88 88),(R u65 Z19 65)⟩,⟨(R Z1038 u88 88),Z4703,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u99 Z1853 99),Z5530,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2769,Z6014,Z2769,Z2769⟩⟩,⟨⟨(R u1 Z206 1),Z3818,Z7310,(R u1 Z206 1)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5255,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R Z2160 u44 44),Z5622,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2983,Z6194,Z2983,Z2983⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z4314,(R (R Z7605 u44 44) u104 104),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨Z1411,Z5339,Z1411,Z1411⟩,⟨(R u45 Z2385 45),Z5716,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3093,Z6430,Z3093,Z3093⟩⟩,⟨⟨Z905,Z4517,Z905,Z905⟩,⟨(R u29 Z1566 29),Z5442,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2576 49),(R Z5812 u56 56),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3319,(R Z6630 u44 44),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3635,(R Z7083 u88 88),(R u1 Z40 1)⟩,⟨Z1105,(R Z5201 u106 106),Z1105,Z1105⟩,⟨Z1931,Z5554,Z1931,Z1931⟩,⟨Z2785,(R Z6058 u28 28),Z2785,Z2785⟩⟩,⟨⟨(R u72 Z289 72),Z3861,(R Z7348 u28 28),(R u72 Z289 72)⟩,⟨Z1327,Z5275,Z1327,Z1327⟩,⟨(R u99 Z2233 99),Z5646,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3009,Z6242,Z3009,Z3009⟩⟩,⟨⟨Z556,(R Z4355 u56 56),(R (R Z7662 u88 88) u104 104),Z556⟩,⟨(R u29 Z1468 29),Z5371,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z5740,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R Z3181 u64 64),(R Z6470 u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z933,Z4547,Z933,Z933⟩,⟨(R (R Z1627 u16 16) u28 28),Z5463,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨Z2628,(R (R Z5849 u56 56) u106 106),Z2628,Z2628⟩,⟨Z3372,Z6682,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z87,Z3719,(R (R Z7145 u44 44) u104 104),Z87⟩,⟨(R Z1145 u88 88),Z5219,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1968,Z5578,Z1968,Z1968⟩,⟨(R u103 Z2830 103),Z6094,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z3963,(R Z7507 u88 88),(R u103 (R u72 Z335 72) 103)⟩,⟨Z1353,Z5300,Z1353,Z1353⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5667,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3037,Z6350,Z3037,Z3037⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4414,(R (R Z7715 u28 28) u44 44),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1493 93),(R Z5401 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2508 113),Z5758,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u128 Z3242 128),(R Z6510 u28 28),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z971,Z4603,Z971,Z971⟩,⟨Z1725,(R Z5495 u56 56),Z1725,Z1725⟩,⟨Z2669,Z5866,Z2669,Z2669⟩,⟨Z3458,(R Z6811 u44 44),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3765,(R Z7235 u88 88),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1187,Z5237,Z1187,Z1187⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),Z5599,(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨(R u113 Z2934 113),Z6146,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4246,Z7552,(R u65 Z434 65)⟩,⟨Z1390,Z5318,Z1390,Z1390⟩,⟨Z2329,(R Z5694 u56 56),Z2329,Z2329⟩,⟨(R (R Z3076 u28 28) u44 44),Z6390,(R (R Z3076 u28 28) u44 44),(R (R Z3076 u28 28) u44 44)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4466,(R (R Z7800 u44 44) u104 104),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u29 Z1509 29),(R Z5424 u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2529 49),(R Z5796 u106 106),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u128 Z3303 128),Z6554,(R u128 Z3303 128),(R u128 Z3303 128)⟩⟩,⟨⟨Z1002,(R Z4669 u106 106),Z1002,Z1002⟩,⟨(R u99 Z1799 99),Z5512,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u113 Z2713 113),Z5978,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3506,(R Z6866 u44 44),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3595,(R (R Z6984 u28 28) u104 104),(R u65 Z24 65)⟩,⟨Z1042,(R Z4711 u56 56),Z1042,Z1042⟩,⟨Z1864,Z5536,Z1864,Z1864⟩,⟨Z2773,Z6022,Z2773,Z2773⟩⟩,⟨⟨Z244,Z3825,Z7317,Z244⟩,⟨(R u29 Z1260 29),Z5259,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R Z2211 u35 35) u44 44),(R (R Z5634 u56 56) u106 106),(R (R Z2211 u35 35) u44 44),(R (R Z2211 u35 35) u44 44)⟩,⟨(R Z2993 u106 106),(R Z6206 u44 44),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u12 Z513 12),Z4325,Z7618,(R u12 Z513 12)⟩,⟨Z1443,Z5347,Z1443,Z1443⟩,⟨(R u45 Z2398 45),(R Z5721 u56 56),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u128 Z3097 128),Z6438,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨Z920,(R Z4527 u106 106),Z920,Z920⟩,⟨(R u93 Z1580 93),(R Z5447 u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2588 49),Z5816,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3326,(R Z6638 u44 44),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3675,Z7091,(R u1 Z44 1)⟩,⟨Z1114,Z5206,Z1114,Z1114⟩,⟨Z1939,Z5558,Z1939,Z1939⟩,⟨Z2805,(R Z6070 u104 104),Z2805,Z2805⟩⟩,⟨⟨Z314,Z3873,(R Z7377 u44 44),Z314⟩,⟨Z1335,Z5280,Z1335,Z1335⟩,⟨(R (R Z2290 u76 76) u106 106),Z5651,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3017,Z6254,Z3017,Z3017⟩⟩,⟨⟨(R Z560 u76 76),Z4366,(R (R Z7668 u44 44) u88 88),(R Z560 u76 76)⟩,⟨(R u29 Z1476 29),Z5376,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z5744,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨(R u128 Z3196 128),(R Z6478 u88 88),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z943,Z4554,Z943,Z943⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5471,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R Z2650 u56 56),Z5854,(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3384,Z6692,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3735,(R Z7156 u44 44),(R u1 Z91 1)⟩,⟨Z1154,Z5223,Z1154,Z1154⟩,⟨(R Z1973 u104 104),(R Z5582 u56 56),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2835,Z6116,Z2835,Z2835⟩⟩,⟨⟨Z343,Z4202,(R Z7512 u28 28),Z343⟩,⟨Z1357,Z5304,Z1357,Z1357⟩,⟨(R u109 Z2316 109),(R Z5673 u106 106),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3043,(R Z6358 u28 28),Z3043,Z3043⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4426,(R Z7721 u28 28),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1497 93),(R Z5408 u56 56),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2514 113),(R Z5772 u106 106),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u128 Z3291 128),(R Z6518 u28 28),(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩,⟨⟨Z984,Z4614,Z984,Z984⟩,⟨Z1737,(R Z5499 u56 56),Z1737,Z1737⟩,⟨Z2673,(R Z5870 u56 56),Z2673,Z2673⟩,⟨Z3465,(R Z6823 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3773,(R Z7243 u28 28),(R u12 Z150 12)⟩,⟨(R Z1195 u88 88),Z5242,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2083,(R Z5604 u56 56),Z2083,Z2083⟩,⟨Z2950,Z6154,Z2950,Z2950⟩⟩,⟨⟨(R u65 Z447 65),Z4254,(R (R Z7567 u28 28) u88 88),(R u65 Z447 65)⟩,⟨Z1395,Z5326,Z1395,Z1395⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z5698 u56 56),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3080,(R Z6402 u88 88),Z3080,Z3080⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4477,(R Z7819 u44 44),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1530 93),Z5428,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2549 113),(R Z5800 u106 106),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R u128 Z3307 128),Z6562,(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩,⟨⟨Z1017,(R Z4678 u56 56),Z1017,Z1017⟩,⟨(R u103 (R u99 Z1810 99) 103),(R Z5517 u56 56),(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨Z2734,(R Z5986 u28 28),Z2734,Z2734⟩,⟨Z3531,(R Z6905 u88 88),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3615,(R Z7016 u44 44),(R u65 Z29 65)⟩,⟨(R u93 Z1076 93),Z4722,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1905 109),Z5540,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2777,Z6036,Z2777,Z2777⟩⟩,⟨⟨(R u14 Z264 14),Z3847,(R Z7325 u44 44),(R u14 Z264 14)⟩,⟨(R u93 Z1286 93),(R Z5264 u56 56),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u99 Z2217 99),Z5638,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R Z2997 u106 106),Z6214,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u12 Z519 12),Z4331,(R (R (R Z7636 u28 28) u44 44) u88 88),(R u12 Z519 12)⟩,⟨Z1450,(R Z5359 u56 56),Z1450,Z1450⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5732 u106 106),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6450 u28 28) u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z924,Z4534,Z924,Z924⟩,⟨(R u93 Z1590 93),Z5453,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 (R u99 Z2604 99) 113),(R Z5841 u106 106),(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,⟨Z3337,Z6654,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3701,(R Z7100 u44 44),(R u65 Z64 65)⟩,⟨Z1127,Z5210,Z1127,Z1127⟩,⟨Z1943,(R Z5569 u106 106),Z1943,Z1943⟩,⟨(R u103 Z2819 103),Z6078,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3878,Z7491,(R (R Z325 u8 8) u39 39)⟩,⟨Z1344,Z5284,Z1344,Z1344⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5656 u106 106),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3023,(R Z6266 u44 44),Z3023,Z3023⟩⟩,⟨⟨Z564,Z4378,(R Z7680 u88 88),Z564⟩,⟨(R u93 Z1485 93),Z5380,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z5748 u56 56),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨Z3211,(R Z6486 u88 88),Z3211,Z3211⟩⟩,⟨⟨Z958,Z4578,Z958,Z958⟩,⟨(R u128 Z1645 128),(R Z5477 u56 56),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R Z2654 u56 56),(R Z5858 u56 56),(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3434,(R Z6741 u44 44),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3741,(R Z7204 u28 28),(R u65 Z115 65)⟩,⟨Z1160,(R Z5228 u106 106),Z1160,Z1160⟩,⟨(R u103 (R u99 Z2015 99) 103),Z5586,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨(R u128 Z2877 128),(R Z6124 u88 88),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u72 Z380 72),Z4214,(R Z7524 u44 44),(R u72 Z380 72)⟩,⟨Z1375,(R Z5308 u56 56),Z1375,Z1375⟩,⟨(R u109 Z2320 109),Z5677,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3047,(R Z6374 u44 44),Z3047,Z3047⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z4443 u106 106),(R Z7748 u44 44),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1501 29),(R Z5412 u56 56),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z5780,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨(R u128 Z3295 128),(R Z6538 u104 104),(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩,⟨⟨Z989,(R Z4654 u106 106),Z989,Z989⟩,⟨(R (R Z1759 u97 97) u106 106),(R Z5503 u56 56),(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,⟨Z2677,Z5956,Z2677,Z2677⟩,⟨Z3491,(R Z6833 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3795,(R Z7272 u44 44),(R u72 Z173 72)⟩,⟨(R Z1199 u88 88),Z5246,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2121 109),Z5612,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2961,Z6178,Z2961,Z2961⟩⟩,⟨⟨(R u14 Z465 14),Z4270,(R Z7573 u88 88),(R u14 Z465 14)⟩,⟨Z1403,Z5330,Z1403,Z1403⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z5703 u56 56),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R u128 Z3085 128),Z6410,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4498 u56 56),Z7844,(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1552 u78 78),Z5432,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2553 113),Z5804,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R u128 Z3311 128),(R Z6606 u104 104),(R u128 Z3311 128),(R u128 Z3311 128)⟩⟩,⟨⟨Z1024,Z4690,Z1024,Z1024⟩,⟨Z1831,Z5521,Z1831,Z1831⟩,⟨Z2752,(R Z5998 u104 104),Z2752,Z2752⟩,⟨Z3546,Z6946,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3619,(R Z7045 u104 104),(R u1 Z36 1)⟩,⟨Z1091,Z4730,Z1091,Z1091⟩,⟨Z1924,(R Z5547 u56 56),Z1924,Z1924⟩,⟨Z2781,Z6050,Z2781,Z2781⟩⟩,⟨⟨(R u72 Z276 72),Z3857,(R Z7337 u88 88),(R u72 Z276 72)⟩,⟨(R u93 Z1299 93),(R Z5270 u106 106),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2225,Z5642,Z2225,Z2225⟩,⟨Z3004,Z6222,Z3004,Z3004⟩⟩,⟨⟨Z550,Z4346,(R (R Z7641 u28 28) u88 88),Z550⟩,⟨(R Z1460 u76 76),(R Z5366 u106 106),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5736 u106 106),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6462 u88 88) u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z928,Z4541,Z928,Z928⟩,⟨(R u93 Z1594 93),Z5459,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2614 113),(R Z5845 u106 106),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3352,Z6664,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3710,(R (R Z7120 u28 28) u104 104),(R u65 Z68 65)⟩,⟨Z1140,(R Z5215 u106 106),Z1140,Z1140⟩,⟨Z1949,Z5574,Z1949,Z1949⟩,⟨(R u103 Z2823 103),Z6086,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u72 Z331 72),Z3882,(R (R Z7501 u28 28) u88 88),(R u72 Z331 72)⟩,⟨Z1348,(R Z5295 u106 106),Z1348,Z1348⟩,⟨(R u45 Z2302 45),Z5660,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3031,Z6272,Z3031,Z3031⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4402,(R (R (R Z7705 u28 28) u44 44) u104 104),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1489 93),Z5387,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2496 49),Z5752,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3233 u64 64),(R (R Z6502 u28 28) u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z967,Z4598,Z967,Z967⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5489 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2665,Z5862,Z2665,Z2665⟩,⟨Z3452,(R Z6795 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3760,(R (R Z7227 u28 28) u88 88),(R u65 Z125 65)⟩,⟨Z1167,Z5232,Z1167,Z1167⟩,⟨(R u103 (R u99 Z2022 99) 103),Z5593,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨(R u49 Z2908 49),(R Z6138 u104 104),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4235,(R (R Z7539 u44 44) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R Z1382 u28 28),Z5312,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2324 109),(R (R Z5689 u56 56) u106 106),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3051,Z6382,Z3051,Z3051⟩⟩,⟨⟨(R u80 Z756 80),(R Z4454 u56 56),Z7761,(R u80 Z756 80)⟩,⟨(R u29 Z1505 29),Z5418,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2525 49),(R Z5785 u56 56),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u128 Z3299 128),Z6546,(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩,⟨⟨Z995,(R Z4662 u106 106),Z995,Z995⟩,⟨(R (R Z1763 u97 97) u106 106),Z5507,(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,⟨Z2681,Z5966,Z2681,Z2681⟩,⟨Z3498,(R (R Z6856 u44 44) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3811,Z7285,(R u72 Z186 72)⟩,⟨Z1206,(R Z5251 u106 106),Z1206,Z1206⟩,⟨Z2156,Z5616,Z2156,Z2156⟩,⟨Z2970,(R Z6186 u88 88),Z2970,Z2970⟩⟩,⟨⟨(R u12 Z475 12),Z4294,(R (R Z7581 u28 28) u44 44),(R u12 Z475 12)⟩,⟨Z1407,Z5335,Z1407,Z1407⟩,⟨(R u109 Z2363 109),Z5712,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u128 Z3089 128),(R Z6422 u44 44),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨Z883,Z4510,Z883,Z883⟩,⟨(R u29 Z1556 29),Z5438,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2557 113),Z5808,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R u128 Z3315 128),(R Z6614 u104 104),(R u128 Z3315 128),(R u128 Z3315 128)⟩⟩,⟨⟨Z1031,Z4698,Z1031,Z1031⟩,⟨(R u99 Z1846 99),Z5526,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R Z2757 u56 56),Z6006,(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3561,(R Z6952 u44 44),Z3561,Z3561⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38614 ok38614)
