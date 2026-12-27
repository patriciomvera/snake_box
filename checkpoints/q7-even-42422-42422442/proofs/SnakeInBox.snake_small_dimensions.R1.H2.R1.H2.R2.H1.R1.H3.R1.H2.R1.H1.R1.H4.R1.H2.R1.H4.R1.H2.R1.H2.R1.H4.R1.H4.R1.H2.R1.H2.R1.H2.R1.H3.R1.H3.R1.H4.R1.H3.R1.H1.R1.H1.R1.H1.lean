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
private def s32706 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457353) (lf 9445795924111591833670) (lf 57349)) (node (lf 3288637449) (lf 7527055294175667142684) (lf 3288637449) (lf 3288637449)) (node (lf 48933703852101) (lf 1071941933398343700) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911047) (lf 1044916484390125588) (lf 16040911047) (lf 16040911047))) (node (node (lf 110511187370117) (lf 3219847) (lf 110511187370117) (lf 110511187370117)) (node (lf 4362477615) (lf 123158187999296) (lf 4362477615) (lf 4362477615)) (node (lf 130856783528078) (lf 10402529336) (lf 130856783528078) (lf 130856783528078)) (node (lf 17114718439) (lf 1098968476816900132) (lf 17114718439) (lf 17114718439))) (node (node (lf 99516071190675) (lf 16107462768) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737953558553) (lf 8855256909476329340980) (lf 35737953558553) (lf 35737953558553)) (node (lf 48934106505241) (lf 666607517547266056) (lf 48934106505241) (lf 48934106505241)) (node (lf 16577781975) (lf 1153012772662345766) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268885128) (lf 1080987068958376032) (lf 10268885128) (lf 10268885128)) (node (lf 4362543153) (lf 8855401042256591503444) (lf 4362543153) (lf 4362543153)) (node (lf 6510288977) (lf 9445795890026731372552) (lf 6510288977) (lf 6510288977)) (node (lf 3514795) (lf 1071986461069115440) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 3359063) (lf 1153051255569743960) (lf 1335443)) (node (lf 8633859947400709554314) (lf 8855337961075482624028) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 110514207752328) (lf 1130533259848810532) (lf 110514207752328) (lf 110514207752328)) (node (lf 1925227) (lf 7305649325995941199894) (lf 1925227) (lf 1925227))) (node (node (lf 11610988683) (lf 734172511369134104) (lf 11610988683) (lf 11610988683)) (node (lf 8929043885775664726162) (lf 131955623329876) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309215443) (lf 138001863344196) (lf 16309215443) (lf 16309215443)) (node (lf 62129722499121) (lf 8560172045895129923620) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7822122132367603810436) (lf 1080958476085649452) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1548467) (lf 8855446060660679245876) (lf 1548467) (lf 1548467)) (node (lf 12765570287955020955674) (lf 747672308155727880) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 17181868264) (lf 1062940778773020710) (lf 17181868264) (lf 17181868264))) (node (node (lf 4362313753) (lf 116558433779736) (lf 4362313753) (lf 4362313753)) (node (lf 1630403) (lf 882790748243132424) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 8560172032700990390284) (lf 1892581) (lf 1892581)) (node (lf 3375389) (lf 1153030364848504888) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221601413) (lf 3408225) (lf 13221601413) (lf 13221601413)) (node (lf 130304812884133) (lf 139649520484396) (lf 130304812884133) (lf 130304812884133)) (node (lf 42336231399437) (lf 1130531060959739942) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057873069) (lf 1044917583901818902) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1171471) (lf 10469531676) (lf 1171471) (lf 1171471)) (node (lf 99517816152213) (lf 8264961094718503436332) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510330671253) (lf 1153059506604736582) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986913395) (lf 1107975676206120996) (lf 7986913395) (lf 7986913395))) (node (node (lf 118209782145171) (lf 864791194952532022) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362575925) (lf 7822320312737077985344) (lf 4362575925) (lf 4362575925)) (node (lf 1810525) (lf 1098953083654111240) (lf 1810525) (lf 1810525)) (node (lf 141304358887615) (lf 130849266139184) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 6778363941) (lf 8855256894083166552088) (lf 6778363941) (lf 6778363941)) (node (lf 125908377247941) (lf 738675560435449868) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258181) (lf 747675608838094862) (lf 7047258181) (lf 7047258181)) (node (lf 3522861) (lf 1108015258624950328) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13355786375) (lf 3285391) (lf 13355786375) (lf 13355786375)) (node (lf 91276186993368266130636814) (lf 117659824472116) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130305886822541) (lf 10402594864) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438324271) (lf 7305658340891777351716) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1163400) (lf 12886237248) (lf 1163400) (lf 1163400)) (node (lf 93694038668630720082395158) (lf 9372026947921477763116) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215151126) (lf 138004547862616) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 134705544077493) (lf 9445831934216913190948) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 48932092846103) (lf 918844288233209928) (lf 48932092846103) (lf 48932092846103)) (node (lf 864795044384964764) (lf 9372026958916594040896) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 14832738461) (lf 891787498379329544) (lf 14832738461) (lf 14832738461)) (node (lf 70926084087873) (lf 1107994367903711280) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 819750800901554310) (lf 94568469331996) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13490512007) (lf 1130533258238197772) (lf 13490512007) (lf 13490512007)) (node (lf 9003074085041038983332) (lf 6125057704176870785044) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3473729) (lf 1153029265337024580) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 155659) (lf 3440973) (lf 130849266401360) (lf 155659)) (node (lf 7046733833) (lf 8855220867485170778140) (lf 7046733833) (lf 7046733833)) (node (lf 48933166948361) (lf 90170355744804) (lf 48933166948361) (lf 48933166948361)) (node (lf 15503777959) (lf 1153002877057695764) (lf 15503777959) (lf 15503777959))) (node (node (lf 1006739467) (lf 3441021) (lf 1006739467) (lf 1006739467)) (node (lf 7583703085) (lf 116561655005256) (lf 7583703085) (lf 7583703085)) (node (lf 62127843418185) (lf 129752774836280) (lf 62127843418185) (lf 62127843418185)) (node (lf 9372026984762366017710) (lf 891802890870915108) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 117110136283283) (lf 17046683715) (lf 117110136283283) (lf 117110136283283)) (node (lf 3825639449) (lf 8855301945472603127860) (lf 3825639449) (lf 3825639449)) (node (lf 53332287234073) (lf 675614716802023432) (lf 53332287234073) (lf 53332287234073)) (node (lf 140204310323383) (lf 8560172046994641551398) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1269907) (lf 6346382606463792283672) (lf 1269907) (lf 1269907)) (node (lf 96718788228421268288241712) (lf 8855446079352376918102) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 140752589668572) (lf 7305649320498383061004) (lf 140752589668572) (lf 140752589668572)) (node (lf 3260681) (lf 891820483057057848) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409359877) (lf 3211609) (lf 1409359877) (lf 1409359877)) (node (lf 59926672416805) (lf 8855392004271011168284) (lf 59926672416805) (lf 59926672416805)) (node (lf 127556839309448) (lf 1153059504323035172) (lf 127556839309448) (lf 127556839309448)) (node (lf 15906726059) (lf 9076536757075279380502) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552835723) (lf 774708756306296856) (lf 112711552835723) (lf 112711552835723)) (node (lf 64325255864371) (lf 139652339056726) (lf 64325255864371) (lf 64325255864371)) (node (lf 1744981) (lf 1130533261996294212) (lf 1744981) (lf 1744981)) (node (lf 111225898279995991998988336) (lf 9445615761434799013924) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 7822230220957885309060) (lf 900815593925050414) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564851) (lf 8265006136212335362102) (lf 1564851) (lf 1564851)) (node (lf 2056413) (lf 747672310840082440) (lf 2056413) (lf 2056413)) (node (lf 8658002029) (lf 8707908129171172032550) (lf 8658002029) (lf 8658002029))) (node (node (lf 158333969596440) (lf 139648178307096) (lf 158333969596440) (lf 158333969596440)) (node (lf 46734412161093) (lf 137997836746760) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876131) (lf 1062926485121859596) (lf 1876131) (lf 1876131)) (node (lf 3490077) (lf 130849266335800) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1105927) (lf 3539297) (lf 1105927) (lf 1105927)) (node (lf 1062952877763674276) (lf 109962840309806) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 59928820162573) (lf 1071947981182058534) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057627309) (lf 882787995705966614) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 148437156880390) (lf 864780749122306076) (lf 148437156880390) (lf 148437156880390)) (node (lf 1098981675319574692) (lf 8855301941074556616748) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1098999269653364884) (lf 127553751547984) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577880275) (lf 1071946878650351652) (lf 16577880275) (lf 16577880275))) (node (node (lf 963870386017198226) (lf 1080963977066709046) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4094074925) (lf 8265060184905422045248) (lf 4094074925) (lf 4094074925)) (node (lf 6510321693) (lf 74772696727560) (lf 6510321693) (lf 6510321693)) (node (lf 9445881521099197104318) (lf 891820483057057840) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 125906229502117) (lf 8265006119719660945432) (lf 125906229502117) (lf 125906229502117)) (node (lf 7822338331541218279556) (lf 85221546786828) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564549) (lf 78071231545358) (lf 7852564549) (lf 7852564549)) (node (lf 3424565) (lf 891820483728162884) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208417415) (lf 3408241) (lf 11208417415) (lf 11208417415)) (node (lf 131403384971407) (lf 105565330604086) (lf 131403384971407) (lf 131403384971407)) (node (lf 1062962225558880396) (lf 129752774836272) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140203907735787) (lf 8707610890496253411364) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10134659219) (lf 13422362691) (lf 10134659219) (lf 10134659219)) (node (lf 105015642742935) (lf 7379562416274619760686) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116066455) (lf 140747891277912) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975162455) (lf 91264834207782) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 31337759285257) (lf 1008916280780783688) (lf 31337759285257) (lf 31337759285257)) (node (lf 8523358271) (lf 9371864833728054919240) (lf 8523358271) (lf 8523358271)) (node (lf 8523620447) (lf 9002902895471056437256) (lf 8523620447) (lf 8523620447)) (node (lf 141304358904033) (lf 129749620490288) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 8486322024707295297670) (lf 105563585773596) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466154191170060422) (lf 137998239137806) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274567) (lf 738671708118220820) (lf 7047274567) (lf 7047274567)) (node (lf 3178821) (lf 9445777908613570691140) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335429) (lf 3178833) (lf 1071984262045827152) (lf 1335429)) (node (lf 7046897673) (lf 8855247889082935050268) (lf 7046897673) (lf 7046897673)) (node (lf 57729796874249) (lf 882795697320525860) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282160193960349040712) (lf 1044916484390387732) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13624254603) (lf 3359103) (lf 13624254603) (lf 13624254603)) (node (lf 3691421747) (lf 139651399532616) (lf 3691421747) (lf 3691421747)) (node (lf 1513271052884082760) (lf 140754333728824) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 62129856946225) (lf 1062939679261130788) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 99516071190661) (lf 864785697394393132) (lf 99516071190661) (lf 99516071190661)) (node (lf 499755) (lf 7822338320538517733428) (lf 499755) (lf 499755)) (node (lf 12691792317210304249880) (lf 738665108900970504) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 16577896681) (lf 891803991590617126) (lf 16577896681) (lf 16577896681))) (node (node (lf 85837127663780156267462668) (lf 8855139800492854706200) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 140750441922748) (lf 738675560167014408) (lf 140750441922748) (lf 140750441922748)) (node (lf 17181712606) (lf 891789696731316236) (lf 17181712606) (lf 17181712606)) (node (lf 3162383) (lf 1062957271447273528) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630683653) (lf 3342681) (lf 4630683653) (lf 4630683653)) (node (lf 90673421238059478307651620) (lf 100067101294636) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15772262603) (lf 137999849816102) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 9445480645749396258838) (lf 1941613) (lf 1941613))) (node (node (lf 11611119757) (lf 864780748853870616) (lf 11611119757) (lf 11611119757)) (node (lf 64325255864357) (lf 7527055302971760164908) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327403610133) (lf 138001997496390) (lf 64327403610133) (lf 64327403610133)) (node (lf 141303419363565) (lf 8707755005684329529380) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10256777027746147745798) (lf 918833290969448500) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1466539) (lf 8265060179407863906358) (lf 1466539) (lf 1466539)) (node (lf 2056415) (lf 9445480638052814864392) (lf 2056415) (lf 2056415)) (node (lf 1711438234393477180) (lf 9445795906519405789222) (lf 1711438234393477180) (lf 1711438234393477180))) (node (node (lf 303139) (lf 8264925054926368129048) (lf 303139) (lf 303139)) (node (lf 97926681079912863791333380) (lf 1044920334828765192) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 738668407435853838) (lf 1892515) (lf 1892515)) (node (lf 3277089) (lf 129749620555832) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1543626759) (lf 3211625) (lf 1543626759) (lf 1543626759)) (node (lf 1062952877763625100) (lf 123156980039726) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100344827885064449117683724) (lf 16844783664) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8855504637150434525356) (lf 891795194960723990) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1171591) (lf 11543273516) (lf 1171591) (lf 1171591)) (node (lf 1098981675319459988) (lf 7896125292435443646508) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1761367) (lf 138004682096720) (lf 1761367) (lf 1761367)) (node (lf 7852433461) (lf 8707908128071660404772) (lf 7852433461) (lf 7852433461))) (node (node (lf 1677910037) (lf 954868685058244672) (lf 1677910037) (lf 1677910037)) (node (lf 499757) (lf 8265096213702441074752) (lf 499757) (lf 499757)) (node (lf 761933) (lf 1152996279987929096) (lf 761933) (lf 761933)) (node (lf 8658083937) (lf 1062957271447273520) (lf 8658083937) (lf 8658083937))) (node (node (lf 1026919682161262724) (lf 8265042148516679974936) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1630279) (lf 891789696731144204) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 882783598196326414) (lf 15638241477) (lf 15638241477)) (node (lf 3359035) (lf 9445624786226239815748) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122313) (lf 3342709) (lf 1122313) (lf 1122313)) (node (lf 1071961176664260774) (lf 117659958689846) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16040681671) (lf 134150821412912) (lf 16040681671) (lf 16040681671)) (node (lf 16175194343) (lf 90163711967268) (lf 16175194343) (lf 16175194343))) (node (node (lf 7748434236364146507923) (lf 14228414548) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107989974220161174) (lf 8265042160611307880494) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1108003719927611542) (lf 1130534363923857512) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 13798700558169410289718) (lf 1098969576328527910) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 5972893705) (lf 1008918479804039244) (lf 5972893705) (lf 5972893705)) (node (lf 12953575607) (lf 8855446071655795523656) (lf 12953575607) (lf 12953575607)) (node (lf 17114603743) (lf 1152996279988125704) (lf 17114603743) (lf 17114603743)) (node (lf 17248821441) (lf 129749620555824) (lf 17248821441) (lf 17248821441))) (node (node (lf 7046750245) (lf 117658213859356) (lf 7046750245) (lf 7046750245)) (node (lf 57729259987013) (lf 1130493676355878932) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927719) (lf 9076536755975767752724) (lf 7449927719) (lf 7449927719)) (node (lf 3293509) (lf 108857557385286) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335431) (lf 3293521) (lf 1153055653616320592) (lf 1335431)) (node (lf 11611234443) (lf 7527136358968959959068) (lf 11611234443) (lf 11611234443)) (node (lf 110514274869385) (lf 1044925280483049499) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175145189) (lf 6125057705276382412822) (lf 16175145189) (lf 16175145189))) (node (node (lf 24740957888523) (lf 3473791) (lf 24740957888523) (lf 24740957888523)) (node (lf 16308936883) (lf 131955086458956) (lf 16308936883) (lf 16308936883)) (node (lf 5839167571) (lf 107762542051396) (lf 5839167571) (lf 5839167571)) (node (lf 62129856716849) (lf 1153011673150717988) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117108525670533) (lf 954857684640227372) (lf 117108525670533) (lf 117108525670533)) (node (lf 516123) (lf 8855392017465150701620) (lf 516123) (lf 516123)) (node (lf 778323) (lf 8560027915313891016712) (lf 778323) (lf 778323)) (node (lf 140753999134952) (lf 1062940778772955174) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 990878240020267148) (lf 100065759117336) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 581699) (lf 85221278351368) (lf 581699) (lf 581699)) (node (lf 876647) (lf 76971183112204) (lf 876647) (lf 876647)) (node (lf 3326229) (lf 108857557303352) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11074084997) (lf 3473755) (lf 11074084997) (lf 11074084997)) (node (lf 90673421238059478307602444) (lf 116559775957036) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1679437) (lf 91269867634726) (lf 1679437) (lf 1679437)) (node (lf 7315693613) (lf 1044917583901753366) (lf 7315693613) (lf 7315693613))) (node (node (lf 112710479093893) (lf 954846689523949592) (lf 112710479093893) (lf 112710479093893)) (node (lf 93091568025198314593337380) (lf 7527082324569524437036) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726248130400632852) (lf 1130531063107223622) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507124990184) (lf 90165859713060) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 118207768879251) (lf 1008905279020490804) (lf 118207768879251) (lf 118207768879251)) (node (lf 2056363) (lf 8265105215404137693238) (lf 2056363) (lf 2056363)) (node (lf 1728667) (lf 74772159791112) (lf 1728667) (lf 1728667)) (node (lf 14093889002893308969054) (lf 5369167920) (lf 14093889002893308969054) (lf 14093889002893308969054))) (node (node (lf 1400995) (lf 8264952076524132401176) (lf 1400995) (lf 1400995)) (node (lf 125907840344261) (lf 1130538755527983112) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990819) (lf 738668409583337486) (lf 1990819) (lf 1990819)) (node (lf 3375405) (lf 1062977062656868408) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4765048839) (lf 3244397) (lf 4765048839) (lf 4765048839)) (node (lf 26941189316623) (lf 105565196386356) (lf 26941189316623) (lf 26941189316623)) (node (lf 130305886871749) (lf 5369102363) (lf 130305886871749) (lf 130305886871749)) (node (lf 1957999) (lf 1153003976569585686) (lf 1957999) (lf 1957999))) (node (node (lf 9530605704) (lf 12080144436) (lf 9530605704) (lf 9530605704)) (node (lf 65424767508519) (lf 8855392013067104190508) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254295) (lf 140754333728848) (lf 65426915254295) (lf 65426915254295)) (node (lf 134706483601589) (lf 9003074047650059616292) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 3825410071) (lf 1008911880586788928) (lf 3825410071) (lf 3825410071)) (node (lf 12953559197) (lf 8855401031261475225664) (lf 12953559197) (lf 12953559197)) (node (lf 15101305037) (lf 8560172030501967134728) (lf 15101305037) (lf 15101305037)) (node (lf 70927023611969) (lf 108857557303344) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 88859811120685952352403462) (lf 8265105198911463276568) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821732469624815622) (lf 137998105247756) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676901) (lf 1071934784022380558) (lf 15906676901) (lf 15906676901)) (node (lf 3506491) (lf 1153029265336959044) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13490004103) (lf 3309943) (lf 13490004103) (lf 13490004103)) (node (lf 8781505959233624260750) (lf 109964048269376) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040648847) (lf 140754333728816) (lf 16040648847) (lf 16040648847)) (node (lf 16175194287) (lf 90165859450916) (lf 16175194287) (lf 16175194287))) (node (node (lf 46732801155093) (lf 15033720928) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953558581) (lf 8855446057362144362542) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106603593) (lf 7231763262812585050120) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577880247) (lf 91264834273318) (lf 16577880247) (lf 16577880247))) (node (node (lf 84122707067016) (lf 1008922871206674499) (lf 84122707067016) (lf 84122707067016)) (node (lf 17114325175) (lf 8855392030659290234956) (lf 17114325175) (lf 17114325175)) (node (lf 1843297) (lf 1152996279988191240) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 1062977062656868400) (lf 3350935) (lf 3350935))) (node (node (lf 3825524745) (lf 7527046286976412385308) (lf 3825524745) (lf 3825524745)) (node (lf 44535120453641) (lf 882786895388696596) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577798375) (lf 747678907909849108) (lf 16577798375) (lf 16577798375)) (node (lf 3227975) (lf 1044943972181147718) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 90117) (lf 3293515) (lf 9445831952908610863174) (lf 90117)) (node (lf 7046832165) (lf 7822203199355556839452) (lf 7046832165) (lf 7046832165)) (node (lf 57729796874309) (lf 1130537656821645332) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 882786895388934164) (lf 16040911015) (lf 16040911015))) (node (node (lf 13490135177) (lf 3375485) (lf 13490135177) (lf 13490135177)) (node (lf 7583703087) (lf 131954281152576) (lf 7583703087) (lf 7583703087)) (node (lf 130856783495310) (lf 16844980280) (lf 130856783495310) (lf 130856783495310)) (node (lf 140203773452463) (lf 1107975676205858852) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117108257235091) (lf 16107044931) (lf 117108257235091) (lf 117108257235091)) (node (lf 3825655833) (lf 7822284277342989189172) (lf 3825655833) (lf 3825655833)) (node (lf 53332287332425) (lf 675614714117668872) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577781943) (lf 7305793449980110340134) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268868744) (lf 1144037461594194016) (lf 10268868744) (lf 10268868744)) (node (lf 70922862534705) (lf 8855446078252865290324) (lf 70922862534705) (lf 70922862534705)) (node (lf 8657838169) (lf 666609714423037964) (lf 8657838169) (lf 8657838169)) (node (lf 3547567) (lf 1108015258624950320) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3408215) (lf 1153055653616320600) (lf 7158066364012550996100)) (node (lf 1417261) (lf 8265060165114212745244) (lf 1417261) (lf 1417261)) (node (lf 1044945627757707400) (lf 1071946881670430756) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449976939) (lf 738672807629848598) (lf 7449976939) (lf 7449976939))) (node (node (lf 13758472331) (lf 10939990040) (lf 13758472331) (lf 13758472331)) (node (lf 1482805) (lf 139652204838996) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 1044942876092203076) (lf 14430134419) (lf 14430134419)) (node (lf 62129454063665) (lf 8707745998485074772004) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7822230220957885309074) (lf 1080971124496269356) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1548459) (lf 9371954894725486215220) (lf 1548459) (lf 1548459)) (node (lf 1827037) (lf 747672308692598792) (lf 1827037) (lf 1827037)) (node (lf 2089211) (lf 1071947978161979430) (lf 2089211) (lf 2089211))) (node (node (lf 6509797401) (lf 117657945423896) (lf 6509797401) (lf 6509797401)) (node (lf 1663171) (lf 1130511267736879112) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 8707754992490189996044) (lf 1925349) (lf 1925349)) (node (lf 3391773) (lf 5906235448) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074183301) (lf 3473761) (lf 11074183301) (lf 11074183301)) (node (lf 130303739076749) (lf 98967723868206) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551710733) (lf 1062940778772611099) (lf 59928551710733) (lf 59928551710733)) (node (lf 130307900154029) (lf 1062931982679736342) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1215997189164187654) (lf 13087506460) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 134702322573477) (lf 7527136367765052981292) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704470204565) (lf 5906235419) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986896947) (lf 1153011673150914596) (lf 7986896947) (lf 7986896947))) (node (node (lf 118209782145159) (lf 900819991971561526) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362575917) (lf 8265042170506912530496) (lf 4362575917) (lf 4362575917)) (node (lf 6510321749) (lf 1152996279987863560) (lf 6510321749) (lf 6510321749)) (node (lf 9445881521099734106334) (lf 134148203675696) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 3557072901) (lf 7379562404179991855128) (lf 3557072901) (lf 3557072901)) (node (lf 117111747289221) (lf 1130493675819008012) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852630117) (lf 747675609374965774) (lf 7852630117) (lf 7852630117)) (node (lf 3359023) (lf 1153051255569743928) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10134610055) (lf 3309935) (lf 10134610055) (lf 10134610055)) (node (lf 91277957943850287122169894) (lf 123157382692916) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306960629901) (lf 16845045808) (lf 130306960629901) (lf 130306960629901)) (node (lf 69826438291503) (lf 747687703466000420) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1147016) (lf 12885450816) (lf 1147016) (lf 1147016)) (node (lf 93696104730989123407855654) (lf 8264952088618760306734) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116164807) (lf 138004682096728) (lf 135804116164807) (lf 135804116164807)) (node (lf 1103514964915290292) (lf 91263223595046) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1677893641) (lf 954873077803057219) (lf 1677893641) (lf 1677893641)) (node (lf 1564735) (lf 7822338331533634011208) (lf 1564735) (lf 1564735)) (node (lf 1008927826794610844) (lf 891787498916200456) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 17249067249) (lf 1153030364848504880) (lf 17249067249) (lf 17249067249))) (node (node (lf 1035927981531652258) (lf 95667980976156) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15503909063) (lf 1071941932861472780) (lf 15503909063) (lf 15503909063)) (node (lf 1892455) (lf 738671705970737172) (lf 1892455) (lf 1892455)) (node (lf 3506497) (lf 8707908145663846449220) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1106053) (lf 3457357) (lf 135247849783376) (lf 1106053)) (node (lf 3825606665) (lf 9371729701549977747484) (lf 3825606665) (lf 3825606665)) (node (lf 57729259970569) (lf 137999715532836) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 882786896194338836) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5033287691) (lf 3473789) (lf 5033287691) (lf 5033287691)) (node (lf 62126769446957) (lf 117661166649416) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192781) (lf 138004547862584) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974385) (lf 90165322645540) (lf 1974385) (lf 1974385))) (node (node (lf 86321931657349) (lf 810742501865848876) (lf 86321931657349) (lf 86321931657349)) (node (lf 4362543129) (lf 7822320306140008218676) (lf 4362543129) (lf 4362543129)) (node (lf 12691792317210438565960) (lf 8559964864919107715080) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 140204310192311) (lf 8707745999584586399782) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1269899) (lf 6420169582758764707864) (lf 1269899) (lf 1269899)) (node (lf 12953567420) (lf 9372026976508780085344) (lf 12953567420) (lf 12953567420)) (node (lf 15101313244) (lf 738667310608580620) (lf 15101313244) (lf 15101313244)) (node (lf 3326217) (lf 107757508788280) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630585349) (lf 3227993) (lf 4630585349) (lf 4630585349)) (node (lf 59926672416781) (lf 8855446047466539712540) (lf 59926672416781) (lf 59926672416781)) (node (lf 1663051) (lf 91269867372582) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 747680004737122326) (lf 16040943819) (lf 16040943819))) (node (node (lf 10537246853) (lf 774702703288090648) (lf 10537246853) (lf 10537246853)) (node (lf 29140480991253) (lf 131956428636256) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972369477) (lf 1071964473856475204) (lf 48933972369477) (lf 48933972369477)) (node (lf 111225898279995991730552880) (lf 891802891542118436) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1237015) (lf 819754099167117364) (lf 1237015) (lf 1237015)) (node (lf 1564843) (lf 8855301946572114755638) (lf 1564843) (lf 1564843)) (node (lf 1810587) (lf 8560036922513145774088) (lf 1810587) (lf 1810587)) (node (lf 1711438234930479196) (lf 9445777892120896274470) (lf 1711438234930479196) (lf 1711438234930479196))) (node (node (lf 158336117080088) (lf 7527046284777389129752) (lf 158336117080088) (lf 158336117080088)) (node (lf 55531042086981) (lf 74772696489992) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925351) (lf 6051198666989325418510) (lf 1925351) (lf 1925351)) (node (lf 3522845) (lf 134148203872312) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1006706695) (lf 3162467) (lf 1006706695) (lf 1006706695)) (node (lf 1062944631225090188) (lf 112161863598126) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928551661581) (lf 1130534359494672422) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307497500845) (lf 882787996242837526) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11745222795) (lf 1008895937198424092) (lf 11745222795) (lf 11745222795)) (node (lf 1098981675319574676) (lf 8265042159511796252716) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1098995421161226388) (lf 138004279394384) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577880243) (lf 1098968476817227812) (lf 16577880243) (lf 16577880243))) (node (node (lf 963870386017198214) (lf 900825489529700416) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4094074909) (lf 8855355995265201438784) (lf 4094074909) (lf 4094074909)) (node (lf 6241820749) (lf 1044909887320424456) (lf 6241820749) (lf 6241820749)) (node (lf 9408965512754617893054) (lf 107757508788272) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 810742502000967812) (lf 8855301930079440338968) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8412634141899923931268) (lf 137998104920076) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778560549) (lf 78070694739982) (lf 6778560549) (lf 6778560549)) (node (lf 3359031) (lf 891820484265033796) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355901063) (lf 3457393) (lf 13355901063) (lf 13355901063)) (node (lf 131404458746023) (lf 109963377180726) (lf 131404458746023) (lf 131404458746023)) (node (lf 1062970472097464460) (lf 138004547862576) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175194347) (lf 9002758795676143108132) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013707411) (lf 13423370312) (lf 12013707411) (lf 12013707411)) (node (lf 135801968320663) (lf 7527136368864564609070) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568553951430) (lf 140754333728856) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 69826975031351) (lf 91265371078694) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 48929945329673) (lf 1080973874818842696) (lf 48929945329673) (lf 48929945329673)) (node (lf 4228309039) (lf 8855392028460266979400) (lf 4228309039) (lf 4228309039)) (node (lf 8523604055) (lf 9445624753240890982408) (lf 8523604055) (lf 8523604055)) (node (lf 141304358904001) (lf 130849266335792) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 3288653861) (lf 109961632350236) (lf 3288653861) (lf 3288653861)) (node (lf 1646665) (lf 1130531059349127182) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 738671708655091732) (lf 7047274535) (lf 7047274535)) (node (lf 3195205) (lf 8781713136357328388164) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597573) (lf 3211601) (lf 1153049056546455632) (lf 1597573)) (node (lf 1400875) (lf 8264961085922410414108) (lf 1400875) (lf 1400875)) (node (lf 57730333745161) (lf 1130512369127571492) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175145191) (lf 1062930883168370708) (lf 16175145191) (lf 16175145191))) (node (node (lf 11476787339) (lf 3383707) (lf 11476787339) (lf 11476787339)) (node (lf 7717969971) (lf 116561923440716) (lf 7717969971) (lf 7717969971)) (node (lf 1513271053890756684) (lf 891820488761327684) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 62129856913489) (lf 1071946878650089508) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117108257235077) (lf 900814494413422636) (lf 117108257235077) (lf 117108257235077)) (node (lf 499739) (lf 8265060178308352278580) (lf 499739) (lf 499739)) (node (lf 778333) (lf 738665109437841416) (lf 778333) (lf 778333)) (node (lf 17249001705) (lf 9002902911963730853926) (lf 17249001705) (lf 17249001705))) (node (node (lf 103914386137229) (lf 94568200896536) (lf 103914386137229) (lf 103914386137229)) (node (lf 17181450430) (lf 1130493675550572552) (lf 17181450430) (lf 17181450430)) (node (lf 17181712604) (lf 76971183046668) (lf 17181712604) (lf 17181712604)) (node (lf 3244303) (lf 1098986069003108408) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630814725) (lf 3359067) (lf 4630814725) (lf 4630814725)) (node (lf 90673421184014633310388236) (lf 105564659515436) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13758980235) (lf 882796796832153638) (lf 13758980235) (lf 13758980235)) (node (lf 7584194637) (lf 82467130572822) (lf 7584194637) (lf 7584194637))) (node (node (lf 13758603405) (lf 878307490654584856) (lf 13758603405) (lf 13758603405)) (node (lf 64325255864341) (lf 8264925065921484406828) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135043605) (lf 108857557303323) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363561) (lf 9002902910864219226148) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 84023517546404981246148614) (lf 954862087988478004) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1466523) (lf 8855355989767643299894) (lf 1466523) (lf 1466523)) (node (lf 1826971) (lf 74770549178376) (lf 1826971) (lf 1826971)) (node (lf 1711431637323710524) (lf 9445831935316424818726) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 319523) (lf 7084360455804573614104) (lf 319523) (lf 319523)) (node (lf 97926681115941660810297348) (lf 1130531058946473992) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 738668407972724750) (lf 1990891) (lf 1990891)) (node (lf 3309861) (lf 130849266401336) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617368583) (lf 3228009) (lf 2617368583) (lf 2617368583)) (node (lf 1433647) (lf 131953073193006) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947084) (lf 107762541953072) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1080994218401956012) (lf 8560181045397803286550) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1433743) (lf 11678277678) (lf 1433743) (lf 1433743)) (node (lf 1499191) (lf 8265060173910305767468) (lf 1499191) (lf 1499191)) (node (lf 52232775720983) (lf 138005084799056) (lf 52232775720983) (lf 52232775720983)) (node (lf 13724904574675183108148) (lf 8781695104366632828964) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 31337759301653) (lf 954870336271843392) (lf 31337759301653) (lf 31337759301653)) (node (lf 499741) (lf 8855392024062220468288) (lf 499741) (lf 499741)) (node (lf 6241755165) (lf 7305793433487435923464) (lf 6241755165) (lf 6241755165)) (node (lf 8658083905) (lf 1098986069003108400) (lf 8658083905) (lf 8658083905))) (node (node (lf 8412526040113556504708) (lf 8855337958876459368472) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736550504451858498) (lf 1130512367516958732) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15638241445) (lf 8560172033800502018062) (lf 15638241445) (lf 15638241445)) (node (lf 3391803) (lf 107758045757508) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4899151881) (lf 3211639) (lf 4899151881) (lf 4899151881)) (node (lf 1071952929991475342) (lf 123157516910646) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 13624729743) (lf 138005084799024) (lf 13624729743) (lf 13624729743)) (node (lf 132507192058031) (lf 882795691481890852) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1220629) (lf 14227767363) (lf 1220629) (lf 1220629)) (node (lf 1107986125593821334) (lf 8265060175009817395246) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1108007568553853078) (lf 1130537662458789992) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 13798732086115580952630) (lf 1107976775717486630) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 5973155865) (lf 1080976071694614604) (lf 5973155865) (lf 5973155865)) (node (lf 12953575599) (lf 9371954905720602493000) (lf 12953575599) (lf 12953575599)) (node (lf 1827031) (lf 1044909887320686600) (lf 1827031) (lf 1827031)) (node (lf 1157564758318907584) (lf 130849266401328) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 3825606695) (lf 123155772080156) (lf 3825606695) (lf 3825606695)) (node (lf 40136939708425) (lf 747682760227078164) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798663) (lf 747678905225494548) (lf 7986798663) (lf 7986798663)) (node (lf 3342661) (lf 1044943972181082182) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597575) (lf 3375445) (lf 1062977062656868440) (lf 1597575)) (node (lf 15772000427) (lf 7822284264148849655836) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147913) (lf 1044925283906158628) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241481) (lf 738672805482364950) (lf 15638241481) (lf 15638241481))) (node (node (lf 42334217805837) (lf 3506559) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282388627) (lf 139651667968076) (lf 12282388627) (lf 12282388627)) (node (lf 14430150867) (lf 138001863278660) (lf 14430150867) (lf 14430150867)) (node (lf 62129722695761) (lf 7305793448880598712356) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 117110136348821) (lf 1008900885470511148) (lf 117110136348821) (lf 117110136348821)) (node (lf 417835) (lf 9371900851529957670964) (lf 417835) (lf 417835)) (node (lf 778315) (lf 8707601867903835865096) (lf 778315) (lf 778315)) (node (lf 17181884660) (lf 1071947978161913894) (lf 17181884660) (lf 17181884660))) (node (node (lf 990895282651873428) (lf 105563317338136) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 614467) (lf 137997836484616) (lf 614467) (lf 614467)) (node (lf 942183) (lf 1062926485121597452) (lf 942183) (lf 942183)) (node (lf 3162391) (lf 1044943972181000248) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221568645) (lf 3490139) (lf 13221568645) (lf 13221568645)) (node (lf 130303739125925) (lf 117659287601196) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388921925) (lf 137999850012710) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315497005) (lf 1062931982679670806) (lf 7315497005) (lf 7315497005))) (node (node (lf 112711552835717) (lf 1008913529116033048) (lf 112711552835717) (lf 112711552835717)) (node (lf 93091568025198314593337364) (lf 7822230229749414133804) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726246480931749908) (lf 1130533262130511942) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140753663541484) (lf 1044925280483409956) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 100615582834823) (lf 1080962877555081268) (lf 100615582834823) (lf 100615582834823)) (node (lf 2056347) (lf 8855446061760190873654) (lf 2056347) (lf 2056347)) (node (lf 2056395) (lf 74772696662024) (lf 2056395) (lf 2056395)) (node (lf 14093889002893308969022) (lf 5906038832) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 1466531) (lf 8855247886883911794712) (lf 1466531) (lf 1466531)) (node (lf 112713432342661) (lf 1153059502443986952) (lf 112713432342661) (lf 112713432342661)) (node (lf 8929278100447367282850) (lf 738668410120208398) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391789) (lf 1071984262045827128) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9597689991) (lf 3309933) (lf 9597689991) (lf 9597689991)) (node (lf 61026184060967) (lf 109963242962996) (lf 61026184060967) (lf 61026184060967)) (node (lf 112713566560397) (lf 10402529328) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856929839) (lf 747687701318516772) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 9530605704) (lf 12215148598) (lf 9530605704) (lf 9530605704)) (node (lf 65424767508503) (lf 8265105209906579554348) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426780905495) (lf 127553751547992) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443547861) (lf 9076861023945032040484) (lf 16443547861) (lf 16443547861))) (node (node (lf 5972893719) (lf 1008913531800387648) (lf 5972893719) (lf 5972893719)) (node (lf 12685058221) (lf 9371909865326282195008) (lf 12685058221) (lf 12685058221)) (node (lf 15101304989) (lf 8707745983091911983112) (lf 15101304989) (lf 15101304989)) (node (lf 8657969249) (lf 1044943972181000240) (lf 8657969249) (lf 8657969249))) (node (node (lf 100617059360903) (lf 8855401009271242670104) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027736550504384708614) (lf 1044920335097200652) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443547845) (lf 1044913185855569934) (lf 16443547845) (lf 16443547845)) (node (lf 3350935) (lf 1044942872669519940) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110511187370119) (lf 3342711) (lf 110511187370119) (lf 110511187370119)) (node (lf 3288719405) (lf 112163071557696) (lf 3288719405) (lf 3288719405)) (node (lf 130856783528134) (lf 107762541953080) (lf 130856783528134) (lf 130856783528134)) (node (lf 17114718443) (lf 1044925280483147812) (lf 17114718443) (lf 17114718443))) (node (node (lf 46732801187861) (lf 15033172035) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825655861) (lf 9371954891426951331886) (lf 3825655861) (lf 3825655861)) (node (lf 48934106603545) (lf 5534689829625983565832) (lf 48934106603545) (lf 48934106603545)) (node (lf 17114783975) (lf 91265371144230) (lf 17114783975) (lf 17114783975))) (node (node (lf 84122707067016) (lf 1080980466318344259) (lf 84122707067016) (lf 84122707067016)) (node (lf 17114325167) (lf 8855401037858544992332) (lf 17114325167) (lf 17114325167)) (node (lf 6510338137) (lf 9445777875628221857800) (lf 6510338137) (lf 6510338137)) (node (lf 3416479) (lf 1071984262045827120) (lf 3416479) (lf 3416479))) (node (node (lf 7046897703) (lf 8855211860285916020764) (lf 7046897703) (lf 7046897703)) (node (lf 57730333745223) (lf 85222083919892) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257863) (lf 81367618945044) (lf 15638257863) (lf 15638257863)) (node (lf 3260743) (lf 1062958370959065158) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 155653) (lf 3375437) (lf 127550328864848) (lf 155653)) (node (lf 3825508361) (lf 7895990175650529263644) (lf 3825508361) (lf 3825508361)) (node (lf 44535120437257) (lf 747687708499165220) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781959) (lf 81369766494228) (lf 16577781959) (lf 16577781959))) (node (node (lf 900803497552822404) (lf 3391869) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 62126769446959) (lf 139650862661696) (lf 62126769446959) (lf 62126769446959)) (node (lf 1071978770662473870) (lf 16845045816) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16040911023) (lf 1153011673150652452) (lf 16040911023) (lf 16040911023))) (node (node (lf 99516339626131) (lf 17046683683) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362543157) (lf 7896071253637961613364) (lf 4362543157) (lf 4362543157)) (node (lf 53332287332377) (lf 675614714654539784) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577650871) (lf 882796791798988838) (lf 16577650871) (lf 16577650871))) (node (node (lf 237595) (lf 1144046257687216240) (lf 237595) (lf 237595)) (node (lf 8657575993) (lf 9371954912317672259668) (lf 8657575993) (lf 8657575993)) (node (lf 8657838161) (lf 675616915825278988) (lf 8657838161) (lf 8657838161)) (node (lf 3178761) (lf 1153051255569743920) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1089541) (lf 3424599) (lf 8781713156148537688168) (lf 1089541)) (node (lf 24741897609229) (lf 8855355975473992138780) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044945627757707400) (lf 1130537657895387172) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040960235) (lf 738672808166719510) (lf 16040960235) (lf 16040960235))) (node (node (lf 95118293049483) (lf 10201096216) (lf 95118293049483) (lf 95118293049483)) (node (lf 31339638579237) (lf 123159664394326) (lf 31339638579237) (lf 31339638579237)) (node (lf 16309182611) (lf 1130531062973005892) (lf 16309182611) (lf 16309182611)) (node (lf 70926083956785) (lf 9002893903664964468772) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 7822230218758660702340) (lf 1144008871808360492) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1548443) (lf 9372026952319524274228) (lf 1548443) (lf 1548443)) (node (lf 1810643) (lf 7231871349203642138632) (lf 1810643) (lf 1810643)) (node (lf 2056435) (lf 1098969576328855590) (lf 2056435) (lf 2056435))) (node (node (lf 6510092317) (lf 123155503644696) (lf 6510092317) (lf 6510092317)) (node (lf 1728707) (lf 1130512367248523272) (lf 1728707) (lf 1728707)) (node (lf 1990885) (lf 76971720179724) (lf 1990885) (lf 1990885)) (node (lf 3440925) (lf 127550328799288) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221666949) (lf 3490145) (lf 13221666949) (lf 13221666949)) (node (lf 130304812884109) (lf 100067235512366) (lf 130304812884109) (lf 130304812884109)) (node (lf 59928820162629) (lf 1062940781927301158) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057823949) (lf 1153003976569323542) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 148435076464646) (lf 774708756574732316) (lf 148435076464646) (lf 148435076464646)) (node (lf 134702322458773) (lf 7822284272944942678060) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098999269653364932) (lf 10402594896) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577896691) (lf 1044925280483475492) (lf 16577896691) (lf 16577896691))) (node (node (lf 819738705199775878) (lf 918834390481076278) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4362575901) (lf 8855337980866691924032) (lf 4362575901) (lf 4362575901)) (node (lf 6510321741) (lf 882780298319167496) (lf 6510321741) (lf 6510321741)) (node (lf 9445881521099734106302) (lf 135247849521200) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88255274414894044026257412) (lf 7822284261949826400280) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125907840311429) (lf 747682759690207244) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315693637) (lf 78069084061710) (lf 7315693637) (lf 7315693637)) (node (lf 3457327) (lf 1153052355081388088) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208351879) (lf 3342703) (lf 11208351879) (lf 11208351879)) (node (lf 91277957943850287122169870) (lf 131953475846196) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062970472097464516) (lf 127553751547952) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13503521126143666995246) (lf 747687704002871332) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1204243) (lf 13087801408) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 8264961095818015064110) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 118211661586583) (lf 138005084799064) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 882796790993518630) (lf 2023543) (lf 2023543))) (node (node (lf 3825410069) (lf 954873085252239432) (lf 3825410069) (lf 3825410069)) (node (lf 4362592311) (lf 8265060189303468556360) (lf 4362592311) (lf 4362592311)) (node (lf 1826911) (lf 8560181037701221892104) (lf 1826911) (lf 1826911)) (node (lf 17249067233) (lf 5906235440) (lf 17249067233) (lf 17249067233))) (node (node (lf 1035923583015338118) (lf 98966515908636) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14430036103) (lf 1130537656284774412) (lf 14430036103) (lf 14430036103)) (node (lf 7449944167) (lf 738671706507608084) (lf 7449944167) (lf 7449944167)) (node (lf 3522881) (lf 8781695121958818873412) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138821) (lf 3490125) (lf 140746079010896) (lf 1138821)) (node (lf 7046897713) (lf 7084360458003596869660) (lf 7046897713) (lf 7046897713)) (node (lf 57730333810761) (lf 90170355810340) (lf 57730333810761) (lf 57730333810761)) (node (lf 1908841) (lf 891794095449096212) (lf 1908841) (lf 1908841))) (node (node (lf 9597722763) (lf 3506557) (lf 9597722763) (lf 9597722763)) (node (lf 7583834161) (lf 123158724870216) (lf 7583834161) (lf 7583834161)) (node (lf 62128917192777) (lf 138005084799032) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946281) (lf 90165859516452) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 99516339658901) (lf 810742495423397932) (lf 99516339658901) (lf 99516339658901)) (node (lf 516157) (lf 8265042163909842763828) (lf 516157) (lf 516157)) (node (lf 12691760790363645214744) (lf 8707538817509052563464) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 9372058511608756486326) (lf 9445615762534310641702) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1286173) (lf 6715317487938654404632) (lf 1286173) (lf 1286173)) (node (lf 140750441922748) (lf 698134917183275016) (lf 140750441922748) (lf 140750441922748)) (node (lf 140752589668572) (lf 747674507178983436) (lf 140752589668572) (lf 140752589668572)) (node (lf 3195149) (lf 107758045659192) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630618117) (lf 3277145) (lf 4630618117) (lf 4630618117)) (node (lf 59926403915789) (lf 95669054717996) (lf 59926403915789) (lf 59926403915789)) (node (lf 12175328511995280900106) (lf 137999849750566) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16040943787) (lf 7231871356900223533078) (lf 16040943787) (lf 16040943787))) (node (node (lf 11610988677) (lf 810737553325326360) (lf 11610988677) (lf 11610988677)) (node (lf 64324987412517) (lf 139653010145376) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327403610181) (lf 1153029265336860699) (lf 64327403610181) (lf 64327403610181)) (node (lf 111225898279994892218925104) (lf 891802892078989348) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 47832447000599) (lf 864790095440904244) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564827) (lf 8265042165009354391606) (lf 1564827) (lf 1564827)) (node (lf 1827027) (lf 8707610875103090622472) (lf 1827027) (lf 1827027)) (node (lf 1711438234930479164) (lf 9003074048749571244070) (lf 1711438234930479164) (lf 1711438234930479164))) (node (node (lf 158336117375000) (lf 7895981166252251250712) (lf 158336117375000) (lf 158336117375000)) (node (lf 97926681115943860034904130) (lf 85221278679048) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990887) (lf 6051207674188580175886) (lf 1990887) (lf 1990887)) (node (lf 3178785) (lf 140746078945336) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1543577607) (lf 3195235) (lf 1543577607) (lf 1543577607)) (node (lf 1062952877763674252) (lf 116559910174766) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100344827939109294114947140) (lf 1130537658029604902) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080994218402152652) (lf 8560172038198548529174) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1171595) (lf 1080953531236483100) (lf 1171595) (lf 1171595)) (node (lf 1098977826827436180) (lf 8855337969871575646252) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9003002017000365523092) (lf 129752774836304) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9224480056519836713138) (lf 1107975676206186532) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 963870385950048390) (lf 900827140743299136) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 499765) (lf 9371864829330008408128) (lf 499765) (lf 499765)) (node (lf 761941) (lf 1062924286098341896) (lf 761941) (lf 761941)) (node (lf 2105473) (lf 107758045659184) (lf 2105473) (lf 2105473))) (node (node (lf 1026919682631049378) (lf 7822320290746845429784) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8412670170696942895236) (lf 882790748511567884) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906709733) (lf 78071231610894) (lf 15906709733) (lf 15906709733)) (node (lf 3424567) (lf 8560181070686570725444) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13356032135) (lf 3482023) (lf 13356032135) (lf 13356032135)) (node (lf 131403384938639) (lf 112162400469046) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854107422429315212) (lf 130852286480432) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192090799) (lf 9076545771971115532324) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14161191059) (lf 13690830915) (lf 14161191059) (lf 14161191059)) (node (lf 855784546461073558) (lf 7822284274044454305838) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 999917328870719638) (lf 1130533264412213352) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 13798732086116386390102) (lf 1044926379994775590) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 48932092846101) (lf 954875276826345507) (lf 48932092846101) (lf 48932092846101)) (node (lf 8523341879) (lf 8265105225299742343240) (lf 8523341879) (lf 8523341879)) (node (lf 15101321431) (lf 74772696924168) (lf 15101321431) (lf 15101321431)) (node (lf 17248952545) (lf 140746078945328) (lf 17248952545) (lf 17248952545))) (node (node (lf 3825524773) (lf 112160655638556) (lf 3825524773) (lf 3825524773)) (node (lf 44535120453701) (lf 1062934733740933134) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986864231) (lf 8560027921910960783380) (lf 7986864231) (lf 7986864231)) (node (lf 3227973) (lf 9445795923012080205892) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138823) (lf 3244369) (lf 1071986461069115472) (lf 1138823)) (node (lf 3154485291) (lf 9371765730346996776988) (lf 3154485291) (lf 3154485291)) (node (lf 99135754527527676485861384) (lf 90170356006948) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789404873) (lf 1153002877057957908) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7453250302387237781643) (lf 3408255) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12282405043) (lf 117661435084876) (lf 12282405043) (lf 12282405043)) (node (lf 1513271053890756680) (lf 1130512371275055172) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 62129856913457) (lf 1098968476816965668) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117110136316053) (lf 918828892922937388) (lf 117110136316053) (lf 117110136316053)) (node (lf 516147) (lf 8855355988668131672116) (lf 516147) (lf 516147)) (node (lf 761931) (lf 738665111048454152) (lf 761931) (lf 761931)) (node (lf 17248985321) (lf 91265371340838) (lf 17248985321) (lf 17248985321))) (node (node (lf 121506572181645) (lf 95667712540696) (lf 121506572181645) (lf 121506572181645)) (node (lf 17181450428) (lf 747682759421771784) (lf 17181450428) (lf 17181450428)) (node (lf 843877) (lf 76971719917580) (lf 843877) (lf 843877)) (node (lf 3260687) (lf 1153029265336860728) (lf 3260687) (lf 3260687)))) (node (node (node (lf 9463472261) (lf 3391835) (lf 9463472261) (lf 9463472261)) (node (lf 90673421238059478307651596) (lf 109962706092076) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1925323) (lf 1130511269750145062) (lf 1925323) (lf 1925323)) (node (lf 7584194605) (lf 891795194289455126) (lf 7584194605) (lf 7584194605))) (node (node (lf 13758734477) (lf 900809545872900120) (lf 13758734477) (lf 13758734477)) (node (lf 64324987297813) (lf 7084360466799689891884) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400632900) (lf 108862053744710) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419347177) (lf 9076689887159191650340) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10256777044238889312262) (lf 963869282075697204) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 2056371) (lf 8265096208204882935862) (lf 2056371) (lf 2056371)) (node (lf 1728715) (lf 882780298319101960) (lf 1728715) (lf 1728715)) (node (lf 2089087) (lf 107756703383600) (lf 2089087) (lf 2089087))) (node (node (lf 1351843) (lf 7379508360984463310872) (lf 1351843) (lf 1351843)) (node (lf 97926681115943859833552900) (lf 1062934733338279944) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 7231862345302922264590) (lf 1925315) (lf 1925315)) (node (lf 3326245) (lf 134148203937848) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764852231) (lf 3178861) (lf 4764852231) (lf 4764852231)) (node (lf 26941189349415) (lf 139649654702126) (lf 26941189349415) (lf 26941189349415)) (node (lf 100344827939107644646129676) (lf 138001863180336) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1067481769849749676) (lf 82469278318614) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11745222795) (lf 11677491246) (lf 11745222795) (lf 11745222795)) (node (lf 65424767508531) (lf 8855355984270085161004) (lf 65424767508531) (lf 65424767508531)) (node (lf 65426915254343) (lf 138005219033168) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662549) (lf 9076843009546522525732) (lf 16443662549) (lf 16443662549))) (node (node (lf 48929945346069) (lf 963875879145463872) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953559221) (lf 9371900858127027437632) (lf 12953559221) (lf 12953559221)) (node (lf 761885) (lf 882780299124572168) (lf 761885) (lf 761885)) (node (lf 70927023743073) (lf 1153029265336860720) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 1368103) (lf 8265096191712208519192) (lf 1368103) (lf 1368103)) (node (lf 12027664485213765386246) (lf 85221547048972) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16443613413) (lf 891790797451083790) (lf 16443613413) (lf 16443613413)) (node (lf 3440955) (lf 1044942872669454404) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9740205143286557491204) (lf 3252619) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1071961176664260750) (lf 131953610063926) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16040845511) (lf 135250333057072) (lf 16040845511) (lf 16040845511)) (node (lf 17114734831) (lf 891802890870849572) (lf 17114734831) (lf 17114734831))) (node (node (lf 29139004497941) (lf 14362632278) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107989974220062870) (lf 8855355985369596788782) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076798001593970114710) (lf 1108015261108060268) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783987) (lf 1153012772662280230) (lf 17114783987) (lf 17114783987))) (node (node (lf 48932092846089) (lf 1080976073842098252) (lf 48932092846089) (lf 48932092846089)) (node (lf 17114341567) (lf 9372026963314640552008) (lf 17114341567) (lf 17114341567)) (node (lf 17114587351) (lf 1062924286098604040) (lf 17114587351) (lf 17114587351)) (node (lf 3187075) (lf 135247849783344) (lf 3187075) (lf 3187075))) (node (node (lf 3288653833) (lf 131951865233436) (lf 3288653833) (lf 3288653833)) (node (lf 48933703852103) (lf 85222083657748) (lf 48933703852103) (lf 48933703852103)) (node (lf 6912794663) (lf 7231871355800711905300) (lf 6912794663) (lf 6912794663)) (node (lf 3162439) (lf 1062958370958999622) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204363) (lf 3391829) (lf 1071984262045827160) (lf 1204363)) (node (lf 11745452171) (lf 8265006121918684200988) (lf 11745452171) (lf 11745452171)) (node (lf 128106595131529) (lf 1130531060825522212) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175145161) (lf 738672806019235862) (lf 16175145161) (lf 16175145161))) (node (node (lf 9887797112474035109892) (lf 3539327) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 16308953267) (lf 117661971955796) (lf 16308953267) (lf 16308953267)) (node (lf 16309199059) (lf 107758045659163) (lf 16309199059) (lf 16309199059)) (node (lf 62129722695729) (lf 882795692287361060) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 117110136283269) (lf 1008913530458210348) (lf 117110136283269) (lf 117110136283269)) (node (lf 11584834534455200006170) (lf 8265105214304626065460) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 778267) (lf 9002749773083725561864) (lf 778267) (lf 778267)) (node (lf 16510779624) (lf 1153012772662542374) (lf 16510779624) (lf 16510779624))) (node (node (lf 990895282651873420) (lf 109961363914776) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 680003) (lf 85221278416904) (lf 680003) (lf 680003)) (node (lf 942187) (lf 1152998479011184652) (lf 942187) (lf 942187)) (node (lf 3277079) (lf 1062958370958917688) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125901) (lf 123156845821996) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388921869) (lf 137999850078246) (lf 44535388921869) (lf 44535388921869)) (node (lf 110016382146554406048989228) (lf 1107967979624464406) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 112711552966797) (lf 1080953530968047640) (lf 112711552966797) (lf 112711552966797)) (node (lf 93091568025196665124454420) (lf 8264952087519248678956) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 102762974726248130400518164) (lf 1130534361642156102) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140753663541480) (lf 1071946878650286116) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 118207768879239) (lf 1080962874132160564) (lf 118207768879239) (lf 118207768879239)) (node (lf 9224227824150015983770) (lf 9371954895824997842998) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1663131) (lf 1044909887320358920) (lf 1663131) (lf 1663131)) (node (lf 14093889002893308837950) (lf 127550328602672) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1351717) (lf 7896026202248525037592) (lf 1351717) (lf 1351717)) (node (lf 125908377215173) (lf 1130481581190922252) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 8560027918612425900046) (lf 1876069) (lf 1876069)) (node (lf 3457325) (lf 1153049056546455608) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10134560903) (lf 3342701) (lf 10134560903) (lf 10134560903)) (node (lf 61026184060943) (lf 112162266251316) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306960629957) (lf 16844980272) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856897071) (lf 747687701855387684) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 9530605704) (lf 12214362166) (lf 9530605704) (lf 9530605704)) (node (lf 65424633258023) (lf 8855446056262632734764) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038939215151174) (lf 138004279394392) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443547829) (lf 9445795905419894161444) (lf 16443547829) (lf 16443547829))) (node (node (lf 31337759301641) (lf 1080969474624847936) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685058205) (lf 8855446067257749012544) (lf 12685058205) (lf 12685058205)) (node (lf 14832804045) (lf 9002893888271801679880) (lf 14832804045) (lf 14832804045)) (node (lf 8657969217) (lf 1062958370958917680) (lf 8657969217) (lf 8657969217))) (node (node (lf 127005875364007) (lf 8855446045267516456984) (lf 127005875364007) (lf 127005875364007)) (node (lf 14430052551) (lf 1130531059214909452) (lf 14430052551) (lf 14430052551)) (node (lf 16443547813) (lf 1071934784022446094) (lf 16443547813) (lf 16443547813)) (node (lf 3375425) (lf 1062957271447437380) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10268778629) (lf 3449251) (lf 10268778629) (lf 10268778629)) (node (lf 35737416622125) (lf 116561118134336) (lf 35737416622125) (lf 35737416622125)) (node (lf 122059348295822) (lf 138001863180344) (lf 122059348295822) (lf 122059348295822)) (node (lf 140203773485231) (lf 1062939679261065252) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 83418980840614172431630340) (lf 15033983072) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772813337) (lf 7822239241346715402292) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287348809) (lf 666607514862911496) (lf 53332287348809) (lf 53332287348809)) (node (lf 17114783959) (lf 1044926379994841126) (lf 17114783959) (lf 17114783959))) (node (node (lf 10268885140) (lf 1144030862041055299) (lf 10268885140) (lf 10268885140)) (node (lf 1144019871287656622) (lf 8855446073854818779212) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 6510338129) (lf 9003074032256896827400) (lf 6510338129) (lf 6510338129)) (node (lf 3449251) (lf 1108013059601662000) (lf 3449251) (lf 3449251))) (node (node (lf 7046750217) (lf 6715398554930970476572) (lf 7046750217) (lf 7046750217)) (node (lf 48933166964745) (lf 1130531059751780372) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257831) (lf 81369229557780) (lf 15638257831) (lf 15638257831)) (node (lf 3293511) (lf 1153030364848652358) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 90119) (lf 3391821) (lf 129749620555856) (lf 90119)) (node (lf 7046897701) (lf 8264925057125391384604) (lf 7046897701) (lf 7046897701)) (node (lf 57730333745221) (lf 90163174998043) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781927) (lf 1062930883168108564) (lf 16577781927) (lf 16577781927))) (node (node (lf 1138699) (lf 3416479) (lf 1138699) (lf 1138699)) (node (lf 4362477613) (lf 112163608428616) (lf 4362477613) (lf 4362477613)) (node (lf 53331750395977) (lf 138004279394360) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718383) (lf 882795691481956388) (lf 17114718383) (lf 17114718383))) (node (node (lf 117108525670547) (lf 17046986878) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737953542169) (lf 8265006135112823734324) (lf 35737953542169) (lf 35737953542169)) (node (lf 48933972287513) (lf 675614716265152520) (lf 48933972287513) (lf 48933972287513)) (node (lf 140204310421687) (lf 882796792335859750) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1286299) (lf 85772107743256) (lf 1286299) (lf 1286299)) (node (lf 8657575985) (lf 9372026969911710318676) (lf 8657575985) (lf 8657575985)) (node (lf 106390194929471084095537232) (lf 738667307924226060) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3211529) (lf 1153052355081388080) (lf 3211529) (lf 3211529)))) (node (node (node (lf 872488965) (lf 3178841) (lf 9076861061328427384936) (lf 872488965)) (node (lf 26941055082509) (lf 8265096193911231774748) (lf 26941055082509) (lf 26941055082509)) (node (lf 127556839325832) (lf 1153011674963247140) (lf 127556839325832) (lf 127556839325832)) (node (lf 15906726091) (lf 8560027923010472411158) (lf 15906726091) (lf 15906726091))) (node (node (lf 112710479093899) (lf 13087473688) (lf 112710479093899) (lf 112710479093899)) (node (lf 31339638579221) (lf 131955757547606) (lf 31339638579221) (lf 31339638579221)) (node (lf 8929188018558074372242) (lf 1062957274601717828) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 111225898279995991999184944) (lf 9076680879959936892964) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 7822230220957683957892) (lf 864786796906020910) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2056381) (lf 7896071254737473241142) (lf 2056381) (lf 2056381)) (node (lf 1810635) (lf 747672310303211528) (lf 1810635) (lf 1810635)) (node (lf 2056427) (lf 1153012772662607910) (lf 2056427) (lf 2056427))) (node (node (lf 6510092313) (lf 131951596797976) (lf 6510092313) (lf 6510092313)) (node (lf 1613893) (lf 85221278613512) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 1062926485121794060) (lf 1876163) (lf 1876163)) (node (lf 3473693) (lf 129749620490296) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221798021) (lf 3514795) (lf 13221798021) (lf 13221798021)) (node (lf 846771849111306380) (lf 105564793733166) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535388872717) (lf 1130533259983028262) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057823917) (lf 7305793441184017317910) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1215997189164187654) (lf 810737553593761820) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 846776247694688404) (lf 8265006130714777223212) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 990909030104334484) (lf 16845045840) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16443662515) (lf 1062939679261392932) (lf 16443662515) (lf 16443662515))) (node (node (lf 963853893275631750) (lf 1008906383028650038) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 532541) (lf 7822338327135587500096) (lf 532541) (lf 532541)) (node (lf 794717) (lf 74772159856648) (lf 794717) (lf 794717)) (node (lf 9445881521099733975230) (lf 140746078748720) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 99517413499013) (lf 7896071238244798824472) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670172896167502018) (lf 1130494775330652172) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693605) (lf 78070694674446) (lf 7315693605) (lf 7315693605)) (node (lf 3375413) (lf 1153055653616320568) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13355835527) (lf 3375473) (lf 13355835527) (lf 13355835527)) (node (lf 131403384971431) (lf 139650057355316) (lf 131403384971431) (lf 131403384971431)) (node (lf 990904631520952460) (lf 138004279394352) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13503584177088541540398) (lf 8560036937906308562980) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 1543675923) (lf 13423108168) (lf 1543675923) (lf 1543675923)) (node (lf 100617327796375) (lf 8855256906177794457646) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653068487) (lf 138005219033176) (lf 135804653068487) (lf 135804653068487)) (node (lf 69826975260759) (lf 891803990382477350) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 5972893717) (lf 963880284506996808) (lf 5972893717) (lf 5972893717)) (node (lf 4362592303) (lf 8855355999663247949896) (lf 4362592303) (lf 4362592303)) (node (lf 6510338135) (lf 8707754990291166740488) (lf 6510338135) (lf 6510338135)) (node (lf 17249067201) (lf 127550328799280) (lf 17249067201) (lf 17249067201))) (node (node (lf 1035927981061849222) (lf 100066027552796) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 127008023044231) (lf 1130494775464869902) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986815079) (lf 7305649324896429572116) (lf 7986815079) (lf 7986815079)) (node (lf 3547567) (lf 9076843027138708570180) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3539277) (lf 1062977062656868432) (lf 1204357)) (node (lf 7046832137) (lf 8264952078723155656732) (lf 7046832137) (lf 7046832137)) (node (lf 48933703852041) (lf 137999715598372) (lf 48933703852041) (lf 48933703852041)) (node (lf 7584161865) (lf 81369766690836) (lf 7584161865) (lf 7584161865))) (node (node (lf 11476770955) (lf 3539325) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 131954818023496) (lf 1466419) (lf 1466419)) (node (lf 1513262256791060552) (lf 140747891277880) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 62129856946257) (lf 1044925280483213348) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 117108525703317) (lf 819749701120606252) (lf 117108525703317) (lf 117108525703317)) (node (lf 499763) (lf 8855337974269622157364) (lf 499763) (lf 499763)) (node (lf 12691792317210438467608) (lf 6125057697579801018376) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17249001717) (lf 891803991053746214) (lf 17249001717) (lf 17249001717))) (node (node (lf 1946329101) (lf 8264843990133075312664) (lf 1946329101) (lf 1946329101)) (node (lf 140750441922748) (lf 698136016694919176) (lf 140750441922748) (lf 140750441922748)) (node (lf 140752589668572) (lf 76969572433932) (lf 140752589668572) (lf 140752589668572)) (node (lf 3244301) (lf 1044942872669356088) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483200005) (lf 3293529) (lf 2483200005) (lf 2483200005)) (node (lf 90671650296583557193433100) (lf 98967589650476) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1679563) (lf 91269867438118) (lf 1679563) (lf 1679563)) (node (lf 9224444023324234301610) (lf 747680006884605974) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13758472325) (lf 819744752580083736) (lf 13758472325) (lf 13758472325)) (node (lf 31339638464533) (lf 139654083887216) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972254741) (lf 108862053679174) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192107241) (lf 8560181053094384680996) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10256632912558071889926) (lf 900818892459933748) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 2056383) (lf 8855337975369133785142) (lf 2056383) (lf 2056383)) (node (lf 1827019) (lf 9002758780282980319240) (lf 1827019) (lf 1827019)) (node (lf 1711438234930348092) (lf 9076861025044543668262) (lf 1711438234930348092) (lf 1711438234930348092))) (node (node (lf 1335331) (lf 8855211858086892765208) (lf 1335331) (lf 1335331)) (node (lf 97926090784102505085681668) (lf 137997836812296) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892547) (lf 6125057700878335901710) (lf 1892547) (lf 1892547)) (node (lf 3211553) (lf 127550328864824) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4764803079) (lf 3309923) (lf 4764803079) (lf 4764803079)) (node (lf 8707709974640019669132) (lf 117659421818926) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344237589254090412032012) (lf 10402332720) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1080994218402152620) (lf 8707745990788493377558) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 11745222791) (lf 11544059948) (lf 11745222791) (lf 11745222791)) (node (lf 9002857884217955877012) (lf 7822338316140471222316) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653250196) (lf 138004547862608) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2007157) (lf 1153011673150980132) (lf 2007157) (lf 2007157))) (node (node (lf 1253401) (lf 918839888039215168) (lf 1253401) (lf 1253401)) (node (lf 4094009373) (lf 7896161332227578953792) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 1098953083654176776) (lf 6241820701) (lf 6241820701)) (node (lf 8658083953) (lf 1044942872669356080) (lf 8658083953) (lf 8658083953))) (node (node (lf 1026915284114751620) (lf 7896107267041817853976) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670172895966150788) (lf 1130511268005314572) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443580645) (lf 1152999578522812430) (lf 16443580645) (lf 16443580645)) (node (lf 3473719) (lf 8707755023276515573828) (lf 3473719) (lf 3473719)))) (node (node (node (lf 7305658333200028598407) (lf 3277173) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 855780147877691534) (lf 116560447045686) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1062970472097415308) (lf 138004682096688) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 140203907735783) (lf 9445480653445977653284) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14161207443) (lf 13691805772) (lf 14161207443) (lf 14161207443)) (node (lf 1107989974220161190) (lf 8265006131814288850990) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1108007568553951382) (lf 1071984265065775208) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13798732086116386258998) (lf 1062940778772693030) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 3825410057) (lf 1008918473160097859) (lf 3825410057) (lf 3825410057)) (node (lf 8523341871) (lf 8855401035659521736776) (lf 8523341871) (lf 8523341871)) (node (lf 1843423) (lf 1044909887320621064) (lf 1843423) (lf 1843423)) (node (lf 17248952513) (lf 127550328864816) (lf 17248952513) (lf 17248952513))) (node (node (lf 2617548809) (lf 116558702215196) (lf 2617548809) (lf 2617548809)) (node (lf 48933166964805) (lf 738675560972320788) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449927751) (lf 8707601874500905631764) (lf 7449927751) (lf 7449927751)) (node (lf 3260741) (lf 9445831951809099235396) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204359) (lf 3260753) (lf 1153051255569743952) (lf 1204359)) (node (lf 11745468587) (lf 7379562406379015110684) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147973) (lf 137999715860516) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257865) (lf 9003074038853966594068) (lf 15638257865) (lf 15638257865))) (node (node (lf 1155085) (lf 3441023) (lf 1155085) (lf 1155085)) (node (lf 12148170899) (lf 123158993305676) (lf 12148170899) (lf 12148170899)) (node (lf 12396716473473078755400) (lf 107757508788251) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 70926084202577) (lf 1107975676205924388) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 99516339626117) (lf 918841537910636588) (lf 99516339626117) (lf 99516339626117)) (node (lf 516139) (lf 8265096207105371308084) (lf 516139) (lf 516139)) (node (lf 761883) (lf 738665111585325064) (lf 761883) (lf 761883)) (node (lf 140753999134952) (lf 1044926379995037734) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 846763051944411276) (lf 98966247473176) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 565315) (lf 1130494775062216712) (lf 565315) (lf 565315)) (node (lf 942181) (lf 882782497342423052) (lf 942181) (lf 942181)) (node (lf 3195157) (lf 108857020432440) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10000343173) (lf 3440987) (lf 10000343173) (lf 10000343173)) (node (lf 90673421238057828838834188) (lf 112161729380396) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1663115) (lf 1130512369261789222) (lf 1663115) (lf 1663115)) (node (lf 62129722466349) (lf 82469278056470) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 95118293049477) (lf 918817891968114712) (lf 95118293049477) (lf 95118293049477)) (node (lf 93089501971846011145191444) (lf 7379508371979579588652) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762089264516544363790356) (lf 138001997561926) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1153054011731837160) (lf 9445624768634053771300) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 100615582834835) (lf 1008905283517022260) (lf 100615582834835) (lf 100615582834835)) (node (lf 1400987) (lf 8855392018564662329398) (lf 1400987) (lf 1400987)) (node (lf 2056403) (lf 891787497708060680) (lf 2056403) (lf 2056403)) (node (lf 70927023792239) (lf 108856349229104) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 1368227) (lf 7822230218754297856024) (lf 1368227) (lf 1368227)) (node (lf 117111747322053) (lf 1130533257969762312) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925283) (lf 7305649321597894688782) (lf 1925283) (lf 1925283)) (node (lf 3162407) (lf 140746079010872) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764917767) (lf 3195245) (lf 4764917767) (lf 4764917767)) (node (lf 61026184060971) (lf 100067638165556) (lf 61026184060971) (lf 61026184060971)) (node (lf 100344827939109294114897932) (lf 138001997414448) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1080994217999302828) (lf 1062931982679998486) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 9597722761) (lf 12080930868) (lf 9597722761) (lf 9597722761)) (node (lf 31339772698647) (lf 8265096202707324796972) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106488855) (lf 140747891277904) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443662517) (lf 9445777891021384646692) (lf 16443662517) (lf 16443662517))) (node (node (lf 1677910025) (lf 963877535526600768) (lf 1677910025) (lf 1677910025)) (node (lf 12953559213) (lf 8265105220901695832128) (lf 12953559213) (lf 12953559213)) (node (lf 15101305045) (lf 882780299661443080) (lf 15101305045) (lf 15101305045)) (node (lf 70927023743041) (lf 108857020432432) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 3691372583) (lf 8855392002071987912728) (lf 3691372583) (lf 3691372583)) (node (lf 12027736542807803314182) (lf 85221547114508) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906676933) (lf 78071231807502) (lf 15906676933) (lf 15906676933)) (node (lf 3473723) (lf 1062957271447371844) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10268778631) (lf 3277175) (lf 10268778631) (lf 10268778631)) (node (lf 1071961176664227982) (lf 139650191573046) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14966907023) (lf 140747891277872) (lf 14966907023) (lf 14966907023)) (node (lf 140203907735727) (lf 90165322580004) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 46731190542357) (lf 14362001475) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653868811560468630) (lf 8265096203806836424750) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348821) (lf 1130538762238869612) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577880279) (lf 882796790993584166) (lf 16577880279) (lf 16577880279))) (node (node (lf 84122774184073) (lf 963886881576763476) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819292335) (lf 8265096220299510841420) (lf 12819292335) (lf 12819292335)) (node (lf 2089183) (lf 1098953083654438920) (lf 2089183) (lf 2089183)) (node (lf 3285391) (lf 140746079010864) (lf 3285391) (lf 3285391))) (node (node (lf 7046832167) (lf 139648446742556) (lf 7046832167) (lf 7046832167)) (node (lf 57729796874311) (lf 137998641856532) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040927463) (lf 747678907372978196) (lf 16040927463) (lf 16040927463)) (node (lf 3211591) (lf 1153030364848586822) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335435) (lf 3424597) (lf 1071986461069115480) (lf 1335435)) (node (lf 15772016811) (lf 8265042150715703230492) (lf 15772016811) (lf 15772016811)) (node (lf 127556839325892) (lf 1062939682415673380) (lf 127556839325892) (lf 127556839325892)) (node (lf 1080992019110461640) (lf 7231862349700968775702) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10537246859) (lf 94568939282476) (lf 10537246859) (lf 10537246859)) (node (lf 16308920467) (lf 123159530176596) (lf 16308920467) (lf 16308920467)) (node (lf 14295916691) (lf 107762542116932) (lf 14295916691) (lf 14295916691)) (node (lf 70926084186161) (lf 882795692824231972) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 6641530511650192507012) (lf 1080958479508570156) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564861) (lf 8855401024664405458996) (lf 1564861) (lf 1564861)) (node (lf 680011) (lf 9445471630853560107016) (lf 680011) (lf 680011)) (node (lf 17181884648) (lf 1044926379995103270) (lf 17181884648) (lf 17181884648))) (node (node (lf 8117414155484147122316) (lf 112160387203096) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1614019) (lf 137997836550152) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 882782498684698636) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326231) (lf 1098987168514752568) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11074117765) (lf 3375457) (lf 11074117765) (lf 11074117765)) (node (lf 103915460010125) (lf 131952938975276) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551710789) (lf 1044926383417786406) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057873101) (lf 82468741251094) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7527046286980775231620) (lf 10940022812) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93091568025198314593222676) (lf 8855247897879028072492) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 117112149942421) (lf 1130538759688732742) (lf 117112149942421) (lf 117112149942421)) (node (lf 140753663525096) (lf 1098968476817162276) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 118209782161559) (lf 1144013269854871604) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548349) (lf 9372026953419035902006) (lf 1548349) (lf 1548349)) (node (lf 9224371956932425629850) (lf 1062924286098276360) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14093889002892771967038) (lf 129749620293680) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 3557138469) (lf 8264961083723387158552) (lf 3557138469) (lf 3557138469)) (node (lf 117111478853765) (lf 698139315498287116) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315726437) (lf 9076536752677232869390) (lf 7315726437) (lf 7315726437)) (node (lf 3506477) (lf 1099008059235991608) (lf 3506477) (lf 3506477)))) (node (node (node (lf 11208302727) (lf 3260783) (lf 11208302727) (lf 11208302727)) (node (lf 61026049777679) (lf 116560312827956) (lf 61026049777679) (lf 61026049777679)) (node (lf 121509793800333) (lf 5905973275) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826572574767) (lf 7231871364596804927524) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1163404) (lf 12885426211) (lf 1163404) (lf 1163404)) (node (lf 65424633159703) (lf 9371954890327439704108) (lf 65424633159703) (lf 65424633159703)) (node (lf 103366625961301253300994070) (lf 129749620555803) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443416757) (lf 9076870031144286797860) (lf 16443416757) (lf 16443416757))) (node (node (lf 48929945346057) (lf 1144019869408149568) (lf 48929945346057) (lf 48929945346057)) (node (lf 12684992669) (lf 9371954901322555981888) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 9445615746041636225032) (lf 14832803997) (lf 14832803997)) (node (lf 8657838145) (lf 1098987168514752560) (lf 8657838145) (lf 8657838145))) (node (node (lf 127005875298439) (lf 9372026936926361485336) (lf 127005875298439) (lf 127005875298439)) (node (lf 15503794375) (lf 1062934733606715404) (lf 15503794375) (lf 15503794375)) (node (lf 15369543845) (lf 675621311724306452) (lf 15369543845) (lf 15369543845)) (node (lf 3408193) (lf 1098986069003272260) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13490004101) (lf 3187075) (lf 13490004101) (lf 13490004101)) (node (lf 62125695688749) (lf 117660629778496) (lf 62125695688749) (lf 62125695688749)) (node (lf 130855441318030) (lf 138001997414456) (lf 130855441318030) (lf 130855441318030)) (node (lf 16040943791) (lf 1071946878650023972) (lf 16040943791) (lf 16040943791))) (node (node (lf 86321931657363) (lf 16107044899) (lf 86321931657363) (lf 86321931657363)) (node (lf 4362543159) (lf 8264961099116549947444) (lf 4362543159) (lf 4362543159)) (node (lf 53332287348761) (lf 666607515399782408) (lf 53332287348761) (lf 53332287348761)) (node (lf 17114783927) (lf 1062940778772758566) (lf 17114783927) (lf 17114783927))) (node (node (lf 84122707067016) (lf 1080987066810892384) (lf 84122707067016) (lf 84122707067016)) (node (lf 1581121) (lf 9372026965513663807564) (lf 1581121) (lf 1581121)) (node (lf 70925010280529) (lf 9076861008551869251592) (lf 70925010280529) (lf 70925010280529)) (node (lf 3482023) (lf 1153049056546455600) (lf 3482023) (lf 3482023))) (node (node (lf 3825606693) (lf 7379481341585722294300) (lf 3825606693) (lf 3825606693)) (node (lf 57729259986953) (lf 1062934734143586324) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577847527) (lf 81369766428692) (lf 16577847527) (lf 16577847527)) (node (lf 3342663) (lf 9003074066341757288518) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p32706 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb5c2fa805707323ae48c0c4d7026b0f643fd88610f3a04d28bfcde91d163afc16682b3136945f62fe81b703ce3aac8428e231d7245ee26b8a8aa27f1c4c1c950858e0a13c23c9c39f0ba20f2c1e681030046087405180cb2109030e02a839909ae0f6489f87f9001221d43c980c2a2f30e7c1e651778abe06628bac5350a5e13aa8b9c32304dd1e6e43f879aa2e314d42755165873e01048b2516f96521d7459d516d885e12028a8c2d905ae4544760516b8fd612bc44088290a2145a6311863ca2cf16bc2d88022a2cb11841e551638b06143a8b0c6f50b75457e2bb874aa2bb105c30f515382be17cc8a9484d910221342cf515b836e079a8acc1f91d15455e7459155841639da8a9c04f0732135c1ec87f50ff621fc43087850f3a01d40028132a2a313a4711514f81a60382379c47901c11bbe0c981268b371bcc2cd86eea29b00ac86b514b873217cc26a83d8a29341d43fb51478a5e119286bc3970b9212b41d944f38742106486b44f189e214b4279487b80da18241d0841900760fa42b9887b02ee13bc24d83cd0ba21c7243dc06d0c1210641d083e91d7e06dc6f4887b027e41ca43dc57309a200ec0a78ec11c463a2c43d8ebb0ba20f348a2c49b09dd21ee2f380e70d820b6c378887b0fb61e7c099805101a636e28a1c0090189450625783b290970e7c425513f87320f6409882d10ff544f602e808485eb181403083e885e70bcc19482f4a2770144098513990ea1e4a89bc00f0016051289ac00b028d0b46430879c859b0b4419082cca26715cc1ee84eaa263155c897c56d0b1541ce0369072a25b043c2af84c890e715bc2c746ed8b3e1bb4426888110e541f62bb86750e852ad61bd907c82970d1c1a88ab48293052c00b8148a1531bfc854512b836a00fc0e55129885e11f2893c0e9023d44963b68590a08b155c2c54657803a029c82246538cae168c329512391161ef643687bc8f831f9c3e05121842a099288fc5df03a5447625f853ea2371894344511986ee0bb288bc0e9028d44562d085a30d11444e3b88590a223175c2308656a21f4174011510d8a6211f281fd03f04c9442e2eb9066a21303a409251078ae614fa882cf691ed61a347b350d3863a434c44150fb820e43ea0f4c60703d1440e2ac90ba8b27148c2c951018ade162c2c9c52708f516462c985230b2143fe17290fd912e1f3643e87cca1f7157c81550f9830e06723a0c74121ef0dcc34450f5893a1b32879c1b90432008a878c373071543be06880e0a1db17d41ebc39907ad43ae1cc805907b121be430886ea1d30a5419e50e7836e180c2dd50e58ade11f2871c60300be079240cc83d103143868648810a1bf10441fb8ba4980732341578c02a1bb016c23e50db896a4366444881f90fa207a86bc03b07991b262dd87250d9214fa86ac0d10045434e44987d0a1a306c43d981c4a19f0d9c1c450cd868e1cb21d8c3970761432e1cc83d2a19321fc3fa50c78a5614f42334ddf82c6055c0b78ddea18b016c030847ca1870194860c06d08f942fe1cb85c108060ec285ec167095e275285dc56f0b1542e60748120a16f15741db84668a2b0dd439186f50ece1d1a22bc3510c761cc2228c4510a2a115a81bc5430a06161a5c5c5510c6640da1cac3750e9104a60948b5f0e9e2d72094c75d0ea62e2a091c123001e04a21c9c395063e0e4a85ac045079142ce819883ea1630dec3a550af8ba6187a856c1b703c942ae0db860903c942a61bc8744a14f0bc427782950936049a852c1b70bfa0792851c29d067942862ae846aa13f1b7c38e509d852a0bba416c04502491dde3bb882d0a191d2e391874a83c306dc0f0509b873e06d40238022a133126c29f50978bae11741e750958aba14fa3cbc8810f2d424e2ef804707951fc641e87f08f6b03ac19e47798ef21ed204ac18b01294246430882ca11f1564363c42f08cd0b0e16185dd0d8e1b8a846c60703cd422e0db81e8a11303a40a2508786be066a842c4330129420e08c81070045420608181130045066e2af819aa0ff15742635071830e41c283ec7230aee1a1c3a4507b836e18240f4507986b20e423c7c8750f1d41de2af810f099d41be0c3906e90b321d442c507591021faa839c60903cd208644988208f77221c3dd4825a06a21023bec77d104941c62b0906f86b206723d9c7f1107a1eca836c7eb110220a2816c56120591d163918744a0d71fac4408850a0d306fc73d50678c4a193a433c8670d5122463e4887d1111221610b827090d31e04446477b910a18d43bd88690d59219e448889310cd419608e83c3099d21ae829863511161aa43bfc77f10d5414e1a79052a0c740cc441506186ae0e2a82fc30f05c941760dc81bb0679416e10b824ca0870d9482147a3910e1e8a82cd04b0711415e24c84e0a0ab18d411a50538aaa414631a8730a09f0a54826c21706b60cf2825d0350fbd41264f5899d14b6411e1ae810d205541160ce819906ba0492821c29105c941062aa872e913b04540c1484b8bb60f323dbc87f0f6d1f9644e83890f071e0c3f247758eea212c2cf503f8e7e40f644c87c590da1f123e1c8930f8540ee0748022a073126c26450378d521cc44349035910e2212819c893112140c619082eea05f0d541c5502d830e02f41af819c8f031e043d4419b830e043c0cd502b830e066a814c43508f5) (ReplayFast.packedGroup 6 0xd4482a47eb8d2221e20e2c55d20c906c60d881c4832306140c843ad872e0eb21d7c397075d0ed61cb83b483b30be482141b3836607621ecc39907b10f6e1cc83da8fcf101c3f547ab8fce1eaa401c8471005203642388448fb7211c406478b8fb61e2a216c83d0859202e436880a900321b440047c990fa1f223eac8870fa91f4e44387d2900f221c4034833912620ca3e5c8930f951ec643087b0902b21d440a478d91021e322cfc84f0b3d148641b8520906b20e4290483390661482401c83b0a411f5641a8520885b200c216431d8faa0c723ebc7d706391f4e3e9831ca1db16cc32750e3830e45da17ac3a105e942d60da911ea16306dc87150978e4a43d283ec72320f9424e02c90eca11b0e7c85a507b86e641821cac723072941ce1cf90968e9317f485740f1831203c2366c7250d9908860dc82208e871c8c3a147478e461d1a317c7230e91078e0db81e2832f061c0cb4199830e06620cfc187033d074e0da81d283a306d40e841cd836a07320e7c1b5039d0f261cf83c8879f0e7c1e744a78e4e18ba1f4c3a107d10a860dd82a0874b0e9425341cb836a072a820c35320810f2e1cf83ca878f0e7c1e3487780d221da2cdc5770b35079e30281e6a09f01b483d4ec3873e424a760c33106560bba0f2c0230b5e079275fc7910fd1094606680228497092c19182509d7b149c2404ebb836e079412980c88fa306dc3e84eb98cf21ae23cec79d10c21e52755d0d720da144274ec68d0c213a2e38284ee9cef19e435e47eb80621faa731c0d301bd388e2918de98a4e11f26dcc5d722c91f661bb904e8f531ea418e88470fb134560c7809c982b10bc2354b0d8c4a40a24e6c7f9227203224dbc575216121ee02f808490ef06dc175908c80933a2c024820d1ced21c6217847a8caf158432b485f90822076443881c8fd70e5c2e091408f330e643cc44c1898244721d9c397076507a603481b705d607a23ccc4d707b11e4e313853e8ccf1894326459b8d0e42c2272c4770a7d079e1d0806b09d20fa2024ce8b00921faa0cec55d099101267458ebb0f2617ec1d0804907d630540db806d07d2134475c8b0d03ca079c16987051d82166c75f86c1033a37a4166816d0566139401d887b010913966f48ebf1d723a7425684cb139a26dc438813f0fb6388c3cc84e4833b0e8403683e90ae600dc04281770339166e1298ebb0f2617ec02483eb0e2a173c761861f0d1619e475e85ed0e6e166c333887710c2217a586ce8b22aa34524e8c7050de11e4e74589d11a2a1e4c73b49d19d5601241fe8eb88f27274402f879290af220442b49d19d563aec7458e7713a217f43c949d19cee012475c83ef1d3a3aec1f583fd1a2a3a2c60a83cd0f2707cc7314483885e14fa1e6c39f0ba200ec1e683cb0aba06dc0f281e7010a187c3c9848313a21c6c26486b50a6a127c23580a30045274638a86d50b7619b431f86ba89070bac0be447f88fe14bc24149cd8b9212cc369487f810a003c0a3479190fe1e4243cc22b0b8a112c8b447d181a6079209ac8930fa20c72024c135009201b4731806122b23452024c13500923aea061c15b018520be1ba876b072113960738155095e00c407e40499d560e640248e8b09ca017402f8e231cc60b5c2fa8eb902c24602272ce8b1a2a20bc745804900d2019471184e51b711e7e3ed879e89cb3aac75c84d71a2a05d42728ec10e263b0c43c80052276160c3cf91830a1d21e626b817500ea1e2c3ed883122c520be0fc8e628ca3173431286af0ca11ff62ca83d687ab0e641ea47f5a28604ba2cbc10d017d139616d915282a70e5c2cb4135a2ae345475d81350bf60e8420d83e909a23a2c0a984e909ca3ae476087f5010a00ec01b8e9d1bd212bc0b689cd0a1a45fc26386df105e1c542ab89b5107a3b0c4e882fb10f21d442cd47f58bf60e8420d83e902a63a2c09f86f10fd7398c0f98e768de306dc83941539d1617ec1d0841b07d215cc71186f1010a00ec01b8e9d1bd2054c8bf87111d7213bc257849b13991bc674583a107d215cc60a817d006e067473184cf22a229aa0cec3a1036e079483983770e0a0bc42778321052a0a6c292849b024e008c04f819c899f1c1417943d382ee021209ad1571a2a3aec7558e8b026a2c3430b8eb907a6398c0b98eb90ffa3a2c3fa8eb91d161c4c7618591070a160c1c989c88997132c29284ce87a73a2c0b981b703ce0bac76084d50be60b4c1cc83d28b2f12bc018850d105220bc440883d0fd621e41d985970de12c3675581350ffa3a2c75c8b0d1cc6021401b8de902da45fc38887f58fea3b028bec6f90b752c3675c8eab036e17f40f3808505d600ec01b8ec11d3a37a426a84af02da27344e7849b098e148c27547fd9d16053c0bb8eb90ffa398c3fa8ec101062c323fac5f500b2135416c87f522952c366f48eb91d161c4c3888ec30b223afc166858305662c323feceb9029e0e640db85fd03ce0b4c1758ec10be613541e9c3d30feb1ff43fa883d10fe21e441386f122c61b048c341359d163aac1cc8e2300ae3ae40b084d722fa398c2fa82d7026945f68c28eab1c4645f475c84d71d16058430b81b703ce42144d149ad87020a244e39061135946261ab8246a30f3afc38a8ec2a30b020c8be51838fb620c28bece231d1645f40a781531bd200dc042517d9c463aac8be8e631d16)) (q (ReplayFast.packedGroup 6 0x1604603919b22d605dc70d805111021e6a0d9c87d088e463a0d5d06b0c2100260048daf1b6207cc6d9405390a620540d6400980120154024917f079a0fac0298e5b0356399c20e8e651cbe16040d98495102243241ea84d71c32017402a8e65222e37842f187fc83670124732858107a21a9473787131cba39b40b984d5107227620d5c05507d617a435183d70ff2205424a85811cc9014e024800922fe0f341f58053083a06ac02a9158835b160424a41ab9cf239cc2c081ab1c36135c0ad89a28357015402e91171bc6059c3fe4053879a0fac00490930ff244e402a805304b20322029ce7b03f639c2004d17f079a0fac02480091cb6398473285810836018420c8e671cbe1a8c24a88131022205c83a87910f621f9c6f091171c3201440ad80c9050206b2018d1171d363ab402491871bce20e48cb90bc80130f34004841b22a5002642283cd07d6454420c803100a601240d980f301be025c004825903ee30647138ea10b2a06aa004c053180e386c0048e728b2b1e4406441b38b02014c8cd825903ee389c7508ded02b603242578dea806301241e683eb22fe017420c91170b02014c8cd825903ee3a846f68167095e00c42888829104e41d43db83b30b2a211c0d9519ba33639ca8cec5572175466e73d918d1bc546660fb8ec4a32f388c83284c6a31f463c2484daba22e36aa8cad09321c2123a3fec031095e1444414882720ea43243fe83b2a30316040ad850e8feb15642c4479b83561e443cd87f49d7f0de419e488181123afc43e47ada1221fea255d14b09aa2202097c581009103162df869b0c2100260ad81ab0f221e6c06280c90012075c09741ab8b02056c3d68811104e06b40d5848f0a22143c1a28553032210ec25584d3230146362c0816722d5460641987a0a2d745ac3f3517f81060f328a0d0c9212537ae3ca90910a21178e2f18deb02e637922f1c16502ce3a321e6c5e300be0f3485fc085139f00d406f487d805a42fa2f1c87d228221948c285e3079a36dc6d68db302b2273c26b8dbaa283178c1e6887d22fe46041e6887d0bc6450484987f9227201544ce80c904b20564738518190ca46148a9517f9c3226740ac8e5ca2f739e426c8e82a2c7069c546513b863e0bda430c03b0ba20f2a2f1c3cd0092178c430803b10f53b2603080848bc7012443e83cd2302018417a883b05e6458c89d85e305ae05644cc4de99b6608346d84b6d8cf242b243ac35920550f366f48875079a21f47648b6d22f63a3473c8381151629e426d8393223f1c4c7664b6d9c3a386c1c080491c4a160441c8b6d168644fc88f4ec980923a2473a8ec9070245de2c8877114f1456684982591399450670e8e1903e6386a88fce2509aa38a26f4c87d079a21d46f44ec9a2823ab26f4c049107246348a08de891031fec848850e908b21147624875879a21f403082f5107620f41798a6b10ea387474b82df1cb921160fb8e78879b01244308049079a21146db83f51b752116030883b107a45da2f1ce8f081a3a321e6c5e301be00d402488450ba20f2c8bf847f225217dc29983cd11011e7e0db860322b6008c14d80f08bc7037c6dc803510fa012403082f5107620f48a183e90bc616841e5845b090215bc3cf884b0e391e7e0a7879e90cb21d488f479fa2b2458c89d80e70f3e3b1476a858109b22a923cfc051081a3b1c7668ec90d36188c16f825f0cca04bc3cf8864a2ef36cc8bb8dbca3271574263853508cd3ad626b84d91d694646247918f902a1fb28a0c5811519218643080611076450474f84031d890f3602f83cca31b38747448e8d0b02135c5b6518b8bae30528c3c5811d59212e261884aa30b018441d51838bee11fa8c0c88122ff3a241fa8e8ca2ef07ec6d75165886602528b1ce25081a389a8accded081a37aa8abc7fd07614556357861ea2a7398474481f31ce9410e8218e889d7f3afc06251519d5e39840fb8e7490fb21f4007805d028e01f443e5141881a1004750487d90fa01740249141107602140a7817710723a347448de50b020fd45b684d51d2e21dc72e90930ff64244388851109623a528a1c60107d1450643e8049228221146d98e8d1d1e3a2473880550b0217a435183d721c212528a0c87d00ba20f488f513b9cca10347334ed38d461a64769511f9d1e39740fb8e70a17f111c85f511d8e421b1438f50f58bae0f2a832c52d0a6a11f282ac37705dd410e73a820d1d5d37a67628acb841a39e24b4c09f0045224e2ad835d21f1221e3b28590908b211475683f71d8921f602e8049010a053c0bb80df10fa06dc43b883d08fe20e430190ad22b6094c33c8137110e21844498dbb1d5a39e476680550be60f5c3fc9139018e021c01185a70c3e083476248938b022db44b48b710046028456582891cea135474148879c460e7c01180a3086e0f2c1e4847d0bb614b4264487d809221f423f88391102221c2c08b6d10ea17dc4498e5b1cc20e0426a8b43227e39b2449c1f31bc639d484987f90ff6205484884950d16187c2e88e73095e1442440c881110f39940f98e7891030fd473a81f31cc121f641d887590ea07ec1068e5a90f342ec2b78ebc90eb39ec0f98e6690db180c856486190c23ab41f68e9e90c310041fa8e9a909f1dbc1c9484785a60522422c40d07ea3aba41ec60907d120ee2fd83e8907342ec2b78de8906f) (ReplayFast.packedGroup 6 0x29e48d5c37506ae46aa15eca7906ae0af4058819701c6037c01b805b010947361a686d10e5d46ee32f8b8a857b0d5c8dd8a5b205a2a1c8438a890a960d5c058819701e6042c1a686d1239a0e2c3a6832b06e21cbc1238a6b111206f414882bca4070d7c058819701fe042c03b90f32391480633a86baa3ff19d431751fd8ab2162a8f9c0ad23e547ee10b80d30d0e0dec13a51f9860a0a341c451f781a621e28fac65f0e7d47ce0508022a3e3033404a51ef8a5e11aa21dc43b096947b6235846723d7175c8bc51e9900622328f3d0590e5d479631991e38712412c39851e1a17a113287ec2e521fa1cf28efc74d0b21477608a84c8a37704348dd47698ed216428cfc34d233e1cba8edc5db0795476630181e2a3af19dc1bd827100ca09d28e7c35f239d47562b8858aa3a7127c07851d183b6033c13751cf8ab6410a8e4c0b1032e472412651cd86ae0e44195824d2397471c12351c9848e042c8e3c5d903a147163188730a3870d5c8c051c1893613b28dfc3e30b750af63e482bca37b075c17151bb8162065a8dcc525217546de08a82caa36b197c43351b387ca04f42784fc18b4a3f023e7c7c50f9d46c6446880d0b0d46be32480b5049946b61ba91ab8ece0e428d4c06b2111219e433873ea34f27ac53c81a1133946965478633150d468e3a7863520a6468689182308faf0a440eb87d70f8a098a8cfc8910575466e1988248a32f0cac124518f812e06428c6d0632081461e08d902aa30b207c25a518186e60e428bfc37304e945f6375873ca2bb14b426251598ada16328abc3490a96026c8a9c0fb03214546831873ca23f17f40f151078072021285ec7db1119410e05890f8a077091c813c21b0c993f062d9864c9f07010c0e54f2f8ba6073276fc1cd0396168400590ac9db7174c76ac039039d3b3620d91848543018c81d40eb81d60a821e6c0650799054e03281528ddf00f4377812720ba25a275dc1350f7208d275ac03f039d3abe09a88830e593a9e2ee81cc9d3717448ae4e298bbe38a2377c03d0ddd3a5e2ef80471b693a4e85687d922b53a1e02185dd058a0742736c041079139862ef8047079d397e1b8902e8c5b18b41104e29808e45e2425c0451095389e229880b106913962e88d7e88e711cc2724e218b960ec270fc431094d387614a82f08113022412f80c69aff105c1e54cf59f8233d46bf820b1f05386640f85209be317740e84ded852a0ddc1784dbd8a4613ba67acf8319ea36f48134de986b6416a6f0c0b508d133de09c80f099eb33d467b8de11db636dc7978de91f0536de01c805f1b6d37ae2e981ce9bd307cc7e04de78936441a6f0cde11f05379636f84ca9bc307fc7e04dbf89ae0fd41ec4dbd841a3f026dbc5fd0ba636d68ad90ad03a21f640e74db38bbe07426d7c357071636b6195824c8eef177c0e740318062135c3bb87fa9b5700e40e54c198ae645b2565c10d139b0d74237c561205511a6234852708dd1f4630487d0935b192435c48bb8d8e10bc3ccc52308f50f3613686032115054e136886c8063015c3cc4009806222ec6db81531b5a36ec26b83cd001245fc6d9816108fe36cc02f8603215a36c4135820d1b7a18744d689da82a745fc01888bb1b6e00241e68dbb10ee36fc2f9805f07d613546f48dbd0bfa10748ad8db51b660b4c0b981531b5522ee01883cd083637a46de488189ae3872423c3710719211601684470fcd1ff63de87d68fcf1244409881120ea43248ab47b18d461a4c73f46a5852a0b1a261c6072159125610f85ba835b14b429a8480818714cc29e847c8063030c018804907a2002402f83cd07d606b42fe8e8d215a130c73c838108fe1254767859107261a9433c8b5c892b015435987131d9a17cc1eb87f9102a125424786a108723b1c3cac5cd0ccd130e004805f035a17f4856825301860f34018805500920fac4e685851d9e01541eb85f3223d06b60d680c31d8906b60618acb1d19032626183ce8187002402f83cd00620f4402480c9074e107c2fe90ad04a6456c0db83eb0b021e5406188771c3a05cc041847f107219fc45d861b22f9030e0d680c31c511e5626b87950f35030e02a85f30956030c0b98e1c835b01540d68e9702e61ff46f8859582ee445a0d6c055229612ac3fc814f02e6059c89c87b081930f340048031009206b402a805f07d616042ca85fd083a42b4743825302e612ac75388771c3e032426b87958f2a42448c045958092160402a83d11d1e05cc2558ed510ee389c26b8839154906b6018804900120f341f585e900aa0f5c3fc88150b2a1a4c0d645e38b5619322cac05507ae1fec84887f92272017c75d86030c0e3a4c76f81730b0213542874031879a00c42f187e70b29023e316808f04411f9e1068e8c8f6f1ac432940318b2a01243db85810fce3a248bf87b70b2a01242c087e71d5e05cc0188e211346269475a87130b2100c62ca87b700920f342c087e722fe0024757805f083a00c23f3c3cd083645fc747817307022694889899a8f6f183482180490b2a1a8c004805f079a0fac20c860922fe42b41298581092a204c40890750f22083474387e70f6337943cd91171c391e6e02880c88bc73ab420d8ec48b2b39e402483cd0012017c1f58c071cea106c20c86f11cf639cc169919b231a165488b8e1b01be01440ad80970f3516560a78e731cf6))) (q (q (ReplayFast.packedGroup 6 0x1fc41d89291172a101461c5291a15a17f435c528d974207d461990ad0bfa083c651528984022ed20f2c1b703c94a0e944928317bd4a26113822b183d4a061928337049a14f4295928118d22f24946846b181208b4944844918b54a3e0f78b98a51b0c9419b824d25094a2e29983a108f94a160c4818b25154a069408325066e0934942853d0a5611ac9468bc503d607dc5e08deb17b54a360c4818b04564a245ea8449213630e40f58048a517073c0da85a700454a260c4818b122a245c0114bd597aa11242228bcc97ab2f542258c98a50f4a1c0f5820117294a1e60281f5172130fe61f820303ee301261fcc1b03d630fa940c325066e09349428189031631149408023036a4a1a940c325066e09349428c4525024a1e0f58c1ea50b14f40c4852b031606dc011839f0b4e11b49428bdf250e073c60f5287873e329c1138917088e3332942c52b0a7a0e7c23692850a5614f41cf846d0452245c9438bcd088a2f52943c39f0896112464c52858b4e0e7c942822b122e112c0e78c10a50b073c5e0528384522f02940c5a7039d18fe31f86450b7549fe2eb85d509893796393862b0a7d047608e8de4a4c715a40c285490fa90b161629262a4fb087413a527b8ace15a45ad52798172067a11cc5350a5e13ba119c239062208ca93bc569150949d620284031af53fa67ec8d5f08223fa2939c0d107ca11fa938c6550d71493e3ae924ea4df126427d84b8a4db033c070526b8dfe0de4934c5770e8d499e08682cca4a30d0c13e92509123224415f5265a3d61b1a931c5dd03a549862b983e50909497e1bd82778dfa15d43a3427384ee0cac139525d8ae604e4277525b821e438a916c35d24594966069867904e9495e3b186fd20f9495637e859a88af15148d88456a4a709ec928c2150469492633b9248a49f47a439852318e1648c2926c10f098d492e09e8180a4930dec31752478ab6411a922c0b30331490e3e587c6a4830dcc138523f8c0e078a91ec4a301e148ee1f29128a47301940f0523784fe085431b809b046948d60eb8262a4671bc423f5205a40a2222918c13f05e141a61449068a45f10dc04a522b8c6e48aa916c10d032d48ae2459016a453122c43346a78aaa18d43a786a6a2af0dcc8175049869e455c36887ab111e4122913c5510e613aee10a8eba8d9709fc8da40eb8d9603aa912c355071d488e1ac90f08f7304d43dc8230872b15dc1ca522180d2078290fc5d9039909860eb8260a43b1dbc42342ab855606423b4c891057109461288a8f0ed2213c53c52198aae21ca434d04910d206428acc55722b148563b38ab4a427114c28d8586a34703cc0cb46a78d4e1cc2128c251146a18d41a8876914f20e4c3a691a307160d8c1b983751522484c44a90350e62414c90a89eaa427292432f874d0e7e15a490951a38ed229e41c9874d04a228d431a835106b20d544f58a5b20a6222c3de921915220a240df91a30472085404b8e631491486e0698274a4331da453c92178ece0e4a353c2151106222c3e187bd0efe098c11881f10d4d48562a0855121f202cc54352138ee22a32838c0b320e1469e2458586a34b085413f8234a09318ec2a887329513154422b4a6b885e11923b4c769151a06944f591a7029e094451a834314d62a3c145876124262a242af810f209206640df809701662a1c8d2854708ae448c11c5213946a2a345478761051627ac0a783430a8618d43988889111e1f243c1921320921584543865309163da2909c343060a06fc3688389062a0ae2908c29124131b448cf4a6b84a228d49048a6b14920d9c10a827d234e053c3b48a8d034a41244f58251146a1d7c0df830506860e243ef87bb206a08bc04b8199021e151c8e68a8894d7469c0a78769151a0694904904913d6094451a834314d60c149088199021e151c3af8a89050e41648e65211a34e053c3b48a8d034a4824824830514d60a8c4f58251146a02cc0558a870a8a072c14381bf1cf2160c1a183890fbe40d422b52098ed22a340d289eb234e094451a83430a46149c2a08561150e18ec3af87311116223c3de8783241248345244a6b86d20d945488a6b241f1d8c33b90a8a4130d0c10a827d219e482404b9211021a483a908c19706ba483e1828a5aa41b19e40698480a4130d0c14382348ed348243a9875d15221da4547520984a228d485d8559150e156c4f5809b0c7615041a184571116223c3de877f0f064494547828b106e08e418b82150712292410386a723ef19648fb51a786fe469c4ce81a7057a2a328b1c6590e7d0af62ad90ba84a30af41bf8251234e26748e79162a40b207c25c51f1886e47c288cc1db223146ce32386410b75435603e80e291d70da439e4251857a23ac473825121a945de18290ce84a309444438a9084a30af43a982bd11d6239c12890d5951a069486a425184a24494547425191d6239c12890d593d60d7c0588197021a042c07f920301b2033486a4251857a0da41a281a5151a094444a9035217615042ac8a870c661cc2128c8eb11ce15bc85d852522ee1cfc39d856b0dca2a2c8d984ef027247cc07180df00fa09428bbc6590cbe21e40698a48857b29e41ab82bd13d648145489177151a15242b4920b14d60db483d839314921d343b78a8f0cbe0d4c904873ea4170dc41c55209912a40d43988631234a481e05a8daea40b) (ReplayFast.packedGroup 6 0x2f7c29c46218bb2090c0e74539865a0c941c585330a56009401a8539010a0fac2c58bf5114114e601280350d2e14e45df853d031214cc0c58bf3004606dc5fd862097e714f429983a117e611f25fdc0830c3e2fcc357848097eb061c47288c3034a23f25f9c0d700492efe1218bbe8d2f06240c5869697df06240c585b50b6e008a5efc53d0a664312310cc3f0c4231925edc61f17ab16ac3274bb587de0942003c53d0a662f6c23e800717be2ed4020839f17aa307c5f68c4503d631a25f6c189031606dc0368022976b2f54295853d08ca001c5ef8bef17da2ed25f7c337064a061c0c58035049202fa5f6cbd5183e08046344bdb98d22f5460f800717be035c9444bd5800e2f7c5ea8c4518d22f6c06b8bec97b7001c5ef818b007e14f40c48bdb036a4a2c0114bdb97b614f4299847d18d2016c5da8bd503ea31125f6c1f517692f8e060847c97b701845da8be317ab14f429990c3000e2f7c01f81b50a7a0624299818b00460e8423e800717be062c01f853d031206d401183a10a66054c23d4007812e2fbc5f68bd5000e31125eacbd517b62ed2003c065000d2f565f78bed012e2f525f7c53d012e2fbc5da8533018211f4030800697df030429e80970a662f8c860802497c731145edc1f919112f5602d8006979b1844835887c919715541a98730914306240c5825100fe020c0118187179a232445081a711952f364708bc98342228a5e0c06d21551f863de87e0971f082c6174b6d804a2db40688b8e971b17342fb915496db030406c4b658b9a187a574c69512d51a5e2d385a900450096012869702a6037a34bc025066e0cb45b6869695630e8423d457f827e2d92012c0e3004a001c19b8325065a14ac5e0857f048e2e345e482710d2e30fc2e68ab11d9a106c30f912f0d6a0e445748aeb850e28b2574c53d0a56249c5748aef179a121c2338aea979300942bf8bc8971b15fc0128c3f171a001c01280e30afe0c9419b8247187e2ac42e6832d0d2e106c140827b0c3e1ad41c88a32979b06240c5839f0076008a5e4cc3f171b001c3128325066e15fc12385cd17192f162db86548aff2f040c58189213614f42958467036a038c01c8023004a15fc299852b17ae162c2c088fc8aff062c0c481b50072008c84d857f186607cc63d4bc1987200940f98c80977f00e49424ba181a603725cac5cd0c4a2e36357864e96db42ac3e8827496d3091c3294b658e0a0bc25b1c6af0c9925c62e685e30c3d25b6100820b18190b1602182c491df16cc32a46978a7a14cc23d45c78c4a439a012c02518ca171c4778b9900721a5a477c211189d1de60e382468d2f30241038c4e8b8f009463281890316171c01181b5036e188660481f11855171e62d8bc90a7a14ac1cf8c5308ce15fe22388ee804b2f24003853d031214ac0c580250b8e008c1cf8c5318b6119c2238c610b6a17342bf85ed8d6a19322bfcc5b0a6614ac63b85890afe25c22e3c1b7185606d460481ed189d14e60c4818b22cd00963bc8c530b8e2e646308409004a004400980070b9a2f2462d90c7088e2ac429c86af0ccd14e65b18c6118a60e5c2e6852b066614e4636861d0d2e1c543898c71098a1b3463a85c9095a435c36085bb0bda25b43f486210ee91a5e62d8c610a6614ac63b85890afe1a5c5be4b6398b631842e685330a56187c35a8c770b1215fc5b24acf8e6e2da2558c53d0a6617dc2fd847a8b8f1de42e38c6093570fb4128478f8b5619522e3cc53006e2fd45e4852b0a7212bc2638c5b218e111c200807f16c5001e94085c7000e314c3bcc03b1732011c4d540078b8e2f2463492810b8a112c3bc822d181200e45cc8acf00862fd401c8b99004a0ec43f687f30f1e1e2c5588075000e3452558c04317ea00e40b18b988ef314ac29e83a708da171c5e48c6908964a041928337049a1de40218bf5074e14ac29c8ab118c12b3e2048c608ef314ac29e83a708da171c5e48c6908964a041928337049a1de45cc89ab981208146274779830e27e401b818f17e9171e2e38325066e09349408779194e26ac5da8039006e2ffc941852b0a7a11b45ef8ccd088e2e324d5c5c7041632223bcc04700764a2460f45c7864a0cdc12692810b8e26ac0718acf00762db43bc81ff18f52db6295853d007611b401b80390456112c5c68bef17f61a8456a81eb17e6180c5b64b8d830e33ba567c53d0a562e3401d8039006e11b49418bd5177e2f34295853917ae2ac626384af159d26ae03880e290bb18cc55f485b8dae0b2a3f8c85b0fe20ec22e3c337065a486c2e347798ef2011c01d8b908ef32e8401c8c108b8f2e542e3877917224a1c10790ad0bfa306a3bcc5c7172a4a1c1008203215a17f45d845c7972a171c5e0820303d62f6c8528bc48b8f14ac29e9281007611b41928337049a2e545f1928300761a442e38c1108962ac456a825b252230122e3c03b040607ac2e3844b1946429461945c783d6171c01b86910c4600940c389f90c7a2b5442e877900fa4a440d889ab01ea2fca5f1cc23040607ac6244b95a5020c9419b824d0a7a06240c3852b0316426c021846d172a32ac5f18c01089608ac677c18f13f1312662490a519dd2e56295853d0316062484d846d250200e40128325066e09345ca8b8d03ea2f1485685fd041e2f6a5cac69104564a3422585c50fd62ac456a885b04b6)) (q (ReplayFast.packedGroup 6 0x4d7633f86850b754d6e24d93598aba0edc2625335807a00fc1665099a66a09d2316c55d2131024e049862ca6af1d4c55652798ac20d7493c5355894614fa8dfc48108fe10d48df534f8dbe157c9a74eb5a6a63ad41635353858e17741655351a2461cca9a7c11b2071147e16485d9251112d628383a9096a147c226534d806e04829a5cf391e821a4c79e51cd8e9a473216ec36f0f860b729a4c06302894ce61ba9338a68f0854117534586d604d29a1c61d0e4109961b7865f04c94d062ae8464a67f081c776533d86de2ab299dcd231a1e081c69553398ed64aba99bc4ad1dc9214e42c8852a66b1a148ad826ea23304ec88c5333879e39840208246a60f0d6c0e39306a663082c10781f51df94cbe0f98d24a65b128437b86d725154cae8d99329894e16ea993c29505d94c966a08d430e5234fa991c35b022e02dc0cb5321806e065a98fc883263b40cc638531ba6322e7c1068bb2a6332e6c628821118cd4c5e6288c2d03f22e6a98ac3dd262715cc23d531183ae0c0c77152ef8662091a942d2ef1a6130462b99284874b0e9429f462f8aee30bc608862ea61f1ca46a7530d9e0234c41028e6ea6170d6c0e38117058d4c2614a86ff05dd4c1e01a8246871f0dd41c7530580be130a981c05f22b54c067b98f6f0d1a3dc297fc4ad1f294bf62b58c64a0af13ec82b52fb8cea1af28fac55f23e94be633a90a8a5c315cc1bc870b25c14bc68ec92f0a5ef15442248730817b02f497ac56118294bce91f904f03c201a427852f1a09e48e423f52ef9a3e07c46bd52ed8ec64aba862c295256e1f6439290c4a5d71d744bf52e986160bfc4df52e7852e03a416352e5868e1cba971c70b0e954b8633a874aa18b0a543ec83770e4e431296fc57310794b7636f811505994b6e2ff870ca1870d6c86182c6a5b3187421352d78c92092a96ac21f094d4a1694284eca5a70f7421052d19dc6447c79e52cf8656093a957c675255d4b362bb916ca59705340bf52c987ba11fa963c3a908a14b160dd9286a5870bfc4a352c183ba221295fd03523894af62258f8aa3df148c8f752bb85e62f0484252b98e4e086c19e52b786b6072436e82c885bb0b7413152b58c3a1c72934c74d0dfe49a2959c635042a08c2384c0bd0e114ac60e486dd059942a63b190a8a55f15dc31752ad893644b2826c189052e4132955c61b25531b7438e52a7838e04441665279822e49e26e2c30303ae371491c8ee2a54b06f416352a3820a045c01152a18dfe1c7a94fc523033d4a763bb84caa5370d9c52842c186b60cc41608246a4a3025c928529985de4a5e301929580d242b2949c1d705fe3b8a948c33106460cdc24a528f86620c8c164528d8202008a945c2990d994a2616482cb1303010c0e7491d923624742dd497f92fe26042dd4ad38c6a2b4a4dbc6fd136d129e21a84a6a50f0a5c01147198dba1c628b5c55d076e45ac26247098ac2067a383c7090e0d4a1629a847aa50709c49268274892b417424a833ca5030d94539525d807e37aa926c06522b548c630e87630d79218e1cf83a1083d206640c8862859f430c1675227867a417410d85ba95630e8c558521b80820f3a901c05f03c132be6578f7ea0a3153482851f58236067a8eec6830b751c1e38385ba9903157c64051cd8dfe41f28cdc7631569387e10d8e1ea3171bfc2cd51878d9e132a8bec7bd24a1328e1ae8ca2a2d714d423251678c66489a8b0c1150995455637c866ca29b1ddc0e78039085143162dd90c103ba0bba861c331049d430637c87030b7519ae33586710b7542d61ae902aa1570f7420f506b8ae61202339c3dd09e119b633686730b751b2e1b786ca97ff3184901484587da2112017c02f17fd410e203916a8caf003432b4c758dbe31d2632c36f23e931162178c6497f7159c6224bed8bca2fea5efcbed17bd3a761bc92309d37128c92e4e21893649326dfc0571b7d1f4603687d0885b0e6c2164c7186da31c26bfc56f0fe930be2bb8c2e9a2b156460a4cef80663882666c54d239932be2fd8e9a995710248a6459580ba1652653c35f2085328e2af918699330d640cd40c98bb603225f6c3a117d91dde023877690c31074430483d80da20f2649c047216932267618db9048d320681590f9011a420a63dc119033d31d614a811b059531c62b5917c98db1be4381863e98d315c41bc874698cb462c2334c61816248b262dc0b324b5314e37f82f097af2f645eb853e85bb40cc39f873b0a3a0b7409a4c4986ba066a622c4f720ad30fe291852d18731b7c8ee4c3386b6466c1644c2f8d021bec3a14c2b8dfa1c6a611c6fd0e85307e02284c123d5306e2b090f8982319ec2dd4c0d86f619dc3a24c058df6458222cc45908ba14fa600c31310692ffe25882b501f9032602280c897f716fc74e4bf59d9a15cc20d85d109e621842ae849b09052fce01985cb07652f7e2e884171afe01b48bc883b17b715742178de6977f017c3038e96973b2e7465a8caf0802324a5cecb9d193e0fd464c4b9d87de0fb46624b8f816a19325b6c5cd17b525b60d289868a73001c299c5390a7a14cc4b68621004a2db48618b8e97330f840374b8f97322e3c6154b9983ea07e46274b9187c21082310c03f0c4125b629c896d17322e440ff8b9c92db2efc4b68c08977f08141008c4e91434a1c615928f18111a5e09f817c8a73) (q (ReplayFast.packedGroup 6 0x7d46a2532f84164cbaa39cd351dca07e479a54718ad2159c554546d907a11faa2fc35b0d6a51b40d6931b074217ec30c87130e2a517aa37c5310a761202a36c6b308fd51ae2b984eca81714b4a05546980d60fa2a33c6090b75519602083caa0d741ac1f4521b88c2486aa31c87709d551867a783f31eb550f6a1e8f6f1a76084479d45e18dba1782a2fd28b26550b3e16783c88bc307242f0532b8b76086c995545d8fbe0e22a24d4471aae51246b94d379a7a34d41f88d36a8b716841f454598a6a149c264543ba8763ce2a2bc329063e0b22a2ac10d0305512e0f582011a4d4c6e0da944aa6334c6c98c544180ca5102a29c5310a7611eaa28c31f2511513e2b98ab0a88b04540bf51f586ba47d2694cd2928891b6614c86d8a89b0f7c305531ba636082c1078c86a823121ca08541ba54640aa1d2c3a528355046a088f1503ea35b2a23d4471fb60fcc7fc544b83720922a24c3f11ac5511e1ff840b1f95511679d8d3b040a39e2a21ce2908d14ca630986190e2a1ad494481bb06624ca267bc4a319ed510691c84c31c3950fe2258d929b4f08a41138da6a87b50f4105820d1ae550f66a4820f1f5d50ee69c81f91dd1173e2e785d3059150e635a8465266317448bc4d4b9a96271427f8b4e9a97141427b89c69a570dc41b9904e859f011c167411786ba045c0208196874b4cc41d281f7041a348a1d2d3311a5607cc6a54297852e0e92477c5a511dd0e9619a8299074950de1ae92c505960b240da92a29a5350dc69481eb1a2d50de10081f51cc950d60f484eaa8674dec05f5431947618ec54a542f815e008a5e2c5a9178950b62ec8ed499ef0a5c67b478f8b421e3a84bc14901e1206640c84908db31b6484b522786b6489aa15c13702f150a60c18181284f04040a65425834a22faa11c31f0e954af695e8fa6a84301f405f80dea51b00f4946541f9fe240141ff8d6ca83b29ec0d289eca2e345c423d496d92da266c0d189e892db069c4b6540f802202fa99dc5d7078d486e2eb921a9d7f00dc94680849d1f2baca074e678e460a5475f4d199a323a3c73381f104124cea747cd19042207ec99d4e679a2607f472e4d199a32399c0f682052675399e77e81ef1a9534667478e6703f23462167c35b00820114167541ba8363b8c77682111a41506ea0d8d3d03f634caa0dc1fd03f23cf2012c0670c0a0094a0c83e8a82f0a5ca0b541989c611caa0bc10101e150560318065264d4a1e82e92870679504e12e82591e453dce12f8f72817b192405e4c1b8166306aa08cf651a7610147a6540f948e09ec5194d959b2a08b473c4fb39e763bec12d8fb2a37b0dac8de540d8162038a575c28115d5502e29a848482d305ac69d81691bfd05ae79d8d3302d637eaa04c56708ad501e2b384dca80b157c6535403802e002c093537f8daa4dfaa00c42f016a42829ffc36915594fee13d93faa7fb1d3c63253d986da0a241a493d8a7f7085413146a78cbe0d3c35353f98eee487c8958468a7ef42040c153f58c6e026c11953f398ca418c8b353f185224f0a9f7c13b03b60bca9f6d12b1f06065a9b2d36514e538862af8e20a7d7157c87c53e980d2422a9f3cc9303a617642325365a6ca26929f2c0b70216065a1c8c37507214f8e23c841ea2a70d2c2a79152a7c306144f953df8a4a44ca9e9c56102164f4a3f2c7e518e14f761a382f9199a4f6e82590cea753183438f51b78dbe46da3d3d31f20a50a9e0c287a7054e0642384c35f0e1131ee2af835f016e31ea757c0f527512b760df8adc844b0d2411282b1054a3aba9ecc65f042a1f5a9ebc34105754f560218246a7a702e40cc406f87ca01ba9e8c3470e614f3e2228b66a79b128429f53cb8dee128427553c98dee1c048d953c78abe379a9e2c4a301e20cd429f46c98c0a1b229e1c21506921f4a399c34d0e654f06006801d024945963dd87d3055a08c2569d1650c662b4a8b2d16515b94efe1238625049f176432640a98152093a9dec6fd22894eee37f874aa4d30de493453b98e1645129dbc32104994ed614e82eea7670a4415c4ebd8a463af29d8c4a50d994ebe392829f0679467e368854d01f2467a9d6c2fd056d4eae1ee8426a75303e451353a7869a459a9d2c3a91e954e8e2d08688a1ff04b487f53a185360bc21c8c35707214b8e1bc92e2a73f17ec2dd47fda0663192153c2af054e1ff411747a786921e9a134c7670e8d024e13480928f4f1e843d381350f7a0c6c152822ea1ff0db437590ff18e14e76123939b8bb24e329ccc1db04dd4e5e173826ea72b092401fc03f2727174c0e85391853a4e3e36a9096a71b00e40e852bb8e0a04fc95d538b8ba6092a9c4c13f0ae64512926c5fd24994e1e36d8720a413155407d9208a70b487c79f5383806e047a6d9c0471b654e069c08aff060a2ca29c0c2fb05fe2c1a9bfc6db0b754df61268249007e37c29bdc03f007a0b1a9bcc3e30c154dde1a18230a3bb19f48ee4235868608d29bac62709094dce1ae9370a6c34d8401c82c699df0fac6775371821a3ad491650bd88a242f454452e9a5d22ca418189c8a6df19e48b6536d83f634c28b2c63b16f9029e10e80a722c94dae2e985cf05994da63bb8468a6cf1d4c56f5365825a2a92919d23304e541fe1db907ea6c71754327498392b21d4c4c1472da2461cb29b0c2c726a6073a9afd123046d) (ReplayFast.packedGroup 6 0xb8c26b81ef1f3e3b346a241c3860a51441a686e50952132c079850d1f263a547e381c30ebe1d4c1d98b7516de1fbc37f9091165e1444148812d0576490c0ec450d89520c14a28949121a21ca474c81c321ae1fbc84890030a16069c28650038996400c27f89d3021e069451050d1860a3f0c3af90038b1a2dc25bdc7130e22174c30c85cd0ba244fc5bd93cf28f25244868900305f60ac45958ec70e0a524a801d00328a1434638985d30b9a174438894910e525254a28840121a1525638987110c3244fc17d82b116561c1476e5491a91e0ac475487291d4551e67da82fb16561c1437f8b5916c25244811875128f1524e5ac949189fa51e62c68b5ca79f1c442e883051f6a1c4c38885cd0c36174c30c85d1060a5144a41942b1f2a3f0c9e79478a8571c4c38885cd0ba251443948f91200710047d34edd8ba217342e98ecf1d5250ac76e84091d9a522a7cec4f90ea6408a5bdcb7b0e261c4430c85cd0ba244fc7ce8b530da2400c17d8b2b0e0a1bfc5ac8b6109f2408c3a8858916b9400ea2885031afe2d727cec7130e2218642e685d1227e400c5bd830528a210041f78409292243447e18f9d1a9a1d4c76686fd28fd524638987110c3244fc7e38f9f1a9e1d7c76686fd1afe04a2801d00316a60c14a44d48f1f252dee38987110ba618642e685d1227e2dec5a983051f6a5144a44948f9f2a1ca47c85451a8a23ec2a44c7110b9a17447da87130c3210041f7840921a23f0c7ce8d4d0ea63b3437e8feea1a31ca47d64fb59f6a3e4c2008faa96f71b445bd900307522d2c18287531f6a3fbc27c9488a0071b446bb8f9309f20c1417d8b590e0a2caa56ecadd16413fbe5bf83a9170d2cce59b83a916650bb618f832103ce20f41764d459a8a12b46a74f338aae1312770c1bf061239c2765cecb03da3c925bdd0231dc23f1c7f784f903da0ea41f78b7b1e6627448014ea589ee1d445b74d5da1a21ca46ae8ea5040a3e4aa46c50304a1522637e8b7aa79f4d0420093cea1a343446af4b6f96ea1bf45b7530fa912522c0f6930f1aa1522e68f87291a395226a448729261a357c41e83ef1ad552266ae8d2f07de20f46b454878dfe2cbaa42c35927d5520e29a85270989520656c863b16f151fe59286d1170d3cb67968ed89a5b51fc68d8d4d03da34b2a3fd47f040a07e4734547f9d2207bc77f547d8416081473e547b8aba1312868cea9040a3e521dac0491fb24064a3c8033095a43441da5479809240641588fac9e5b3efc0f68f2ca8ef3e440f68f0a9e63017c8564d679f863b740f68f309a1b36046be8d5b1a3635343ad803303da34b443b8d0d02c23aac1f78d6728c3274441e4eab895a3aaaa2fd4511d9608146ba4ecb9d961ca476754519f6e1ca47da4f259e4e1ca479254459d8e3ec40ff8f70a87307fc7bb54379d9e08147db54339d8e08147d85147816a092a7efd021095a3fb26bbcfdf1fc21ca47ee4d759aea35e43948d768b1b155c2c645898ab2451c2c4458d898a14b42c6542b9d6e0fbc75448258aaa161c4129040a8530034005808127ed1e4e93f864d0e4e1e4a87fc29121fd50961458388a8270be41c45411837e0122902cccd0da248129d8c065214941ae835847ea75f518420583ff1e9107360e581cd001616848ad4657830e195a63ac35d18e94b5614f93b08cff19fc96a5329866e14e4318832504991f5e1b587d6a49f0d1c92751c986be47223f3c3ed0fcd2d06031911693874ca45a0850513854ca6284850313894b2e10181eb1e2d25960c493ae83cb2594a0681e49187230c0d188a6a13727dc0d189a892cb2594359909b01c145c62b99170803b007405f4eb58ba2105c8bc496581c2033406880e312ca0e840f2835d015602cca1b92c50e2a1ae49658eb483cb1dbc0f2896c92cb038c23f80cd01a21dbc0f289652652164c5e2896d216a4a8c608c5a70b6a19524b2c76f25b2038c23f80cd01a2034c0f286b90c321c4c38a90a5266a073ca2b82cd213a42246088965265302cc4b64965a66a073c05f8ca3286e259469452cb978a4a8ca194f739332068c4f34ddd8592212c1634dc99ee6370c6ee825b1b913dcea098f731dd54a761a8872e803b0074090528d834e228a84dc1530749259e08a86df253a4b722cbc31f05e1079607081e502a61acc1d241e58b2e259c0f24c3f93ce31c44fb497794d231c45424967816a26b4324846904961874a008e2883cb165c0f286b50c3a184c30c87130e2a259c06980d1215a30fca288976987f184c30c86b50ede15cc9968ab126520c8c1ae84a70b7629aea1288e092ef1c5430e842f10764b2c2c98c3f2871259e75e81ad01ba29ac61c80af22f107962cb80e101a6034406680e3030602bc0f245978b2e31841ad876f288a1ad4a2f861d0c261c5498d8c3301a6034406690ad254e3b0c94692bb213650ac011896504a25044a0e496592ee259c27b8964a51b0334068835b2636038c0c1928d285151162cb80e101a6034406680e3030602b40f2c10103ca0e92a15c1012855165e2cb86b50f1e038406980d1215a0e9284dc1150dbe511496e84cb026e426a2cbc6b90e2a038c0708183011a4cd42cb5451852a514484e497789fa140c4bb52cb801e04449654c3f822a30fca2c847a99ef040467b54759a7207bc774544f91ca0694461528da89e4a32997d32f1dee))))) (q (q (q (ReplayFast.packedGroup 6 0x6b43cb862501fa00bca0082a319263a622cecfc7008a011c166817f1c123a6415a89b48b1312a42589179008a38221d9c1d90e260ecc7d0841703cd0ece0ec87110e263f1c7db811b10ee3c041d984a90962382402283cf08723eb47db858123290ece38988771e020ecc8a0882687671c4c7db81710a2216047d641d98e263d1c7ca8fb70e223f1c0ec8d5119561fcc3c5802b076607d4780859d009a16222cec07502be162643b8e4483b31c4c7a387131f6e3eb42c081d8857717d487541d98e261c447db82bb1f8e3e542e483b31f5a07646ce844723220eb20ecc7131f5a0ecc3888f951f6e00d40ec8fc31f8e188474c803303d63c0443b8e450b02056c75541d98e263eb41d987111f8e3e542e48fb705761a8422283ad0fda1fbc42c886f0b1218f42ce86d3054607649c98e9883b31c4c3888fb705763f1c7ca85c907663eb422283ad0fda216435085890c7a16643f490c90bf207ac7808877260639143828dbf03b1162611182291db63a62280c44b005a1fc43f543b38e263e541d98fb6876b3e5c1f78f8a85c73f641f78ff68237070c08d85d10b9a174c30d87110e2626bc1718501076a1024686948b03fe4c921dad45f286635d2171c9af0386046c89f85d10b9a18642e987110bf21c4c1da82e30b7a4c0c37f85888b7b3b2c2c6cec703da3c822c4cd770eba1d3c3ad81291afe2d341d4858d16a90b8e38983b5135e174c17143b5935e17442e987130b120ed475481ff1ea90ed608d869f0c6a18cc2c481c30ba2174c2de87110e2610041da469f8b12070c2e885cd0ba617e43898fed1ace0fbc02f915b20021c147664589823644fc2e885cd0ba61c442fc874f0eba162434f8ea328ee21dc02f915b1c9e1c1437f8b5b1d9a135c7e7469f8e521a7c7a9458982361d743a7875b03861c441f785890c661ca434f8f5f227e18643898ecd0dfa04a46bf8b4c8b13070c1f785cd0ba61c444dd8fff0b123cb24ddc1c307de100408d875d0e9e1d6c2e684ad1fea44fc2e886190e223b3437e84e302523ccc5aa49af935e070c38987110b9a51442e883b3291126be38987110b9a1744a2881c3291210047d387291f551f1e1d484b6836300cc0d847a1a86e35e22c4c9d11d990b967a184ad1e6907667668fa08387186c128411d912a40d4465411b8c36094408d81c30e261c4430d85d30c3217342e8913f03b235dc2c4811d06161e843e384fd05ca275c2c689dc85cb1c4c38885cd0ba2186c2e98619227e07646bb81c30b12046c08e830b05fe1e843e384fd25ba2cdc5c182e50dfe0a545c392b70ea652047f647c797024b744ed47a189f22a9a08ec11d09f22d622c4c7130e22174c30c85d1227e186c2e681c3023607646bb87050b120474281859116b9162617f8a748a03357475182051ab5076608d85d30e22070c94782cd0e26186c30c85cd0ba216a42d381d9075214041f784090a0612b42c48d691afa347498781ed0e0a1bc469745898b12017c0308f1303da3aca2c4cebf23e2028c2c88b7c8a03070c38885d3227e1c4c2fc861b0c3217342e8811b03b22a0c25485010e0a1bfc14a82c905da16243af8753025235fc7f745899ffa14361f6900c8a030bfc2548b330a02408c7ef8ecf28be07b49818f248a031d7c3a9916f167e134e2ac91d4887f3ff40f386f11cb20b5c79342e58ba21734389858883b30b9420083ef0e261c4430d85d30c3217342e8913f0386046c08e82ff087e2cdc96e81d8887f1c4c388861b0ba618642e685d1227e070c08d811d06161c1437f829505920bb47fb8753170e4b744ef42e58e261c4430d85d30c3217342e8913f0386046c08e8347059a03cc37282e524ce4b74514855505fe2cdc38286ff052a2e045c392b70ea615ac56c8edd204223ac11688950f460642172c7130e22186c2e986190b9a174489f81c30236047417f81d90dfe0a5495b830b13be26bc3a982871eed076618589c0823b515c5a992dd023a272c039830316561c145ac85011aea021402e805f264d046e0ec87130e2217342e8861b0ba6186489f948928a2070c3728b4502362dac15d8ea50ea62dc45b78b75290e514427d89d324ce28841b282bb0ea62dd42b884990a9a0d1c16680f3095a3efc17287f516cd0b960c2863b087e112c5668191256e1e8414787cb1066134c17242bba5fe3f1a0ecc7110e2617442e6945103b250ac7da41d987663e5208dc5d10386047438885d3059a046c96e87130b9a186c30c945103b23e4c15d83ef08123e7c7648d4e83b317440e1811d0e22174c166811b25ba1c4c2e6861b0c325144a4781d928560aea0ecc1d90577274c0d08a2083b30fbc2048fa11d9235420e1c7130e2218642e8913f03862c2415d87c70a1a07623e3c4cb061626ec0878a11034a1634590450d8e22174430c861b03862c3c38985cd28a2523ca1583b388023eb215dc619038644fc58487130e22186c2e985cd0ba22c6415d83b328a212b4a4743b396322c3c17f8b010e0a1bfc58f947f09f21d4c171d4391d9d0aee30c861b03862c3c89f8b090e261c440ec82ff16021c1437f8b1f1f3a2c920ecc6190c36070c58785d10e223ed20e1c7130e22186c2e986190b9a174489f85bd0dca0d345bd8b45060a51440e18b6b0da23e4c74a8fc7095e1d4c5ba8b6f0dfe1bf4597836505220aec3e387cb03b2) (ReplayFast.packedGroup 6 0x54c61a8c5503ea035c5d145bd87a2167629d910c8b1331541068c7c8a7b054c23e450d8bee514a273cce10c422f5a272d0e728a5138e32686af28a510fe30e886287ff21445f641d387d610fc1ff8ec303a6138c1fc83f31935138e5d483ed1745074e21f83eb07fe3b0c0e98ba5192a101465843ff87fe130c15d85f90bfa36cc1f58e29087e074c298832f066a14dc24b811505de13ac27184e517720ff467344e589ca2ebc5cf8b9709aa05cc16c89bc89cb0ff464281f91879138e5d28c3703f231fa261c53b0a52119c3108464892f0c9c19a86df05950ffe1ff843f03a62ecc65c83f919950ffe0e9843f21be2ea41ff8cb0887f10fc02d853103a614ec23e443f87d600e404281d30a5214dc1d98db3187238a21d9c3b3087e32dc1f68cc6887f10041f78cb08767325464d83f51941074e1f5843f092e0ecc25f81d305c5116663e81fb1869074e1f5843f092e0ecc25f803907b60e84393853b067614c429481b50bbe0aec2798ec307a61b2430081d3081a1162260c1fb03ee314225fc03900c202141ed8339064e0cbc0da8ca50eee177c6d982bb09e63b0c63083d30c02045405a91af188233c45fe8bdd18ce09c412d8ccb0d32063c5044497887e0f6c24b8ca509670f6c0da85df07a631040fc8c86892f10fc20881fd193606d42ef83d3187511d6311868d0c790ece1ed83b31765116e5cb81f71735116663181f7187910fe21f83a705c510fe1ed8ccb080233721edc1b50ba60ec21e9c7270e4a0e84a3343b3975210345d743b18e4e1c941d0939e85c70b8c6508403198d0eb664283fb18fd0b8e203840d19350b4e4b689a5150206844f941d386720cbc138833505de335462e8c3b1906334416c869504b62b9c4d6909f03a50b4638084ea85771c9c39281b5073e177c2dd42698b8612b422283ac83b308a46c541c38eb223aa0cac359032d015e02b84db07b500061f684450b8a0f5c00083b0832717dc359861e82670cc49cb40fd838617e430f40e786ea09a2014c42f2129009e02e803707a500961f58713004a00a401d80e728c2009a073c713000a0094014803b008e0242013c0e701fa009c7fe40fd87fa103c7fb40e79af235c41fa8d6a81234c340fc8132805300941f580050e221c4c07e8037007200a476694610e0a0b34265809101ce064c1f5840120463854767843f056212cc57e40e79eda07fc0244029812200a2012c713004a039c07e41939e1a07cc7aa40fd81fa357c6bc84011ae103f607e840f08123f6207ecfe1080a4032073c713000a009407380fd1af233ac7fe8bdf03f23c9a07ec713004a039c07e840f000a1c4c7fb8cd917be07e478e40fd8e2603f46b5413383da347a07ec71317762f7c698800503e6350a073c0e707ea0ff46b840e79af2009e1fc900c804b1c4c0138025012302442868fe081230f441fa82e2806302cc2344025804e046c2fc83eb0c3e00143888713004a00a41d080611d9a079c04286f70e0a1bf42739303224a05f41c980910d5e19ac0da808914d6499c0598195194e043c018409187264c0c06b946f0d7645b48358273237e14f4048837d20ba064c1229420804b009c389802500533f447fe840105c5009608d85f907d6187c00287131d9a1bdc382802501be0e8423c912507264cac0da81b9048e0d6c1af8a6b2701009608d85f907d6187c03080851d9a1c1437b81e70742009c00287130052037c23c80cd224a05f41c986bb01ce18fc2dd80230e4e03fc2b1802481cf2f14363856114d60226961895880634e046b38031128a18ec487403187d610fc17d8503126500a608d85f90c3e01840428ecd09ce138c37e870507421c4438984cb29064ab4262896702064834294852b01be0e4c066836106fa443a013c11b0bf20fac30f80050e2645e41e5802701123b6c01481ff00610226324940080633d8c63b8c7917e900be0f68ef4805330a46138bf51d6d009e3898005004e3ddc6748ceb03e607fc7938db71d9d009e1fa871319ae3364002802700922efc78e81f31ed9009e0ff8f6c800b1c4c7db8c91191e076400280271aa22fd47d083f51f59009e2078fac800b076438887131f8e3edc08d85f9000a354420e8589004e391402e88610872107401d861f010a1a2c0a78fad0b02144424b88151055009e3898c9103b2323c0028d5117ea3e8408d8fb70e223f1c20e858910c210e401d839f0bf2135c30f868b004e017c78082bb0ff220542488fac804f02140a780310bea17bc7808fc5036e4c0c8aa84c2800b1c4c7db83b31c8a009c7d084d7009a057c0178dcf07aa1fe43fd87ff22720b443c580750006001406381330052094c169923f1e0100be38981d9191e32442fc80291e02019474b8f4704023a62014c1f51e8d009e3898c9103b21c4403883b31f6e39140af84170b3a2f7c7808fad0e2617e4388811b03b20ecc20b80711f6e39140af859d09ca00a421c9179191e3244013846108b63f0c26084e707d2019c23a8dcf1f8a17c4347862304be2064332402783b2046c20b87130e2201c41d98fb71c8a057c2ce91790bf2139401484bf0aba01346478c911b3a3054013845900ea139c3c283e90f22019c23a8dcf01123f12014c0711f6e39140af859d22f215747e38589009a0e7c647817f1c120674a2c9039116a00a4073852d07d201d436480670f0e)) (q (ReplayFast.packedGroup 6 0x3e646da81f31e211666009801b09ce14342d385af0b320fb400083a1073e2e747d18db503e63c522ccc5a7002616bc000801b073e327c7c68db503e63c1a286c3a1073e14347ac44e78742139c7ac83a109ce3ab41d081ff1f3116267e584031fe114f61f88f4c89cf139c1cf850d9eca0fb47a6450186ae20ba273c39f0a020fb42734501809207fc7d144e79d3e07fc7c644e5844e36a2271c2031d3d015e2f9805689b7511c1fe841308123f3225fc3ef07f635621ffc3ff097d130ea2b909c89830e7c4ad88b309fa140c4ab89531c42513a25fc3a1073e12fc6ab8d6307da35b225fc3a1073e12fc1fc84051f9512fe1d0839f1fa60fcc7f844b38ade2ac224bc56f0a7d0ffe1ff83a1073e12446a983f51aa9124620083ef1ac10ffe20483fe88eb15548f088ca88b7020c2104459a65e51ca1ffc3a1073e103c1fe8fc887b71b140f482eb0e1a1c3c55a438d9eea136c71b41ab90fa100c0d5438386b2460215dd3af1a6d09a61a886350a8e1cc20e9c20303a5093e243941c83a7031c1038f38818f3e940ff8f6680e307fc7d740558c4a4e8c3264047850646d2001cdb30dbe38a2000c0010576000c30280548007000c023860d0002427c6d94003800600042ef839f0e4e1c9427984e500e103162c5877280e3011c029c05318a207ec616405383ee0834618404780060004023841d18ce014c2ef839f0e4e1c9464381f309ca3102023c00300a600046d980471c5214ec2988497022a4374042405380020e9c20c84be8007000c00085df036a014c5d283db00e1000e1e8872700020e7c39285df09ca4c5c00082bb000603140fa820b186103161e8850d1765000e306800308b501c65cd8bb307a609a202ac5ff28a5014e00082bb00a612cc286931880a701c43069318800701c498c4001818e130c00081d3036a000c2e983db192a014c02a8cbb088a514c39387250bee16ec2e4897480ab00041ed8c950ba6031c26181d30e4e1c9439181b50c42093c02a8bd30d6a32f42238cc10b9216ec2fc8615159e32fa029c00100060f6c62b80c709861a2c350824f1975000e00180011972315c1c1853d28a5000e0628053000509a60fb8b9680a7014c1348c6b041a322a134c3a10e4e1c940da85d907a616ec30083fe80a706d40298ca90bb20f4c22c40538bca031c34981d30b821844428907510fa014c29d85310a5214dc273405383a6179406386930b82014c3084003818a06d467685d907a6000c63340c58742031c26187270e4a14a429b81b5071a03146528cf1088a18042dd85dd19e6337426284ad19ba14c4294858b0b3903162c481b5018a0f4c2ee826918e606d41e985dd041a3232134c1b5018a0f4c2ee85370a52131406384450d3618c426182690d721244671426988ea12b41344475978219e45bc426998c6083464240c5818e111434d85bf0c620e8426181d30e4e1c942948537036a0ffc30085bb0bba13046168c4d187a131413484ad018a1fb45bc859910b21afc3b7863d050e2d1a062c0c504d10ffe62581f718dd0e3698c80c70d1e196431884c303a60ffc2df84e30d7216f422285010b8a035c23a8bd90bba0e345f245c58cb20ce4197827517822bd412e869e8b7b1a3c32c8339065e16f406b8275178207dc61a45bd8c620ce4193824d179e11241158ad489c7031c26185bd0bba138a1c6c38d04d1031683a80c489c71a3c32c86310a5214dc62a86b918e611142718c628b7b031c34786590c620e8426181d30e4e1c940da85bb18aa1ae422283df16cd11d601c81cf044616fc06381d30b7a2f3c2248bed10a611d22dec039039e088c2f285bf018e074c222847510ae031642880c487ff031c3478631194a11141ff8c668b3b16045bb43ff994a196426185290a6e1ae466e83ff0bba33cc271c4c5092312b45bc43ff83a6130c5b38659065e06d41e9914d1882221412d8af4871b41d41ff438383ee30da063c00119620f6c1c140018002031c1c1cccb18ba083464140c787a2514c00085d307a2074c3938725064e0cbc0da85f70b76031c3598c5d19b2320c1c683830c3a2532063c7270bee14ec29887230921000627184c307a2074c393853b0e4a14c439181b50cca00042e985f70b76004c6f58055018e124634480d308f9031e19c8327049a031c22285c8818f31ac2de8153188e07d406b8bb680ab1c9c5b1400189c60004222844700aa33b43108bdc80ab19942718001088e1e1a000c66507a200042ce8c6702a6000e3948c408003130c000824f0cca138c1e881d30b3a054c3c2887d0fd21fb486488152126124434d8c468003199436480010c422f74369878517790006364868b0cca138c0e9879719da319c5ee800117d6054c62081f501ae2eca000c5c500aa12443f388131022000c42b907521921e4400080c70b3209ec31e47978cca1b243c3c3d10a7614c423e878582a61e143c38c2d041e035c5cb478783fa07dc06b8b9a8f0b2f2c0fb8bc68da70f4429d853117c51b26271868b0d9219940e986d318ce1ca45f5815318811ca60f98c868da717a42e08bcc8d930154422469f97d62fa40fb8be68a7b14ec298853c8b9318744b0424f8e4e093a271c4c307a21c9c2c48ca50ba617242718ca88b931724332c3d128a517262de86310b1232942e9872706721c9419381b50bee16ec00981cf049a) (ReplayFast.packedGroup 6 0x4c3cf4537802643ca1e9c0130b75008e0098022876715d461143ad8076018420c83e909e62f6c1e5433589320b8e2a69204818b00ec1e4405384a2031417180c500a623f4000853711fa00041fd8917081a0eb43678001066a0c9c16481b70c1a0f4c41e85d712162174415804918ba33441d9894d0d3a1c7455f87050cf2413a485c1b707a6175c42e840d0d1a19640db83d30bae0eb43678001066a0c9c164860d129a20ac02486b907662afa47ecc85081a320a1d6c1b711fa32141d68c8d080e0f4c2ed8c7c91fb23f41fd80011216245e1038c12921723f420681b707a6334c2ed82e291fb000429bc207182d014e02980c4876714dc20683b290bb33842068cce8a6f32141588ce487630ec442e8ab8876318ec31a8b14818b25a406283b08767320c1588cd2876323f41d987150a5214dc1d885d1098a14c46318c73136a2e6c62a84ad08122c2a298c00112162e7c0ff8b92876300041d881b70a6225d44858b928a6306dc98b43b1876214c2485c0010402082c60745318326514a1d9c001064e0cd419740c592d223f40008327066a0314197c7150591031647e8969018a1c5419385290a6e0cbc2e8803b10c245e426481771836449a197c013065e0c9c1c587251216000439383390a7614a439185310ee61ad430c8613049211941d980270b76245c815801f281d14c629490ba818b23f41978327071614c429487230e260312485c2a30e2a242c01b83270a5214dc38989af02ee03a489381251836218426249af865e0c9c1c585310a521c8c062c9af018926d60008c5118160ac463949af8a6e14c42778ecd0a761acc23d490b800226bc6078c2505662fc21d9cab712160ec41d949af98060ac415a8bf6922f000448b8c0b179608b463549ad8bfa4c0a4bac1ff03d630c24b5c6b50c9d25a60008c1d190e07fc63344ab809e0ff425549618b6a28f24add3c30fbd255e206825092a7017c2d090ac905720ac66749178002254c48b8c2092a708a41138be0929b000419c8327048e36e43f7494580020ce429d83270a52119c5b449238806094248bc22b1785243e1fb825091fb32440008c2903fe31e2202c40504a123ae24d84c491cb11ac60f86c69187004c1bb8217052a1f64826818b26524dec0119415273121a61a9809b10d122d61988323058d22ce08d861e914f170451e4885837e08ca43ec013014650ba437c013015625a2432cddf19fe05446824863850e0a3456a48579a96215a2e3c0130bb2171a42cc00f2269112e42c844b1b4a11146cf444b8892112c7e94859a00e36a42238fdc90af2d445ab84fb13911f9ea0e8a968b8327840d28a328b6b27840d18992873f0d048fc401380260e7a2d3c21704e912ce24685bd18c906ae2e081aa873f0e7c25987e711f9163e29485310b1d0e7e00984b311fa230c427839f0b6a169c05890710c9a36bc1cf48538c9a092a422c3711c3920be2b48c648fe702c412347eb8ea22a223ccc7991cfa3a441058d1a8f331e646a682011e7d1e66a3e81ff1a7d172694285af83de082479544c190ca13040ff820303d63bf2260c4c103da4cfa273c6350d950e8e06982728743187435e439f909e0e842da85a707460e7c3cc87f2887f0d6490543a18b6a169c32a84b311fa20bc1d084e7087e214a273c7eb0b910e86417843f0b5e169c1d08c1110a6187a1d0c5b50b4e1954273882f087e0e841cf8ff5202a3f5c80783f1108a2ba47b444e78c6210fc27388538ede1aea428c22d044e3da2422c43f0b6a169c938482f873e0e84210843f08fe035c21f83a10b260e7c21084b311fa020c83788c290570004024822918b91fbe19c87ee8f3310fc1d183a10f3116662cc864c90330124a259474902b153424c80f92409204e72e8e7103ea344a260cee303e23cf222dc4f70b0d10fe22d843f09811ffe3b783828ff70d5442347f98e9a0e4a3f9c64f08c91fc605a84668fdf000412447ed810603823f5c48d090e25d2286d2751fd1116e2da85af08b61a2428684c1096623f41d0839f0842020c91187e68a1b13041cf83a10842020c259850c8fd30d641c5445b896623f4009845b0fcf229c0d388e488b7004c3b3837520f2230a009c01308b609423cbc3750ece41e23c8c1bf001119963af92e483a70dec33240c783a6031a3c3c77f0e1d1e1636f91608e5302c406f470f8c1e1ab2369c0b104951b260df82871ce11b1612a81348d3f02cc8fa46658cee09d231ec5612489185614a837918a518467408e6b03ea3472302c34723cd17e61a69059199917ce04181828bcb187435f45c992c2122c4b545c586f24c220e1c569038516fe0eb8f068b7b42cc2c3445b87420e7c22d44b3a24a15bc2da85af07420e8c23e84b301a6221c3444599a05a193a273c4e712ea18ec49144e78c6618d448b44c1802609421ffc20303d63c7a1c6c38d1eb10ed67ae8e75045a364200dc32b0715004e27383a1002616641f7840708023fca009c3b509ce0ffc1f585af0b4e006c00980850c3e053c892884f09810ed627385bf07ea16f41cf83a1076a0e047a545bf873e16f41d08f4907023e222dec4e707de10041d085bd07023d5a2dec4e708020fbc1d08f968b3b3d6c2038f488b330e841cf85991f9a10347e4459987f60fd47ea450d918623f2273c5af0b4e0e8400d801309ce00042868599196a))) (q (q (ReplayFast.packedGroup 6 0xdbc3534acd98c247224b5c52f12d521a627b8acc8477000411d40b98ac202e2303c55310d10f6e30383da82670ca40994ba385fa43fa5c9c13f277114c6298931691d709fc5c9482f8eaa20ba2e5c55711d506c62e581b093770cac4dd4acf8eca2b3a5cfc5d327191fbe19387ee973b190c70f4b9b8002302a134c75b04d12e5e1a49164844b08b411242a7869e0a9a353c27f0d4d26f62b989bc859f4cec1674ab786ba2ada514c66b14510a5e199829697270d4495949bb867226ea5c7cbdb0186062c0c483e510fa008c1e190c697030a743664b7d89362c025bdc57326dd2de61ba876704ed2dd60dd81b705dd233e46788ad16ea2ccc1ad81b503721fcc59f8a6a96eb233c0da88ad03721fcc8928a6a96df02d496b48ad86ae4c6c5ad83930d6a22b25adc35716651fce1af87f2966f0dd487b4985930a2cda599c5b70b5206e40da8247171e4c6a590d3150a6a44ca58fc1b7036a080640981eb0402348a299c533097d2b9e17c829127ad25ae29a847109d524ae4a885031295247e58f892b1259241e0db81b51b0e36340f68d8e92030f7457348f18ea231c246dc1bb036a0d6c16348c7918e234e5ad87fd91a622fc1a2837f036e221c3fe8b191642241c46d8753224a2404478828d0fbe2cca48ac48904a1234e4438907117e0dfc3fe834506d21d4c4698b75112a449447848d3917e234c5b748f18aaa06ec0da87a3206a1cbc46586cf0c620b3416480f306b6064404b8d15123e25ac8b3891491a71d4c1bf87fd036e06ec0da88f50ad644944808b7905de23c4a2b88d30d9e46349fe4b7985fe236a5bac6e50e7a15ac47a4b6f917e0dfc3fe8345120e0da43a98b6f119e4494480828d20b2414a5b7c555068a06e40dd81b506b60b2416386cf01e61cbc4468781231e091a5adcbc9117d2d16372913296670bfc1c44ae9a08a155c8ae48c7918e069449b46658522467a12fc5470cc9097612f825d1dd10b7e2b4873e85af2ccc16b8ae91c650b5e16f82d71dc52cce7a282d71c7925fe0db81b51d0a00be0178f4684af40cc09a82570e7d25ce38a84c09277151c3a8929c8e8306fc13d8e84897f0e4c25f837306ea16dc2d885a90ede1d0432788cf1202241c469827f1665233610a90d29153075c17044bf897e0c9c1c544bf92760e2c1ac84bf115a213c1c985b10b521dc445480830c3d22b60db81b5098112fe49d838b06b222b41c9876f072606d40db84c10b6e16c42d485b90c3e1dc404184bf0c6a23340d1897e92d718ec31a8972927724ec1c9494996b6344249dc8ad036e06e40dd81b51276228419e493b86aa06dc0dd81b509821dbc38982ef119e06dc0da8635127625240df82fb1025246e0db81b51a5122b64568393118b16dc2d481b7036a13044b58d2c8c2318445a28ef103de3502456c53920ba0d641aa88ac9153231448d81a311512dae8cc8e6496d31c4c17748ad915a0e4c5b3c5b70b5206dc0da84c112d62d8e7488eff03d63cfa456c1b7036a13041c985b70b6216a44b58715115a020c427861e915b0044010811f16c606d40b288ad055e0acc76c4b63836a384c5a3817311592d6e0fc8e5a96ab204c5a6cd3303de3b8a5a3ce071c2e0ac46f74533837206ec1ab931b0a660cf2535ca6b11f12d1610081eb1a5d2cfe88987fc9147228c0b3817102e633fa451c8a31a92059468048a382de058c70248659146377c43281591a11228e0b3817102b633ea11ac88b111e1ef43c18235062e0e223fec2bd0ffa22fc0d088e08ffb1ff44514b3792ba1d3c4af4b338cbe18d47c048f1836e06ec82a47fd8ffa239e89285b10b52004447380830c3e444c4ae894b0c1e15bc8819045129e0f2c4a8848907523f52473c1832176004401085570ab6049a3fec8d7224a240414691df068e16c42d481b700320c1447888db16321ff447383e90c3e183c7cd8faf07ea3e923fec1b7163223d41829125120206ec0da80830b2234643b280051642241c17791f90ad60ddc3ee87fd11a52cbe2d885a9036e06d42608e711dc6187c0f780831a6523c618283650bf24674478492b85fe24aa48fc91f151225ca590c369120d26163a9875d13092c7e17d830512812c6609f84ce917b13ac27686e5025643f226dc575277912fe31a88bc8923136ca248491097e354a58ac57307ba44a22a5c7851d864b7225ac54b09692c3e13e90ce9617152c1d48454887710ec4194b0187ba51aa2e3c21704de416c2e3824681ab085c05280d5245d2bf61d4844c95eb15d43a142418d0219ec1e9423b8476090419e42d785b60b5c7794ae99c7a0b6471545158aee145203dc08100f6008a573d06522652b66382813f09e10236046803d00252b563bb942d08d12b3e37f8c6881730eec05c8466959b12642b384de957f04dc09d887c854315dc21a867b0901004e00982a09573004ca144ab78026506a558c013244d28a6009932a9443004c9624a1180264fda504c013250d27760098ebe93b7004c95149d780264dfa4e9c01327912746009935c9383004c8ee49bd802646fa335c0130cd518be009862e892b004c24a49bb80264a424dac01321891c1e0098706935f004c6404975802630124b4c01318d9245e00991b28cdb004c336490b8026430247ec013210118fe009863e90bb004c84146ef80261bba415c01323e51e7e0098bfe8b77) (ReplayFast.packedGroup 6 0x7c08f8125014a4faa409c04327251ff62a687f585f648423bac62526e900460088bd2843f004410f470780222f3a360c01117791ad60088b8e811b0044046407b802201ea336c011157d090600882408cd70044461463f802221ba317c01110f9004e00880128c47004455c461180222ada2f6c0111451170e0088a108b7300444ee45b78022276a2d8c01113ad16a600889d28a6700444e8453180222702286c011137912fe008866a87a7004431743ad802226d21b0c0110e0d0cbe00889ae85cb00444ba42b3802225a20ddc011122d06e6008866c836f004448541b5802223f20d7c0110c7d0226008885c80470044415402180220f4a00fc011004500661bd837903c50046044801f036e06d426080190d660acc0d787f50022233c010828912b906be00f81b7036a130400c86b3065e16dc2d881bb05de0ddc1bc868880330cbc044801f036e06e40dd801904e20bbc0d780110fea12fc3b78b5a803306dc0da84c1003e1c540449457167e23e400f831f097e1dbc5994011836e06d4260801f0e2a0cbc04480110032204c79d8e711dc63d14042841d08360b941f58f3511622fcc02c914922950cbe0db81b509821c4c00f41af919e143411184be81130d840d783ad065e0d7445f87fd063e007c1bf81b7036a13040dd871305de069404443ad835e0c9c192831f003e0d8401081b7036a13042d885a9037206ec4098b2f1dc6020c3598f3904e21c4c79d82ef0a6210041fa8f35075a3cda298c92903ae250a197c1af063e0d841bf81b7036a130400f81bb115906be00f81b7036a13040dd832f036a06e40db84c1003e14c435a82490d661a2c1b080210b6e16c42d481af0b721c4c5ef87150c3a14cc1828b671e723d0c7388f411dc63d142e181bf0be2188c360889f122624743ba848710aa45a2299c531036e06d4260861d06c22f7c0108937125e231c0cd8c1b126624c428184871ec914c600f8361004206dc0da84c103762cbc38a83050592235a1b0c1b7036a130400f85b70b520d8429884bf17ce4c6c05a85ec8a6314cc1b081b7036a130400f85b10b5206e400c892d11ce1c544ac85310106064c30f894b0d6a092448881bf0092121c4a7842f20d6035c5ec4531836e06d445088130a62184482e891f05620ddc28689488a670d840db81b50982007c0dd832e86c30c7c193853306c20d6c48881b7036a130400f85a9002206ec389871525ba0bbc1668951128222bc48d88c50c2218d4256895d08b218748bc48af863e0c9c29981b7036a130400f85a90372020c0bb819305ae09c42864361863e0c9c29988af06c2088c46748af863e0c9c299892d037206d43f98911037e06dc260801f03761c4c47382ef12b2247c5b388131d1a2f940418c5b125522b65b4891e8a1b0084493827b119d007e00f82b3915a12fa090c1f303fe343a00fc01f11c2008614388ce803f06dc0da897f098223244bf801f24ae2f5a00fc121029e008400c88d3029a0acc0db81bb036a25fc26088af11b6204c48f810d0592515c1ad801f12be4abc286401f97be35fc00f48db8242008400c88d3029a06dc0da84c105663b3445888db123e043453548db9c663cec26b88f48243234c15981b7002200640da897f09821fd440980850c3a048428647f593061fd44a041218022008443992190ab60482469cb75036e06d44bf84c11193257c4c2861d0b6216a4892861e916306dc0da8e751dce07b479b47f5860622c2159c97f05661fd4286895f16ea0064010925702991fd659f82b3036e006401081bb036a130416382cd11b60c7c1ae871105de234c00f87f50ada053200fc011003e02fc4648906856706d40db84c1036e06d41598e7917d73bac4a3c1ed1e750ace0db81b50566378c6f981ed1bf50ace4bf8beb036a386c0aa8e71115e0b3474082b3128d2fae4bf8beb115e05540b68e3297d706d41668bed056a251e59f8bea915f06dc38882f305ae22bc4a08bdf0ebe251a5f6c1b71de207b47a14beb925a1d7c49b4be986de40fa47cc8f911c12dd61bc8b7497cf06e40da9189097d23e694688f897cb18ec4a74be386ba306a5f0c1d71c612f7e59f924711a5099610a826496eb1bfc5ba4bd78b2214362db85b10b5216e45eb92eb12b1102e7f4850d2026102c6b841ef81664bd2048c0911e023a640f78d5094d7164453548c99222232404d894e97bb0d44544863b234117262e492851cde07f476b4bd99a2a30542b08a6a97af1d7c3ad895c93070bfc18588ae92bf257c4c14b4d8cea4b3258fc547236233324afc75f0ea2257a409c1b7036a204c58f8b4c97a7275c5e943398eee0cde02184ca843f23f484441338cf20b442b98bd701a6126c13981330de21d0c8e041338e0a0ddc8a2827502660c8c19b8339043d0b4624d857307c60b4210fc21f271e12544eb86190e392f5e33c81b707452f4e2af885d20711d0e378946285d3476491f874285cf0ba4173833c979f00dc013802301da13ba5e6cb9f1db6174c0da8ecd0bf6106c30f932d14512f2e37c829d05e1153e2a780fb0971127624e80289793046c9c34bc78c7642f25e2c71b004a1c825e1c03910f52efe66689ee977b06244159328977736cc2344bb98c660ea423a4bb3826e05f25d7c0f30321031e06380489753020c0c04b938aea2e4a5d2c705271121464288d928d4f)) (q (ReplayFast.packedGroup 6 0x544186831318b623b2189c5810b0615ec2a38397073a0e6c21c839910be18c431988dd10ea0c4c4198805089e025c92d922d1cc21c5c46d88b909ee333449a890d04ee0d7c967431390ea15ec2c1858111ba151c42f8633073210e448488ab1cc2160c46c8041079e174447985470b060c4c39786cf09ee333493386e290eb15ec2c1858111ba151c42f8633072e0e741cd88e1012e113c402880b1066300439786cf20ee24241cb8cad11b604345fc84b110e9236e43a8ccd11b523862bd85830b0223742a3885f0c660e641cb925b245a1c5c45c8ccd11b63f6246ec54707320e5c1cd888b1016113c04b88d891b71d8c49e471792fa24fc38b892491b348b42a388b911a2236438bc35f23461c5a45cd25b11e51c5e1cb839d0da2333425dd0d909751b8e49a893d0dfa1d8c38b41178bb60f3c08b86e290eb1d8c4bd482380f6492c00f430d82a20c3447b882310ea13f427b87510b0223b41cc88ab12c6246405888b78106038a455d08711a121d627b84ff0ea222e445b8581073222aa411c8f709fe02cc411925b1149217e1cb839d07361134405888b18021cc2411c8f709ee23ca186c30d0a8e061c4118c990336421c92d8327012e2f6c43a4823861a054441188f282f7043467b922d0c7e04f403b817a9047140c12880831046043467b922d02f604f431f48238ea2151c290c397073a236466686d11112207c46d84ba861b054445285090a0a0c3447943198e7a1cfc372865916410c362af87510ad2151c1ce839b0a420c3418c836d06d20dbc41988830e5e1b3c47488e311ba23549ad835920de211c47680970ede41ec47045219946126c3a8856911b223a42b983dd11861c1446e82fd052222f21dcd3cb083e0ee425f43998c76244a0cccb450e7905460a888c110461f5447b885f11fa18f42a387510332065c04b80b1073221d20ccc63d06b20d740cc88d90a4223ca47ec75111fa23cc29088a5021a236247ec10f114922aea0288aa90bf23dc40383998a8e0e5c1cd90710732217c0ca4399a0e2151c1cb839b0732217e04b80b111da234431d890b0fd50e6683888ed20de157c07987510ad20e64479885f11fa2444243881f0626094444483dd25ee2f42488c39d0736153470c88fd872e0e7449541998abe151ca028199012e21d23b5c3750ed641e2411c8c102a2242441188fd0f2e255247ecb7911c5208e3ea882311fa23dc92b890291fb122c48d48238ebe151c47b86fd11da230c479892117c6236240dca8904fa4f6a22ac66f076505460a888c082af0d7c0cb41519046054422a8c9924b6206c23a854702ad206e23a88fd11f5137e09b813b0c7d11560a8882308aa150428985170a8e411c26f445588aa11d447d810d01e6206c3af875111c61e5c484445591e611d447d845511fa48b447188d90ebe148247ec097016221d61cb839b11c62344476875f122111561cb839d07320e6c43a81950a46025c05888d111da18ec22a88051016208444594070fd61b94073890889bf11d44bc84df1271208e0a884750ac2316c83890470c7a23ec07988e30ebe206e1ce88f305c62362290c54d1241137e1cb839d07361534368852082a3229446087d509be0544403880906b204b483888f311ba23b42af940520de234404b8397108e1dbc5e3848b120520263a8875b125e2422403c1a711c5137e0a887d511820e641ce856709be208c40381a7072e0e6c47988e30abe151c838940520de23b446880970c7611523eac47511f5058e04490e282af15444b7415188ea23ec404839702a232744048151095213441cc8163196613cc0ab8baa82c720240a883990faa055e2a18397073a0e640ab816311fa21a23eaccb308322eaa279c06128b613ca0a8c5430ad60e5c1ce892d0faa206c0a8485f8a860e5c1ce819501e61d4425b885f0b0d202623a8397073623ec46089090ace069c2a188e320e223b44048931089a18ec319891c926311d447d848b125d20261cb839d073220144048821103e137c0a8c151096d24be99c8902925b0e741cd856b106524ae2a684b6923b240c28088d088eb0af423a4913872e0e6c2a891e1151111d648e88c12206244c2c888ed04a21d3423a47d5873a0e643ea4929885e379c24d818b0312249c09e83e52381249e0da801f0786131a490c397073a333448fc6d121b5246e1cb839b123511d631983970736122423a4913873a0e6c489891d110e24242c8910311da154431990bb0a4a156c46081a1030a229492780830ad623dc1ee91330e26109a48ed1251205246e1a385510c661d748f09166922f0a5474e4913a226238a3eac7d51046137a488ca890c76242e445880b08a9241e36787310c6245aa47ec823103a12da47cc061003d23d62ad858a91cf1bf489948e1872e0e741cd8551106620144418455151218cc49048db81e6060a46bc70b09e1234e04180da82ff020c0bf48cf8c66232a290d1850a4123261aa90e887ff0ffc5b548c79f7a35ec0fc8f2a918b2efc4f248bf85a2157c0c383dd117d230e16885730abe061c24d84eb226622fe1f280531bce10d421b80108fab0e6c1ce87d49163187421448af86be02c482d406780ce20ea456d457264d21466d38850914303fc31f424f849e094244fc1ed03fe3ba243ec343284921be2b48aa290bb350c0fc8ef490ab0a343ab8f469057) (q (ReplayFast.packedGroup 6 0x25bc066801e877b126c2b983dd0c3a44cc9e5841f077a1bdc25f9028922318cc9e84337815a092c76183368eeb18dc4d745e78bce069c4b6899f132a0d9c3af8b0f135215a448889931512115c5a288830e0a40cc46183190ee924461af80b1280a065c07189a101be016c48880cd0b6e265a5a2c999133e1d7c4a74b0f868e1d7c1b3857324ae269c14291671716223c32c878325c60e2417f899891f723ec81b494f85fe206a1cec6590739237e1a18b0e90370d1c40d45e792da266c5238a7b168a179c93b8a8506de237c481d405118628cc37291511511237e4b68a7d120624445198a590d870d7c058819701be033406885b68bcf29ec2a2857309a21bf492b88c314fa14145b0851b0a3214742f3835f194e02c40cb80f305c629644a789828bcf29ec54186330e6a237c5198653042a2a241a8827f16b633d4441888b0cb2196c405877f0e9611341b183ab026a1b0c2f34b618dfa115c58f8a3314b20d7c65380b1129e260c0cb4b45968a24ba481c45712061faa5adc35104fe2e2a061c0c30e0224025a2c75b24ae2a0a59fc0d124c126be13f86a8930b4cb436e802082970d340a548b5a09e26bca35485d807200dc45a930683eb21747a38f0103ea354242ec85d04162612599d2bb25e507c60f88048965f00ec1e749afa09e50d2061c3dd018626ba305c7010c152c867618c89049126be1ee85732592284483289ae9603126c8994ad18aba0f042634abf816e2c02312c6250bee1abc34441f1a5963ba40f88f6691af2f04979813f11ad2ae60ae8e54956f17349c54ab1874a2f042134a6b866203c429b41fb83f63ba2514c57525c524a679c8fa503ee3be2227c573089d1c2e2b992e30e1624a412041e983d213b2508c3dd1c450ffe1ff8e791dd607c47b749dfa72a09324eecd3b1e7607e477549db9e763dbc0fd8eea93af3d947a584091a7123767b28f67080e3d2a463c751170d22ce38088b282d7231c46e8d5103fa3c020b4c16902d605d40b68cfc8bc716842f149d39a7605846814193a22a064a4e8d1051382403c34a901493831a4434e90108f6b06243da49bda076092a4dac5730c3a0f7435e86bf279619c40dd499d8ea229523bac99d0a062682326c97f049a1dd432649af9bca1a221f3c3e700ba13c24c2c1f31a61260e2928949235213aa4bfc24d0bb2091a29dc53b262a014a4becbc10bfa4a548424769a09e1c4c2fe93e909e11cce3b4873292f7104c2038d5492eb1d7c4ba497987a210824bac7510eb62d824b7c41f0076109a438c6bd0d76184c0dd46e199ee208a2edc4bf078f0f8c43842cf878e176c16746cd8dc21b324b4c49b09d601ac8a24963874e11a21e2c3f11fa50ee62b983dd0c3a0ee41cc40a9827204f405b8537015102ee32580bb08f211a45ce83c50041257e0c4935492bb269c2828aa092b3149460a4955884e10842e883ce87370f7498a92d30736109a4a8c0632111253e1bc870b06be061c9918e671c3a08644a5c1430282007a20ac20b041a10524a1c9431c4125262928dbc9287476c956464b8c96190c010446da38e11b24a0c4330111237646e88c6927f4adc55846178c2e186c010493d87c61c0427846cd878251ea250c4a10d9924e6a05946a926f04fc6f64929894244ca45fc49b117e51aa05bc13d1251029605280b68bc306ec2f686190bc124d62a18545152524ce3688a929263126c2ae8c38925f1d44542492d890e40da495c677136d24a609c801e924b1d444d449218ea224763ad8aae923714dc19e4919891646ea489c75b150524462b48ccd163e220c2819033121b0c64128490b848e092c2e690269213146417149078ea21d6c4ef466585fa1992481c883138640cc18c48fd860a215247dd0b3105d23de00b800b024902de05b801e91e7169487640fd8e362f1407e872085bb197c10a82dd11051bb61af93e48d5729843688a9c8bcf1bb432e85e70d5523b682988e9a24620da471c65f17d123868318ccc885b075c78e4151885a0542236cdb308d92376108936c91b718cc31a8ad0905b042c05b819481db03b4416459f8e4a428a0a8c1510b3d21360a8884c8ddb054437648d986ae487246ac54d0da21cca468c6d70dba12fa460c35120a122e61db88b08a2f40d49e890cd0a2e2e5a455c291237922961b793f090eb0d94538485f920e1cba403c763100d171e82d82470b8e0a7411d483ba0a6412c43e43d38aee1d1c37a83d290671dc46bf48098c3a20ea403d07d0cea1bd461781bb0bda186435b433983963a9c19c47d58646211a1cec3470eba0a145c5439b8ba209020a8c83302a21f540d288070a9206141ce839b11c62424404856924c6200c44a888d18ca235483d905311a120ce0a887d5034a485c471480991c6213c481480782a21f540d2880911c514562bb851507a62f243a348058f0a4b7436f85df0e364d0c172854b0cd22e743bb46f78e021bdc0104717812e18c460a46e3885e42da290c09b234911d60eb8ee8889f1574494439987ba10bc98940b98ac2061c2178573162a02e429f80cd01a2128c00f415188ea054447d439786be02c40cf415182a22302189c49b162a10bc83f808d216d0c361db948308cd05460a8830d06260e5c45284ff11ee2de44844397900e2292189c30d0a8e05442c18313072e23b456588f30a0609440418520872f) (ReplayFast.packedGroup 6 0x4a5202ac0d500aa267a2efc3ad0676177a2cfc369153501560d380d514f6167c91180548b3f03543ed44358ede0dcc92c87d5171d06661d3842081ab015406a8435133606643ac8761135224ac4d341998332035421a8055133626a42bc859f132618ec5448883111640cc3bf81c30dca2f244d3877309160a2c9d486ac8b3f266c2a288af134e2444441896d206602c41af8ca70386065c29186e50b3e260a457c96d0b3e02c41af88af194e065c2d485b18a46260a21ac0d5086a2de4492443596f2035421a805506e626f44c986530b621fa44c345b1934e09a44468781091626a42b4845706a2151404d8bc703220e9c07984af134219fc26582d10b6126f683d805484eb09d419190f092ff01e4070464d8c3226ea21ac0550ede232421a45e78c7628fa0ccd25500a9035602a80d50e9a497c06a81990af204a406a8bdf00aa2e3c3a681b9086b15cc33c920d0d7a1aec21a86190ca903560d380d48267085c3f940d592fe2f7c0cc805514d203540998a8324aa122c2a28a8524ee161c284850502e629e453e849b269e2964148857307ba179a099c0d50332151402a892b24ee26f4099858681ab25fc0cc8a6917be015441f903317ae495402a8a8524ee0db439e873f0dca19645db88c3138629f42b980d31506122c5e98b1f06be085c05880d514b219340cb83e50b6d2f5e4958a8524ee20fc8198a6906da1cfc32c80d3246526f602a8487137a29e24bfc1a7033201545ef8bd70b3e194c92a8a830c66122c2bc882b8ee6405a2cfc377030e0d7c10b80b1075a1fcc2d381970002010c06787b5105504ce282813283730ddc0c3835f042e02c482d897f0b3e06ec0dc92c097cb032c067801e8b8f034c2d3c377030e0d7c10b80b10b8e169a497c75f125d2f7e0cc896c97b32a244f04133826629f25ebcbc900a92f4e22b8a329793034c33c80e101be2edc939803501090ef61bb83bc833301541b987e903312ede06992c897570d64a4290fb0c7d2e3e0698679246526f60698679259106665bc89bd124226f45bc80550af2068c4fb89f50ad2122c319907b0ca625843f58457110605c40b385090a0a056c0b9903304a227bc24d8b8f13ce0db40cc4b8f9cbe35347038e4300fe449a5adc1a313ed26f63b78055238626f259fc48b08ad26f61b9899181a619e448ed27d121b037c0708035017d23261b983bd842e496202ac3bd16f201523edc99f034627b23dfc2910a3a4d122ccc63709161ce43df91a484bb0dac2cc405580aa1f6c12e8a4a8fb7015454d459983ae4fea12ec25d00aa267a12ec751077a01540d189ed0ad22e3c54c882f112a226c81a880d1532151c1348a37280a2a4c28285870fb62a1a02ac59914aa16644ca83bd0b32068c4f18359171e294c3aa848b0ad2151431980550ca628b41348457111605c412e850510162934a4290fb012e18fc229807908562edc46440558b320ef40d189e306b22e3c5298755280a482c5268a450cca015452145998b3226a43a8856917a216645c789a68fb70f741ac8ca70162038c5088593032a01e401b80cd222a16dc0e889bc80ab02c40ca8ca70a4e4c8c6d781050fd2015419591f1167e007a2cccb8f121a24745c7890d132216641de47398a8a20343ed92128b332abc24585450c660b045208b69042a2d6c13f888b0cb21ef44058837012e52148378aa30a4e141422b851b089a0ea498a825085832abc1ac80b1280a06549058a770e7236bc16092b70b3216ac0f1895d85064c42486c7510ad226442a283bd121a122c417865f112e226444d87cd0efe20343ba85870a0a056c0b9895d14722d149a7834d145d25761b78359194e02c4a02920b0a4606545378983168a1b9482f490d86de15a44c88b8f12ba2d84441888d2066203439e86e511862a84496890c92bb2e3c1de899106b202c4a02920b032a2a844ae8a750cca29946d782c1256e01542cc85ab03c60c0c7d94991971e2eac48389a90ad22f244c88bd189162f3e3198046979315a44d3835316892efe245865f16b52ef61a68b449757068c4fa89f7091618cc3aa8569008d2e760d189e2972f140c58f4b8f909e0ef25c3c1bf17b92dfe24385868e732a8c533866514ed16f62b485bd0e712dd63ad8b7e8bc326d499682cf10e219c42f04b6b86ae482a5b4ca8914812d865448a3e84bb26542848a4884b70d4c5b0425984b209746e3825b1b812d9e78b81f31f492d861a689e483d307a427546d386de265212ccf6b1e3609646ec43bd877a1b4c0d3899e950f2a642468a86968b1d3c9f941938d66064a4bec97d0ed10f9e38083e6938306249e2483b8eba20ea186c55d06190ef621c83bc92231d74488496f8d422702464c187278d099613f8264900b1d8c40248bd86e2232224ec7250939205627d8814825325d409444f3883213ca22ac76308a919ae1aa91ac8bcf0db445e4235868608d2023c36f008d177e1ad866a877b179c24382510bce1b4c0d3848b134e16041ee861d12de109c1de841f00f20f3c2ef85a1215a0ffa597c6710e020f8c8b84b0f86ce0da452a49af815a038a369ca7b0bce1b4c481c48704a11b4e2f3857d0b0a25b41ee89af14f6291c542848b06de2a0c18c89030c3a4b6444a841f206a39845978a890bae1b4c51949af8ae60f749e586fd11ce19cc8ba890109464c54031867b0c2e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x122425a473781a2037218ec2910fae0c7439b87cd2379304e10b8acc98230d1c17c851728b9303e17f87e4981b0c148f1493981a2007a3a1c6f1281615cc3a189388fcb0da43f24c0b827e0602602c0b71279300e00981809803038c5ffc181011a060a26fd25b021e137c0be4bfd860a17e25fcc2f927652fde17f8a7297e70de49dd4bf185fe478a1c2c387070a3cfa5f6c077003d2f9e14a93729793025c5e4825097c3025c9164bdf85f229ca5ebc54b113b020c44e406f81a201ba5e9c379213a387494b874a979312249634bb78202044400f4219843247c2585c8090d7908ce1199113134920d641a880b161510f697b843d23d108ce4d2912504650eb631d83ad15112d6e5ee82af05c50eb68be888a846726941d682328a430d4c2b58b44875b269c4cd899f0eba0d1c8e7863322ce220c44690330f0214842b79045130e26a44d08b5b132a034c29c80df01c2025c0569153132e0eb44cc8c71134644bc5088e2317570f940424b5b86d20d1c3ae9167110640cc142865f25fa46ec39d89a309121b9489793df04a114861a3875d22ce223c3c18acf133247ec4ca828505fe433a119c99f134e266c31989a50a4215441a3875d1222222c44687bd0f022d6c4c98995130e0a2c04d8191046a08cc07981bd055e034c4cb82cd0dae1b74299887896b70af44d2470f84a212243874521934e266c3198551068e244444587bd057a264c2908986969719dc60686fb25050ef61de8b8e9387155c26446478c32191c35f49bd897e21c231fc35d216a041431f90f893073f5480284091add25fe21485fb084122a62a889108fb71d7c3ad8b4a8f9f1f3c12e47b582c61dd41b0c3610cd614023bac1a714f50d861b0850102c601540d38a9514ba29ec3b58a99102a2a4ca029485146e19be04b86118c6a09a489188848a03058c54d8163034e140453d4505a0c609a2280c1630ea215a402a87db152a10fc5368c71174604b4375889714ba1df46519057152512e65cf824a86c31f6c0b1c1630ebe0d8200ec03d00390d860b1836109721404489837502c61d3483c450186c2058c0d1875b13e913fe3ad8aa689730d84490816286c301540b183610a0a184433784ff0ed61d342c284b90292140472a466f8ed629fa308c3610a0a1dac0b1805514fe47340a4850114b229a417e85851c7d169e83e86750aee40a417286190d7914161b0933912d914060968a6889730a541bc86ff181a1ab2239c27b268d0d86427892f02c7069c0b14303850e28fa0efca53051628b20e9c66f0041058e02a81d303be29fc27f856702c62f4c2458a830cea29fc27f876321520524534812d1cb1077e0b1866b00aa058c0ef856709fe0c0c99c836108e6121c245825114ca20545508761175511ce27f940886c315145178361147d0c3e24591b086074ce418741df8cd628ec197876b154e18dc245865315122224446881f03be1424282817104a22a745d5876700f236020efc80d0a8a161c39c8519012e0654a4280f3153a1aac25c41d388e6140402a816312da328c6a5854514fe159c0e98a830916161c41f88410f9640d48fd81df0605074e02a816312da29fc653852303a6291c2d38a69029204b43b182e917c11406239896d00aa501452c8a7f102a29f2239c16300aa19ac3cb8501061d0d8624591b1274d0c3e0d18545065e27d42b384ff091646c4239430394d204b45238a8322ce0c3c1b5830283a71c8c1bd904d042e0d6c0e991d701961b0401187791411077e0b183790e460d6c14a8187067a08641b086150b8a0b1c94a81df0b6d0d8605883790e460d6c14a8187067a086495c81c906c2387484e929503be180c2db929f0e95169e97c816286370d5c3b3884682c7069c0b1419f8abe02c41af819e856f0d0414381bf26ee0c6c15b41258f6a0492181c30311510b061ac921c82c7058c30885a7150a151402a9471155e122c55484ff0b0e210481a82c120f62da2160d4710a8a2abc2458aa909fe161c420903514aa0b045b445a782c601543ba85a70ad21514541848b14fe13fc2c38a69263a20fa2d3c7750c22058c02a85690a8a2a0c2458a7f09fe161c41f9033105e291c06985a717a5221614488848eeb18440b1897f0ad2151402a898309161dd427f8587107e40cc4178c71148a41ec22b8a308eeb01544c183590eea43c45274775891615a42a2882f0cbe226444d877f101a1dd42c38a3b0a0a501454e498394ea2a9c63886eb174604b444b8a650efa328c5fd8aa092ff10fc30848af86060a0c71947598eb22102308c61116b51d6681a88ce8c230154a388163065e25b42a284ff034627d42458587107e210481990350eb2397c239c25b22cd0cbe0d189f082c70154427892b14fe49ec5428163065e121c12880d30cf225fc30e876101c2037c75e86b9146650b4004809f0c2206fc52c432f89fe15142c3883f206622bc5e9416389fe291c4bf8a3306de2f4c544848711060944819861d0ec21cfc32c83a1130603340b18a7d102a29641ae85b703ca035c0cb4163819a061c2af8163065e18fc06b8327093e11cc213498388fe2f046e4497f86be02c4a028729032e29f406880cd102a16dc52c492b909e25b2457c7ff037225da0cfcc7b033e041c3ea80890a6e47c23eac0d100f203723b0c0d112fd1d6663889e68d5b1c7c17882ef0c26) (ReplayFast.packedGroup 6 0x5eca0e46718ec610bc5a686750aee41f461780d108f61bd4404867084c3085413d82608ce306bc35b449d8ac207bc0599264877315cc24e833b089d08e6054823907721d7c53f43b9a4ae24ba11cc239015215e49968c8d19ee24c436683b904a21b844688671097e2f140d786191666079403b84c10c5e4da2370c57319ee45b493980cd176e0b440c146cd816a22dc64245439472140c51a44558ec611521cdc5490a8627ba054c0a905b71d7c48940a981522a9c05483c705b629fc54a8545073618cc48881a5111627c43de8c61245a494451d439b8f6a268a16dc0a9047329fc5f180c9834a27c2054c0a9150608e406442d180fa007a064c05502f6032211cc0a915062f8c064c1a513e902a61e380c901520154142932d0a8e08e40d2941d09160d1c31989112376222c44689f7101620341cc82510a9627bc81b851b0f9908e60bd805481530d9c2bc81a517c6323467b893113de0eec1288347091a140c661900d1f461dcc37e89170152402c4f385c103920b5446641c984d2278207ec98720a6264a064c0fd078d02ee2b98cf7265a0f7406180830176109c06892d30192185c0118e61161a430a0e2c5cf0e3902ee1ee80c30106108406880cd1cc22edc16640a9a65a33dc0e2835b01761a0433d8241130a192c0e492a7015208e205dc0b5043210bc60c92732626007c1f180ba838b1bf43918573265a1b7c24d82d117b607144b486cd17de008207ed32d01fa015453d817b0c6627a446588831116223481987bd105e305c5428a330dfa245c534839904a2152c53e850305b50e66473853507350b6e2458739012e0b6a07ec57917c632344f483990ee62a144178895206a414c8208a330d9e02d495382190dc203f21ccc42f0af232344988a7d17c627a499686fd122e29a41cd8251091a140c1cc80b505b708647d18da52016063c16d8e0f1caa04f45db439997c627a42bc8c8d0e1228cc10a826910d6222c32c87bd18320e649398837019a09445db818f0a06383a1ddc3dd01062c5421080d1019a0eea4cec31314f91fae2b9923a8e131c24142827d147d1c26541827f14650f1e0ca8a42833302d445b41958e121fac335899d14aa213c529819518c22dac4f18a450332293c6388895206a232c4678631240e292a0ccc355205e0ca48db8a4d0cd629545b58a4506da31844f1884f14a615a499681991496322c441888d206620344968319149106661b680b51b5e18c432588cb110640cc39f86590ae60f1a0cac7eb109e294c3358a550ad226742a38967145a29341a8863504d2220c444888b111a208440f880b0f0206544f18ab11492020c5e485f30302293c079812b09ee126443484b707a206625e4c5f301e6064404d8c0314952ac62818c9a832b213c5298acb021a065452585f317911fae5588a4714aa06944f18c61159605ec5f38a2d1496293c3f58a44967f1d6c59f4ab1948e06943af89e318923184565817b149a28b45258a4f09ee159c22b848b090e294c5248675246111ae30e8ab08117022c0a842398dfa13c438e8239129211ac23293351d690eee1dd801e8737020c1cd445588aa30ac1d986691309326e2a38269192b12348d84c91a05e0ca41aa93709807020c2f98b150222033460147099922290a05cc0b90e11324664a8c910cd6267264acc91132a0d845f18b9c992332443af8a46992326543da8c8f8af232365f182d2861f0c3c4674c8b8eb6233a644c4c11b560e9214bc563052d321e13f8c8696fb13f42c345bd8dd616f229dc1d71e4d0c4e5ed805306262df224ecbdb093a14ea643c5690cbe18dc9144c85816a1924a218b6e9907020c96c449d8ce210bc24e84bf035e0f049a04c81868609f49a34c0f8502303a3f5c7eb20c623c263fc6f9272131f68d8891097a71bfc5e94bbb816a19245dd8b6e98e7194c73e40a7a7a618f460d80ff0642446405342ab8aaa0d2404d8c731512220c44681350f020aaa138c9bb04e10b160c182c50e41249e2ae892698f319b4610862e98e718ec04d935f151131be1ac93ec95fb2bf4738860d1b563b7c1d24c6da6a208c2448cccd0da203ec4484c6b8696085482981bf0c6a4682634c0f30be5319ea00849d0c95318e3de888b20a53176217855d2142442c3634c57826e4e82186c3b7061a42da60ad1f11272036a186c43108d24d8c18642a5842a18d415482a5044a30523dcc3a70d8d029e00f80cb014d1cb62b080b885531ee4154872c92b7256c46f472d8e5a08c262ac5170fbd0196032847e98a70c8489d4c4d829e0b4a4c1c0b105a50a863b182a105ca41f24bdcc4d12f6260a626c401081a103c6ac4c4b9ade507c1fd8d60988f47c400f4c41947a06fc5314c3d80fe01e400f4c3b8432007a5aecb5d18730a341408af896bb2bbc1418b5c986f002c08f4c3581a614cc13944f58ae602dc27a4c319d0e074403e818280df33dc0378077004501be0508cf7016e4bcc0378022985b01a40c0422f8fbe1eec1174c29a6c205e21d1c6790745309e81e825c984b028c0da4c23819649f2610c29b0206474a4afc95f0c5d307e8958dab01b122964528894983b01aca134c17869e48da60ac27f1d752bf679e8f2f1ce123961e18466845f4ddc38b822e8faf15dc06987d680eb0fac03a40b98ae602cc0c3842f017223923ebc68722d91f362448afc896b)) (q (ReplayFast.packedGroup 6 0x22c453815112ce13842819255019e0322035c0cb0116020c4b3808117a2060c0c084e1019204040a684f700d201ac69487771bd61092149ca69034a279a067c5671935032e2bc808b114e08744b384e105260a5449b9119019213dc06581e5012a2edc5d980ce8527022c4b384e1043a15e445380cb04a2140c14980c919ee033c0f240cb810649b406541c183822a12270c9ef034a29f2149c251043a098444d880d0b0e12345c7815084c325dc0d28c3e84bb34a411bc581103108762b49277038306944fb40cb8106060c06580e082a327d40d28a828193032453f40cb81962eda040c1110102060a045c2a30116455c07e40998f6a0872045cc911cbe259c427866b0546455c0238567032a0d542708351042a026447f89f5155e2a8453a818506de31c45e48499046e225444c889b0cc6198440190350fa61f14465829304c218e40454099842a0d442b38269051e220c445888d20661f0c3de93fd11d627dc4828a77154607040c28c1701320dac12e8499026a197432d880305260542270c567147e29045188a3927fa1bac27b8499112e12cc3be8251122213823d0c4fd16fd0b16041861d058a1e820f2d41d049e115a048c57905a60444080809100ee2b542dc80cd23e24a3c21788d110963af4233409183ca036c60a8091019a004c195944088170a544b382cb058e30a44688e290cda04ec45d8ad5101207942054c7d8af20b4c235c08308d5033e04a8931019e18bc86a801e98bb062424f848298931f846404485907a121261dc9e1193228ca615c269184f2d8454c4c0580ee28849b049858ec64922341caa109ee2a9a33ec6770ec61aea298d32d0dfa26dc341867d0a622614601d36b0e392fb630e8083275524de382893697a34cb437e89b7255614c25bac75f1335087610e89a9263e2662545c9a109ee268a10ec99f1512264a04ac21d019610cc0518094924b30f407080e3019e18ba3bcc0d316291a761db841e8d230fe47fc416b8b9e4a22048c16b1bd6024221ed301087a1a4434a901a887b407c34e901c820b085c1ad877881fb011c1e380fd020904b62db819681fb04b407e884f134d03f633589a9124a4bf444a889b206a203421e898701fa233c4cf40fd930e03f446589cb816a18c46d7443d8cd624942b38ca320e226842a3899f09ee469a082c12d12da328c2b389a109ee12642bc8c8d0a8e266c4cf896d194626841ae843d132602c40cb828101e604144e584870e52038c12880cd1879272e1a3875f0b0e210440e9035096e50fc398443d868e1d7c13e83ad08ae317c21e48af8ebe122c63e412d93962a2c096884f0b8104b64e58a8b0cd6068c4fb875109a24bf444a903503922dac0a489e7025a22ba545c9cb0cd641c428049cb834e15e4646816314f51c362d285a10e1923962ae842f01a2033431788e5003d120e391857709051d565508269147113a63af875b139508e619789a2808f08e442780bb0472011c1e341c78182037a06acc5d0901011e5538047152a13a406a8a3b18c240bc4f8837517da2aa206acb7513e2026c1474047954e41c44f881a31346071c06a80b51b5e22dc817863115160dd42469471008e2aa20e3c74d0eaa48941ba8aa881ab28ec83889f120a6220c819882f0cd62aa205dc239078e071c427843901aa0d54601920b07160ca41958375256e46dc9998b3317a22a8453a81d7017609441d485031e0d2f4621c80d507260d541c5837524162ccc0bd874d17a2122c4678883206620bc53b8475850611d25e8c9f713ea15a45e84c03887203540bd835516f224845df8bef046e0dac1b792bb14ed2fbe51f8a4117db0d4c5d7c569168908de0c289210a8a085404d834f051e2d844468781175e2a241a8863b046d2f8649e861e977f27844fb8bbf13e92f6e06880cd05a12f165d4825096eb2f841474acb8ea22dd2498c0e101be01dc317491182562ea2463c4bf0de90c463ad88c6838f08e41e38311038e213c1aa8a9916f22a6c4178755112a40d41348a3724163184536838b13da075c194832b20820a0c59991b7256e3bac5499333266d071e67b835512220d549968931016a36bc1c5864b0656091c0e38219180924c65bc892112622b2c6018251178a28fc550850325762ccc53a827b03ae3baa5e4c36f184e0b7a5e2c8fb091a2f142b4882f112a226c81a880d20a640dc51c4bc5891a290413f8b4d8c1e1dee3bd826891f712344fb89ef0ad223ea4a7c0b501c60864489c07d17d924461c9838b0656079403e8077003e23a631791f090d717cc04188b701c202340c047cd839227d2188c239078e213c18846f58d761af430981ae862301542a38b7920e2170484d875b105e197c1b78895113240d43e282690b6a02d45b58daf0c621cc44658283062248d44f346e1812e0a3a2e0c9a7034627d2147c21504fe23a41344239878e08e40378a7f051e13a40d289f118c248b451d80970ebe0eb2274c16313450a3e11c806f152908de441888b026a1ef414792a5046d01be11c80a9078e13a43af84e90dc201bc02a817b257606942e0894f13cd13a622a892f0dea1b82037c05509d24aec67b806e8deb015467b817b257613a44f485e100de28ca2f0c353013618ec544888b0f7a494a037c5e103ca01f403b806f187513a636f854b022a1874041817f256a13a421346e180aa) (ReplayFast.packedGroup 6 0x5440698a470e1231aa1bdc7631d9d0a8630e943c851f01444f44231826e3082028c1a500a104c65328a67105e0f1a028c05113da018c4f289e10262278c0e4c21504fa2e1a098c0d3002902462bb848b073a2fca028c05101220702028c05101cb495c33840918af2229c031801506d2034c4f1827d019a03442638547060a17e430289ef0d9e06d41e188e480a300540608151012208743eb805113c502462bc88a702a20a2c00a80c101a6278c10a88e313ee01462bb8579114e08541b3828b00c6131c0e488830c6a1f0c6089121052619645f9401581ca024411780150af2229c03184c700a2507409889e9150a291c0c2836f051d00560288015012104c604880e5026208be33a8ebd035a1d8c150861924fe1ada098c22f161e04c40318579114e131c0d2941d06862bac4f18305037e0e243f08230845f024409880158fda0e8c33c890d08fe005421b860920d504c609880e50aba018c2bc88a7098e06941a189e315d6085418281bf045e237a098c09101ca038406f807718f22e3a048c1310122291c54186e1146502460488581026227a42a48a831466018c52c865b283a18dc04d837b084a114c21586870aee1202212d41d013618dc40787c111090dee0988a331506024432d941d0c6e16042bc8653105502460988a83146602443708a46812304c44f48a8314660244a0e86370916026c39c888d04d102463eb8131150628cc10e809102622a0c0728425012a020c1db88d308420f841bd442580c60944246865c8317062c212437b8c5e127c1bd437986f21bfc8af466d94b613f4530413182a204c4a0e8579114e0a2c0d28063098e19b41cf87c50fbd19b618b8b86826304c432dc5810cd90dee83f83e1036904c607280630af2229c26381a502a204c4a0e837b13c62efc23983670a3a159c0648b9305260a4417c895a86f750742458063098e15e4453837b04a2234c895941086f715e4453828b06f6032432d92550439196ea0e84738a8a22ba1bdd41d091615e445386370a8a159c2c38787108504c62a381a502a204c44f185790dc2229a098c063098e039409887ed04a104c61f580530262113c0644131891a159c239858681cb0144a0e8063098e15e4453837b0f75014603184c70af2229c32e93f9037e01442c08e8f1cf101462c08dbb029e094c07089310012039409c84d11c4a1e6c028879d0261166618286c883bf1c240ef437b80c615e445384c709c2196ca0e837b0af613dc28185810192094404185990c3a10a464994108b3306942bc88a702a216644f18bbf0dfa24022ccc6370516495496481c10cb20da4433437b8cb613841cd8579114e069403184c706f6196ca0e839b0af2229c1a181a502a21df44f18599012e037a3bec15109161f4c2c385670efa08723e9c1a510821f1681a8bd88cb7018c32d85810cb9196e2bc88a700c6131c9fc8305037e3a32239c65b0fae0702118c27b042a11cc11880970892036c6d580488f7727a482484e086f71eec1bd89e304fa0d9c5fe437b86f619dc48e47bb80c6131c2bc88a7069250740d2821d0f8a278c13e8215060a06fc46f87df0fc61eec4068473046211242c347c5843a1fb4127858703820da410e883f20661cfc32c9233121a0ddc611477da4aa0322370c6e101bd19b6031865c8cc727a48a984e08cbb131c2bc88a727f2504232dc369109218e63c1839e898f131c52c44dda7de0ddc62b801e898f06944f244258aba14fc21989268817043c2af912d098e1b6ca3243ed8c662b0a1e1c49f0339044e08983c309950cd627e8c9a858b08540c282aa851f0854155426389fa12ca0f2c0f305c506565ad881a81970be43f2408b89ee0cd2031c54700c6022c2bc80cb0f6a01540ca89931346267c169856719462a2c15180fd08ae121c12880d30cf21d8475e863e832b018c06580550f6a022c2bc8993134e268c4cf82d30916159c6518a8b08ad032e031808b191d018e031922d0156027c065410d8ace2ac2067c6350469032e086835d180a5152040ca33146e22bc51f406b94fe2a9c4578a9480c70204031837925da022c151806b008e032c2b38579114e0544067808b0af2229c151806b032a05441478179812e22da031c081054601ac02384d100c619c40bc808b054601ac02380cb0ace15e40f288a682f3018c040808b054601ac02380cb0ec60b12031c08b054601ac02380cb0ace15e4453815100c6033e64d825080c7022c0a882a300d6011c26881950af2229c0418181030604040a680630dc2234a048cb3f2839020604582a300d6011c065856709a206542bc88a70382020412884b302a2033c0f2817900ee01f4048840b02fa0c8c09b866d188d0246080862f012105e60c081830cda0242067c08b054601ac023856701960704040825109a215e4453829304c21bac44a88971136207481a877d101a161c4b384e109322fec49d84dd02561b3c1f683f7096e03cc0bc82cd00fa38a46f581cf0e1a3f9a040c08b038201ac0408c7d01060a8c035819506de022c02385670af2229c10a81510e12319432f8c8717d22264a0e80c10f8a234c13180a30cda07540bc8b99176d032e27b896709c102060408083054601ac02384d125b2060c60e81808103022c151806b008e098444a90350af2229c134815080d7032c8c580cb233601ac12880cb0af2))) (q (q (ReplayFast.packedGroup 6 0xc0c54488890f9209442438a5908ae13f45a7810f09be438c5938097178e05fc1d391868607159c53f42e389fa115a13cc08115122234406888b101618ec11b806b00c6045c12880830c3a10a41d38c9304f20b8c2c0941085c71514634826084f3020c58284f7054108de00a828f046e033c03580810c76018c13c8b0916a61b445448889111622343e4880b101a045c1288083181605fc5954279802a0a3c11b80cf00d6020431d865300c615e42458a8911162234405880d05c6045c13c42e396062a2444587bd06a2122c31d8579037e0a244758b8b15da19644db882a84f309e41284237851e194c00a808100d6018c11b810f09be438c04b912b060618ec1718b0916560bec0df8e9085c7159c1718b3e86072c143088b58846f01ac53f806b14fa159c035808109ee2cfc541417f869206fc1ce408180d60a3c53d406b80d6020411b8bed051e28dc2a28063145e0054128848702fe28e42a186d1199a2e5c1d488890a32461211bc08100d6018c5178341051e28dc2bc8a3f0ca618cc245916711162234405880d046e09e6415825f8aea0f749e58398846f0a3c51b801504a2045c0bf8a38810301ac00a8063145e28ec04082370fba1f7c8199035199a097c51c86cf09be066c8968a31063e14b44788a410ec647fa11bc06b1476020403182790106187496c842919261fb415087d1046d09e6040856700d600540318a2f06820a3c51b854504a2121c27e8b970b0e28e441f8841021e137c8719033206a28c420588f107c214b45b4898515d502062b3806b002a018c5178341051e28dc2a28a3f0102459c27b888f14721e0c26f8a31051a0f82055c077172101ae0318015051e01ac0558279015615141a1863b060a0a1c0df91e3062e2f7215cc91f151109e62a28a890c76222c446880b101a09e40418181068604fc52b8365050e2fc213cc251022e297c0bfc10f0936102c8714117890e15141d4892d0a361132055c28f002a018c03580ab019f043c71090e30082027c4a180b702fd02ae52e8a93084a22243e486d106860a1c0df830505720c542fc406b802a02ac035810f051e018c0678a9514c2137c544819b21c621d4538888f063e0c8c04b82f90f060eb443e8a4f022e2a9a067c01500d6066c18f80ab25da09e400a806b021e438c04b80cf06f20eb45294279802a01ac08790e3012e066c191831f0156033c13c84df022e0de45b08a750c760be4181823486f30054035810f0ace033c245845705c713f41dc4279821e066c871831f0646025c26f83ad078e166c06986870df609e49818182819f0a3c0318a5d002a02ac035810f0336438c26f831f0646025c53682f9019e06fc08b8a4b1892237a08bc7631695033e54c8c2b0516033a035c28f126a02ac00a806306f62a54a1886ab05c615f42c0848700d609443b1861d0106408408b902285c7018c147837b126a2984212888b101650c454a8a9d06f2146c28c857b089a0b8c1d480f3077317cc128437980c60a3c1bd8015015610944478783111a2034445877f0d5650c454a8a9d125a094404183790ec6187480c9017022f10a4477811686f350c40318a6106862a9c14586a907c219641bc8a7086f702ac1dc828f0686018c21d876306f6160427b84fd14be0944212863b01061874445888f08524a844058783074e324c53784510092089c1f0437b8ec6018ca04848704a2020c96c861d1af210a49508c9306f61bc42d7443b81560ee41a1828f00c610ec2c084f70d06297c14584251716223c32c878307c20de4537443b851e194c1dc8567126a018c22b848b15422d8453286d10c7612644418889103e337c21d43e186ca504a1dcc567051e0d0c0318a5d152613dc212808b0da22c7c44480f30f92070c3b181bf17f249ac53641c38be62a1a065c083229d02ae00a828f00c60ee4055810f21c6025c0cd8323063e137c06583ad1512220c81981c324b2293a0e1d25914aa23c452240cb8686297454a8a9b14da0a1c06540ab851e24d400a806308a61094441903309c2025c055809f07c22a4c5518a9d075a070c4788a4d0dca137453743e187720054a38828f00c612f412880830c3a109c1f088a10305138649a947109c2094425e8a930f422a7225ec92d0979138604188d3019a060c0c0810b002512f652e859f0da20a1c182860488a7210481a84259512097c4998a5c8773005414785790772043c87187730ca602ac04f8c2b110640cc04b842515322abc55383ad038623c452986e509ba29d2212c6352042160480b43b9a8e20a3c2bc87730ca6114c1dc842488a72a4c9158aa0884b194c49a842515321a0c31d9020884b194c21285810c6a4082212c58709ee236c80b43b9926a0d0c1dc43c38c3a3ae21dcc841206a01421cec2fb27650a3e03d801484c31b4466690d9097907065268ccd078d03265338bfd154501ee60d83230c7a03fc9e980b318b647c460a807b0939014603182690e5e1d543688a64802b005406980c9051e01442bc88a7283a178452340c9802a034c1ce828f030a01440318579114e131c52383c30aba0ee447280c90462317414981c1114a09821e1c579114e00540698051051e291c10a834f00c6131c2a484e101f633343688889111a207c3c08663012e197474781bf0b0231b425e863112c50e761478051002a018c2bc88a7098e) (ReplayFast.packedGroup 6 0x3405a8e63205a151c4fb815113c620bc44a881d206a4f44318940108d2231447d89ef074e011c4f5849909ee31a425b42618a9a0982087c567021d0aae3ad8c9a85530d2c44842a78ec6169a150c54d24210a3e1a083e0819f316c067427597764fe2134c55d18b9041605681048177134405d423781a21faa10cc14f06c107661e38ae281fb0a8c07e40478546011a0d4c14f0a01058e0a787b4824f10e40b1411381420862055c74f237501ae1be891a802b280c28189fe801b21ac00a884f04a20054006812700d600540068c990156044c4f08a37148228fc4678bef090e15a4441888d145a40cc40680d30b0e06a427e865914761cfc0e1836d1461044e2a4854513f102ae0358015001a07640318a2f0aba213c51f8127085e02ac5208053146a15a4227848d147613f44128fa30d9e0ac408993e7009102ae1db85f30dc602ac61241d980d60054006837f187506a61b9827482f32144024414d8c1e41a2035c14d00d504c64f2874113c504be2b3833481ab239449840cb885e157462e88e501a901ae035801506ea032c006406b80d604c40df800d002a32644fa8185155e05e4529836f042a0aac54c855d0a8e018c061812f04f606fc10a818506923a341548717054d05e60358131037e005455780630726030c09781bf0ad239e4746820b041a0bec68b8ec514ea020c03e8713051e137404a8a98826301ac03180c302f2160403180c300d606fc1448e71026209440418d1104221dea0bcc1bf051239e2098c289169901ae00a800d00d6049e1ba80cb8ece1452035c06314ca09a444190330c6a299c0988569019600541b98063001a32641c58321064601ac52b81c3223219b404186230b86072c04a86530f3101ae1b6806b05bd032e64d80cb04a100360068127147100f601e90f0824f049c0a6c84f0029049e0068a3f024e00548388a3706b2018c517879721e2290451685691779049e006801500c628bc4f080fb06960614666808b110628ec81981c316f228c4520829106da15a49fe813505be06a4516410d92122c7a085c10b1b2a08ac0ec410b9d8e13947b840c39f0636ac0c1400d802a213c00640518da218ec0df8732801b01445508015001a1e5c028886f20e20d64878812680a3018c00a800d0f2e0d64878810d029a020c0288aaf0ad217cc08580ff01e641c4329854714ca1a0c54c8a53184e0d244118c0b0c7608541b78883013e29d4819906f0522484439e85250a4604d416c88b51885014608684f7002a0034838879706b243c40a685f301fe042c0bc83490106151c02888832066030c4178a4f1046302c04f8a4520de0db429382df0cb24c52061c0c3155105e603181788187208c06680c282f30f1c13f8a5d14ce0d4448c414d821a52345508015001a1e5c086907106b243c4a46886f024f049c1a4886f15262a8c5a28a4c824f018c1d88b1116360f1c24586ca807b0c8c0a6400d82f200f41a48015054206140068aa10eaa220c8198b7903862a8c537882f05220db4526813503520b7a035c6590299003601e82a101f60e6c0bc8015038600343fa8a74801b00540bc8b79073600f40e1810d0a06094404185f300c6060409c8127008608dc006806b124a194c31a879885430e6c0bc803d021a00544f78503038627ac2f989e701e61fd20bcc015242e00f41a4839b021a01444468781110640cc3418635002a018c0bc8a9d154613f497e88f104a2293453780830be60dcc8788181280614e419381370dde22da0bcc17f0a06454c0bc825082ff27c427b89ee807b04340318a5f0a0613dc52d8a610be62ea409c803c821b00540868b79002a213c0bf428f9206115a0bfc10d002a05fc83886532446018c63792bb16660a3c0df8ec71d1a18d417d8a74851f194c1d8858d1f61070e605813f0e0a2c6456c83710d2e020c03e8c5725be429a0bfc1c30a8e043400a817f257608dc035c349037e01ac14782a10d4e2912150c185037e0d2417d93d911222932035c9f513c601ac4f3417f8a8e0dcc878886b064209442bf82370ad205fc1a481bf19360a3e5508a7505f6224211bc9f7154629dc07d87f48387018c5328a670ad2326c4358a5a83531964109814d81a645fa095c56909660942086c015109e0534086812b002a1e5c0c6854506fe053ca38922315122cfc4418aaf154e23fc5508a53206612640d4836f0e7a0b7c15c87af0dce1ba433083ab10990536031812b14c2159c59f8a64825700544278015025641c40318a5d15262a54045856701e6070c58f412b802a213c086c015242e0534031810d04a217cc0418181026e00f6093803d116d043611b854700c627945308a5f021a0d3c24c80510be6020c441888901e60604410881f096e04ac1d3897910d105362a38063029a04341a4825100a2222440f828f0a32159c4f88a9d0d56153a147c17f19360a3a11bd47102fe08dc147caa7154209e607d808a846f51c464d417f93ea2ac44f7410d94c2297c532810d14b505362f9808328060604074814c80d7197c5e4401580d60054519410f890e0b8a040c0831161005600a828f021e033c0358a7d021e08dc0408a890c76222c446880b101a045c5f68250821f08dc00a808100d6018c544863b1116202c13c810f0106187421483a7192605fc2c0804908a2025c92d81bf160505fe04182a0821f)) (q (ReplayFast.packedGroup 6 0x2c8419482cf01b2087603b9203036a132c36d8c3112e50366012884f001a0aec08980030a9206040c185c301e6034409e80d9012e0d4c0c7819110821eac2c3888f09fa232c55386331529063e81a87a306a6232c0c88631012e36ba086c10d077504162a4830e815315dc05a855d280209a4622864311ca0b948b686810482319c199938e804b003401280a9004a034c3f682d1001a29ec01291fb24ee0ef4541800314f2041453e81178eb224b2082c2d1001a29e401283bd150629ec24591fb24ee2a140018549119e220c4469033101a161c27e8a7f174a29a41b68104804b00340898003031a009405a842f05a222dc071811700ee01f42b2821d060602dc00f86fd0e0e25244e04117801a0b4401281170d9a2a0c53e8a470006152453c8503057212341498a59150a15dc5e992f108ea29a208bc003001a00941688353016a4ca42a486e328020c4c53c82570c6229fc1818a830e6213f464a4025800615241688a4714f60094541848b0c66233c441888b111a40cc405880d105e2a140c78a7d022e29e412f8a7f0606116a0c7c2d1001a291c0128a8314f6000c4678883206620bc5428577111a2034319848b06a6044c2a4818504ba152c1278a590b0e1ce4181818f174a136c24d8a69116a04f410f836b052237e43628dfe84bb044c04187610b85093e0898a7909fa29fc26d8115816e02b486a402585a200340128a7d000629ec5238807150a49dc1b7811514b2011c27b818d08d629ec0068a79049e03fc1d48fd2822b03ec666808b1106223453f9033101a0c644968a78804b0b440128bd714b100961518025010622c496c8db317820972012c00d05a2000c0c68a47100e49dc54281130a9229e412780250b0e13f453f8ba525e629a40eb82fb1df10096151836f06a6061441f8841206640d439f9041119619643678631066e1ae430c93930796012408a82ad00490b460d28002859f0d6c8db42bb950e121c2458a8e821b003c0864293950604ac5234003801a000c12dc79f2819095e3249401190901be32494010d9900961b78256802b0d0414091768007003400a8807002a213c00683bd0006020c45887ed116e024430e842707be11e435c8245047a486c0dd896504620df2001c00d002a213c001854713ee15a40378a19142e121c0128ec3018e186443089af079503fe2a582ce804b0054427800d0006286450b8487077a044c07f8a0d172e286c12d86130c3200942f6938f0daa0a7426592f1102606d403b881884b7031c0bf807700fa06d46f884ca82ff25eca1e41159eda23744eb871500ee06d426540ff802a213c50c8a17090e00341de80470a960c5c50d85870752210c7a58f8b10021052037c015109e00341de8003283a09444f18487001a0a0403789e5060a3ce2037c54b059e4e944f740038c922dbc13a86cd016a37848508003022a516200ac00d00de0d5c07f89f500de00341ab801501ff1e7c0588197105a036407f80ba82a341e41958acc8177044c49c401582fe02ec151806f242e00544fb825b175d0056006806f06ae0e2c1b192170916151405d815116d627f450593a70ad2220c4469033101a23c439e85870226281437285731d36024400a896905a2170a0bfc0bb05460034037921702fe151c4f689f704b602d44178daf257e22520bfc00d00de0d5c1c5832d242e02ec0a88b6b13fa282c5008547069a15a405a88b71b5e27fc31882b90e62280c4419033062623c450240bb93ca003403792170526122c0a883c716d6011c2b380bb179e285205dc00d00de0d5c1c58329236e054405d8047242e0a4c2458545078e27dc0bf865f0b790a4e0378151078e00341ab89e513da40bc33580b5065222dc8db88fb13d50546006907b00dd04362518abe815302d4731406f8152003403780b118c2304c843835f032e054452c80f314f6291c5418a7d274e122c0458883021a29fc8198503105e29e412f8a8482a301bc00680b106be065c07f80f3210e3184376879f015205441498aa1199a1b440458889154e1f245738c0b14e90a4e00686ed01623184609908706be065c07f80f30f3e054414982df06ce0aea16fca4d199a1b440458889149e1f246058ae714890a4e5258a9301160a149ee8a95181629b20a8c00d14ba297c53286331152222c446880b101a044c08b801f04a203444694091916e1d84011406f93d2054417189e3050a0d9c054941d00de0b7c14983410a8a0242171c2e300dd0a4e4f8854513ca245c149828d05fe0d9418ac34723c90b7e054941d02a201bc2a2800d23f6278c1b3828505be131c1a0809181220a4c31982f923c50b7e0a880a9283a159c18a406f93d202a4a0e815113ee01bc1b482bb873e1f7c81a88a8820b034c16f86590e8609ca037c00d02260544054941d13ca0d6c19a89f100de33dc10b8105003e02dc14680770ec20f941288b21057600942784335843a0c5623984d109fa05fc44e89ea8153003481680a913d10ae62468b968153003415c834f062a40b40a889e306ce0a144f78bfd001a40b40a882b9069e0c5405a89e5015202ec19a434f84d2035219ac56702fe278c1428577001a044c2a383350b0e12344f588d30be603445db4335868e21243c190cf17a60bfc149431789ee13f450d889d142d062e0c58926862b0ae4171d1fb00190ae6006902d13d2) (q (ReplayFast.packedGroup 6 0x68c4f240eb80a2023c10c907101d62de419740eb811e014440a81a309a20864838814f01fa0dd43b389ef0aee09a405483d324d64fe4093874705d2239408d80090b91023e8d58767011d039e02881c0811f0144006806326720dd43918577072a49ac07386590cf61b940a8818706b2023c19e80eb08de01520a8c051001a018c4cb85b50b82058c1448c6b02a1023e1ac808f044252149e08196838341c402a4163931226344c587cf05f622aa028c16300a224820cdc349037e0c2415f4163909e058a028c16316f2014442784fe82c7058c16d419581a62dea0b1c163125d063e60d82d282c71d7c92b805114fd05465ce899480a31fe4028414b8642165a028c05105b5049e0df89e080a31fe402840db8cf20e8c069946c80a324bc06d805112d9036e072874d156a201c09380f324d201442a3815112ce052c06d875f13d229ec5238a691466061404d829106d608543d4819082a301443a6875f0a8e27a453d8a7d1466026c1a9860709ee12640c886cf0f4a4d0c40f87c714f1049e028815124d2049a0a8c74d00a220142f9875f0a8e159c268857913d229ec53e8a3314f2061404d84990c76121c713842b0aee19d4957907d052e11ec18f81e71851049e0a580db1d1e1d7c4f48a7b148e29a4519818501360a441b5863b1d75036e3af8a5880a3036c028907105b5014602880db024e06a4483412781b6014409383590e9a0e3a093c7db024e13a2028c0db0e9a058c4ba907106b241e464c884702a22b2c194854706224dcc3ad875114ea2c94570829105f60d2402841638f2e0b6c06dc84f125e039406d41318c3a02cc45c83b7216e1a7403089412325036e06d876b02c62dd206dc75f0a8e04c43a685830b0a036c04192d90c3a35b49509005209e07f478a40db8b0a159c3a6876b14f229ec26885770cea4abc40382a720fa30bc18f8a3307d20bd40cd863b0016034453e83c901b6120424c83a9012e10ac64b883482631d3455a813082c7049c3ba413d8746034c33c847f0fda20f2098c74d070613444ba83a301a619e45c781db161611fa06cc0d9020e047602a81a7034604648388be314b10466001857905a627948ab80fc821f09d4098410781b22054151805509a2069c08780b320e218f460d902d064629f45198119020e09d40df8c1511ca0022087c0031255041642782d281b3000c06c8105008e455c4cb410580aa000c2bc8c8d132d03664278055004a306c191863d01e60a8c26880030116268408c810701b209d40018055205a264c60d8323016606fc06880091829036605991f10111026630c86be80ab026406c8105021e000c0b180551346159c54589a1133e011c42789a709162c7a082c00302c6026402a899f13462a2c4c38567023a04144d3411d8006058c02a80991346036409e8987134209e402340d9800602642bc82d301b2043e0018163021e265c3618062821f000c0b180550546034c07087291326307c3c840d98006058c4cf80551346266c4d08a8b132a011c24c80d91326085413e819481b302c41af81e5032d0266087811d01b250141ac83830ece000c0b1805501310366087811d242a000c06c811d02c6261c02a89a3134e267c4d483530c66459c441888b20661ef4638899916d6397c4c989970136221208ec0d90006058c2bc899f134e0b4c4cd848b280a264c31b828b0ca63da2087c0d9000601540b18047133e268c4d389950ace04749d3888b0f7a043c1a68b45130e1e5c4d4410f86962d144d487670722305c4c940d981b2043c3ff813d86e623244c8410f81b2000c02a81630af204f433b82d3133e268ca028993021e48c4128413d8006058c2bc82d31336267c4d49405194615141b48993132e0d2431d82871819036606c9339023b00940018163008e50144cd899f132607244ca40d9823a0364001816300aa04f41ac80999346482c04c413d81b2000c0b18047130e267c4c9899513521b4c162411d81b2000c0b18047023a16044cd899f132626544d486d304fa08541d6881b17ba317c112411d81b2000c0b180471336267c4c9899513521b4c13e8215075a206c5ee8c59044903660018163280a03642c0811d132a23643b792f10a763dca08ed40500490366001940502c600944ca88d90ede4bc42168f72808f03f44cb402592da000e006802506ae0e2c19580d9016a09343188199242e213c8788003008e2a3c5488a490ad204746324047801a00941ab838b0656036405a824d0c62091c90b884f21e22dac00188cb110640cc09e848d01c62abc53a807d18e2011c8e3413d80060034012835707160cac06c80b5049a18c487888cb111a20341238549129e003c8e380470ace2df2095c55d06ae0e2c19482cf065602d4123894f085e003c23640d990d6036208bc17d030201dc0da40d98006009490b884f04a20aec06c81170a3615a44378aaf17722a6a08bc00d004a0d5c90b884f21e203641c5832b16420aec5b58003022e04f4901812b14a62a645508a750a060ea42df412b8256220c4469033101a4ff481b8a4c825715240e08c8b0256140c5494117955e2a8c08b8a9a827b0d4c0068549030603cc0c78841206e2a845268b4515250366006802506ae0e2c1958b2102260ca490b90f107262dac167821d0302170c09e9471004a00341ab8b6b072643c41c5832b0226) (ReplayFast.packedGroup 6 0xc4f9800325361d741a393e10d16229c08d8a508123000c0238a63008e024402840c980062a9455692fd14a10246001868b0ee623f455640518006011c5558003008e298c001804713e601443b18091100e15dc33a80e524621af435d822f0c3219540338b0c8123000c0238091153e412440388a68123011c07287e680a3000c0238a630006011c5558003008e2ab4001804727fe01443a98047000604f41828a9f14a20a042fc4051800601440238aab027a015406a855d04ea005c118849f020607842648ad10daa12fc4b986f480ab000c54b4051808e014400193ff0aa60d1421c8aa514c62ab455580fd027a29441828c0f0502206c53991e30c0a28f411886310d9e02440898337022e04ec00f4051800627cc023c887002a014402a80c905161d7431a90531112222c44787c90f7a1e0c0938a67051e29dc08c8095008e2a8c18280fb056d04663ae828b030a0d0c587811914a9049e3ae90530c6a15545338127153503268928aae80ab0054028805501920da441d830514c103262b5875706d2155431a9053110640cc97e873f0cb2440c43c80d31486049c52540558ade440c822912502c62a648248aa080a327dc4f883430261011e1189045022e14b409d8926802b054400a8aa9008e0da43ab856f208a1aac530812f2081011e8928aa6802b005402380550ade16443a68b0f14aa411414280c8808f00540a8910300aa0d142b587570346467485d8541008e292c0288a92808f1d5c2b58345030a18cc5a288cf149a223407d84990f020644023924e834729745a28a4300ab42ec0698e2310f21fb40708077228500560a8801523be058c8928a3f00aa29d417c8291241246745504055842e0ddc85d80d31c461fb441e826e802b477c0b1912514a615bc82280550029058e8928a6482a327c44fb89e5068204c6881856b224a27d44f6875706d222a45a2888313c640cc8fb873e825f18e44474127911a1e0444587bd05160d0c04d93f503220abc11a411da2c645b208dc1df02330a9441d410f816a3452083c5590fe103f6001935681db000c9b340eb80062c1c5a882a11651039e0018abd0bf22b5a06cc003158e06fc58340cb80063102032d04f00ca422a052c35f0a6e029412340b980063cf46fd8f3520863cea047c6f91701022e001834d15822b5c56f86d10a9a018e98f872e80ab1f743ef9033206a333455192fd154101464708c64801b000c00640478a9a1b44220844309762352012c63507d900360df8ac0800700340d281a70006261c028805518360c9c31e8025000600340d380ca804b014402a8003001a069c1bf857901b2269c1698be3016618f4816899701e602e44c9400d8006022c0c6800d004a014402a80d9032a08e2012c003011606340128239001a01440838054804b022c0c680030b82014402385b5034600340128063132e015413c812f01ce2682023c00d20f60092006c0250006022c0d1818d008e03f40288055132a00342e0876f177609d43a085b4801b000c045818d011e08e40d18995001a011c07e805100aa20bc44a90351196410466690530c621b3c4d085b5228e126c2ae8db30989023e04581a300062654006818d008e014402a83530a92036413c85c1134220bc047889504a240d442f400d8006022c0d1800d1351023e2b3805104c5022e001808b004a023c07680eb00c7014483d806281db023c21a808f130e41ec2da89f50c6a16d4151830905124e1477040e784a219bc186408f80a204641a68987001a06a407e8051173a023c5dd876f021e16d2047c00d13ee15a42a3805113ea319444a90350e62272c3e64025804a022e073808f00a2015460d831f064649640288055205a28cc5f18a590c7a03cc60d83270166022c3968a7e81172a0c0288055011604bc53e86e304a1023e073800301fa0144047811d1365023e0288055205a03b406c863d01e615840598187011e160408d899d14fd046e02880550f720982076ca470236003493b8a83146614149fe408f8006014402a863d01e640b4059800d24ee061c093815102c629f40988251011e1424076408f80a2015460d833f0a8e161c047884082c7000c028805518360c9c31e800d24ee15e42548b1f0e5a215a0a8c11b001a49dc0288a83148e139c51941278236014402a800d24ee03640458151061a094427e812682a32b145a984e715d9046e0068a8480070144001410781a6453c3bc8237217d03b64e383131389023e81a91c503dd022618981890676239435a400d801a023c02885790006323402a400d80a2000c0068089034e265a044c00d011e2962006c00d011e00960288024801b014402a8c1b063e02240d38003001a041c3b182771345003604481a700a20154816800d000618f407980b30e46269c05c80cb8e5a268a05cc05100060154045812f13420c34128408980a2015406580b900231bf42ba81870e46126c31684eb086210cc4b4801101121804a11846e8173014402a80e501961bf42ba805100aa000c15180b90ac202cc0c381ef01da1b1c237910b284502e6065805100aa158439180b88197014402a80b30196046a093ca83055628ca065c57701520394065411b80a20154047863d01e629fc0458a7c81db1b1c0768482801b0144006899281d7046c4cb408fa42a0144047814f043203f483880eb0237))))) (q (q (q (ReplayFast.packedGroup 6 0x9cc18f8685215e0922023c1150f3e044c48980770106000408180b9042e47ec06990990ee604a41948117008e1c8438f911d07b64b6c1394047a82e03c4023839501e606d4075411781a614b429a84a5022e16841f49064822f034c61a8533090903fe16b82b88173006c3cf80830206000402880ff0f0a01dc08985b92406045405c8296822b044c489818900fa1e7c03b80830002040c09e805106b616e451082c726a60b2c40383bb11a217b430986b902fa08ec09b837c82233e3c78481f31e9d0006089857302222ea408a807d122633dc251800107c61c0427a41158302044608981148207040c2b9835707160cac089886b022205f40c0893d00ee16e40004111816e01f405693d50305040e1ab838b06ea096c878801b109e0394156834105a2058c290805480c707040eb8312807f25bc4e886990d464092014c0e5055a233c02a4001822601f405b817d0226244c03e80b700361e7c08b85630002128c03b86c10e0e51ac2d487ef0a7e11c435d87130d710006089807d016e244c251946b09de518400d811300fa02dc08b8913094651ac0be879f0ac6024403b86c1098200040e8853f00c6168c23882730772044c4898091005200fc260409191663a6a01fc0d70226244c251807d016e01dc360879f003606f4000803f273636cc11f8091247a040c2b1946b0a7e11c40978111024e3d3c7b7812b88020942093c79f074e2dac1c9874d024e04ac0d481a7034a2994098c2fb055104ae21e86a10d3210047f54127824e0a0c098411182221a8c0958130825f09644e881c882571a8c2068dc90391044612888dd080610347a6409186520a6c1c58395074e3cd479e89231e7100a60898913094601f405b80770d821e7c00d80df00520244000939b00c648f453593b680c7128c03140918226244c251807d016e01dc360879f0036092c03785d7247a2514031c1030e0e158ca0c946a80530744429401b822602d40cc809100ee01f4489801b0b4a16cc14f8063005202dc91e86f70e0d00a621781130122244c00d84a50e4a02d4994819904ae00a4031853f00ee16cc2d6807b07d2164c0288357166e0e2a031c913094a169403e85230d8e45e408186d50991006e0cc80b50036192c8f780628037024403e8199005202d403d85a100361b1c4a69179089e04ac028406f86424bba00dc113085e024403e852500de02d401485a103a201ec02883570036091a037c3e309ea17fc9894063816a4ca4633864b016a0f1c2344029816a038c08980b501be0344069811106b64ca403d842f010601f448983c9144233dc014806f23d6119c45d85250a822e34a0b813725ce0b2c11d86cf043e0e4c1ba874d05a2018c09782cf057616241fb83c4859f40147fc89ab1fb5087e1de837c80df044c05a80df01a201f451082ce8053044c4898083016a037c994847700de157424f86c7129a00a2037c113016a037c0688083122633dc17a8ecd01a604445e083c90c6201f4510806f06b610bc27984670a4a1504a0b813705961b3c38f874d01720a5c90b821f11061caa10fd03301920ab2031c21905d2018c16f412f89f2087c097831700c70d4c0314297874e0b9414b82c509f2276a05cc14f07560e7c05c4111822604440808913017603721efc00307a70d1c8f143c9816a11a4a0088b7078f38a48a343bd86b64ac412083bb8532216a1dcc07721590ede20e803b22f10ec6195939d0151000e001929a875b000c75743ab800630e21d3c00316b90e7e0018bf68467000c119439d800612aa1cdc00315b90e660019364872b000c9c0439180064ffa1c7c00327c10e0e0018ad286f7000c974437980064cf21b1c00325010d860018b38869f000c4d2434580062aca1a0c00314a10cfe00189b0867b000c247433b8006143a19bc0030a150cd600185108667000c572432f8006284a191c00315fd0c660018b30862f000c596431380062ca2188c00316790c3e0018b76861b000c54f430380062752174c00316690b960018b5085c7000c57b42df80062e1216dc00315b50b460018aa4858b000c5ab42bf80062e2215dc00315190ae60018a72856f000c53142af80062a02156c00315550aae00189c88543000c5a4429780062d0a149c00315790a3e0018b1284fb000c4dc427980062c5a13ac003163909a60018b0684c7000c59142618006276212ec003137d093e001898e8473000c5604231800628f2117c003158d08960018ad68443000c50e421f8006287a10ec003141d08660018a2683fb000c24941e580062bca0efc003140d07260018af88383000c57741a9800628aa0d3c003170506960018b3a8347000c5af416380062ab20a8c00315f504ee0018ade8263000c5b8412f80062dca093c00315e1046e74688811d11046610b93bf20b503563928727004102a618f8dac812302d4071405180062a04023c003008e298c08c80470122014405480e523f60352072c00313e50356001928117be000c41d8a3c8153000c02381192502024402880d501ca284c50382f9050a02a2072c0030aaa4a045288a73050a0be407241198006011c531800301220144023918b2536035408c8a07050a0c14054c0030eba0d1c1c485f90fbe289c81a80a91152288a08cc5550006462c528828525360c14072c0030eba0d1c2fc91e3153e18cc05487e681ab) (ReplayFast.packedGroup 6 0xcbc000822e865f0d4c466905283bf221c22a82ad16f2097c298891703b205ec00081df114e0e7c41d41df855a069c0bd81df065e4bcc949425f8756097c1d586fd25564cb43858241048f1bf496482470ce50eae92a83aa838b1b740e243a987520f1a1d5c423084e4cb412083b30802221c3b18b7908560eac8ec84c088570ab42ec83ab074e0dec79c8f3f0d363cf2213c4230802221c1d98763055a2de451483a706f64d2a211c40107661d8c99685750dfa108c3a58a2906520c7c2e7850d12a22f82211c715110e1d8c9968b790dfa25ac12085d10b9a174c1d583a7186616c41bd846507063cfa200c88707661d8c1568251265a2de437e89170002069c2118769084e09042e88401004e03fa213c5750e9649cc194831f176e173c066850c884733dc99686fd0e3a1b7442582410a1a2f6c0bf440193ba1164200943a87674cb437e83b304ee0ca418f82410b9e1c620c9c50704a1062e3b281928273126c4b491450272062a177cec1213a0bbc19089de882b08a415643ef8ba626021c6c38d09ae135471e43279c6a0e3426c8f60822b20cc1194103822a040a01fc03f13a20fbc193440d98c623aa1f7c9d10d261a6c7c043ed811a228a1e8c05d10fd0f260c188a30465003e0078017010905d67dd8fa50d323cf20aec9d302ea057471b43a9875205d455c417f82fe10a412843ad87920eb479c43c98d461a547d443c5893e23e483243bd88924af21ddc6a1088a2a621dac07721dd0eb63498f40875335b40b08d0687370dfc453436b926e4aea18ec68b0ee60e9c146828923f608ba115c149073238ea114c7f90eba0aba07bc00105a503d607a80f71575035632281af01aa4f32113c3b5044e36241148da2844f089c1158eb0862f1ddc6ee407380e60942184c21d07920aaa17cc25d05f209f216ec70d2551072e21381cb04a10b2612b8d97088a366215dc42305750b061d48250833718d41ed40f9911203e43e4819a8127024c42782ac84a708c41a883590546094c15682c10ede0ae406593ed05f609ec1b582150ed6301c3a0831d02c5094e11883590d1609fc31a80cb27da41c463940938126488c1a040938462024c15c827f19460c341a8854d05ba19ac0b140938ff61d3414a8231042a09fc651830d0d160d640c38be720e20d3c02a83830a9a2f7454481bd1112222c12982c9103e1ef440580f30d9e12d441b926f04a2025c16883dd21f214a42c98a11012622f2176ccf712610bae32086690d750b8e6bf8232849f495c156421d86160c2413440fb843a093c13e80fb060508761d683ed04390afe15f859d081905167148ddc81df15d403488b501de051215fc3d1081a0fbc1fd8f4e83cb15540ef854d0aa20b8c62d81e4851f472c054425386aa1a9204cc099118d00360068322841f094c14081e12525072e18b83bd07760f146b141818f6239ea01ed1130079053606a8494807b213c01e411b85262a24147403d887e41ec3fc803d1cbe083c002870506e60e2c08d834f0396039208dcc8905d60adc061818101060bb4128814d0736046c15f414d829a183c16d8e411f36135c7d741cb829e0adc4b080cb055a03d414481cb1ce109b61368292841f083c1c9907b007a397c427871301860adc11882ad191205341758bc4841f397c15b8309069d072e111921f1e5e3e0c89581cb041e360c1158dfa864f3de43478f7a864b064407a82b684cf072c895803901c500f601e82670725051e25092d5028d09b631a8a6484cf099c20a83771cbe43c41908325064e0d5c17782f104da10ac04a842d183e038406f80351296032c004442d81be18bc0778559085e125a215c77121e20d5c3db876f0706397c1bb832105de09b460f82f108561096212842d1cfa0834768442d840e07fc7bc442b8f321fa438a842b1e7e3a447df839b051225841498177056a2d1a215c0cb1d8e05cc119857f0011109679f8fb904063a4220ac37723a1083e79f8fb90406083c74880391a99099e1338ec0881b3dbc29e8f5888170c04183832286df09a417286650625068e20581c106de068a205c36906ce054219fc6130c320352075c33f01d60b8a1fbc6450bb606ba1f6c0f704f10b7631a874f05ba1cc2076c0ed045d0f9618f937c87c3191c4de43db86ce085462a88de87930c1413e43c79c7e351c0af8fa2878b0ef41fb8d72877b0c5c1dd840d07ea35921ddc411081e1a421d5c77306eb15dc5e94333a4f2127218bcc4b283e104c1fe8ff2859f27b40d08a7a8577124412842a98d860b4a14bc251091209664fa81a11505095e7c88fa7088e366a124c2330246228a123c1492692128c473423f83aa075c2e282b8843f2f049d8842683b30d8c15741d1929242ea0e4d24717c608ca0dac28d051208ba0d4c023156d069e0d3822f050a0d120d3c27f051607020d2c71528ad06663a78814826f035c5ff412fa60630b48ad412994ca230413c41278b422f5208bc63513f104563198635146d040e2f38a9881e327ec31d8a2481d70ccc33281d881730c5c28382e8808f0a4407a93ac8003000400dcc0101c1000608989130f3e01dc04180010206006c09b80510b7205f200dc11500fa1e7c03b80830002040c00d8113008e21847668971017201441d385b914420d6c95b82cb0c3e1c5461781291eee3d8c5da8f54817326b410b80d32132)) (q (ReplayFast.packedGroup 6 0x34440b8800901c639e40048d11005a39cc128802b013a03a4199882920ea0cdc21c80091a2200ac73c825100ea012c6d8808d811a0f22074c0091a2200ac73c8251095e378c0468db1009601d204ece79001234440168e7304a21e248488333095e378c04680e0810f002468880871cf100b60048d111cf200b4043c2a5009100b60048d110516021c73d84171cea00246888e79005a21dc0a9408782720026004802d810e39e2004c34b0012106473a841d1cf617a40d58e7906760514413401385aa0cd2004c34b1cf2004c6c3808301ae0024016808782e639c2016cb150465004e73c834b1ce600b4024844705f2378c04b81ab01be060473a841f021e004c70d8dbf02b608d2009c34b021e020c01b8049088e00b40d580e900262f9404393b11cb6016419787f720ea1e3419b809d095206349a64181812e037c1a58e730092106c73d81b327c606020d5c049069639e426880090106035c6c381c91ce600b422382f91bc62d0470d84d71cea106c3e884791cf6396c0c085eb03550be6257816706660b56836833683930d2c73c841d083239ec73a84d509ae3a0c70d88771cb618340ea84c0809f39e413b8e790392013c26b8e1b10ee0a2e72d81f91ce108d63d6833a809f013c0a78e790676209c86482d48393053c0a98e78832312b4655906d0665054e1ce8e82828b432417c41399a220844738411da1c20cf2087c5ef0bea39fc0a98e5a814b00dc074805d02ee029408f4107a40630b40f040f38ad60b4200ac015021e29f200ac0151472041c550828b028a2a8c3ab836901e6297c1a4830d0c6a04e4526819107120f4c3ee85130aa215bc0699033023a2a4a0c8c0f3060a297a09cc63505161d5c1b4821507b6145c09c88950a3a31920a2c887061903ce079814514fa06440838aa1002a28e4144830d06de18d40e48a93151208d404b809b112627ba0e4c1c9149a1f5c07941c9820e051453e836f01e6064400a8a3915420d9c40d883b15262f8c4f741458cd603ce18680f3222629f2079caa3020e2a8400a8a3905120c343ab80f313de156c5f181c906ba43e4549830b012e18dc11a88a8802b041c18691cf13de051452691fb22262a8c00a8a7c828b0c348e789ef0aaa041c5508283021e29f4079875d06ce2a8c2b88191028a0f4a0c8c30d05fe2b3c5374145820e2a84186863323fa2a4a087d1130619041e892830c81e70c3489280158aaa0d1c3a9830d1542068400a89a114720a2c8298635111622343bf87810ade47f4549809b032203cc2f9870e802b2a842aa875306d20c3400a8a6f05fe0a341e986310c66043c5494015834226840c68aa10aaa088c3a983690e6a0c340838a5f002a15b4182828d23fa0f4c3198a92820f041c2ef8a4c820f041c0d089a0820f0d6c14a886b028a0a04186886b068e44941868aa101562a4c8fe852f020d02ae48a80aa875f3fd45da8fd6875b0154118881b06810eae31a8230847f08fc1a0439b85be1d4c17240fd81fa0aba1c7cf67048e3d6a1b7c75d154105e60bc810b048e089a195c35b04990a3e195831f051d0676265849b033a21820f8c3ff03e2255c0958f091e9e07ac75043519dd63b9c5da8ee4869739e46048b9b0092255c123812b1cf639d45fa8e72867b0fac19e433b87d60cea19bc3eb075d0cd61f5833686670fac19a432f87d60f62196c3eb07ad0be61f590ca85ab0fac1ea425188120942163c60f04a10afe2038250854b103c128427787fa094212fc3fb04a1093e1fc8250848f0fd4128424187e60942110c3f104a10866209825083cb10441284175875a05d20efc2951bb90606769818083b315cc1fb41b3880606ca023c34b008d04b61ae812c83af1a7c199419b8d5e1e520bdc5d1076d04e61a882a4802f005c61b4129801e4e0a008c8870021046e1a781a101c903be20582f8819f0dbc1554011a4aa033c000801081cf15342aa82188023077c1a3800301de0adc1a78341060e039c97082ad082a0a140d090cf0bf203943ef830d206a0044454805481cf0d3c07782b703be033c2ba86fd0572039c3a681a10cca0394186855f228a25a4844839681cf0ae40ef834f01de0adc067857504ee0cb492b841503421994072830d0162157c24d80110f2602a2067c0ef16f205ec95d839503b2077c0b48347019e07941a280e723c618d412740cf819e039e92b8414819f03bc0ef834702d22de40bd92bb03b20e5446b85750dfa1c8c1c487df206a033c07383230236075c09c8ef50ec604a2073cb79257603bc1ca819a819f039c067839a8337066c12741df96f20aba0bdcb7902f64b841d380ef03be0aac06c821d15f9077e07782b701de05ec970841516f20d0400183a7055a1bf4182819b05a6230c073417b81de2de41ca86fd24ae0ab420a83a705a62bf40de800d01b205ec46180ea82f74a4c0eb91d903c6480c9688f41024e1a343cc4169850e0a041a240ef910e11545bc9255074e1bf40ef8af50aea1d2c18f825f06520b2c38a86df26a60b1c1958a2924aa221c22a817b265a2de412382511c520b4c4e6823301de0084253865326160afc5d5816881df28a41f1893d01de182a0efc25f265a1bf412086dd180505ee12f888716f214c422a83a716f2221c0ef891704be14c422a86fd062605ec11081c1071e105415681d925e6075c7718ef305aa) (q (ReplayFast.packedGroup 6 0x2f40758b8f25e20dec005803b18f60a2a067c065019e2e3c1bd82af1e8e0a041a040eb8162038c0678b8f06fa044c61e8187171e4bc41f0861d0bca0a7c11d84c0819f019405e80b1171e0dec13f874d0202067c3ea86c3055e033c0758551041e0c62080c0b101c60d7c0588065001e1ca499080ba813315441568415062902065c7814480cb00040328081055a10543b98099010606d41638f471efe0e5476d89ad12ce0bfa04cc0810ee61054156800101320b540da86f100f6350c7b68f6325e2229c1278ba10c6a10842308f84813302043b9841503e9020604c8001171e0514978808101ab0024129820516a902065c78001028a02643bb808100550266000806501322e3c9788145010606340d3409980ee020c03e8065000201ec0288967013223440c682cd251e04044748bb681332e3c97880990b42184c76a84c0813310bc1f4906b0b26035c8f64065800204340328195028a026460c80cd01aa035c4898ad519ee0c3206ac19500022cbc0a2842f17da15cc01580d5067e113c17b40d58366084c22e80d4813304340328195000208dc0a2842f17da15cc04c847905da00ac06e821708c20cfc175805285db11e40a282ed1b560c360658008827f3ce479d89571e7902662b991292796033404c81d90d66072c03e80d7016e25642764065821a2fb4597857300022e3c09f8065209e0f3483288b4827f051409f81a71db61ddc183c27b13b5069e00484c110c2069c183812b17d50c1e44f8f38834f3cd40f68ee4827f00ac761825310320a94694410d80021dcc16a8415055a000418381a71eee3db4086813f048e3d8a086cb15019a0432183c4150ae600040698779225206d409fcf771eda255c657813e86071be436b871a85ff020c00484c105ee3b3417cc1c903da0d4217bd331008300ec02042eb8e9a1afa174d1c727261afa171c39106ce0d941a0920f05710b7618382b6823b047419641859cc2092c2eb8666827f3db40958f548147028c09f818521750b26164895712463e32164c11102563eba14dcf711ea204ac7b440a398160b2405192bb06ee15fa051c001002215cc198829b122610dc06691f1014611f416a920d17822c6216ac4150ee606d407742c986e20e2c190857e84330a94123812b1aa506ce0d982c9199208645d342c9854a255c5d841b383662eb2020c04101c50a9e09a801106c10a8663f864c85170a2c0a882a08533086c0db8ec085170e6c06c82c102a2018c77b427f87220aba13ec2630ea609a213dc27b02560afc7b3427b9e96255c7a7427785ca2054134409b81ba0aec90d82128127024c403876320fa4abc97d920106520c7c388851e8127024c008876301360a9c1da8c2f07d1024e97c809284d70e1c00a82d1102a0ada049c2770ed6024c135427784ee4ce416942778022213c028426b802205241cc8763069e19d4153907d07420bd40398d0483a70bac0e9887083d32f040f44257836e0bda129cd21001207b469942359e6e08d47194241871a0c9a11ac4d71e7505be0b78f3b02e234ca0b7c16f02e634ea0dfc13b037e098a0a8c753041e054206cc3130ea60c42067c0cf01d60a04107860506461b441744007846a2f34120825708f2037c01a80611d9a17dc003827701b21d34359805304a626b4856826b010a22cc34b836b174a315c37740d9848208d45e6825708f2037c01a80611d9a16441c9827b082a0e1430c8085097e000499680d884f7405c0958fec84ef3e9c0958f9084af3a8c095804884a707b478c812b1e15090611a8bcd288908d611a83af0256091c7e74235a00e3f744d58ffa845307cc0ff8e68842f117c4af42138d7200fc15641b5836a0ab20fccdcb03da37020f2c31f232d072679a8f37176a3cea0e0c1c11fa6355413b8fc88383070412882411fe107066b08bb51ad906f653f81a113e106ce66281e519b506ae2ad863e834b393472982411a1506461e4908d02fd06366d58edb05ba3b5208bc257077a0b22078c0f113c218dc08b4025804a2b2431a863b153103d607a89e0830b148c2928e8a818b39b406280e28303035c1f641699c2605947d8402b80563d347b284051a75054e382909c828b05a40e0827b045d04d609a918b06e904d609a801100a104d639a8c4d013903be32983831f09026e1d087ed08f2320a04cc1d90131024e077804d0555011e1298093056d00a60a78399005200440b1402982b2056c0c6814f05a60ae41b683530aaa0614114868b028a0adc092829100aa00a44418889111a04d43e487810426011c19281bd012e026c8c48960828b0634169902f06e63cec09cc2830681049607d82b705a6105490b81631746022416840fb882a03ec15b8015082a199415c40fb81f6097418187fd04f904567aa8f630482350a087c115069d03a610b83770fb2049204ec9a9069e134c1194087842a09fc4764075863e45ca027c289037e0022026c0ef06260bf4134404b85321b5c0b5402d87260694817402b80560a940958d34805734e41288f4a801300246888e710056084473d402b801234440168e1b009a39e40af804b1d0645ec1ce8e75010e0cec20b88311ce61e2c0158074809739c40048d111cf207e472d804b04ee518473a404b9cf20024688802d1c36057c30e87110e263a047428191082a39cc20b8e75009e0b8a016ce790012) (ReplayFast.packedGroup 6 0x3bbc16c800c80b7007c01790710ca60e0c0158edb16c500be015801f036a00bc01d801100b6018c067801f082a00ac017805b00c606d476d8f470e2a499c037406386f60e5403e8077245a027c031405b805600bc01d80111d9a3b6c00f81b50012016c1bd83950106259c0bd82f880b7007c156802b005e00ec0088ecd036a3b6c20a8005114e013c032871505a63d1479b8f3b0106016c26a8027059a09d2032c01f082a3d1a017c02b1db6007c0da8009082a019409a8773005d01960158065011e07ba037c01f036a01ba047c5610166007c2e681270c9e187c313841d08cd01be0158edb061901960158edb003e06d400483830ca63bbc0f68f3e80bf049c5ca88f304e1016e7a28e3305ae1364153405782920e640ae8e3280630a1404c402b803e105415680310ba600ac0fa83c91302204c02b8283063a455c1a0405782de0004119402b805600c606a820104160482015c0e3016a497200fc84f0056007c018898301c500c6000802a803f00ac02d83e1003e015c02f8105003e015c02f80310056213c3a680b100ca18c4037940500e501be015801f1776015c02f884f06121d3406c834100aa0a042a883de80cb007c01584b90425017e015884f00c900c632c80570e9a0364427802b00b600c40d1801f06120abc0b18341068e0a041c487dd206603cc39f405780ae00ac06c870500be1ac485882f31d82050c0a08023049a02a406d405f803e036402b87050056023c02f90a504264e6c049835f01620ec403782f1014a065a049c0d900ae4aec082408f80ae1c1402d802b05e6050c0a08023011e06ec10980a905dd023e02b87050c264de2032c25b00a1016e02d801f2736213c02b80d90b5a3cc42d2802b05321fcc07b405b80b603642d68f3100ae1be400f802b04260bbc5cf81e480b7213c02b80d90b5a3cc4015801f00b61ac4032808f0a4a329c07b40658b4a02f414c83e480b700ac06c80010b5a3cc402d8065136a0214056803904961abc26040658056000406c85ad1e62015c37c829d0b66169400f8065015a216462983b104ad019601580d90b5a3cc402b829d0b66169400f82e900ca02c41478257014a055a032c02b109e03da02dc02b0002213c02b8c7f003e016c03088f71c460e5c07b40578056213c403803a80631d8c32381d2803f213c00f80930075007e015885d0062015c041807900ca00ac14a92b70226007c05c84bf11a21be496a40b98c3a00ac14a92b706b6084c32081b705e6513488b885b0041019602b80790106213c06c8bc110da164c0324057806200ac42e8295256e000401583d1010a017c17987030df217b2018d32d00560a5495b8b2f0bd900ae42780d9028a039c049803b00624cb402b802b178202e40e58f310c06084c0ec878e8173184c9d88f3101c100ae14a84cf0982054c30e831f0d4a0c5c013802a80af1c1414a80c701da054c1d2831f038a3b52018c84f01b2051402b8777018e03b41d2942d0d7e1d341838083055e0d3c05c830b00620eb2076c7770c3a3b6c01540c78eee2f0406382bb1bd6002c85240c792a63b5202bc84f01b20514345800901da081c10280fd178203e469e80c71eb63cc498286031efa084c3c7843903fa204440b90c92122015c71c85951c023dbc0b6838f09aa0cea07cc0d901fa03e49d880e081fb213c06c8145001203b40f682050982348407cc84f01b2051400480e7012600ec14a861d0c263b3479880f901fa1c443568101063e077a080c84f01b2051417c40fd859a165445640f98e261c5426140ed909e03640a2800901da03e469980fd0c3a3b340bd81c881fb213c06c8145027e039c42780d9012600ec0a2800901f234cc076808300f20b4c260835d1e6221b435285a10b56084c2db86570ca903e642780d9028a03e41048f3c81f3213c06c81451e7218741528f3a81db039c42780930076259c63a82d281cf213c06c814504ce0c3206dc3212532052a06cc0db01b219f4427803b01da186433c80d3035a039c047850c81db036475c40db81b20f0c06d40e78d761c5410940d9971e0364051813d01b30e8c0ee863101b203b4171834701ce31fc0dd81af01f24f442a8805481cf00f4076834705c60364318810101ce4f4407e80f881cf153407381b904490406076834705c603641d181db03ba0ddc318822301f24f448668a890a9a1b3c18782b3035e0a740a38bca81f3223c3c180f906160d3a076c03d055d03661d181dd06ee1d3406c83031cee18644dd925881b3483c01e874d020203b41d181dd0c6209f490f859901b239dc1bb82a124b1040601e80fd83720b4a07cc38901d70a1c11840d9855608bc13482e511aa1b4407c40bd8df24ed205cc76f05a502065f1805480e70aac13b82c480cb18fc169406394424dca01dc06505a6018c5c792f100760204032837b019e0364032837b00c600ec04080bd019e1d3403988bf171e4bc409f8f3b000a0b5c05c825c80e70dec04080cf0e9a44dc075913d01fa08cc0398d3281fb022424e40eb971e4bc406cc61d07ba107c3bb84c0819f0e640a48e32817b03f4031803b010201941bd8f46807700ec031c773082a0ab4032837b1e8e0a34157403b80ca0b4c06780d900ca02f411980eb00e602c45c792f106f600ec39b8d2302a2018a01dc06501d6003c01d80bb0e5100ee06780d900ca)))) (q (q (ReplayFast.packedGroup 6 0x34000814f000a0ab490181e11a564bcc3b0839907960b1c0d2402d9cbe00ae00692210033000400f82ad0682257415c4017802e002c05a80130002053c16989cd03ae1f542db4017801602d400680df1cbe0304000801f055a0d0415c82831b89004e089800a801b455c02f800b801a034c06f800b0026003405980170032455c01d40198002053c01e82d2802f007c00b8127001a034c0008005055a0064139817508fe01b410e803d22b50066005801f0166006405780172222118c006809501a600040a79067229e17541e293590252133200bc00b085e0034000814f000a007c15681ef0cfe00fc342801700324d041e0802118fe049415c4019801a00040a7801f05a600f407d4017801a07bc000814f22ae0b4a005c00d000a007c1568653007e1a1400580d3002e0034878800a802f003401e807526060382009c00d000a007c34387d70ca6084a006c00d0017002c157400d8462007c20a82ad001a03941a09053081a021c44180970f86004c0b181c704c9004e33580ca801b011c1a0400b801a000c0758001003e105411883430342002c07282b906820c0410a90cf00261f7a005c37f001604d4118800d000603ac000801f082a0d0410a80130fbe0c2c46f4013803e0ab431a8343082a40d428b916701020ada006c00b2316007c0758001029e0034118800b055a18d411587d70ca5003692a800b86fe007c0da801f06fe1dcc20a80ef0002053c1bf801f0ee60b4c0598561000a007c20a8f7f055a07bc3638f6d22161a4c7c34001869e003403d80010016001400f82ad0706194c0da8f79058e020c69f82111e7d002e006907104660d64878801f20e200041c1920b00150036006834f002e004c00c8001055e001400f8415055a06d442a8f7f058e08440418d42803304d40b1401781ca070c0009217007a007c20a82ad005a0322006c00d002e027408787350075005e07280170032485c0009157005e00ac002801f055a08e41918c89039a013a015c01f055a00ac19c8033037e04ec14480088067007c20a82ad18e200b644a903520a608c2015c02b005900be0028033039a3222015c01f082a0ab43d3802a805b007c20a81bf04c604c416f402b803e105404582928033005c028805f00560aba00bc001000a007c00b83a700a2259c00c802d0de2480c91c91d9013500b6002801f055a0e947768083058d006611f803a802f001490b8107098206341d2400b800a007c00b81e303c21684093800b039e109200bc005003e0064156400d800a007c156834f0002003400b92f3003313041d28083285a0b1c7948f7903e63ee200bc00d003e004401d8001000a455c0618c89084a049c097400d803e00041d582ac800b00bc00685fd000a00b41b8803d215a4a543f48019002e17f494a8f3110ca043a00cc7fb0e262112002c057005e012c184800d0bfa007c20a800500b23d1c0da82d306be02c402d902d023200643a2405b8096015c00f802f061210547a381b505a6171c01d4059803e1054017804b0612001402b859b0ee5015e017804b061200342fe801f082a3cc45e09295074e34cc7198f4712fa08d402d8f3a809700342fe801f0096447c79890ad17824a5430a87730ec20162025c02f001a007c02f81b500961c543b98011069e018c4d6805680c70a54009835d02d5012e00f805f036a00bc00685fd082a0b4c63b8f4706ba0dec025829506ee173c0a6405f8bbe47ec01d405b82be098202cc00d0bfa007c20a83a70c3e174408a402f805e034c01793b1001900be00685fd005e0ee4070402f805a003401e85fd003e1054156800123161fb40da877305aa2d947c28635014e229a016c00d135a4934070402b873e0d8c072801f055a20ec453400d801a00ac0168b9f00b2007c817837302720ab2006c02b005a2e7c02c902f065200341ad83930e2a0b2c3898e5f00022f3402d8079211213c4017405b80b200ac0168b9f07261c4c00f8e5f001a00045e68039010a42bc89e83e7005d0166006802b005a2e7c1548001001900b6016805b001a01641ab802b003e41ec83083b103ca035c05a862512e2106c23f402d805a016202dc00d2356016600680f7003e0d7c058902d121500ce00f82ad05b6013c13a402f85ae09041b04013803e04d43b9400d80563b6c00f8415005e016c00980050066002402c87150ece3d1479d8f4300be00b40df8063001a1bac16b81771bf60ad42588275033a09e2031c3712062482a02fcc51189e00ac76d800900be3b0445e80ca80bf00ac07f801f00ba052484482cd033a03ea02cc033003e10540098f468067007c1568283002600bc0158edb0066016474885cd172a193c144862924820d12019c01f055a00cc35081eb1df100ce00f82ad05060a240f583451dfe0dcc2e6805e8027016c00981ff00563b6c00f80330106018c5b6822880c700ac76d8059803e0ab435080488067007c156828912c1004e0158edb003e105400480630b9a194c0938b950872187c20d80131dea3e1c7b68f630be2016408e40138056107420d87150e2607b47738ee51dd63bc477984d5006612b4009406380563b6c004802f003e105403181ed1dea1c5477882b104da0d54a2b838a80c700ac76d800903da3bba02dc02f00563b6c00f907106b20e0c329920b00b60e4c3f487150e26515c67a82290012) (ReplayFast.packedGroup 6 0x3e00780e080db382c15f8e10801f00a44e7887a801b030400680711e2a0384032860900da20f400980291786005c042887b00aa187c5b2800f006a00dc0d4936b021603d4707408580522f0c0248f6504064012038c0c1010a248c070802901123c7c02d8bc300e23b12044c00d018203842fd8057179a02247758e6503fe3bea044c065002600a400b887b16ca00d42348086810b00340608f0701c201b47a68029010a3f6c5e184e2810b00a443d90a5006a398a006c013005601ac0068029010a3c1c3a485fd10f6187c5b28057006a2adc234844b02f20222042c08500d600a4006802b002626ac78887490bfa21ec30f8b6500ae00d455b84690896089c044408580d600a4006802b00263f4c78a87490bfa21ec042861f16ca015c01a8851156e11a4225808990c62b0a02ecdd11baa26ac6eb405b8126248c7a6405580aa016a000c02902b2059471b8dff00ba00dc88480012171020e0818053059e18cc12c407d80ca06f201ecf4f0d323f92005c03d0ca6014c01d807d008e004400580470106022c0c880290111022e034871309de019a005c03b0bc601f402380110106194c0299469001602261198077859e005403b8087852e0b3a03ec08300fa00aa041c04121e901f60cd807a80ef0b040c98fd2805700ac043400d801a022200fc01f02e6005a035c1c1043207040358d571356358a033cecd00ce038203ac043000501ae0e0824f080a3f2a02ac71500a900b635186a1203500ae0168957005500b6016824702563f32016c02d1fa900c60188f8a809b04ac4ab8fe308923682018cfa5057e3e8a016cbb51fe500ae043825f057e3f22005c003009a00b4015804b0062002c0bf404583f63d9a018c0330e2601d40168177007a000c017804d00564b4c4b8402d8306012c005402b808a41ca014c0470015007e047801f048e00aa00fcf8b176a3e5a006c00d048e04ac7a4400d9eae2ed47a5400b803e017c0418011018a002c06f84790052004c048802d007e2a64006827b089500b6041807d00ee178c32983e91d3602ea006c05f00262a6401480910e3a018c041801f00d2002c04580df006214ac00880c5001a015c03e807703e20b0c2ee8ed51be201ac1f485e3022e0e04106802d022101ae1ad807d00ee028c67b8be500d502460098083003e01a4005808b0052037c23c805f0022031402b807703ce0bd40be80a3019a2edc0f8939b007e2a645328117060a0bec595408b907a398c0f440298016037c00f80831d9a033448980130121002e0348033003e020c03e80770116450c04b80b709de002c35988b28017004c0418077003e022c8a180a30de2017c00880c500ae07c431080950016020c02f8011018a007c03b808b2286028c3788307051a0e0454c8aa105920b0401440978026017c045803301421edc00f808300ee450c05186f10022031404b81f10206001a04bc01f010601dc045914301461bc402f8011018a00cc3db8edb0206025614d8095041a07dc77f4095a0363f8c095900e812709ec7b7408b826e0142016c08b16a5007e016805f01060044062801f010d023e7cc8fa313563e32045c2c1153102267ac8f6513563d32043c0871fa63f2c4878fda810f021c7f882212009021e4d589231ff1021602489ab1d5900b602f8083005a091c12f8bb50022031400f8fd4800306ac00040819386000203dd101000101e6872800080eb0744000407391ea0002037d08f000101a68dc800080cb0af40004063910e000202fd1fd0001016e8ac800080b32ba40004057a226000202ac5cb0001014e8e7800080a321e4000404f90720002026d1310001012e2b68000808f15bc00040438aae000201ec76d000100ee3b880008067164400040318b160002017c559000100b600091fd01064114016812b057e007c7f9402d818a3f244ab801f1f9900ae0958f88805300040419045018a3e2a00fc0010b2220e488080d3031500668818000802f00048818232802744940004011a08a0002006c00100a61d342c7400b94f618cc541400590e60002001d0bb00030044000907b001500061a0800b00220014000814f003e000c838800d16d603ea006c00d003e1054044400380060de4005801106ae00340028001029e007c20a82ad02c60adc02a865f069a459c5a2888320661f2c39d86e50026039490582b9005203ec14882fd0f7e2c0417082550155004e00f800500220adc0068001082a10fc46182b90cca0052008c003000a002c000814f003e0ab4169902d0022068c157805506820b740184011801600040a782d306be02c40cb8ca70a52061ca028003007604cc02180e8801b000c002800b0002007c20a82ad02c60b4415b81991746005415c800d16d60aba006c00b0002053ca02811a800700140058001029e007c20a800d063604d4008835f031e50142e38073000609ac02a82dd0131003600591ab001647ec0088001029e001402681490732007c1d38e32800b00040a7801f001a005c1d3800500260dec0158011073238ca009c0050026185403485c4800b004c00580190162005c00f800d074e001420a82ad0ee63dfc3ea82c68027002c00c80b1002604b200cc017189a000200bc01f205e397c00b800d001600b405485e303c60062016c00b205e0ca495b8e5f001a0064005802d1cbe02b400f902f002e)) (q (ReplayFast.packedGroup 5 0x7e01281a101e1007611980831f61003600b82330012015c30e815902e6007c1f780750012048c00e82a301c6107403f90b90019007e0b2817302d237fc1c08024802f21ac00440058012187400280170de6009a00bc19b00121874031841b00fe005c06b804e802f17dc125801f173e005c34440058012010c0348021083a0012010c0090bee066c034802b08420efc30d80330e261c54040886b005a1b6408480210c56086c014802301a201e2016c0810086014c08f818925aa00840238de48057010c0048417000b131438a800480530374125832b08f236cc2104027884225540568184801b112c72b8e251c963614116800c803f092c6f49392802f086c195400f807e0962006ccef0f6606c2003c047000d002e7b8802d200d001e003801100be0312004c009000e00644304009800e038c0018043005e39b2003c009006601a4003806b01c2038c0338003009600bc389808d09dd001e0058029001a0024003805d01be2f3401a8dbb10f6370c0f68dcc801b002400685fb003d0036009800d0012001c00b90af0092002c00781f8803f006c00f40178036005c00680e101c606041d4401b8052006a006c007002604ac152805519f2015c0328019010e300400b400b8066035c03780130052005c03a8065007601da004c007002605fc0158009001a04ac4ab8dd301ae11e4019806f007a002c0268a98801b00240bf8029002e05cc0184009805605fc003801300123d946eb900501ae11e4019806f2012002c34a8084801305fc003801300b6002406b803300de0032004cddb12463742003c00700110036005802d0109001e01c8007005601840149106801300340ea81f1000f009c006801300da42bc00389470011001e0098039006e030403880510032066c1dd800680e3004c03690af004e00340388e9e810b112c54c407183da3e32036c0c10bf6460a01bc0c1009e00e4013806d006e383a036c029002e05947d1403981820382013c0c101c200a400b8055004e01b40428089176a01c401c8048811300a400b81671c15021601480171bfa05b479c403980722f3489e8e0d02aa3942038c1eb001901b601380550052005c0b3806c804f015401b8071004e39245da8e5080ab04ac1238055006e01c40138e4680e300a40ad8016806f00dc0148ec880ab00a400b8173025600a400b81671c050036060800d001e01c40148017010a04ac4ab82471e123c0c766805500ca02240b38df4811300dc85c8ef702c238b2042c0710052005c78282bf176a3c5c7878ecd00aa01940428df7006e42e477c81611c5d02160b3801680e301c478282511a4d01c609582a51a49) (q (ReplayFast.packedGroup 4 0x41ca000c0050032011c003807300ae006c11980112156107c0bf800901be4f8c3e8825900fa00540ba800d09f600040f986991e45002600c80470016194c0898007000a05fc61e807f2156178c001852b0a5201cc034806300221d8400d80d7048a08f4028911b0012048c007826f21320b9c2dd400f86520ddc84b40098032002c00285e30ca6090c00390ab000614ac29487611d260022002c019008e002c32981131f82001c001852b0a5201cc01980110ec2006c38a80050c2e164c314841b01c609241218245015a515c504400b800e000c2958529008e01cc034803300c6015c00d8019046600443b0801d00160384071897f08520334069821f0e261c5400b8249266a0bcc510928b017e0df449f400b8016011c03980070006015c00d80190466164c20d800e8017001c00e804700e6015c00c8011000a42ac00d823304b201f4041801509f6002a004c04700ae006c00c8233002200241ff401d80c600640038047002201041e7801d0832013c03d80d3222900760208019000e011c00883cf0ba203844aa8479007e006c00c8233008e01cc02b8258802f03840c080e2801b24a4022820d16cd002603e84fb00290016002865100ca00cc38a80170466002402b861d001a00740ad8171003e390c6a6841d00fe01640b390b91c0d) (ReplayFast.packedGroup 0 0x980470022000c00580010082)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32706 : (runProg 6 (evenMask 217) (s32706,get4 s32706 0) p32706).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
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
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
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
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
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
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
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
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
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
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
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
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [12] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [12] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [12] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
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
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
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
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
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
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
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
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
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
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  intro h15 h16 h20 h62 h72 h79 h80 h84 h88 h92 h103 h104 h108 h124 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s32706 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3656,Z7790,(R u1 Z3 1)⟩,⟨(R u20 Z1001 20),Z5106,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1829,Z6218,Z1829,Z1829⟩,⟨(R u113 Z2613 113),(R Z7232 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z182,Z3868,Z182,Z182⟩,⟨(R u20 Z1206 20),(R (R Z5263 u15 15) u79 79),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z6502 u92 92) u104 104),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u103 Z2830 103),(R Z7509 u88 88),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z488,(R (R Z4238 u15 15) u79 79),Z488,Z488⟩,⟨Z1419,Z5594,Z1419,Z1419⟩,⟨Z2251,(R Z6757 u108 108),Z2251,Z2251⟩,⟨(R u124 Z3033 124),(R Z7587 u92 92),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z4696,(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u16 Z1623 16),Z5839,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u16 Z2453 16),Z6877,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3337,(R Z7678 u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3716,(R Z7826 u108 108),(R u65 Z31 65)⟩,⟨Z1091,Z5153,Z1091,Z1091⟩,⟨(R (R Z1866 u104 104) u108 108),Z6384,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2681,Z7311,Z2681,Z2681⟩⟩,⟨⟨(R u72 Z276 72),Z4050,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1304,(R (R Z5294 u15 15) u79 79),Z1304,Z1304⟩,⟨(R u109 Z2121 109),(R Z6544 u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2856,Z7525,Z2856,Z2856⟩⟩,⟨⟨Z507,Z4355,Z507,Z507⟩,⟨(R u93 Z1485 93),Z5643,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6806 u88 88),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),(R Z7613 u108 108),(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u16 Z789 16),(R (R Z4930 u15 15) u79 79),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5990,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2506 113),Z6995,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3451,(R Z7704 u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3759,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1139,(R (R Z5221 u15 15) u79 79),Z1139,Z1139⟩,⟨Z1931,Z6428,Z1931,Z1931⟩,⟨Z2764,(R Z7347 u92 92),Z2764,Z2764⟩⟩,⟨⟨Z300,(R (R Z4123 u15 15) u79 79),Z300,Z300⟩,⟨Z1341,Z5449,Z1341,Z1341⟩,⟨Z2180,Z6600,Z2180,Z2180⟩,⟨(R u49 Z2895 49),(R Z7544 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z554,Z4470,Z554,Z554⟩,⟨(R u29 Z1501 29),Z5710,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2329,(R Z6826 u88 88),Z2329,Z2329⟩,⟨Z3246,(R (R Z7639 u88 88) u92 92),Z3246,Z3246⟩⟩,⟨⟨(R u20 Z896 20),Z4998,(R u20 Z896 20),(R u20 Z896 20)⟩,⟨Z1755,Z6046,Z1755,Z1755⟩,⟨(R u49 Z2525 49),(R Z7099 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3534,(R Z7725 u92 92),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3823,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1169,(R (R Z5241 u15 15) u79 79),Z1169,Z1169⟩,⟨Z1969,(R (R Z6466 u88 88) u108 108),Z1969,Z1969⟩,⟨Z2802,Z7492,Z2802,Z2802⟩⟩,⟨⟨(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),(R (R Z4210 u15 15) u79 79),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104)⟩,⟨Z1381,Z5505,Z1381,Z1381⟩,⟨Z2212,(R Z6636 u108 108),Z2212,Z2212⟩,⟨Z2992,Z7565,Z2992,Z2992⟩⟩,⟨⟨Z575,Z4556,Z575,Z575⟩,⟨(R Z1552 u126 126),Z5749,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2364 109),(R Z6848 u104 104),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3284,(R Z7658 u88 88),Z3284,Z3284⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z5058 u15 15) u79 79),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u103 Z1798 103),Z6084,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2574,Z7202,Z2574,Z2574⟩,⟨Z3617,(R Z7753 u108 108),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3674,(R (R Z7799 u104 104) u108 108),(R u1 Z12 1)⟩,⟨(R u20 Z1005 20),Z5111,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1833,(R Z6354 u88 88),Z1833,Z1833⟩,⟨(R u113 Z2617 113),(R Z7247 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3876,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u20 Z1214 20),(R (R Z5270 u15 15) u79 79),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2042,(R Z6514 u92 92),Z2042,Z2042⟩,⟨Z2835,(R Z7513 u92 92),Z2835,Z2835⟩⟩,⟨⟨Z495,(R (R Z4251 u15 15) u79 79),Z495,Z495⟩,⟨(R u20 Z1427 20),Z5604,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2260,(R Z6772 u108 108),Z2260,Z2260⟩,⟨Z3043,Z7591,Z3043,Z3043⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4906,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1628,Z5853,Z1628,Z1628⟩,⟨(R (R Z2482 u104 104) u108 108),Z6950,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3355,(R Z7688 u92 92),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3726,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1108,Z5174,Z1108,Z1108⟩,⟨(R (R Z1870 u104 104) u108 108),Z6400,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u113 Z2714 113),Z7318,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z283,Z4062,Z283,Z283⟩,⟨Z1311,(R (R Z5302 u15 15) u79 79),Z1311,Z1311⟩,⟨Z2136,Z6552,Z2136,Z2136⟩,⟨Z2864,Z7530,Z2864,Z2864⟩⟩,⟨⟨Z511,Z4382,Z511,Z511⟩,⟨(R u93 Z1489 93),Z5658,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2316 109),(R Z6811 u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u62 Z3169 62),Z7618,(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u15 15) 16),(R (R Z4936 u15 15) u79 79),(R u16 (R (R Z798 u8 8) u15 15) 16),(R u16 (R (R Z798 u8 8) u15 15) 16)⟩,⟨Z1723,(R Z6000 u104 104),Z1723,Z1723⟩,⟨(R u113 Z2510 113),(R Z7017 u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3456,(R (R Z7708 u92 92) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z88,Z3764,Z88,Z88⟩,⟨(R Z1143 u88 88),(R (R Z5225 u15 15) u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1940,Z6434,Z1940,Z1940⟩,⟨Z2776,(R Z7354 u104 104),Z2776,Z2776⟩⟩,⟨⟨(R (R (R Z325 u8 8) u15 15) u39 39),Z4146,(R (R (R Z325 u8 8) u15 15) u39 39),(R (R (R Z325 u8 8) u15 15) u39 39)⟩,⟨(R Z1355 u92 92),Z5460,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2185 u108 108),(R Z6606 u104 104),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u113 Z2933 113),(R Z7548 u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z561 u79 79),Z4498,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u29 Z1505 29),Z5720,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2333 45),(R (R Z6832 u92 92) u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3261,(R Z7643 u88 88),Z3261,Z3261⟩⟩,⟨⟨Z927,Z5007,Z927,Z927⟩,⟨Z1760,(R Z6054 u88 88),Z1760,Z1760⟩,⟨(R u49 Z2530 49),(R (R Z7111 u88 88) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3566,(R Z7733 u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3827,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1190,(R (R Z5247 u15 15) u79 79),Z1190,Z1190⟩,⟨(R Z1973 u104 104),(R Z6474 u88 88),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2815,Z7496,Z2815,Z2815⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4215 u15 15) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1403,Z5532,Z1403,Z1403⟩,⟨Z2235,(R Z6650 u108 108),Z2235,Z2235⟩,⟨Z3016,(R (R Z7570 u88 88) u104 104),Z3016,Z3016⟩⟩,⟨⟨Z579,Z4572,Z579,Z579⟩,⟨(R u29 Z1557 29),Z5760,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2385 45),Z6853,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3298,(R (R Z7662 u88 88) u104 104),Z3298,Z3298⟩⟩,⟨⟨Z988,(R (R Z5062 u15 15) u79 79),Z988,Z988⟩,⟨Z1815,(R Z6124 u88 88),Z1815,Z1815⟩,⟨(R u49 Z2578 49),(R Z7207 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3632,Z7758,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3689,(R Z7804 u104 104),(R u65 Z22 65)⟩,⟨(R u20 Z1009 20),Z5123,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1837,Z6362,Z1837,Z1837⟩,⟨(R Z2649 u60 60),(R Z7266 u104 104),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u65 Z227 65),Z3880,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1255 29),(R (R Z5276 u15 15) u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z6532 u92 92),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2844,(R Z7517 u92 92),Z2844,Z2844⟩⟩,⟨⟨Z499,Z4326,Z499,Z499⟩,⟨(R u29 Z1470 29),Z5618,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2268 u60 60),(R Z6794 u88 88),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z3080 124),(R Z7598 u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z696,Z4917,Z696,Z696⟩,⟨(R (R Z1656 u80 80) u88 88),Z5974,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),(R Z6973 u88 88),(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,⟨Z3382,(R Z7692 u92 92),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3732,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1117,(R (R Z5210 u15 15) u79 79),Z1117,Z1117⟩,⟨(R u109 Z1905 109),(R Z6408 u92 92),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2734,Z7331,Z2734,Z2734⟩⟩,⟨⟨(R u72 Z287 72),Z4078,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1322,Z5422,Z1322,Z1322⟩,⟨Z2152,(R Z6572 u104 104),Z2152,Z2152⟩,⟨Z2868,Z7534,Z2868,Z2868⟩⟩,⟨⟨(R Z534 u15 15),Z4434,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R u93 Z1493 93),Z5675,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2320 109),Z6817,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u62 (R Z3182 u61 61) 62),Z7626,(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4974,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1735,Z6006,Z1735,Z1735⟩,⟨(R u113 Z2514 113),(R Z7083 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3472,(R (R Z7713 u92 92) u108 108),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3794,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1147 u88 88),(R (R Z5230 u15 15) u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1947,(R (R Z6452 u88 88) u92 92),Z1947,Z1947⟩,⟨Z2783,(R Z7362 u104 104),Z2783,Z2783⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R (R Z4195 u15 15) u79 79),(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R Z1359 u92 92),Z5475,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2189,(R Z6616 u104 104),Z2189,Z2189⟩,⟨(R u62 Z2965 62),Z7552,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u16 Z566 16),Z4526,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5733,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6838 u92 92),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R u62 Z3267 62),(R Z7647 u88 88),(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩,⟨⟨(R Z933 u84 84),Z5016,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1765,Z6065,Z1765,Z1765⟩,⟨(R u113 Z2551 113),(R Z7130 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3589,Z7740,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z141,Z3849,Z141,Z141⟩,⟨(R Z1196 u88 88),(R (R Z5252 u15 15) u79 79),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2015 103),(R Z6482 u88 88),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2819 103),(R (R Z7501 u88 88) u92 92),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z455,(R (R Z4226 u15 15) u79 79),Z455,Z455⟩,⟨(R Z1409 u92 92),Z5546,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R Z2239 u108 108),Z6660,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3023 u60 60),(R Z7575 u88 88),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u16 Z583 16),Z4604,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u93 Z1580 93),Z5779,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2411 109),(R Z6862 u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u124 Z3309 124),(R (R Z7668 u88 88) u108 108),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u20 Z993 20),(R (R Z5067 u15 15) u79 79),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1821,Z6180,Z1821,Z1821⟩,⟨(R u49 Z2588 49),Z7213,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3639,(R (R Z7769 u104 104) u108 108),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3694,(R Z7816 u104 104),(R u65 Z26 65)⟩,⟨(R u93 Z1076 93),Z5139,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1848,Z6377,Z1848,Z1848⟩,⟨(R u124 Z2665 124),Z7307,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z255,Z3884,Z255,Z255⟩,⟨(R u93 Z1287 93),(R (R Z5281 u15 15) u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2084 45),(R Z6538 u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2850,(R Z7521 u92 92),Z2850,Z2850⟩⟩,⟨⟨Z503,Z4343,Z503,Z503⟩,⟨(R u29 Z1475 29),Z5634,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2302 45),Z6800,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 (R Z3100 u92 92) 124),(R Z7607 u104 104),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4925 u15 15) u79 79),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5982 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2495 49),(R (R Z6984 u92 92) u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3420,(R (R Z7698 u92 92) u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3738,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1121,(R (R Z5215 u15 15) u79 79),Z1121,Z1121⟩,⟨Z1924,(R Z6418 u104 104),Z1924,Z1924⟩,⟨(R u62 Z2752 62),(R Z7337 u88 88),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z291,Z4095,Z291,Z291⟩,⟨Z1329,Z5434,Z1329,Z1329⟩,⟨Z2159,Z6580,Z2159,Z2159⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z7539 u104 104) u108 108),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z542,Z4451,Z542,Z542⟩,⟨(R u93 Z1497 93),Z5693,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2324 109),(R (R Z6821 u88 88) u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3232 u61 61),(R (R (R Z7635 u88 88) u92 92) u104 104),(R Z3232 u61 61),(R Z3232 u61 61)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4986,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1750,Z6024,Z1750,Z1750⟩,⟨(R u113 Z2519 113),(R Z7087 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3527,(R Z7718 u92 92),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3813,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1154,(R (R Z5236 u15 15) u79 79),Z1154,Z1154⟩,⟨Z1956,(R (R Z6461 u88 88) u104 104),Z1956,Z1956⟩,⟨Z2787,(R Z7382 u108 108),Z2787,Z2787⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R (R Z4203 u15 15) u79 79),(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1369,Z5490,Z1369,Z1369⟩,⟨Z2199,(R Z6628 u104 104),Z2199,Z2199⟩,⟨Z2982,Z7558,Z2982,Z2982⟩⟩,⟨⟨(R u16 Z571 16),Z4534,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1529 93),Z5739,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2357 109),Z6842,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3274,(R (R Z7653 u88 88) u108 108),Z3274,Z3274⟩⟩,⟨⟨Z962,Z5042,Z962,Z962⟩,⟨Z1789,(R Z6076 u108 108),Z1789,Z1789⟩,⟨(R u113 Z2555 113),(R Z7148 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3595,(R Z7747 u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3856,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1200,(R (R Z5258 u15 15) u79 79),Z1200,Z1200⟩,⟨(R u103 Z2022 103),(R Z6492 u88 88),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2823 103),(R (R Z7505 u88 88) u108 108),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z475,(R (R Z4234 u15 15) u79 79),Z475,Z475⟩,⟨Z1414,Z5577,Z1414,Z1414⟩,⟨Z2244,Z6738,Z2244,Z2244⟩,⟨(R u124 Z3029 124),(R (R Z7580 u92 92) u104 104),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4655,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u93 Z1592 93),Z5798,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2435,(R Z6868 u108 108),Z2435,Z2435⟩,⟨Z3328,(R Z7673 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u20 Z997 20),Z5093,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1825,Z6193,Z1825,Z1825⟩,⟨(R u113 Z2603 113),(R Z7220 u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3645,(R Z7776 u108 108),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3668,Z7795,(R u1 Z4 1)⟩,⟨(R u20 Z1002 20),Z5108,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1830,Z6224,Z1830,Z1830⟩,⟨(R u113 Z2614 113),(R Z7238 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z185 72),Z3873,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u20 Z1208 20),(R (R Z5264 u15 15) u79 79),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z6504 u92 92) u104 104),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2831,(R Z7510 u88 88),Z2831,Z2831⟩⟩,⟨⟨Z489,(R (R Z4239 u15 15) u79 79),Z489,Z489⟩,⟨(R u20 Z1421 20),Z5601,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2253,(R Z6767 u88 88),Z2253,Z2253⟩,⟨(R u124 Z3034 124),Z7588,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z4706,(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨Z1624,Z5843,Z1624,Z1624⟩,⟨(R u16 Z2454 16),(R Z6906 u92 92),(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3339,(R Z7680 u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3718,(R Z7831 u108 108),(R u65 Z34 65)⟩,⟨Z1095,Z5160,Z1095,Z1095⟩,⟨(R Z1867 u104 104),Z6386,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u49 Z2682 49),(R Z7312 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4054 u15 15) u79 79),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1307,(R (R Z5297 u15 15) u79 79),Z1307,Z1307⟩,⟨(R u109 Z2122 109),Z6546,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2859,Z7526,Z2859,Z2859⟩⟩,⟨⟨Z508,Z4356,Z508,Z508⟩,⟨(R u93 Z1486 93),Z5646,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2313 109),(R Z6807 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7614 u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u16 Z790 16),(R (R Z4931 u15 15) u79 79),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5992,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2507 113),Z7004,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3452,(R (R (R Z7705 u92 92) u104 104) u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3761,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1140,(R (R Z5222 u15 15) u79 79),Z1140,Z1140⟩,⟨Z1934,Z6429,Z1934,Z1934⟩,⟨Z2770,(R Z7348 u92 92),Z2770,Z2770⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R (R Z4124 u15 15) u79 79),(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨Z1342,Z5455,Z1342,Z1342⟩,⟨Z2182,(R (R Z6601 u104 104) u108 108),Z2182,Z2182⟩,⟨(R u49 Z2908 49),(R Z7545 u104 104),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z558,Z4474,Z558,Z558⟩,⟨(R u29 Z1502 29),Z5712,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2330 45),(R Z6828 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3258,(R (R Z7640 u88 88) u92 92),Z3258,Z3258⟩⟩,⟨⟨(R u20 Z897 20),Z5002,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨Z1756,Z6048,Z1756,Z1756⟩,⟨(R u49 Z2527 49),(R Z7100 u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3536,(R Z7726 u92 92),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3824,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1170,(R (R Z5242 u15 15) u79 79),Z1170,Z1170⟩,⟨Z1970,(R (R Z6468 u88 88) u108 108),Z1970,Z1970⟩,⟨Z2805,(R Z7493 u104 104),Z2805,Z2805⟩⟩,⟨⟨(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),(R (R Z4211 u15 15) u79 79),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104)⟩,⟨Z1382,Z5516,Z1382,Z1382⟩,⟨Z2229,(R Z6640 u108 108),Z2229,Z2229⟩,⟨(R Z2997 u126 126),(R (R Z7567 u88 88) u92 92),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u16 Z576 16),Z4563,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1553,Z5754,Z1553,Z1553⟩,⟨(R Z2381 u126 126),(R Z6849 u108 108),(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨(R u124 Z3295 124),(R Z7659 u88 88),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z5059 u15 15) u79 79),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u103 Z1808 103),Z6086,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2575,(R Z7203 u88 88),Z2575,Z2575⟩,⟨Z3618,Z7754,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3675,(R (R Z7801 u104 104) u108 108),(R u65 Z19 65)⟩,⟨(R u20 Z1006 20),Z5114,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1834,(R Z6356 u88 88),Z1834,Z1834⟩,⟨Z2626,(R Z7249 u104 104),Z2626,Z2626⟩⟩,⟨⟨(R u1 Z207 1),Z3877,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1216,(R (R Z5271 u15 15) u79 79),Z1216,Z1216⟩,⟨Z2044,(R Z6516 u92 92),Z2044,Z2044⟩,⟨Z2840,(R (R Z7514 u92 92) u104 104),Z2840,Z2840⟩⟩,⟨⟨Z496,Z4318,Z496,Z496⟩,⟨(R u20 Z1430 20),Z5610,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R Z2263 u60 60),Z6773,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3044,Z7592,Z3044,Z3044⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4907,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1653 u80 80) u88 88) u92 92),Z5865,(R (R (R Z1653 u80 80) u88 88) u92 92),(R (R (R Z1653 u80 80) u88 88) u92 92)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),(R Z6952 u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,⟨Z3359,(R (R Z7689 u92 92) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3727,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1111,Z5183,Z1111,Z1111⟩,⟨Z1871,(R Z6402 u88 88),Z1871,Z1871⟩,⟨(R u113 Z2719 113),(R Z7320 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u72 Z284 72),Z4063,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1315,(R (R Z5303 u15 15) u79 79),Z1315,Z1315⟩,⟨Z2138,Z6554,Z2138,Z2138⟩,⟨Z2865,(R Z7531 u104 104),Z2865,Z2865⟩⟩,⟨⟨Z512,Z4422,Z512,Z512⟩,⟨(R u93 Z1490 93),Z5659,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2317 109),Z6812,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u62 (R Z3179 u61 61) 62),Z7622,(R u62 (R Z3179 u61 61) 62),(R u62 (R Z3179 u61 61) 62)⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u15 15) 16),Z4957,(R u16 (R (R Z799 u8 8) u15 15) 16),(R u16 (R (R Z799 u8 8) u15 15) 16)⟩,⟨Z1729,(R Z6001 u108 108),Z1729,Z1729⟩,⟨(R u113 Z2511 113),Z7039,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3458,(R (R Z7709 u92 92) u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3765,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1144 u88 88),(R (R Z5226 u15 15) u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1943,Z6436,Z1943,Z1943⟩,⟨Z2779,(R Z7355 u108 108),Z2779,Z2779⟩⟩,⟨⟨(R u72 Z329 72),Z4170,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R Z1356 u92 92),Z5468,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R Z2186 u108 108),(R Z6608 u104 104),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u113 Z2934 113),(R Z7549 u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z563 u79 79),Z4514,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u29 Z1506 29),Z5721,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2334 45),(R Z6833 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3263,(R (R Z7644 u88 88) u104 104),Z3263,Z3263⟩⟩,⟨⟨(R Z930 u84 84),Z5008,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1761,(R Z6056 u88 88),Z1761,Z1761⟩,⟨(R u49 Z2532 49),(R (R Z7120 u92 92) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3572,(R Z7734 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3829,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1192,(R (R Z5248 u15 15) u79 79),Z1192,Z1192⟩,⟨(R Z1974 u104 104),(R Z6476 u88 88),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u103 Z2816 103),Z7498,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4216 u15 15) u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1406,Z5533,Z1406,Z1406⟩,⟨(R Z2236 u108 108),(R Z6652 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3018,(R (R Z7571 u88 88) u108 108),Z3018,Z3018⟩⟩,⟨⟨Z580,Z4576,Z580,Z580⟩,⟨(R u29 Z1564 29),Z5770,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2394 45),Z6855,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3299,(R (R Z7663 u88 88) u104 104),Z3299,Z3299⟩⟩,⟨⟨(R u20 Z990 20),(R (R Z5063 u15 15) u79 79),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1818,Z6148,Z1818,Z1818⟩,⟨(R u49 Z2579 49),(R Z7208 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3633,Z7759,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3690,(R Z7807 u104 104),(R u65 Z23 65)⟩,⟨Z1042,Z5133,Z1042,Z1042⟩,⟨Z1838,Z6368,Z1838,Z1838⟩,⟨(R u124 Z2659 124),(R Z7273 u108 108),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3881,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1267 29),(R (R Z5278 u15 15) u79 79),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R Z2054 u8 8) u39 39),Z6534,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2846,(R Z7518 u92 92),Z2846,Z2846⟩⟩,⟨⟨Z500,Z4330,Z500,Z500⟩,⟨(R u29 Z1471 29),Z5620,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2297 45),(R Z6795 u92 92),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3083 124),Z7602,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z714,(R (R Z4922 u15 15) u79 79),Z714,Z714⟩,⟨(R (R (R Z1657 u80 80) u88 88) u92 92),Z5976,(R (R (R Z1657 u80 80) u88 88) u92 92),(R (R (R Z1657 u80 80) u88 88) u92 92)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R Z6974 u88 88) u104 104),(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,⟨Z3385,(R Z7694 u92 92),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3733,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1118,(R (R Z5211 u15 15) u79 79),Z1118,Z1118⟩,⟨(R u109 Z1906 109),Z6410,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u62 Z2748 62),(R (R Z7332 u88 88) u92 92),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u72 Z288 72),Z4080,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1323,Z5426,Z1323,Z1323⟩,⟨Z2156,(R Z6573 u108 108),Z2156,Z2156⟩,⟨Z2871,Z7536,Z2871,Z2871⟩⟩,⟨⟨Z536,Z4442,Z536,Z536⟩,⟨(R u93 Z1494 93),Z5676,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2321 109),(R (R Z6818 u88 88) u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7631,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4980,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1736,Z6008,Z1736,Z1736⟩,⟨(R u113 Z2515 113),(R Z7084 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3495,(R (R Z7714 u92 92) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3795,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1148,(R (R Z5231 u15 15) u79 79),Z1148,Z1148⟩,⟨Z1948,(R Z6454 u88 88),Z1948,Z1948⟩,⟨(R Z2784 u126 126),Z7364,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),(R (R Z4198 u15 15) u79 79),(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1360,Z5476,Z1360,Z1360⟩,⟨Z2196,(R Z6620 u104 104),Z2196,Z2196⟩,⟨(R Z2970 u60 60),Z7553,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z568,Z4528,Z568,Z568⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5734,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2338 45),Z6839,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u62 Z3268 62),(R Z7649 u88 88),(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩,⟨⟨Z934,Z5017,Z934,Z934⟩,⟨(R Z1786 u39 39),Z6068,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2552 113),Z7131,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3591,(R (R Z7741 u104 104) u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3852,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z1197 u88 88),(R (R Z5253 u15 15) u79 79),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2016 103),(R Z6484 u88 88),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2820,(R Z7502 u88 88),Z2820,Z2820⟩⟩,⟨⟨Z459,(R (R Z4227 u15 15) u79 79),Z459,Z459⟩,⟨(R Z1410 u92 92),Z5554,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R Z2240 u108 108),Z6664,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3024 u60 60),(R Z7576 u88 88),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u16 Z584 16),Z4606,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u93 Z1581 93),Z5782,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6863 u108 108),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3314 u126 126),(R (R Z7669 u88 88) u108 108),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨(R u20 Z994 20),(R (R Z5068 u15 15) u79 79),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1822,Z6182,Z1822,Z1822⟩,⟨(R u49 Z2589 49),(R Z7215 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3641,(R Z7770 u104 104),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3707,(R Z7818 u108 108),(R u65 Z27 65)⟩,⟨(R u93 Z1077 93),Z5141,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1854,Z6378,Z1854,Z1854⟩,⟨(R u124 Z2668 124),(R Z7308 u88 88),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z267,Z3885,Z267,Z267⟩,⟨(R u93 Z1292 93),(R (R Z5284 u15 15) u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2110 109),(R Z6540 u104 104),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2852,Z7522,Z2852,Z2852⟩⟩,⟨⟨Z504,Z4350,Z504,Z504⟩,⟨(R u29 Z1477 29),Z5637,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2303 45),Z6801,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),(R Z7608 u104 104),(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4926 u15 15) u79 79),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5984 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2496 49),(R Z6987 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3422,(R Z7699 u92 92),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3739,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1128,(R (R Z5216 u15 15) u79 79),Z1128,Z1128⟩,⟨Z1925,(R Z6420 u104 104),Z1925,Z1925⟩,⟨(R u62 Z2754 62),(R Z7338 u88 88),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z292,Z4104,Z292,Z292⟩,⟨Z1330,Z5436,Z1330,Z1330⟩,⟨Z2161,Z6584,Z2161,Z2161⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7540 u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z546,Z4454,Z546,Z546⟩,⟨(R u93 Z1498 93),Z5698,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2325 109),(R (R Z6822 u88 88) u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3233 u61 61),(R (R (R Z7636 u88 88) u92 92) u108 108),(R Z3233 u61 61),(R Z3233 u61 61)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4987,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1751,Z6028,Z1751,Z1751⟩,⟨(R u113 Z2521 113),(R Z7088 u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3528,(R Z7719 u92 92),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3816,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1155,(R (R Z5237 u15 15) u79 79),Z1155,Z1155⟩,⟨Z1957,(R (R Z6462 u88 88) u104 104),Z1957,Z1957⟩,⟨Z2791,(R Z7489 u88 88),Z2791,Z2791⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),(R (R Z4206 u15 15) u79 79),(R (R (R u72 Z401 72) u80 80) u104 104),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨Z1370,Z5494,Z1370,Z1370⟩,⟨Z2209,(R Z6630 u108 108),Z2209,Z2209⟩,⟨(R u124 Z2986 124),Z7559,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u16 Z572 16),Z4536,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1531 93),Z5742,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2359 109),Z6843,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u62 Z3278 62),(R Z7654 u88 88),(R u62 Z3278 62),(R u62 Z3278 62)⟩⟩,⟨⟨Z979,Z5043,Z979,Z979⟩,⟨(R Z1791 u39 39),Z6078,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2556 113),(R Z7152 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3613,(R Z7748 u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z176,Z3857,Z176,Z176⟩,⟨(R u20 Z1202 20),(R (R Z5259 u15 15) u79 79),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z6494 u92 92),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u103 Z2827 103),(R Z7506 u88 88),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z478,(R (R Z4235 u15 15) u79 79),Z478,Z478⟩,⟨(R u20 Z1415 20),Z5580,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2246,Z6748,Z2246,Z2246⟩,⟨(R u124 Z3030 124),(R (R Z7581 u92 92) u108 108),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4659,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1594 93),Z5803,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u16 Z2442 16),Z6873,(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3331,(R Z7674 u88 88),Z3331,Z3331⟩⟩,⟨⟨(R u20 Z998 20),Z5098,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1826,(R Z6202 u104 104),Z1826,Z1826⟩,⟨(R u113 Z2604 113),(R (R Z7227 u88 88) u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3647,(R Z7777 u108 108),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3671,(R (R Z7797 u104 104) u108 108),(R u1 Z5 1)⟩,⟨(R u20 Z1003 20),Z5109,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1831,Z6350,Z1831,Z1831⟩,⟨(R u113 Z2615 113),(R (R Z7241 u92 92) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3874,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1210,(R (R Z5267 u15 15) u79 79),Z1210,Z1210⟩,⟨(R u103 Z2029 103),(R (R Z6508 u92 92) u108 108),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2832 103),(R Z7511 u88 88),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z491,(R (R Z4249 u15 15) u79 79),Z491,Z491⟩,⟨(R u20 Z1424 20),Z5602,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2255,(R Z6768 u92 92),Z2255,Z2255⟩,⟨(R u124 Z3035 124),(R Z7589 u104 104),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4718,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u16 Z1625 16),Z5846,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u16 Z2455 16),(R Z6925 u108 108),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3351,(R Z7681 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z35,Z3719,Z7833,Z35⟩,⟨Z1101,Z5161,Z1101,Z1101⟩,⟨(R Z1868 u108 108),Z6392,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2708 113),(R Z7313 u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z281,(R (R Z4055 u15 15) u79 79),Z281,Z281⟩,⟨Z1309,(R (R Z5298 u15 15) u79 79),Z1309,Z1309⟩,⟨(R u109 Z2128 109),Z6548,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2860,Z7528,Z2860,Z2860⟩⟩,⟨⟨Z509,Z4367,Z509,Z509⟩,⟨(R u93 Z1487 93),Z5649,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2314 109),Z6808,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7615 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 Z793 16),(R (R Z4932 u15 15) u79 79),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5996,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2508 113),(R (R Z7009 u104 104) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3454,(R (R Z7706 u92 92) u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3762,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1141,(R (R Z5223 u15 15) u79 79),Z1141,Z1141⟩,⟨Z1936,Z6430,Z1936,Z1936⟩,⟨Z2772,(R Z7352 u92 92),Z2772,Z2772⟩⟩,⟨⟨(R (R (R Z322 u8 8) u15 15) u39 39),Z4130,(R (R (R Z322 u8 8) u15 15) u39 39),(R (R (R Z322 u8 8) u15 15) u39 39)⟩,⟨Z1353,Z5457,Z1353,Z1353⟩,⟨(R Z2183 u108 108),(R (R Z6602 u104 104) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2921 113),(R Z7546 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z559 u79 79),Z4478,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u29 Z1503 29),Z5713,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2331 45),(R Z6829 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3259,(R (R Z7641 u88 88) u92 92),Z3259,Z3259⟩⟩,⟨⟨Z908,Z5005,Z908,Z908⟩,⟨Z1757,Z6050,Z1757,Z1757⟩,⟨(R u49 Z2528 49),(R (R Z7107 u88 88) u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3540,(R Z7729 u92 92),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3825,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1172,(R (R Z5243 u15 15) u79 79),Z1172,Z1172⟩,⟨(R Z1971 u104 104),(R Z6470 u88 88),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2810 u39 39),(R Z7494 u108 108),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z406,(R (R Z4212 u15 15) u79 79),Z406,Z406⟩,⟨Z1383,Z5527,Z1383,Z1383⟩,⟨Z2230,(R Z6644 u108 108),Z2230,Z2230⟩,⟨Z2999,(R Z7568 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u16 Z577 16),Z4564,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1554 29),Z5756,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2382,Z6850,Z2382,Z2382⟩,⟨(R u124 Z3296 124),(R (R (R Z7660 u88 88) u104 104) u108 108),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z5060 u15 15) u79 79),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u103 Z1809 103),Z6092,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2576 49),(R Z7204 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3619,Z7755,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3677,(R (R Z7802 u104 104) u108 108),(R u65 Z20 65)⟩,⟨(R u20 Z1007 20),Z5116,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1835,(R Z6358 u92 92),Z1835,Z1835⟩,⟨Z2628,(R Z7257 u104 104),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z221 65),Z3878,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u20 Z1219 20),(R (R Z5272 u15 15) u79 79),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2047,(R Z6524 u92 92),Z2047,Z2047⟩,⟨Z2841,(R (R Z7515 u92 92) u108 108),Z2841,Z2841⟩⟩,⟨⟨Z497,Z4319,Z497,Z497⟩,⟨(R u29 Z1468 29),Z5612,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2266 u60 60),Z6774,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3051,Z7596,Z3051,Z3051⟩⟩,⟨⟨Z671,Z4909,Z671,Z671⟩,⟨(R (R Z1654 u88 88) u92 92),Z5954,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6959 u88 88),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3373,(R (R Z7690 u92 92) u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3729,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1114,(R (R Z5208 u15 15) u79 79),Z1114,Z1114⟩,⟨(R Z1894 u39 39),(R Z6404 u88 88),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2720 113),Z7322,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z285 72),Z4070,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1316,(R (R Z5306 u15 15) u79 79),Z1316,Z1316⟩,⟨Z2150,Z6565,Z2150,Z2150⟩,⟨Z2866,(R Z7532 u108 108),Z2866,Z2866⟩⟩,⟨⟨Z522,Z4426,Z522,Z522⟩,⟨(R u93 Z1491 93),Z5667,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2318 109),Z6813,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u62 (R Z3180 u61 61) 62),Z7624,(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩,⟨⟨(R u16 (R (R Z802 u8 8) u15 15) 16),Z4960,(R u16 (R (R Z802 u8 8) u15 15) 16),(R u16 (R (R Z802 u8 8) u15 15) 16)⟩,⟨Z1733,(R Z6002 u108 108),Z1733,Z1733⟩,⟨(R u113 Z2512 113),Z7054,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3469,(R (R Z7711 u92 92) u104 104),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3767,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1145 u88 88),(R (R Z5228 u15 15) u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1945,Z6440,Z1945,Z1945⟩,⟨(R Z2781 u126 126),Z7356,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4174,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R Z1357 u92 92),Z5469,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2187,(R Z6610 u104 104),Z2187,Z2187⟩,⟨Z2942,(R Z7550 u108 108),Z2942,Z2942⟩⟩,⟨⟨(R Z564 u79 79),Z4516,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5724,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6834 u92 92),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3264,(R (R Z7645 u88 88) u108 108),Z3264,Z3264⟩⟩,⟨⟨(R Z931 u84 84),Z5014,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1762,Z6062,Z1762,Z1762⟩,⟨(R u113 Z2549 113),(R (R Z7121 u92 92) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3575,Z7735,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1193,(R (R Z5249 u15 15) u79 79),Z1193,Z1193⟩,⟨Z1975,(R Z6478 u88 88),Z1975,Z1975⟩,⟨Z2817,Z7499,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4219 u15 15) u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1407 u92 92),Z5535,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R Z2237 u108 108),Z6656,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3020 u60 60),(R Z7572 u88 88),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z581,Z4593,Z581,Z581⟩,⟨(R u29 Z1566 29),Z5774,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2409 109),(R (R Z6856 u104 104) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u124 Z3307 124),(R (R Z7666 u88 88) u104 104),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R u20 Z991 20),(R (R Z5064 u15 15) u79 79),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1819,Z6150,Z1819,Z1819⟩,⟨(R u49 Z2586 49),Z7209,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3635,Z7762,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3691,(R Z7808 u104 104),(R u65 Z24 65)⟩,⟨(R u29 Z1044 29),Z5137,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1844,(R Z6370 u104 104),Z1844,Z1844⟩,⟨Z2660,(R Z7277 u108 108),Z2660,Z2660⟩⟩,⟨⟨Z244,Z3882,Z244,Z244⟩,⟨(R u93 Z1281 93),(R (R Z5279 u15 15) u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2055 u8 8) u39 39),Z6536,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2847,(R Z7519 u92 92),Z2847,Z2847⟩⟩,⟨⟨Z501,Z4334,Z501,Z501⟩,⟨(R u29 Z1473 29),Z5621,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2299 45),(R Z6798 u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3089 124),(R (R Z7605 u104 104) u108 108),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z715,(R (R Z4923 u15 15) u79 79),Z715,Z715⟩,⟨(R (R (R Z1658 u80 80) u88 88) u92 92),Z5978,(R (R (R Z1658 u80 80) u88 88) u92 92),(R (R (R Z1658 u80 80) u88 88) u92 92)⟩,⟨(R u49 Z2490 49),(R (R Z6975 u88 88) u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3386,(R Z7696 u92 92),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1119,(R (R Z5212 u15 15) u79 79),Z1119,Z1119⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6412,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u62 Z2749 62),(R Z7334 u88 88),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u72 Z289 72),Z4082,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1327,Z5432,Z1327,Z1327⟩,⟨Z2157,(R Z6574 u108 108),Z2157,Z2157⟩,⟨Z2877,Z7537,Z2877,Z2877⟩⟩,⟨⟨(R Z537 u15 15),Z4447,(R Z537 u15 15),(R Z537 u15 15)⟩,⟨(R u93 Z1495 93),Z5688,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2322 109),(R Z6819 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3211,(R (R Z7633 u88 88) u92 92),Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4981,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1737,Z6010,Z1737,Z1737⟩,⟨(R u113 Z2516 113),Z7085,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3496,(R (R Z7715 u92 92) u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3810,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1149,(R (R Z5234 u15 15) u79 79),Z1149,Z1149⟩,⟨Z1949,(R Z6456 u88 88),Z1949,Z1949⟩,⟨(R Z2785 u126 126),(R (R Z7370 u104 104) u108 108),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4199 u15 15) u79 79),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1364,Z5477,Z1364,Z1364⟩,⟨Z2197,(R Z6624 u104 104),Z2197,Z2197⟩,⟨(R u124 Z2975 124),Z7555,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z569,Z4531,Z569,Z569⟩,⟨(R u93 Z1527 93),Z5737,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z6840 u104 104),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3272,(R Z7651 u88 88),Z3272,Z3272⟩⟩,⟨⟨Z936,Z5037,Z936,Z936⟩,⟨(R Z1787 u39 39),(R Z6070 u104 104),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2553 113),(R Z7138 u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3593,(R Z7742 u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3854,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1198 u88 88),(R (R Z5254 u15 15) u79 79),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2020 103),(R Z6486 u88 88),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u103 Z2821 103),(R Z7503 u88 88),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z471,(R (R Z4230 u15 15) u79 79),Z471,Z471⟩,⟨(R Z1411 u92 92),Z5555,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2241,Z6682,Z2241,Z2241⟩,⟨(R u124 Z3026 124),(R Z7577 u88 88),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z585,Z4608,Z585,Z585⟩,⟨(R u93 Z1583 93),Z5785,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2420 109),(R Z6864 u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3318,(R (R Z7671 u88 88) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u20 Z995 20),(R (R Z5069 u15 15) u79 79),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1823,(R Z6186 u88 88),Z1823,Z1823⟩,⟨(R u49 Z2591 49),Z7217,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3642,(R Z7771 u104 104),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3708,(R Z7819 u108 108),(R u65 Z28 65)⟩,⟨(R u93 Z1082 93),Z5143,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1860,Z6380,Z1860,Z1860⟩,⟨(R u124 Z2671 124),(R Z7309 u92 92),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R Z269 u8 8),Z3886,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u93 Z1293 93),(R (R Z5292 u15 15) u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2115 109),(R Z6541 u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2853,(R Z7523 u104 104),Z2853,Z2853⟩⟩,⟨⟨Z505,Z4352,Z505,Z505⟩,⟨(R (R u29 Z1483 29) u61 61),Z5638,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2305 45),Z6803,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R Z7611 u104 104),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4927 u15 15) u79 79),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5986 u92 92),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2499 49),(R Z6991 u92 92),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3427,(R Z7700 u92 92),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1131,(R (R Z5217 u15 15) u79 79),Z1131,Z1131⟩,⟨Z1928,(R Z6424 u108 108),Z1928,Z1928⟩,⟨Z2757,(R Z7341 u88 88),Z2757,Z2757⟩⟩,⟨⟨Z293,Z4106,Z293,Z293⟩,⟨Z1332,Z5438,Z1332,Z1332⟩,⟨Z2162,Z6588,Z2162,Z2162⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7542 u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z547,Z4455,Z547,Z547⟩,⟨(R u93 Z1499 93),Z5701,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2326 109),(R Z6823 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3234 u61 61),(R (R Z7637 u88 88) u92 92),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨Z883,Z4996,Z883,Z883⟩,⟨Z1752,Z6032,Z1752,Z1752⟩,⟨Z2522,Z7089,Z2522,Z2522⟩,⟨Z3531,(R Z7722 u92 92),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3817,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1158,(R (R Z5238 u15 15) u79 79),Z1158,Z1158⟩,⟨Z1967,(R (R Z6464 u88 88) u104 104),Z1967,Z1967⟩,⟨Z2794,(R Z7490 u92 92),Z2794,Z2794⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R (R Z4207 u15 15) u79 79),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1375,Z5499,Z1375,Z1375⟩,⟨Z2210,(R Z6632 u108 108),Z2210,Z2210⟩,⟨(R u124 Z2987 124),Z7560,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z573,Z4538,Z573,Z573⟩,⟨(R u93 Z1532 93),Z5743,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2360 109),Z6845,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u62 Z3279 62),(R Z7655 u88 88),(R u62 Z3279 62),(R u62 Z3279 62)⟩⟩,⟨⟨Z980,Z5047,Z980,Z980⟩,⟨(R u103 Z1796 103),Z6080,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2557 113),(R Z7154 u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3614,(R Z7749 u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3861,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1203,(R (R Z5261 u15 15) u79 79),Z1203,Z1203⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6496 u92 92),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2828,(R Z7507 u88 88),Z2828,Z2828⟩⟩,⟨⟨Z483,(R (R Z4236 u15 15) u79 79),Z483,Z483⟩,⟨Z1416,Z5591,Z1416,Z1416⟩,⟨Z2247,(R Z6752 u88 88),Z2247,Z2247⟩,⟨(R u124 Z3031 124),(R Z7582 u92 92),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z4671,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R Z1604 u79 79),Z5807,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u16 Z2444 16),Z6875,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3333,(R Z7676 u88 88),Z3333,Z3333⟩⟩,⟨⟨(R u20 Z999 20),Z5103,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1827,Z6212,Z1827,Z1827⟩,⟨(R u113 Z2605 113),(R (R Z7230 u88 88) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3649,(R Z7781 u108 108),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3672,(R (R Z7798 u104 104) u108 108),(R u1 Z8 1)⟩,⟨(R u20 Z1004 20),Z5110,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1832,(R Z6353 u88 88),Z1832,Z1832⟩,⟨(R u113 Z2616 113),(R Z7243 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z194,Z3875,Z194,Z194⟩,⟨(R u20 Z1212 20),(R (R Z5268 u15 15) u79 79),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2041,(R Z6512 u92 92),Z2041,Z2041⟩,⟨(R u103 Z2833 103),(R Z7512 u92 92),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z492,(R (R Z4250 u15 15) u79 79),Z492,Z492⟩,⟨Z1425,Z5603,Z1425,Z1425⟩,⟨Z2257,(R Z6771 u104 104),Z2257,Z2257⟩,⟨Z3038,(R Z7590 u108 108),Z3038,Z3038⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4904 u15 15) u79 79),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u16 Z1626 16),Z5849,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2456,(R Z6947 u88 88),Z2456,Z2456⟩,⟨Z3352,(R Z7684 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3725,Z7835,(R u1 Z36 1)⟩,⟨Z1107,Z5173,Z1107,Z1107⟩,⟨(R (R Z1869 u104 104) u108 108),Z6398,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u113 Z2713 113),Z7314,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z282,(R (R Z4056 u15 15) u79 79),Z282,Z282⟩,⟨Z1310,(R (R Z5299 u15 15) u79 79),Z1310,Z1310⟩,⟨Z2133,Z6550,Z2133,Z2133⟩,⟨Z2862,Z7529,Z2862,Z2862⟩⟩,⟨⟨Z510,Z4378,Z510,Z510⟩,⟨(R u93 Z1488 93),Z5657,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2315 109),(R Z6810 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7617 u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z4933 u15 15) u79 79),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1712,(R Z5998 u104 104),Z1712,Z1712⟩,⟨(R u113 Z2509 113),(R Z7011 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3455,(R (R Z7707 u92 92) u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1142 u88 88),(R (R Z5224 u15 15) u79 79),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1937,Z6432,Z1937,Z1937⟩,⟨Z2773,Z7353,Z2773,Z2773⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4138,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R Z1354 u92 92),Z5459,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2184 u108 108),(R (R Z6604 u104 104) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u113 Z2928 113),(R Z7547 u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z560 u79 79),Z4494,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5718,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6831 u92 92) u104 104),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3260,(R (R Z7642 u88 88) u92 92),Z3260,Z3260⟩⟩,⟨⟨Z926,Z5006,Z926,Z926⟩,⟨Z1759,Z6052,Z1759,Z1759⟩,⟨(R u49 Z2529 49),(R (R Z7110 u88 88) u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3563,(R Z7731 u92 92),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3826,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1187,(R (R Z5246 u15 15) u79 79),Z1187,Z1187⟩,⟨(R Z1972 u104 104),(R Z6472 u88 88),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2812 u39 39),Z7495,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4214 u15 15) u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1400,Z5528,Z1400,Z1400⟩,⟨Z2232,(R Z6648 u108 108),Z2232,Z2232⟩,⟨Z3011,(R Z7569 u88 88),Z3011,Z3011⟩⟩,⟨⟨(R u16 Z578 16),Z4568,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u29 Z1555 29),Z5757,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2383 45),Z6851,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u124 Z3297 124),(R (R Z7661 u88 88) u104 104),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z5061 u15 15) u79 79),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1811,Z6120,Z1811,Z1811⟩,⟨(R u49 Z2577 49),Z7206,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3620,Z7757,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3679,(R Z7803 u104 104),(R u65 Z21 65)⟩,⟨(R u20 Z1008 20),Z5122,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1836,(R Z6360 u92 92),Z1836,Z1836⟩,⟨(R u20 Z2647 20),(R (R Z7265 u104 104) u108 108),(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R u65 Z226 65),Z3879,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1254,(R (R Z5273 u15 15) u79 79),Z1254,Z1254⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z6530 u92 92),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2843,(R Z7516 u92 92),Z2843,Z2843⟩⟩,⟨⟨Z498,Z4322,Z498,Z498⟩,⟨(R u29 Z1469 29),Z5613,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2267 u60 60),Z6793,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3079 124),(R Z7597 u104 104),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u16 Z682 16),Z4916,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R (R Z1655 u80 80) u92 92),Z5958,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z6971 u88 88) u92 92),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3375,(R Z7691 u92 92),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3730,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1116,(R (R Z5209 u15 15) u79 79),Z1116,Z1116⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6406 u92 92),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2731,(R Z7324 u104 104),Z2731,Z2731⟩⟩,⟨⟨(R u72 Z286 72),Z4074,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1321,(R (R Z5309 u15 15) u79 79),Z1321,Z1321⟩,⟨Z2151,(R Z6570 u104 104),Z2151,Z2151⟩,⟨Z2867,Z7533,Z2867,Z2867⟩⟩,⟨⟨(R Z533 u15 15),Z4430,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R u93 Z1492 93),Z5668,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2319 109),Z6815,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u62 (R Z3181 u61 61) 62),Z7625,(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩,⟨⟨Z830,Z4962,Z830,Z830⟩,⟨Z1734,(R Z6004 u108 108),Z1734,Z1734⟩,⟨(R u113 Z2513 113),Z7082,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3470,(R (R Z7712 u92 92) u108 108),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3773,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1146,(R (R Z5229 u15 15) u79 79),Z1146,Z1146⟩,⟨Z1946,(R (R Z6450 u88 88) u92 92),Z1946,Z1946⟩,⟨(R Z2782 u126 126),Z7357,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z4194 u15 15) u79 79),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1358,Z5474,Z1358,Z1358⟩,⟨(R Z2188 u108 108),(R Z6612 u104 104),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2946,(R Z7551 u108 108),Z2946,Z2946⟩⟩,⟨⟨Z565,Z4518,Z565,Z565⟩,⟨(R u29 Z1508 29),Z5732,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2336 45),(R Z6836 u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u62 Z3266 62),(R Z7646 u88 88),(R u62 Z3266 62),(R u62 Z3266 62)⟩⟩,⟨⟨(R Z932 u84 84),Z5015,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1763,Z6064,Z1763,Z1763⟩,⟨(R u113 Z2550 113),(R Z7127 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3577,Z7736,Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z139,Z3847,Z139,Z139⟩,⟨(R Z1195 u88 88),(R (R Z5251 u15 15) u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1976 u104 104),(R Z6480 u88 88),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2818,Z7500,Z2818,Z2818⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4220 u15 15) u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1408 u92 92),Z5537,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R Z2238 u108 108),Z6658,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3022 u60 60),(R Z7573 u88 88),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u16 Z582 16),Z4603,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1568 29),Z5775,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6857 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u124 Z3308 124),(R (R Z7667 u88 88) u108 108),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨(R u20 Z992 20),(R (R Z5066 u15 15) u79 79),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1820,Z6178,Z1820,Z1820⟩,⟨(R u49 Z2587 49),Z7210,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3637,Z7767,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3692,(R Z7811 u104 104),(R u65 Z25 65)⟩,⟨(R u93 Z1070 93),Z5138,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1847,(R Z6376 u108 108),Z1847,Z1847⟩,⟨(R u124 Z2662 124),Z7284,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z247,Z3883,Z247,Z247⟩,⟨(R u93 Z1286 93),(R (R Z5280 u15 15) u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2056 u8 8),(R Z6537 u104 104),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2848,(R Z7520 u92 92),Z2848,Z2848⟩⟩,⟨⟨Z502,Z4336,Z502,Z502⟩,⟨(R u29 Z1474 29),Z5633,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2301 45),(R Z6799 u108 108),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z7606 u104 104),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4924 u15 15) u79 79),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5980,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2492 49),(R Z6982 u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3413,(R (R Z7697 u92 92) u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3737,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1120,(R (R Z5213 u15 15) u79 79),Z1120,Z1120⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6416,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2750,(R (R Z7336 u88 88) u108 108),Z2750,Z2750⟩⟩,⟨⟨Z290,Z4087,Z290,Z290⟩,⟨Z1328,Z5433,Z1328,Z1328⟩,⟨Z2158,(R Z6576 u108 108),Z2158,Z2158⟩,⟨(R Z2887 u104 104),Z7538,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z541,Z4450,Z541,Z541⟩,⟨(R u93 Z1496 93),Z5689,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2323 109),(R Z6820 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3216,(R (R Z7634 u88 88) u92 92),Z3216,Z3216⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4984,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1749,Z6012,Z1749,Z1749⟩,⟨(R u113 Z2517 113),Z7086,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3498,(R (R Z7717 u92 92) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3811,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1152,(R (R Z5235 u15 15) u79 79),Z1152,Z1152⟩,⟨Z1950,(R Z6460 u88 88),Z1950,Z1950⟩,⟨(R Z2786 u126 126),(R Z7378 u108 108),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4202 u15 15) u79 79),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1368,Z5489,Z1368,Z1368⟩,⟨Z2198,(R Z6626 u104 104),Z2198,Z2198⟩,⟨(R u124 Z2976 124),Z7556,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u16 Z570 16),Z4532,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1528 93),Z5738,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2356 109),(R Z6841 u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3273,(R (R Z7652 u88 88) u104 104),Z3273,Z3273⟩⟩,⟨⟨(R u20 Z941 20),Z5038,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1788 u39 39),(R Z6074 u108 108),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2554 113),(R (R Z7145 u104 104) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3594,(R Z7743 u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3855,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R Z1199 u88 88),(R (R Z5257 u15 15) u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 Z2021 103),(R Z6490 u88 88),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2822,(R (R Z7504 u88 88) u104 104),Z2822,Z2822⟩⟩,⟨⟨Z472,(R (R Z4231 u15 15) u79 79),Z472,Z472⟩,⟨Z1412,Z5567,Z1412,Z1412⟩,⟨Z2243,Z6684,Z2243,Z2243⟩,⟨(R u124 Z3028 124),(R Z7578 u92 92),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z593,Z4652,Z593,Z593⟩,⟨(R u93 Z1590 93),Z5797,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6866 u108 108),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3324,(R (R Z7672 u88 88) u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u20 Z996 20),(R (R Z5072 u15 15) u79 79),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1824,(R Z6192 u92 92),Z1824,Z1824⟩,⟨(R u113 Z2602 113),(R Z7219 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3644,(R Z7775 u104 104),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3710,(R Z7823 u108 108),(R u65 Z29 65)⟩,⟨(R u93 Z1083 93),Z5152,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1865 u104 104) u108 108),Z6382,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R Z2677 u84 84),Z7310,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u72 Z275 72),Z3915,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u93 Z1299 93),(R (R Z5293 u15 15) u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2116 109),(R Z6542 u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2855,(R Z7524 u108 108),Z2855,Z2855⟩⟩,⟨⟨Z506,Z4354,Z506,Z506⟩,⟨(R u93 Z1484 93),Z5639,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2306 45),Z6805,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),(R Z7612 u108 108),(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨Z722,(R (R Z4928 u15 15) u79 79),Z722,Z722⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5988 u92 92),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2505 49),(R Z6994 u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3430,(R Z7702 u92 92),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3758,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1138,(R (R Z5218 u15 15) u79 79),Z1138,Z1138⟩,⟨Z1930,Z6426,Z1930,Z1930⟩,⟨Z2763,(R (R Z7345 u92 92) u104 104),Z2763,Z2763⟩⟩,⟨⟨Z298,(R (R Z4122 u15 15) u79 79),Z298,Z298⟩,⟨Z1333,Z5439,Z1333,Z1333⟩,⟨Z2171,Z6596,Z2171,Z2171⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7543 u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z548,Z4467,Z548,Z548⟩,⟨Z1500,Z5704,Z1500,Z1500⟩,⟨(R u109 Z2328 109),(R Z6824 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3235 u61 61),(R (R Z7638 u88 88) u92 92),(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨(R u20 Z894 20),Z4997,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1753,Z6034,Z1753,Z1753⟩,⟨(R u49 Z2523 49),Z7093,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3533,(R Z7724 u92 92),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3822,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1167,(R (R Z5240 u15 15) u79 79),Z1167,Z1167⟩,⟨Z1968,(R (R Z6465 u88 88) u108 108),Z1968,Z1968⟩,⟨Z2796,Z7491,Z2796,Z2796⟩⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R (R Z4209 u15 15) u79 79),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨Z1380,Z5502,Z1380,Z1380⟩,⟨Z2211,(R Z6633 u108 108),Z2211,Z2211⟩,⟨(R u124 Z2988 124),Z7562,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z574,Z4550,Z574,Z574⟩,⟨(R u93 Z1534 93),Z5746,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2362 109),Z6847,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u62 Z3280 62),(R Z7657 u88 88),(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩,⟨⟨Z982,Z5053,Z982,Z982⟩,⟨(R u103 Z1797 103),Z6082,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2558 113),(R Z7177 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3615,(R Z7751 u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3866,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1205,(R (R Z5262 u15 15) u79 79),Z1205,Z1205⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6500 u92 92),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u103 Z2829 103),(R Z7508 u88 88),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z486,(R (R Z4237 u15 15) u79 79),Z486,Z486⟩,⟨(R u20 Z1418 20),Z5593,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2249,(R Z6753 u92 92),Z2249,Z2249⟩,⟨(R u124 Z3032 124),(R Z7583 u92 92),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4694,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨Z1606,Z5813,Z1606,Z1606⟩,⟨Z2452,Z6876,Z2452,Z2452⟩,⟨Z3335,(R Z7677 u88 88),Z3335,Z3335⟩⟩,⟨⟨(R u20 Z1000 20),Z5105,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1828,Z6214,Z1828,Z1828⟩,⟨(R u113 Z2612 113),(R (R Z7231 u88 88) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3651,Z7788,Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32706 ok32706)
