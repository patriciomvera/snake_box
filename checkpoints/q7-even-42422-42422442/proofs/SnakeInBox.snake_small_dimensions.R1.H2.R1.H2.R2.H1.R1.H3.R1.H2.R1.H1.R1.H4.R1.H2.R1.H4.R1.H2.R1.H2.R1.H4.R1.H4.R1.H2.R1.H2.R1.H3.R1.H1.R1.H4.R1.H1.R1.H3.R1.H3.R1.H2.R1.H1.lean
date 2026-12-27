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
private def s24002 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 963864889196724268) (lf 548871) (lf 548871)) (node (lf 25841409253391) (lf 7896071249239915102252) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728659) (lf 7674593214670058078230) (lf 1728659) (lf 1728659)) (lf 139104933028069)) (node (node (lf 13624254603) (lf 1135012670153392192) (lf 13624254603) (lf 13624254603)) (node (lf 16577388695) (lf 9150593962542034059310) (lf 16577388695) (lf 16577388695)) (node (lf 761939) (lf 130855172161606) (lf 761939) (lf 761939)) (lf 139104060407996)) (node (node (lf 118209782145171) (lf 7379454321087469649950) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819292335) (lf 9298167919530025418806) (lf 12819292335) (lf 12819292335)) (lf 1990891) (lf 3391803)) (node (node (lf 1368103) (lf 9371909846634584522782) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 139654620758136) (lf 57729796874249) (lf 57729796874249)) (lf 8389501035) (lf 3187075))) (node (node (node (lf 1597587) (lf 1116988376039227438) (lf 1597587) (lf 1597587)) (node (lf 1071961176664227982) (lf 138550008840236) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1098999269854691524) (lf 8560262117887677497380) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 69826975162455)) (node (node (lf 112711552835717) (lf 1144024269602144328) (lf 112711552835717) (lf 112711552835717)) (node (lf 136352328237224) (lf 9371810779537410097204) (lf 136352328237224) (lf 136352328237224)) (lf 1024093) (lf 3293443)) (node (node (lf 153937533648904) (lf 7084333437505344225310) (lf 153937533648904) (lf 153937533648904)) (node (lf 581699) (lf 123158187999296) (lf 581699) (lf 581699)) (lf 15638241445) (lf 3162439)) (node (node (lf 8486322021408760414342) (lf 7379517376979811090472) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107668906121) (lf 107761266884616) (lf 128107668906121) (lf 128107668906121)) (lf 1135037413930598604) (lf 774706001822973982))) (node (node (node (lf 13221798021) (lf 1116991674574110772) (lf 13221798021) (lf 13221798021)) (node (lf 64324987412517) (lf 7896017207143898185774) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441649815) (lf 118761215164496) (lf 119311441649815) (lf 119311441649815)) (lf 140204310323415)) (node (node (lf 1712271) (lf 15033172035) (lf 1712271) (lf 1712271)) (node (lf 1548349) (lf 139650057355316) (lf 1548349) (lf 1548349)) (lf 15101321375) (lf 3375389)) (node (node (lf 14966841503) (lf 9297969747952281223198) (lf 14966841503) (lf 14966841503)) (node (lf 13758931077) (lf 136352864600136) (lf 13758931077) (lf 13758931077)) (lf 15638257863) (lf 3391835)) (node (node (lf 15637749925) (lf 7896125290236420390952) (lf 15637749925) (lf 15637749925)) (node (lf 100344827939109294114947140) (lf 8560226073697495678984) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 139654017630382) (lf 13087522846))) (node (node (node (lf 13355901063) (lf 1135007172595253302) (lf 13355901063) (lf 13355901063)) (node (lf 9002857884217955877012) (lf 109962840309806) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526963769417) (lf 7969885260326791331908) (lf 66526963769417) (lf 66526963769417)) (lf 16712130805)) (node (node (lf 434197) (lf 1144031964036055126) (lf 434197) (lf 434197)) (node (lf 16980091053) (lf 8265042165009354391606) (lf 16980091053) (lf 16980091053)) (lf 15101272273) (lf 3309863)) (node (node (lf 29140078370853) (lf 9298059819944828796958) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259987013) (lf 8265105227498765598796) (lf 57729259987013) (lf 57729259987013)) (lf 128108474212521) (lf 3285391)) (node (node (lf 59926403915789) (lf 7527082324569524437036) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854107422429315212) (lf 9076734911060837531662) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1108019665060905138) (lf 1008898681950502947)))) (node (node (node (node (lf 1138821) (lf 1135014320024813612) (lf 1138821) (lf 1138821)) (node (lf 11142112669538808283150) (lf 7527172396562072010796) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16443449555) (lf 1228822) (lf 16443449555) (lf 16443449555)) (lf 16712114357)) (node (node (lf 1155085) (lf 1144019866924638272) (lf 1155085) (lf 1155085)) (node (lf 12282405033) (lf 7527091336166825705524) (lf 12282405033) (lf 12282405033)) (node (lf 1827037) (lf 127557308317776) (lf 1827037) (lf 1827037)) (lf 1720444884563509310)) (node (node (lf 118209782145159) (lf 9297915704756752678942) (lf 118209782145159) (lf 118209782145159)) (node (lf 17114325167) (lf 9372080996614564446262) (lf 17114325167) (lf 17114325167)) (lf 1990819) (lf 3408193)) (node (node (lf 56628003266567) (lf 9298275992726942973982) (lf 56628003266567) (lf 56628003266567)) (node (lf 128106595147973) (lf 9372081014206750490710) (lf 128106595147973) (lf 128106595147973)) (lf 8389501005) (lf 3416479))) (node (node (node (lf 1409392645) (lf 864790095440904244) (lf 1409392645) (lf 1409392645)) (node (lf 3557187603) (lf 9298122878036193493036) (lf 3557187603) (lf 3557187603)) (node (lf 1098999269451923604) (lf 129753513033766) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 113038991888536552793096246)) (node (node (lf 25840603750407) (lf 1008918477656555596) (lf 25840603750407) (lf 25840603750407)) (node (lf 499755) (lf 9298059832039456702516) (lf 499755) (lf 499755)) (lf 1810637) (lf 3449251)) (node (node (lf 156136825651220) (lf 8264925058224903012382) (lf 156136825651220) (lf 156136825651220)) (node (lf 1630403) (lf 9150548936441364922432) (lf 1630403) (lf 1630403)) (lf 16443547845) (lf 3457353)) (node (node (lf 57727112241189) (lf 7379562412976084877352) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262138234951729288) (lf 127552476479496) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1957999) (lf 810734798842003486))) (node (node (node (lf 2617368583) (lf 1144013269854871604) (lf 2617368583) (lf 2617368583)) (node (lf 11363716799950764785700) (lf 100067235512366) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 9076798002144061571270) (lf 134154378182736) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9372063017957968363702)) (node (node (lf 114358739894408) (lf 16644595832) (lf 114358739894408) (lf 114358739894408)) (node (lf 8389140541) (lf 9371909858729212428340) (lf 8389140541) (lf 8389140541)) (lf 1843297) (lf 3490077)) (node (node (lf 1843393) (lf 100066161770526) (lf 1843393) (lf 1843393)) (node (lf 12027736542807803314182) (lf 9150548940839411433544) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16040911015) (lf 3375457)) (node (node (lf 1400875) (lf 138549740404776) (lf 1400875) (lf 1400875)) (node (lf 130305886871749) (lf 127552476479496) (lf 130305886871749) (lf 130305886871749)) (lf 7449944145) (lf 1116979577060089886))) (node (node (node (lf 2751537159) (lf 900827140743299136) (lf 2751537159) (lf 2751537159)) (node (lf 11437260579116744491030) (lf 112161863598126) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15101272279) (lf 8560226106682844512324) (lf 15101272279) (lf 15101272279)) (lf 16712114409)) (node (node (lf 98966046916740) (lf 1135030262339436640) (lf 98966046916740) (lf 98966046916740)) (node (lf 4362592303) (lf 9150503894947532996662) (lf 4362592303) (lf 4362592303)) (lf 843811) (lf 3391789)) (node (node (lf 88255274414894044026257412) (lf 8265060166213724373022) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 44535120453641) (lf 9150593979034708475980) (lf 44535120453641) (lf 44535120453641)) (lf 1049465172316979368) (lf 3482023)) (node (node (lf 11068532865973856059404) (lf 9150395803058917769260) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 5436448841) (lf 90169885884436) (lf 5436448841) (lf 5436448841)) (lf 68727329415221) (lf 810742494416699427)))) (node (node (node (node (lf 1138823) (lf 810743601377476654) (lf 1138823) (lf 1138823)) (node (lf 11142328850567594819598) (lf 9371846803936382615596) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16443400341) (lf 118757322850326) (lf 16443400341) (lf 16443400341)) (lf 16443547829)) (node (node (lf 5167751181) (lf 963880282359513160) (lf 5167751181) (lf 5167751181)) (node (lf 16711606441) (lf 9150404814656219037748) (lf 16711606441) (lf 16711606441)) (node (lf 1827019) (lf 127557845188696) (lf 1827019) (lf 1827019)) (lf 140204243140798)) (node (node (lf 963870385950048390) (lf 7379472335485979164702) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 175926223028284) (lf 9371846814931498893376) (lf 175926223028284) (lf 175926223028284)) (lf 7852630117) (lf 3522881)) (node (node (lf 100617059377319) (lf 6715389554328785485864) (lf 100617059377319) (lf 100617059377319)) (node (lf 128107668906183) (lf 9076437670186895654920) (lf 128107668906183) (lf 128107668906183)) (lf 68726792233005) (lf 3539325))) (node (node (node (lf 4630814725) (lf 12080021539) (lf 4630814725) (lf 4630814725)) (node (lf 92487031301390908245950482) (lf 9371954890327439704108) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48934106488855) (lf 114362363281476) (lf 48934106488855) (lf 48934106488855)) (lf 140204444672231)) (node (node (lf 11745222795) (lf 1135019269370642508) (lf 11745222795) (lf 11745222795)) (node (lf 1414164371881738282) (lf 8265060178308352278580) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 6510338135) (lf 3211529)) (node (node (lf 1288081172555022350) (lf 6715425577628246376478) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 11953832472922519257092) (lf 9372062987713613070400) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1892455) (lf 3539277)) (node (node (lf 1333122667058069512) (lf 8265006128515753967656) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 13758980235) (lf 7969876220142187741192) (lf 13758980235) (lf 13758980235)) (lf 7449927727) (lf 864780749256523806))) (node (node (node (lf 4765048839) (lf 900819985864613942) (lf 4765048839) (lf 4765048839)) (node (lf 12148170901) (lf 9297978763947629002798) (lf 12148170901) (lf 12148170901)) (node (lf 9076798002144061472918) (lf 130856380121176) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 9372058511608756486326)) (node (node (lf 12013707411) (lf 17046986878) (lf 12013707411) (lf 12013707411)) (node (lf 499757) (lf 9298276004821570879540) (lf 499757) (lf 499757)) (lf 1585320401457348696) (lf 3440927)) (node (node (lf 319523) (lf 7379562407478526738462) (lf 319523) (lf 319523)) (node (lf 1035945575462789314) (lf 9371954905720602493000) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 1908841) (lf 3490145)) (node (node (lf 11745468587) (lf 9298167911833444024360) (lf 11745468587) (lf 11745468587)) (node (lf 130306155323533) (lf 1146892) (lf 130306155323533) (lf 130306155323533)) (lf 202317522370640) (lf 1135014319085289502))) (node (node (node (lf 13490004103) (lf 12886237248) (lf 13490004103) (lf 13490004103)) (node (lf 11437512784544503480342) (lf 117659421818926) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 136904298930391) (lf 127556503011396) (lf 136904298930391) (lf 136904298930391)) (lf 2072701)) (node (node (lf 3691241495) (lf 1135043458626453624) (lf 3691241495) (lf 3691241495)) (node (lf 4228309023) (lf 123157516910646) (lf 4228309023) (lf 4228309023)) (lf 1925349) (lf 3375413)) (node (node (lf 99517413499013) (lf 117658348077086) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933703852101) (lf 123159664394326) (lf 48933703852101) (lf 48933703852101)) (lf 7449976939) (lf 3277173)) (node (node (lf 130304812884133) (lf 7527091331768779194412) (lf 130304812884133) (lf 130304812884133)) (node (lf 123709085556937) (lf 118757188632596) (lf 123709085556937) (lf 123709085556937)) (lf 68727329300533) (lf 819749694678155308)))) (node (node (node (node (lf 1204363) (lf 878307492130979886) (lf 1204363) (lf 1204363)) (node (lf 855780147877691534) (lf 9150503889449974857772) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14564237461) (lf 7969741127546529169444) (lf 14564237461) (lf 14564237461)) (lf 69827109511223)) (node (node (lf 112711552835723) (lf 1135017068199903304) (lf 112711552835723) (lf 112711552835723)) (node (lf 16711688361) (lf 7527136372163099492404) (lf 16711688361) (lf 16711688361)) (node (lf 8389402717) (lf 130857453863016) (lf 8389402717) (lf 8389402717)) (lf 3187075)) (node (node (lf 5972877321) (lf 9150359766565317345310) (lf 5972877321) (lf 5972877321)) (node (lf 21475369020) (lf 9150503900445091135552) (lf 21475369020) (lf 21475369020)) (lf 6778560549) (lf 3227973)) (node (node (lf 127005875364007) (lf 9150359772062875484200) (lf 127005875364007) (lf 127005875364007)) (node (lf 119310502109321) (lf 7969732104954111623176) (lf 119310502109321) (lf 119310502109321)) (lf 139104127590605) (lf 3441023))) (node (node (node (lf 11074117765) (lf 963869282075697204) (lf 11074117765) (lf 11074117765)) (node (lf 12282388627) (lf 6715425586424339398702) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215052822) (lf 114362497499206) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 136905775440055)) (node (node (lf 783713206178758790) (lf 14362001443) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1564851) (lf 117659824472116) (lf 1564851) (lf 1564851)) (lf 6376054815) (lf 3211535)) (node (node (lf 12819095703) (lf 98966650126366) (lf 12819095703) (lf 12819095703)) (node (lf 13758963909) (lf 9298077857433082495048) (lf 13758963909) (lf 13758963909)) (lf 7986798631) (lf 3359063)) (node (node (lf 11342766217) (lf 8265042157312772997160) (lf 11342766217) (lf 11342766217)) (node (lf 59928820162629) (lf 7969885227341442498568) (lf 59928820162629) (lf 59928820162629)) (lf 139654017663206) (lf 918821190502735902))) (node (node (node (lf 10134610055) (lf 963870386754863158) (lf 10134610055) (lf 10134610055)) (node (lf 12148056213) (lf 7896071250339426730030) (lf 12148056213) (lf 12148056213)) (node (lf 66526963769431) (lf 1949806) (lf 66526963769431) (lf 66526963769431)) (lf 1693419988264583256)) (node (node (lf 1220629) (lf 1117010363385823299) (lf 1220629) (lf 1220629)) (node (lf 12953559213) (lf 7896071254737473241142) (lf 12953559213) (lf 12953559213)) (lf 15101321433) (lf 3309861)) (node (node (lf 1368227) (lf 9298023791147809767454) (lf 1368227) (lf 1368227)) (node (lf 1035945575395639430) (lf 123158993305676) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 66527500509225) (lf 3195235)) (node (node (lf 15772016811) (lf 95669054717996) (lf 15772016811) (lf 15772016811)) (node (lf 8707854109071898132676) (lf 82472901722126) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7852679219) (lf 900812295390167080))) (node (node (node (lf 900812293645844612) (lf 963875879145463872) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12819292311) (lf 139649654702126) (lf 12819292311) (lf 12819292311)) (node (lf 16711885001) (lf 114362497499206) (lf 16711885001) (lf 16711885001)) (lf 14020088509751603462204)) (node (node (lf 30238650327047) (lf 1144052852273938499) (lf 30238650327047) (lf 30238650327047)) (node (lf 8523341855) (lf 8265105215404137693238) (lf 8523341855) (lf 8523341855)) (lf 1925351) (lf 3506485)) (node (node (lf 8412526040113757855906) (lf 139648580960286) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 48933166948361) (lf 136354475212896) (lf 48933166948361) (lf 48933166948361)) (lf 16040943819) (lf 3277175)) (node (node (lf 1062952877763674252) (lf 9297978762848117375020) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 123159329734856) (lf 114359142055956) (lf 123159329734856) (lf 123159329734856)) (lf 136905641320629) (lf 11543085091))))) (node (node (node (node (node (lf 548875) (lf 1008900885470511148) (lf 548875) (lf 548875)) (node (lf 61026049810471) (lf 8265006130714777223212) (lf 61026049810471) (lf 61026049810471)) (node (lf 16309215443) (lf 114359276273686) (lf 16309215443) (lf 16309215443)) (lf 16980582645)) (node (node (lf 11476787339) (lf 1135012667535679552) (lf 11476787339) (lf 11476787339)) (node (lf 135801968320663) (lf 9298167915131978907694) (lf 135801968320663) (lf 135801968320663)) (node (lf 778315) (lf 135253218738246) (lf 778315) (lf 778315)) (lf 1139544861982818492)) (node (node (lf 100615985488007) (lf 7527028273677414498334) (lf 100615985488007) (lf 100615985488007)) (node (lf 12819292319) (lf 9371954895824997842998) (lf 12819292319) (lf 12819292319)) (lf 1925315) (lf 3506491)) (node (node (lf 30239724216359) (lf 9150593953745941037086) (lf 30239724216359) (lf 30239724216359)) (node (lf 57730333745161) (lf 139654889193596) (lf 57730333745161) (lf 57730333745161)) (lf 68726792478765) (lf 3219847))) (node (node (node (lf 7158066364012550996100) (lf 1144009973803499566) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8781505959233624260750) (lf 139649520484396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 990910679371776148) (lf 114360350015526) (lf 990910679371776148) (lf 990910679371776148)) (lf 69826975031351)) (node (node (lf 918828891447050372) (lf 13690830915) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 136352328220840) (lf 7527172400960118521908) (lf 136352328220840) (lf 136352328220840)) (lf 1843421) (lf 3326211)) (node (node (lf 153937533632520) (lf 7379481342685233922078) (lf 153937533632520) (lf 153937533632520)) (node (lf 614467) (lf 136352327729216) (lf 614467) (lf 614467)) (lf 16443613413) (lf 3211591)) (node (node (lf 8486322024707295297670) (lf 8264961092519480180776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8560262142083443769540) (lf 108860778528776) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1135037413930598572) (lf 878296495940796446))) (node (node (node (lf 7231862348606289805445) (lf 1135006073083625524) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 64324987412501) (lf 8264952088618760306734) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804250415255) (lf 127557308317776) (lf 135804250415255) (lf 135804250415255)) (lf 140204310323383)) (node (node (lf 1155209) (lf 15033983072) (lf 1155209) (lf 1155209)) (node (lf 4362575925) (lf 8265105214304626065460) (lf 4362575925) (lf 4362575925)) (lf 17114587351) (lf 3391773)) (node (node (lf 999903581552427150) (lf 9371756724247253647390) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8412634141899923931268) (lf 138551887888456) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15638257831) (lf 3490139)) (node (node (lf 128104447385737) (lf 8265060171711282511912) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344237589254090412032012) (lf 114358336749576) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1144045712696983726) (lf 963859941058854942))) (node (node (node (lf 13356032135) (lf 1135007169977540662) (lf 13356032135) (lf 13356032135)) (node (lf 1499191) (lf 7896107279136445759534) (lf 1499191) (lf 1499191)) (node (lf 6510288969) (lf 8560181070686570725444) (lf 6510288969) (lf 6510288969)) (lf 16712130793)) (node (node (lf 3556941829) (lf 1144031961552699459) (lf 3556941829) (lf 3556941829)) (node (lf 1135012671898681516) (lf 112162400469046) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 1013431976714764496) (lf 3326247)) (node (node (lf 24741763391493) (lf 9371846796239801221150) (lf 24741763391493) (lf 24741763391493)) (node (lf 40136939708425) (lf 9150548943038434689100) (lf 40136939708425) (lf 40136939708425)) (lf 136904835670185) (lf 3375473)) (node (node (lf 11068316684945203691532) (lf 98967589650476) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8707854109071898083468) (lf 9076770939857856561166) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2007157) (lf 1008913530189774888)))) (node (node (node (node (lf 1204357) (lf 1144008874291871788) (lf 1204357) (lf 1204357)) (node (lf 11142328850567594852390) (lf 109962706092076) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14564352149) (lf 7674728322658879438870) (lf 14564352149) (lf 14564352149)) (lf 16980549861)) (node (node (lf 3020005387) (lf 1144021520621748288) (lf 3020005387) (lf 3020005387)) (node (lf 16711606453) (lf 100067638165556) (lf 16711606453) (lf 16711606453)) (node (lf 1810643) (lf 129756331606096) (lf 1810643) (lf 1810643)) (lf 1720444884026638398)) (node (node (lf 819742003734659206) (lf 9371702681051725103134) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 17114325151) (lf 7527172407557188288576) (lf 17114325151) (lf 17114325151)) (lf 8929278100447367282850) (lf 3440961)) (node (node (lf 88859811084653856798556166) (lf 9372062969021915398174) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 110514274869385) (lf 9298276029010826690656) (lf 110514274869385) (lf 110514274869385)) (lf 8389500973) (lf 3441021))) (node (node (node (lf 2483134469) (lf 900827139937992756) (lf 2483134469) (lf 2483134469)) (node (lf 7717953587) (lf 9371909854331165917228) (lf 7717953587) (lf 7717953587)) (node (lf 1098999269854576788) (lf 1359910) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 140204444672243)) (node (node (lf 1215988393071165446) (lf 1008918479804039244) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 516147) (lf 9371846808334429126708) (lf 516147) (lf 516147)) (lf 2072797) (lf 3482023)) (node (node (lf 156136825651212) (lf 9150368773764572102686) (lf 156136825651212) (lf 156136825651212)) (node (lf 1663171) (lf 9298122889031309770816) (lf 1663171) (lf 1663171)) (lf 16443547813) (lf 3391821)) (node (node (lf 57727112241161) (lf 7527136365566029725736) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443769480) (lf 1114120) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 8523735147) (lf 878300893987373086))) (node (node (node (lf 4764852231) (lf 1144021519816441908) (lf 4764852231) (lf 4764852231)) (node (lf 11363716799950764785684) (lf 7896026214343152943150) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 8191327264458147414166) (lf 135253889826896) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 9372063017957968232630)) (node (node (lf 1204243) (lf 16912769148) (lf 1204243) (lf 1204243)) (node (lf 4094074925) (lf 9150593965840568942644) (lf 4094074925) (lf 4094074925)) (lf 53332690018385) (lf 3522845)) (node (node (lf 15033958558) (lf 7896026205547059920926) (lf 15033958558) (lf 15033958558)) (node (lf 98531217821732469624815622) (lf 9298122893429356281928) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16577781959) (lf 3408225)) (node (node (lf 3154485291) (lf 9298122875837170237480) (lf 3154485291) (lf 3154485291)) (node (lf 112713566560397) (lf 130851011411976) (lf 112713566560397) (lf 112713566560397)) (lf 7315726417) (lf 1116999920575774750))) (node (node (node (lf 4899282953) (lf 918839882200645667) (lf 4899282953) (lf 4899282953)) (node (lf 11437512784544503578662) (lf 7896125293534955274286) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564384969) (lf 114362363281476) (lf 14564384969) (lf 14564384969)) (lf 16712114393)) (node (node (lf 1237015) (lf 1144037461594194016) (lf 1237015) (lf 1237015)) (node (lf 4362592287) (lf 9298077847537477845046) (lf 4362592287) (lf 4362592287)) (lf 942147) (lf 3457325)) (node (node (lf 99517413531813) (lf 9150503881753393463326) (lf 99517413531813) (lf 99517413531813)) (node (lf 57730333745223) (lf 9298167931624653324364) (lf 57730333745223) (lf 57730333745223)) (lf 9150634525732254580904) (lf 3178869)) (node (node (lf 11068532865973856010252) (lf 9297969755648862617644) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 6510223437) (lf 107762072190996) (lf 6510223437) (lf 6510223437)) (lf 68727597867109) (lf 810742501865848876)))) (node (node (node (node (lf 1204359) (lf 878300895061114926) (lf 1204359) (lf 1204359)) (node (lf 96218744414351) (lf 112161729380396) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443482329) (lf 127553416003606) (lf 16443482329) (lf 16443482329)) (lf 9298276040563618513076)) (node (node (lf 9887797121270128132100) (lf 963880277192015939) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12953493673) (lf 9297978767246163886132) (lf 12953493673) (lf 12953493673)) (node (lf 1728715) (lf 130856380121176) (lf 1728715) (lf 1728715)) (lf 140203706269886)) (node (node (lf 963870386419851398) (lf 94568603549726) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 175926223028284) (lf 112163071557696) (lf 175926223028284) (lf 175926223028284)) (lf 7315693605) (lf 3547567)) (node (node (lf 96218610196615) (lf 7084324435803647606824) (lf 96218610196615) (lf 96218610196615)) (node (lf 119310502125705) (lf 81372987424776) (lf 119310502125705) (lf 119310502125705)) (lf 139104127639757) (lf 3359103))) (node (node (node (lf 10000343173) (lf 12080930868) (lf 10000343173) (lf 10000343173)) (node (lf 12282405043) (lf 9298276000423524368428) (lf 12282405043) (lf 12282405043)) (node (lf 65426780905495) (lf 118760409858116) (lf 65426780905495) (lf 65426780905495)) (lf 140204444672215)) (node (node (lf 10671480967) (lf 1144026466477916236) (lf 10671480967) (lf 10671480967)) (node (lf 1564861) (lf 9150503893848021368884) (lf 1564861) (lf 1564861)) (lf 8523620447) (lf 3178765)) (node (node (lf 1288081174635470870) (lf 7084360459103108497438) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 97926681079912863791333380) (lf 9372081002112122585152) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7047274567) (lf 3178833)) (node (node (lf 11342766245) (lf 9150449844055423057960) (lf 11342766245) (lf 11342766245)) (node (lf 15772246155) (lf 8560172030501967134728) (lf 15772246155) (lf 15772246155)) (lf 8523735087) (lf 900809546275553310))) (node (node (node (lf 10134560903) (lf 918834384642531382) (lf 10134560903) (lf 10134560903)) (node (lf 12685058213) (lf 9371765740242601426990) (lf 12685058213) (lf 12685058213)) (node (lf 9076798001593970114710) (lf 1769560) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2039929)) (node (node (lf 12013723795) (lf 17046683715) (lf 12013723795) (lf 12013723795)) (node (lf 8389107757) (lf 9372080995515052818484) (lf 8389107757) (lf 8389107757)) (lf 1585320401457348688) (lf 3490079)) (node (node (lf 352291) (lf 7527136360068471586846) (lf 352291) (lf 352291)) (node (lf 963880284776317062) (lf 9372062992111659581512) (lf 963880284776317062) (lf 963880284776317062)) (lf 8121032777) (lf 3514795)) (node (node (lf 11611234443) (lf 9371954888128416448552) (lf 11611234443) (lf 11611234443)) (node (lf 130306960629957) (lf 107761535320076) (lf 130306960629957) (lf 130306960629957)) (lf 202317522337872) (lf 1144003926154002462))) (node (node (node (lf 11342520453) (lf 12885450816) (lf 11342520453) (lf 11342520453)) (node (lf 12282388647) (lf 123156980039726) (lf 12282388647) (lf 12282388647)) (node (lf 136903762043081) (lf 129755526299716) (lf 136903762043081) (lf 136903762043081)) (lf 1711436585663037500)) (node (node (lf 5838725143) (lf 1144050655733727352) (lf 5838725143) (lf 5838725143)) (node (lf 8523341879) (lf 136351656640566) (lf 8523341879) (lf 8523341879)) (lf 1990885) (lf 3391797)) (node (node (lf 125906229502117) (lf 123155906297886) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874309) (lf 136353804124246) (lf 57729796874309) (lf 57729796874309)) (lf 16040960235) (lf 3309941)) (node (node (lf 846771849111306380) (lf 100067101294636) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027432137) (lf 134150351650836) (lf 14027432137) (lf 14027432137)) (lf 13724918087124272316468) (lf 864785697394393132)))) (node (node (node (node (lf 1335435) (lf 11678277678) (lf 1335435) (lf 1335435)) (node (lf 1071961176664260774) (lf 117659287601196) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16443482309) (lf 114360215797796) (lf 16443482309) (lf 16443482309)) (lf 66528440148023)) (node (node (lf 11610988677) (lf 1135017070347386952) (lf 11610988677) (lf 11610988677)) (node (lf 105565331554472) (lf 105565196386356) (lf 105565331554472) (lf 105565331554472)) (node (lf 794717) (lf 130857722298476) (lf 794717) (lf 794717)) (lf 3195139)) (node (node (lf 5972860937) (lf 9371720695450234617886) (lf 5972860937) (lf 5972860937)) (node (lf 1581247) (lf 9298077853035035983936) (lf 1581247) (lf 1581247)) (lf 15906709733) (lf 3260741)) (node (node (lf 6715398561535624495238) (lf 9371720700947792756776) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 128106595131529) (lf 91268592222216) (lf 128106595131529) (lf 128106595131529)) (lf 139104127590573) (lf 3506559))) (node (node (node (lf 13221601413) (lf 1008905279020367907) (lf 13221601413) (lf 13221601413)) (node (lf 16308953267) (lf 7379508373079091216430) (lf 16308953267) (lf 16308953267)) (node (lf 135804250415315) (lf 118760544075846) (lf 135804250415315) (lf 135804250415315)) (lf 136905775308983)) (node (node (lf 1171597) (lf 14362632278) (lf 1171597) (lf 1171597)) (node (lf 1564843) (lf 123157382692916) (lf 1564843) (lf 1564843)) (lf 8523603999) (lf 3244303)) (node (node (lf 14966579351) (lf 7896017198347805163550) (lf 14966579351) (lf 14966579351)) (node (lf 125907840344261) (lf 9371864833728054919240) (lf 125907840344261) (lf 125907840344261)) (lf 6912794663) (lf 3424599)) (node (node (lf 15637749927) (lf 9150485872852442087464) (lf 15637749927) (lf 15637749927)) (node (lf 44535388872717) (lf 8560181037701221892104) (lf 44535388872717) (lf 44535388872717)) (lf 1144045712696983726) (lf 918841536971112478))) (node (node (node (lf 11208351879) (lf 963877534855512118) (lf 11208351879) (lf 11208351879)) (node (lf 16443154597) (lf 8265006131814288850990) (lf 16443154597) (lf 16443154597)) (node (lf 6510288983) (lf 1998964) (lf 6510288983) (lf 6510288983)) (lf 1693419988264484952)) (node (node (lf 172051) (lf 1117010368419266646) (lf 172051) (lf 172051)) (node (lf 16980123837) (lf 8265006136212335362102) (lf 16980123837) (lf 16980123837)) (lf 15101321425) (lf 3326245)) (node (node (lf 1400995) (lf 109961766567966) (lf 1400995) (lf 1400995)) (node (lf 1646665) (lf 136353133035596) (lf 1646665) (lf 1646665)) (lf 136904835915977) (lf 3260771)) (node (node (lf 8633859947400709554314) (lf 6715425585324827770924) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8117504253868195217548) (lf 114358739402766) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16577896691) (lf 900827139132686376))) (node (node (node (lf 1006739467) (lf 963877535526600768) (lf 1006739467) (lf 1006739467)) (node (lf 16577454263) (lf 8265105211006091182126) (lf 16577454263) (lf 16577454263)) (node (lf 136904298930377) (lf 8560262136579375169606) (lf 136904298930377) (lf 136904298930377)) (lf 139104597410012)) (node (node (lf 47832447049751) (lf 1144052856904466556) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953575607) (lf 9298122883533751631926) (lf 12953575607) (lf 12953575607)) (lf 1990887) (lf 3359031)) (node (node (lf 8412490009117514285188) (lf 8265105202209998159902) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259970569) (lf 138553498501216) (lf 57729259970569) (lf 57729259970569)) (lf 16040943787) (lf 3424633)) (node (node (lf 8707709974640019669132) (lf 9371765739143089799212) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728595) (lf 127553281785876) (lf 1728595) (lf 1728595)) (lf 16980549875) (lf 11544059948))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008913530458210348) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 61026049810447) (lf 9150449846254446313516) (lf 61026049810447) (lf 61026049810447)) (node (lf 14430134419) (lf 118757322850326) (lf 14430134419) (lf 14430134419)) (lf 139104933028021)) (node (node (lf 13624270987) (lf 1135014321366990912) (lf 13624270987) (lf 13624270987)) (node (lf 9076653868811560468630) (lf 9371954891426951331886) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680011) (lf 8560262142076933308496) (lf 680011) (lf 680011)) (lf 1720444884563640414)) (node (node (lf 118208171532423) (lf 92369580261406) (lf 118208171532423) (lf 118208171532423)) (node (lf 17114325175) (lf 9298276005921082507318) (lf 17114325175) (lf 17114325175)) (lf 1925283) (lf 3350935)) (node (node (lf 30239724199943) (lf 9298167906335885885470) (lf 30239724199943) (lf 30239724199943)) (node (lf 99135754527527676485877828) (lf 9150593984532266614870) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 8389501029) (lf 3375485))) (node (node (node (lf 1409359877) (lf 1144021519413788718) (lf 1409359877) (lf 1409359877)) (node (lf 1466419) (lf 8265105209906579554348) (lf 1466419) (lf 1466419)) (node (lf 1098999269854691476) (lf 118758396592166) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 65427854778423)) (node (node (lf 1171471) (lf 13691805772) (lf 1171471) (lf 1171471)) (node (lf 516157) (lf 109963242962996) (lf 516157) (lf 516157)) (lf 15101305037) (lf 3350935)) (node (node (lf 156134677839884) (lf 95668115193886) (lf 156134677839884) (lf 156134677839884)) (node (lf 680003) (lf 138551351017536) (lf 680003) (lf 680003)) (lf 15906676933) (lf 3293511)) (node (node (lf 1384489) (lf 9297978760649094119464) (lf 1384489) (lf 1384489)) (node (lf 7969930299079227113608) (lf 114358336749576) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1067481769849749676) (lf 878297595452440606))) (node (node (node (lf 1006706695) (lf 1135006070465912884) (lf 1006706695) (lf 1006706695)) (node (lf 64324987297813) (lf 9371756733043346669614) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116164759) (lf 129756331606096) (lf 135804116164759) (lf 135804116164759)) (lf 140204310192311)) (node (node (lf 1712269) (lf 16644333688) (lf 1712269) (lf 1712269)) (node (lf 4362575917) (lf 9150548929844295155764) (lf 4362575917) (lf 4362575917)) (lf 14967038111) (lf 3440925)) (node (node (lf 1581215) (lf 7379517371482252951582) (lf 1581215) (lf 1581215)) (node (lf 1630279) (lf 139651399532616) (lf 1630279) (lf 1630279)) (lf 16577847527) (lf 3539291)) (node (node (lf 15637749897) (lf 117659019165736) (lf 15637749897) (lf 15637749897)) (node (lf 100344827939109294114947084) (lf 8560262102494514708488) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7449976937) (lf 963877533244899358))) (node (node (node (lf 7305658333200028598407) (lf 1144014371850010678) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 65424633258023) (lf 9150485876150976970798) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120967257) (lf 108864805060676) (lf 8120967257) (lf 8120967257)) (lf 16712130777)) (node (node (lf 12147925139) (lf 1117015863829921888) (lf 12147925139) (lf 12147925139)) (node (lf 1564735) (lf 7896125297933001785398) (lf 1564735) (lf 1564735)) (lf 827459) (lf 3457321)) (node (node (lf 55528357437477) (lf 112160789856286) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933703852103) (lf 9298122895628379537484) (lf 48933703852103) (lf 48933703852103)) (lf 1117020816129425608) (lf 3408241)) (node (node (lf 11068532865973856059428) (lf 7896017206044386557996) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1712209) (lf 82473304375316) (lf 1712209) (lf 1712209)) (lf 68727597867123) (lf 1134999476013858856)))) (node (node (node (node (lf 1335429) (lf 1144008871808360492) (lf 1335429) (lf 1335429)) (node (lf 11142328842320922066958) (lf 7896107278036934131756) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 16443400389) (lf 7674737329858134196246) (lf 16443400389) (lf 16443400389)) (lf 139104664461493)) (node (node (lf 3020005381) (lf 13422362691) (lf 3020005381) (lf 3020005381)) (node (lf 12953510057) (lf 7896026217641687826484) (lf 12953510057) (lf 12953510057)) (node (lf 1810635) (lf 130855843250256) (lf 1810635) (lf 1810635)) (lf 140204243271902)) (node (node (lf 963857191810515078) (lf 6641602572536254922782) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1581121) (lf 109964048269376) (lf 1581121) (lf 1581121)) (lf 1876069) (lf 3473729)) (node (node (lf 88859811120682653817520134) (lf 9372080983420424912926) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107132035271) (lf 9372063005305799114848) (lf 128107132035271) (lf 128107132035271)) (lf 7315497005) (lf 3473789))) (node (node (node (lf 4630618117) (lf 918833285130903604) (lf 4630618117) (lf 4630618117)) (node (lf 3691405331) (lf 9150593961442522431532) (lf 3691405331) (lf 3691405331)) (node (lf 1761367) (lf 8560262118987189125158) (lf 1761367) (lf 1761367)) (lf 136905775538391)) (node (node (lf 1215997189164187654) (lf 1117004870861127756) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 516139) (lf 112162266251316) (lf 516139) (lf 516139)) (lf 16980353229) (lf 3514795)) (node (node (lf 1302559) (lf 9297942726354516951070) (lf 1302559) (lf 1302559)) (node (lf 1728707) (lf 9371909865326282195008) (lf 1728707) (lf 1728707)) (lf 15369543845) (lf 3457357)) (node (node (lf 57727112224777) (lf 105564391079976) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443753096) (lf 7305793433487435923464) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 7449960495) (lf 819744752982736926))) (node (node (node (lf 2617434119) (lf 864791194952532022) (lf 2617434119) (lf 2617434119)) (node (lf 11363716799950764670996) (lf 8264961095818015064110) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 9076798002144061571222) (lf 1704016) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9150697582724241866934)) (node (node (lf 1543675923) (lf 16912449603) (lf 1543675923) (lf 1543675923)) (node (lf 499765) (lf 9298167918430513791028) (lf 499765) (lf 499765)) (lf 12986944728738600517712) (lf 3359007)) (node (node (lf 1335331) (lf 8264961087021922041886) (lf 1335331) (lf 1335331)) (node (lf 12027736550504384708614) (lf 9371909869724328706120) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16577781927) (lf 3440993)) (node (node (lf 7181033515) (lf 9371909852132142661672) (lf 7181033515) (lf 7181033515)) (node (lf 130305886871693) (lf 135249057988616) (lf 130305886871693) (lf 130305886871693)) (lf 1657385143260479568) (lf 1134996726899245086))) (node (node (node (lf 9740205152082650513412) (lf 918839882200670272) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11437512784544503578646) (lf 8265060175009817395246) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711885015) (lf 8560262135479863541828) (lf 16711885015) (lf 16711885015)) (lf 16712016089)) (node (node (lf 2080563219) (lf 1135043456478969976) (lf 2080563219) (lf 2080563219)) (node (lf 8523358271) (lf 9371864823832450269238) (lf 8523358271) (lf 8523358271)) (lf 106994141370981130044981282) (lf 3359023)) (node (node (lf 95119098552453) (lf 9298077834343338311710) (lf 95119098552453) (lf 95119098552453)) (node (lf 48933166964745) (lf 9371954907919625748556) (lf 48933166964745) (lf 48933166964745)) (lf 1117020816129196200) (lf 3195253)) (node (node (lf 95119232770189) (lf 9371756731943835041836) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510223433) (lf 108861583835156) (lf 6510223433) (lf 6510223433)) (lf 68727597867061) (lf 878300894926897196)))) (node (node (node (node (lf 1335431) (lf 819750800632234030) (lf 1335431) (lf 1335431)) (node (lf 131403384971431) (lf 7896125292435443646508) (lf 131403384971431) (lf 131403384971431)) (node (lf 14832836757) (lf 129752439291926) (lf 14832836757) (lf 14832836757)) (lf 2023543)) (node (node (lf 11610988683) (lf 963880284506996808) (lf 11610988683) (lf 11610988683)) (node (lf 16711688373) (lf 9371765743541136310324) (lf 16711688373) (lf 16711688373)) (node (lf 122060556353738) (lf 135254426697816) (lf 122060556353738) (lf 122060556353738)) (lf 1148553160883421374)) (node (node (lf 1543675913) (lf 7895981169550786134046) (lf 1543675913) (lf 1543675913)) (node (lf 175926223028284) (lf 7896125303430559924288) (lf 175926223028284) (lf 175926223028284)) (lf 7852564549) (lf 3178821)) (node (node (lf 127005875314855) (lf 7379472340983537303592) (lf 127005875314855) (lf 127005875314855)) (node (lf 128106595147913) (lf 82472499068936) (lf 128106595147913) (lf 128106595147913)) (lf 139104127639725) (lf 3383707))) (node (node (node (lf 11074084997) (lf 12080144436) (lf 11074084997) (lf 11074084997)) (node (lf 12148170899) (lf 9372062976718496792620) (lf 12148170899) (lf 12148170899)) (node (lf 103366625961301253300994070) (lf 127556503011396) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 140204444672183)) (node (node (lf 11745222791) (lf 1144026463994478659) (lf 11745222791) (lf 11745222791)) (node (lf 1548467) (lf 9298077846437966217268) (lf 1548467) (lf 1548467)) (lf 6510338079) (lf 3244301)) (node (node (lf 1288081174635470862) (lf 7379508364282998194206) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 11953940559313576148996) (lf 112163608428616) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7986864231) (lf 3244369)) (node (node (lf 92919941079177) (lf 109962437656616) (lf 92919941079177) (lf 92919941079177)) (node (lf 1053954476615417994) (lf 107761266884616) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 140203773485231) (lf 900806791725080606))) (node (node (node (lf 11208302727) (lf 12214255651) (lf 11208302727) (lf 11208302727)) (node (lf 12685058197) (lf 7527136368864564609070) (lf 12685058197) (lf 12685058197)) (node (lf 1777753) (lf 1900648) (lf 1777753) (lf 1777753)) (lf 66528440393817)) (node (node (lf 14161207443) (lf 17047249022) (lf 14161207443) (lf 14161207443)) (node (lf 1024061) (lf 7527136373262611120182) (lf 1024061) (lf 1024061)) (lf 1585320401457315920) (lf 3522847)) (node (node (lf 417827) (lf 105563719991326) (lf 417827) (lf 417827)) (node (lf 1035937878814244998) (lf 9372081006510169096264) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 8121032745) (lf 3539297)) (node (node (lf 15772000427) (lf 9372080988917983051816) (lf 15772000427) (lf 15772000427)) (node (lf 121509793800333) (lf 127552744914956) (lf 121509793800333) (lf 121509793800333)) (lf 202317388120144) (lf 1144001175226966046))) (node (node (node (lf 13490004101) (lf 13087801408) (lf 13490004101) (lf 13490004101)) (node (lf 16577388723) (lf 136351119769646) (lf 16577388723) (lf 16577388723)) (node (lf 15101272265) (lf 7969930297422576746566) (lf 15101272265) (lf 15101272265)) (lf 1711436585662906428)) (node (node (lf 5838659591) (lf 1144050653250650179) (lf 5838659591) (lf 5838659591)) (node (lf 4228243487) (lf 138550679928886) (lf 4228243487) (lf 4228243487)) (lf 1876163) (lf 3424565)) (node (node (lf 125905692565637) (lf 136350046027806) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120437257) (lf 138552827412566) (lf 44535120437257) (lf 44535120437257)) (lf 15906726091) (lf 3162487)) (node (node (lf 1062952877763674276) (lf 7896026213243641315372) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15101206733) (lf 1212436) (lf 15101206733) (lf 15101206733)) (lf 139104933028083) (lf 878307491996762156)))) (node (node (node (node (lf 1597579) (lf 13087653934) (lf 1597579) (lf 1597579)) (node (lf 1071952929991475342) (lf 123156845821996) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14832672917) (lf 127554355527716) (lf 14832672917) (lf 14832672917)) (lf 69826975260759)) (node (node (lf 13758472325) (lf 1144024267454660680) (lf 13758472325) (lf 13758472325)) (node (lf 136352328237236) (lf 8265006135112823734324) (lf 136352328237236) (lf 136352328237236)) (lf 8389369933) (lf 3219847)) (node (node (lf 153933104447496) (lf 6641611579735509680158) (lf 153933104447496) (lf 153933104447496)) (node (lf 1581245) (lf 9371864829330008408128) (lf 1581245) (lf 1581245)) (lf 16443580645) (lf 3293509)) (node (node (lf 8486322024707362447522) (lf 8264925063722461151272) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 128107668971721) (lf 7969741112153366380552) (lf 128107668971721) (lf 128107668971721)) (lf 130307497500845) (lf 136350381572163))) (node (node (node (lf 11074183301) (lf 1008905283517022260) (lf 11074183301) (lf 11074183301)) (node (lf 8929043885775664726162) (lf 7527082325669036064814) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 122610110881991) (lf 127556637229126) (lf 122610110881991) (lf 122610110881991)) (lf 140204310421719)) (node (node (lf 14026924173) (lf 14362001475) (lf 14026924173) (lf 14026924173)) (node (lf 1466539) (lf 136351522422836) (lf 1466539) (lf 1466539)) (lf 15101321431) (lf 3424537)) (node (node (lf 12819095695) (lf 8264952079822667284510) (lf 12819095695) (lf 12819095695)) (node (lf 13490495621) (lf 117661166649416) (lf 13490495621) (lf 13490495621)) (lf 16040927463) (lf 3490135)) (node (node (lf 128104447402121) (lf 9298059825442386935848) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928820162573) (lf 108860778528776) (lf 59928820162573) (lf 59928820162573)) (lf 131407344877742) (lf 10940039198))) (node (node (node (lf 13355835527) (lf 1008906383028650038) (lf 13355835527) (lf 13355835527)) (node (lf 16443154581) (lf 9298023799943902789678) (lf 16443154581) (lf 16443154581)) (node (lf 5973401673) (lf 2015350) (lf 5973401673) (lf 5973401673)) (lf 1693419988130267224)) (node (node (lf 3556941843) (lf 1135024764781297750) (lf 3556941843) (lf 3556941843)) (node (lf 12685058221) (lf 109963377180726) (lf 12685058221) (lf 12685058221)) (lf 15101305049) (lf 3162407)) (node (node (lf 1466531) (lf 7896107270340352737310) (lf 1466531) (lf 1466531)) (node (lf 44535120453701) (lf 138552156323916) (lf 44535120453701) (lf 44535120453701)) (lf 128108608430249) (lf 3309923)) (node (node (lf 1417261) (lf 7084360466799689891884) (lf 1417261) (lf 1417261)) (node (lf 8707800064226900869260) (lf 118756785979406) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16443662547) (lf 918841537642201128))) (node (node (node (lf 2885787659) (lf 1008911880586788928) (lf 2885787659) (lf 2885787659)) (node (lf 12282290327) (lf 9150548926545760272430) (lf 12282290327) (lf 12282290327)) (node (lf 1117015867454570696) (lf 118760544075846) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 139104597409980)) (node (node (lf 100615985488019) (lf 6346436652957855711262) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953575599) (lf 9371909859828724056118) (lf 12953575599) (lf 12953575599)) (lf 1892547) (lf 3424567)) (node (node (lf 8412526037914533249156) (lf 9150548917749667250206) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57730333810761) (lf 139653010145376) (lf 57730333810761) (lf 57730333810761)) (lf 1071986469458493610) (lf 3449251)) (node (node (lf 1062952877763625100) (lf 7527136367765052981292) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1761491) (lf 90170020102166) (lf 1761491) (lf 1761491)) (lf 139104664576181) (lf 11543273516))))) (node (node (node (node (node (lf 1106053) (lf 1116987276527599660) (lf 1106053) (lf 1106053)) (node (lf 61026049777679) (lf 9371810775139363586092) (lf 61026049777679) (lf 61026049777679)) (node (lf 14564352197) (lf 130851950936086) (lf 14564352197) (lf 14564352197)) (lf 16712114405)) (node (node (lf 909820592747806859) (lf 1144019869408149568) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 12953510069) (lf 7084369478396991160372) (lf 12953510069) (lf 12953510069)) (node (lf 1558297154291384394) (lf 118761215164496) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 1720444884563640382)) (node (node (lf 118209782210711) (lf 8264898036627138740254) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819226783) (lf 9372062982216054931510) (lf 12819226783) (lf 12819226783)) (lf 1990851) (lf 3375425)) (node (node (lf 56628540203047) (lf 9371954882630858309662) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912455614661) (lf 9298276023513268551766) (lf 114912455614661) (lf 114912455614661)) (lf 7315693613) (lf 3391869))) (node (node (node (lf 4630585349) (lf 819754099167117364) (lf 4630585349) (lf 4630585349)) (node (lf 3691421747) (lf 9150548925446248644652) (lf 3691421747) (lf 3691421747)) (node (lf 1098997070428668052) (lf 127554489745446) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 113039213253971786519593046)) (node (node (lf 25840603750411) (lf 963882481382768716) (lf 25840603750411) (lf 25840603750411)) (node (lf 499763) (lf 7896107282434980642868) (lf 499763) (lf 499763)) (lf 16980386013) (lf 3416479)) (node (node (lf 156136825323532) (lf 7895990176750040891422) (lf 156136825323532) (lf 156136825323532)) (node (lf 1614019) (lf 139650862661696) (lf 1614019) (lf 1614019)) (lf 15906676901) (lf 3424585)) (node (node (lf 22542605918217) (lf 9371765736944066543656) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560226109437932765320) (lf 118756383326216) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 9298226494919463764140) (lf 810737553727979550))) (node (node (node (lf 1543626759) (lf 1144013272338382900) (lf 1543626759) (lf 1543626759)) (node (lf 11363464594523139899412) (lf 7527091332868290822190) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 135804116066455) (lf 130855843250256) (lf 135804116066455) (lf 135804116066455)) (lf 9372063017957968363734)) (node (node (lf 1712265) (lf 16643981379) (lf 1712265) (lf 1712265)) (node (lf 532541) (lf 9298122882434240004148) (lf 532541) (lf 532541)) (lf 17114587295) (lf 3473693)) (node (node (lf 1843359) (lf 7527091324072197799966) (lf 1843359) (lf 1843359)) (node (lf 12027664485213765386246) (lf 8265105225299742343240) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 16040911047) (lf 3318163)) (node (node (lf 1044928033423917192) (lf 123156577386536) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130306155323595) (lf 118756383326216) (lf 130306155323595) (lf 130306155323595)) (lf 7449976913) (lf 1116982328389730334))) (node (node (node (lf 1122313) (lf 1144021519950659638) (lf 1122313) (lf 1122313)) (node (lf 65424633159703) (lf 9298059828740921819182) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901705) (lf 7969930296323065118788) (lf 8120901705) (lf 8120901705)) (lf 136905641238745)) (node (node (lf 12147925125) (lf 1117015865977405536) (lf 12147925125) (lf 12147925125)) (node (lf 4362592311) (lf 8265060179407863906358) (lf 4362592311) (lf 4362592311)) (lf 843843) (lf 3162411)) (node (node (lf 88255274378863047984037892) (lf 7896125284738862252062) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874311) (lf 9371909871923351961676) (lf 57729796874311) (lf 57729796874311)) (lf 1117020816129425576) (lf 3457393)) (node (node (lf 11068532857727317475340) (lf 8264952087519248678956) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 53331750395977) (lf 7969669061156398088212) (lf 53331750395977) (lf 53331750395977)) (lf 66528306159669) (lf 1144006675268616232)))) (node (node (node (node (lf 1597573) (lf 1144021519279570988) (lf 1597573) (lf 1597573)) (node (lf 11142328850567594852366) (lf 9298059827641410191404) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14161584277) (lf 114359276273686) (lf 14161584277) (lf 14161584277)) (lf 16980549813)) (node (node (lf 5167489029) (lf 13423370312) (lf 5167489029) (lf 5167489029)) (node (lf 16711688375) (lf 8264961099116549947444) (lf 16711688375) (lf 16711688375)) (node (lf 1827027) (lf 135253889826896) (lf 1827027) (lf 1827027)) (lf 140204243271870)) (node (node (lf 963870386419851410) (lf 6715389548831227346974) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 175926223028284) (lf 7896107289032050409536) (lf 175926223028284) (lf 175926223028284)) (lf 7047258149) (lf 3506497)) (node (node (lf 88859811120685952352403462) (lf 6641602578033813061672) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912455614601) (lf 9372081019704308629600) (lf 114912455614601) (lf 114912455614601)) (lf 68726792429613) (lf 3506557))) (node (node (node (lf 2483200005) (lf 918841538447507508) (lf 2483200005) (lf 2483200005)) (node (lf 7717969971) (lf 9298167914032467279916) (lf 7717969971) (lf 7717969971)) (node (lf 65426915254343) (lf 108864805060676) (lf 65426915254343) (lf 65426915254343)) (lf 136905775538359)) (node (node (lf 10671480971) (lf 1135019267223158860) (lf 10671480971) (lf 10671480971)) (node (lf 417835) (lf 7896125296833490157620) (lf 417835) (lf 417835)) (lf 1826911) (lf 3547567)) (node (node (lf 1288063580368977934) (lf 9371729702649489375262) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1613893) (lf 9298276011418640646208) (lf 1613893) (lf 1613893)) (lf 9003074085041038983332) (lf 3490125)) (node (node (lf 1333122667058085896) (lf 7896071247040891846696) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 15772262603) (lf 7674728314962298044424) (lf 15772262603) (lf 15772262603)) (lf 8523735143) (lf 878301993499017246))) (node (node (node (lf 4764917767) (lf 878307492667850806) (lf 4764917767) (lf 4764917767)) (node (lf 12148170917) (lf 9150404811357684154414) (lf 12148170917) (lf 12148170917)) (node (lf 9076770979996205891734) (lf 127557845188696) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 9372063017957162926262)) (node (node (lf 10134659219) (lf 16913031292) (lf 10134659219) (lf 10134659219)) (node (lf 8389107765) (lf 9371954894725486215220) (lf 8389107765) (lf 8389107765)) (lf 12986944728738600517712) (lf 3408159)) (node (node (lf 303139) (lf 9297978755151535980574) (lf 303139) (lf 303139)) (node (lf 127008023060679) (lf 9150593976835685220424) (lf 127008023060679) (lf 127008023060679)) (lf 15503777959) (lf 3473761)) (node (node (lf 90068884478223274941366282) (lf 9150593959243499175976) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306155323589) (lf 129751768203276) (lf 130306155323589) (lf 130306155323589)) (lf 202317522370664) (lf 1134993975838007326))) (node (node (node (lf 11342520455) (lf 918841539252813888) (lf 11342520455) (lf 11342520455)) (node (lf 11437512780695877238806) (lf 9371864819434403758126) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123709622509769) (lf 118760409858116) (lf 123709622509769) (lf 123709622509769)) (lf 1121531563521933528)) (node (node (lf 5838659603) (lf 1135043453861691459) (lf 5838659603) (lf 5838659603)) (node (lf 4228309039) (lf 117659958689846) (lf 4228309039) (lf 4228309039)) (lf 1892581) (lf 3277107)) (node (node (lf 125905692598437) (lf 9371864810638310735902) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729259986953) (lf 9372062994310682837068) (lf 57729259986953) (lf 57729259986953)) (lf 1117020815994978472) (lf 3228021)) (node (node (lf 130303739125925) (lf 7084369473998944649260) (lf 130303739125925) (lf 130303739125925)) (node (lf 1513262256791060552) (lf 114359142055956) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 66528306044981) (lf 819749701120606252)))) (node (node (node (node (lf 1597575) (lf 864786796906020910) (lf 1597575) (lf 1597575)) (node (lf 131403384938639) (lf 8265060173910305767468) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443449541) (lf 91270471270436) (lf 16443449541) (lf 16443449541)) (lf 69827109511255)) (node (node (lf 13758472331) (lf 1117002671837872200) (lf 13758472331) (lf 13758472331)) (node (lf 16711590057) (lf 7379562419573154644020) (lf 16711590057) (lf 16711590057)) (node (lf 6510321741) (lf 129757942218856) (lf 6510321741) (lf 6510321741)) (lf 3162371)) (node (node (lf 5972877333) (lf 8264916051025648255006) (lf 5972877333) (lf 5972877333)) (node (lf 21475369022) (lf 8265060184905422045248) (lf 21475369022) (lf 21475369022)) (lf 7852564517) (lf 3195205)) (node (node (lf 100617059360903) (lf 8264916056523206393896) (lf 100617059360903) (lf 100617059360903)) (node (lf 128107668906181) (lf 90169080578056) (lf 128107668906181) (lf 128107668906181)) (lf 130307900154029) (lf 3408255))) (node (node (node (lf 13221568645) (lf 963869287243235380) (lf 13221568645) (lf 13221568645)) (node (lf 16308936883) (lf 9372080991117006307372) (lf 16308936883) (lf 16308936883)) (node (lf 103367511432038939215151126) (lf 1605700) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 136905775440087)) (node (node (lf 11745353871) (lf 1144026468625399884) (lf 11745353871) (lf 11745353871)) (node (lf 1548459) (lf 9371864822732938641460) (lf 1548459) (lf 1548459)) (lf 8523604055) (lf 3162383)) (node (node (lf 10671546511) (lf 7527082316872943042590) (lf 10671546511) (lf 10671546511)) (node (lf 11953940561512599404548) (lf 7896125307828606435400) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 7986798663) (lf 3342673)) (node (node (lf 128104447402149) (lf 7896107275837910876200) (lf 128104447402149) (lf 128104447402149)) (node (lf 1679437) (lf 7674737322161552801800) (lf 1679437) (lf 1679437)) (lf 140203773452463) (lf 900827138461597726))) (node (node (node (lf 13355786375) (lf 12214362166) (lf 13355786375) (lf 13355786375)) (node (lf 16443220149) (lf 105564793733166) (lf 16443220149) (lf 16443220149)) (node (lf 53332287348809) (lf 1933420) (lf 53332287348809) (lf 53332287348809)) (lf 1693419988264583272)) (node (node (lf 945853788350218387) (lf 1117010366271782998) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12953559221) (lf 105565330604086) (lf 12953559221) (lf 12953559221)) (lf 1585320401323098192) (lf 3227941)) (node (node (lf 1351843) (lf 9150449838557864919070) (lf 1351843) (lf 1351843)) (node (lf 8486466154191170060422) (lf 117661435084876) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7047028777) (lf 3162467)) (node (node (lf 11745452171) (lf 7379481350381815316524) (lf 11745452171) (lf 11745452171)) (node (lf 130305886822541) (lf 129751768203276) (lf 130305886822541) (lf 130305886822541)) (lf 7986913395) (lf 1144021518340046878))) (node (node (node (lf 13490266249) (lf 963875884313002048) (lf 13490266249) (lf 13490266249)) (node (lf 12819292327) (lf 138550143057966) (lf 12819292327) (lf 12819292327)) (node (lf 16711950553) (lf 8560226107782356140102) (lf 16711950553) (lf 16711950553)) (lf 1711436585126035516)) (node (node (lf 5838921751) (lf 1144052854756982908) (lf 5838921751) (lf 5838921751)) (node (lf 8523341871) (lf 139650191573046) (lf 8523341871) (lf 8523341871)) (lf 1876131) (lf 3473717)) (node (node (lf 6641602578041397330052) (lf 138549069316126) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57730333745221) (lf 139652339056726) (lf 57730333745221) (lf 57730333745221)) (lf 15906726059) (lf 3252619)) (node (node (lf 1062944631225090188) (lf 8264961094718503436332) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101206729) (lf 108861583835156) (lf 15101206729) (lf 15101206729)) (lf 16712114419) (lf 918841537910636588)))) (node (node (node (node (lf 1335443) (lf 1008901984982138926) (lf 1335443) (lf 1335443)) (node (lf 1071961176664260750) (lf 136350985551916) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16443285653) (lf 1343524) (lf 16443285653) (lf 16443285653)) (lf 65428660084791)) (node (node (lf 13758734477) (lf 1144024264971190339) (lf 13758734477) (lf 13758734477)) (node (lf 136351657132200) (lf 9298023803242437673012) (lf 136351657132200) (lf 136351657132200)) (lf 761933) (lf 3227907)) (node (node (lf 153937533648916) (lf 6715398556030482104350) (lf 153937533648916) (lf 153937533648916)) (node (lf 565315) (lf 117660629778496) (lf 565315) (lf 565315)) (lf 15638241477) (lf 3342661)) (node (node (lf 8486285992611741450374) (lf 8264952085320225423400) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128107132035209) (lf 91268592222216) (lf 128107132035209) (lf 128107132035209)) (lf 139104127393965) (lf 774708756708950046))) (node (node (node (lf 13221666949) (lf 1008913530995081268) (lf 13221666949) (lf 13221666949)) (node (lf 1482805) (lf 98967723868206) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 1622086) (lf 135804250415303) (lf 135804250415303)) (lf 140204310421687)) (node (node (lf 1171593) (lf 14362894422) (lf 1171593) (lf 1171593)) (node (lf 104466222563498) (lf 138550545711156) (lf 104466222563498) (lf 104466222563498)) (lf 17114603743) (lf 3490073)) (node (node (lf 14966579343) (lf 9150395795362336374814) (lf 14966579343) (lf 14966579343)) (node (lf 15369609413) (lf 123158724870216) (lf 15369609413) (lf 15369609413)) (lf 16577798375) (lf 3359067)) (node (node (lf 11342749833) (lf 9371846801737359360040) (lf 11342749833) (lf 11342749833)) (node (lf 59928551661581) (lf 7969930263337716285448) (lf 59928551661581) (lf 59928551661581)) (lf 139654017663150) (lf 10603749406))) (node (node (node (lf 11208417415) (lf 1116992774085738550) (lf 11208417415) (lf 11208417415)) (node (lf 134702322458773) (lf 7527172397661583638574) (lf 134702322458773) (lf 134702322458773)) (node (lf 8120901719) (lf 7674737355146901635140) (lf 8120901719) (lf 8120901719)) (lf 136905775554793)) (node (node (lf 172037) (lf 1135024762163740739) (lf 172037) (lf 172037)) (node (lf 16980091061) (lf 7896107283534492270646) (lf 16980091061) (lf 16980091061)) (lf 15101305041) (lf 3211559)) (node (node (lf 1351717) (lf 9150485867354883948574) (lf 1351717) (lf 1351717)) (node (lf 48933166964805) (lf 139651667968076) (lf 48933166964805) (lf 48933166964805)) (lf 136904835899561) (lf 3342691)) (node (node (lf 24741897609229) (lf 7379508371979579588652) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132620) (lf 1163278) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16577880275) (lf 11275624488))) (node (node (node (lf 9597722763) (lf 1116998271643877440) (lf 9597722763) (lf 9597722763)) (node (lf 16577388711) (lf 9298122879135705120814) (lf 16577388711) (lf 16577388711)) (node (lf 778333) (lf 127556637229126) (lf 778333) (lf 778333)) (lf 139104597278908)) (node (node (lf 118208171532435) (lf 7084306415907579953182) (lf 118208171532435) (lf 118208171532435)) (node (lf 17114341567) (lf 9150593966940080570422) (lf 17114341567) (lf 17114341567)) (lf 1892515) (lf 3359035)) (node (node (lf 8412526040113556504708) (lf 9298122870339612098590) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852041) (lf 138555109113976) (lf 48933703852041) (lf 48933703852041)) (lf 1941613) (lf 3539321)) (node (node (lf 1433647) (lf 105564659515436) (lf 1433647) (lf 1433647)) (node (lf 1990867) (lf 91269531746326) (lf 1990867) (lf 1990867)) (lf 16443662517) (lf 13087637548))))))
set_option maxRecDepth 524288 in
private def p24002 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13b2243c745090d1c0e39f84868e031d0c24346ef8e82121a158c70305611a7e38082b084631bbc11840058d3e001234bc69700091a8635080048d471a8c0024daf8a02168a6c5c54706a135f60288d8a9adb0ca46be451382ae35b20b3c51302cd35860288d609ae712fc6b94d2d865634b2690c5431a41076e0ad81da833f05640cf419d82b206721dac32b076905fe0ab817e82fb055c0be417982ae05e20bdc15702f5066e0ac819a86af0ca41ab423d82ba08f20bbc15702ed32d616a8cb486870c9c1a14d1f80be347a6a1c3051a85343e1938d0e999f12b466741fd87fa11220fbc1f7056e07f26d6c38b1a1536ae2a38d0a9b5315cc2d0403b8a4a00ea65fc301197d1b8e38286e29b4f09cc15f4da58986348a6bdc54b1af53686373830e8bb70c846d0441d8a9a09fc2ed440f883a103a19ac31f066906360a8818c8347017c0ac82830345368e25184e29b4310c41a54cf580c633d21c8c0610721102e20584949b3f12a42124d29896634a26cecd950ad1366e0de80788d6f1e0435b4d99806601e237fc7950dfe0ac26cbc5bd0a021932678c5010b790d561948541072a0d52215c15919e1109e213848b0855365627885bc8e4b124c248844887ab0e6c6ca42818502044201dc32700760f52370c2810541110615182a10606094612a8251057d0e462a08329072211021ebc6e10e490f561eb834287970f541e584948f0718ac28547598f061d6427641a182b206823bac7810ee9365628f856a9b2715cc2d24d918ae616f26c7c6c30d9d36360ec82be9b17054429d818c9a3f150c68f4d898a7a16f229bc3210a6e10bc1a546e18e8e1b826c3c49107b1114618f85150669113e227848f08a1153e031854e9b0b0ff42264d8380a601e235dc7770d75110622083569b03002c003810a9aff001c08645db8bb61984326435186520d426bec05d06a933c60318cf09af710fc1a84d798912044e1828690821f044c009810e9aef055c01c81769aeb033c0744d7385661a4a6b8c78d0dd71da43754d6f8396083a6b6c52d02fd103e207849484eb09ec13a82be8c9f033c0864167829e00ac0f081668c97192c27d864e8f0f0ac43c38784834715340d14d6b85fa33f23ccc26d0f321bf63be86fc9ad30ffc2f04d6781d210923b6c7230f061db26b2c15b03a6008a6b1c1ff0b79358629d834986420d223b8c7610ee1357e11982be9abb05642a4850a8e671c843994d5b83a208621cbc3970ac9356629e85669aaf0ac438387878f2a1bfa353c7870d4e35563a584d09aa70ba4189477b858e0c4a354c6a90ef50cce18f83328e431e043904d51829e059a339c2cf0ce5353e29e85648daf1ad436b4d4d8b7a074415f4d4b8c1e19fa6a4c4c706161a4a6a3cd3b09a13516254833907b5350e26186450d21350617880f10265345e1748d169a7f182c2fd850a8d0b185c342459185a6164433b4d3d89a634ee18a8d398ea21d4c3874d3785fe12fc348854505b6129c34085730d3934d625f8d309a6712ac30186828ecb12742c487649a630bfc349473b8e761b42697c4ad0d011a7633f86810bb6148c28541bf82ae00d4295825b037e05f234dc0050d3a1a6a696c57907690d6603083589a5718ac348848f0bc134a62698d278d16349665487488d7b1df435e43598652111c2a583589a470c2434a4d218a4206dc2b44d1f82b209f40dd81a09a3b0c14347441b881a106c24a4d1b84760afa68cc4a907bd345e16483149a2b033c0884d13864e055c02080229a230ff424a4d0f8a5a01041a1471d8e8e1c72686c38d0db7150468546a58d4a1b6a1a9c32906a5342e19483548a9f0ca42a74cff896a2872366ccff0d9934262d4821e9a0f15cc2dc4d05834615242a686948a9f153c1aa4d0382b2068a680c0cf021533fe3ca874899fb074410f4cfb8952108a67cc32906b133de67684d299eb0ca42a7835887e312941f883da99e70ff421446b58eee1ad238bc7830e2d33c62a781a08e731e5439c4cef8d861d2a374c7890dd133b6658874a8e7b1d4c39e473b8d521cea675c4ad07c133a616c8cd299cf15fc2ea4ce58dea1df43624ce38bda0b3c33a4ce18aaa058460e4cdf8ae6168a3b1c7630ba11e2e37a877d0f1533760e8821a8adf14fc2b2456d8ada13bc2b74cdb89f614042dc4cd989de13c42dc479386321e3a3b3c0890afe334a3b1c7930f2a1d8a355c6ab0ecd33061688cc099af32a43c24ccd859a3332111c285057a088a66ac15b02ba0afa669c1d103f133461d88494999f0b842cf86828ba715542e94ccd894217b433a46e78e121b0e3c486c28d3332e418843d185ba07440b58ccb07a207d20e7c6990dce073a665c16b19930b740f946f38f121bca663c32b065a1252662c24f1979330e06c85e308493306250858b0ced32fe1198cbd83a20b7415f4cbb894204a265cccb10e1132de113826c996b128433a46dd8f021b722e0c6c9062d16fe2df84f90b811c4638383108d5f1abc38847578d321d5c27646ed8f2a1bb2659c3fd08491d962e886770eca32c63c48786995f1c1c656c7950d9932ae3cd86d38ea61b4a654c7950f25329e16e81f4994b0c54364c7930f2a1c1a356c4b512e90c6635686c8862f0c6415283169947126c1638128994312d4175813289af0ebc1ec44d589ae11fc26a4c9f85ce0c5a64ec3eb16b5) (q (ReplayFast.packedGroup 6 0x3b3624d82cd08ca13446778e7a9d97343c01d81f28d130be43444e01896e3802729c4b705da185c7298316822712fc0894ec989661342763c4b11d8b126c268426599521a1c13286fe9d8712e407981329d8312d42698d290e9216a46568d6b014a04d275fc4d11a4a1a2275ec4c706161a42705c6050cf901fe10d821f00fe382a75dc4a102551e0e2cf8d2e8ec318c43c143d386161d82138c3c907a61252137c271055609ba68ac0531a292d1e233846508be2d1a75cc5730a8e16e2748c3390759374e301867e80b3016405c46dd813e16820c5c53b00a21b740c543318a8606ec6e94027804e0cc21c3c3871d2133de67b86769d6f19141424eb58a8a16f2759c0c507c1066e02f827d03353ac625d81349d5f128416a86769d5b32bc1894eab894219da754c6cb0f2219da6fec4bb1bfa32ac6a04ea78a7e198c2b34ea58c661122751c50309ea0fcc2d24ea184b210a26c4c5731b1106de0db85668daf1b5c0494e9d8a4a3a7274fc03f1ae93a761e78d929d3715cc6ae4e99818e0e8a74bc32706520ea2748c5251d213a5627c85a49d2705c40f94e91879e0d0a36cc6670cfd0cc603683310d6105a60b48e910db1199e28e86670ac90aa625a82a89d231c7419b4e8f85d60c4a746c0f30261352e25582df1a953a2e12d81789d1302440954e878a4a148c2104e85893238aa741c4c50c76041c2264e8185ce09a473fc3130dfa1c2a73ec579092939ee24d8e029cf318242134e7781fe04140114e758966126c3774e7387fa11ac2114e71832a071a2fec5fd0c1a142a737c4b31bf639b669284d09cd712c42598b2c9cd30eb41d2854119f137ee1798dfa9ccf33bc2684e6599de134a154c13503d71b3426841e783d60aa40f34e6398d22f041b18c769cc30dd41b98bc89cbf31ac5da838118e138562ba83b483270adc15981931c2939761848e5b8c6608862618690843b088415d821c9cb318543484e578d5e121a72ac3090d25394e36486888a9b14ac0bd419d8a9a0672728c49919c5393e16d86809c9b16cc725c2f909761a2a724c55518a919762aa865c9c8f0b2c0b0824c9c8b127433b4d09814a3422721c52702f139060c18208849305840f282af04911e3611382488b9f072c3c2878d0dda1bac355820b03ca06a42e74dfb896637ea0f4c1cb03d1164624e85909c7f181433f4e3d8d421d0271dc2ed1c2712dc7094e3985da1a2239ec73d086d386625382e1097e0c1434086910d26165470c4e33813638ca71bc1d10612087a71ac5b30d1538ce04a80229c63180c7114e2f89220f7a716c6990ce937f625d8dfc9c570c44714ccb90ced389e2128e2589260f7a711c2e11c43129c33f47058e0a0f0270fc5550cb51e2e167878b0ce9387637e86d09c3715240ce4e198a8a1a72613c1a7184d385e0cb8e15816a08623bfc6af0efd384e30b86889c2307cc707c52702f938361fe844a9c17016c01147638b661d8c3454d4f8a8a353a704c58b198235c66b881e49c0f32ac09a4e058a960d42701c0e102511e2e3c5824a878b120c1e2440988121252700c6230d1137fe07b826c9bfb0bcc6fdc6190d1137e605b821e9bef150c0ce473d8e7a1e6a382c7050f1d37d629581789be70ed424a4df1865e0f026f7c1f303aa16826f6c421007e1d726f5c03d02ed37a6146828f0ad9379e29081789bcb14846f1c03502f51d1e1ca8746842f016c10b4de1897e1a426b1c05d1b55062e6b1818a882b016c20a4cf189f633c26edc03d1bb5377e28c83349bbb017c13e81a09b8f06dc6e343898a3e0e226edc1c10a4209640be4dd980c21b6a6ebc51906650e362a0838c8afb0ebc2be4dd58cda0e742b6438d871a35b26e9c66d0acd0e261c483429ba31a5c35980929b9f14ac0be4dcd85ba334a6e5c09f07b9372602a80789ac31c543908d609b8f150c290819f8342067c0be8cbf02f53716296817c9b870aec0fc47518a5a05ea1aac05706a90f8e01a8176866b00c419a43dd87ba12341f14217842e15246814415842e1d42205c4150815176e02785da8e8717d4285471b825a052a314c5d708a218a43a1871a9b831344377874a9b7f08ec6b44dbd83b2142a6ddc4f90b411d6e2a2875a9b7318242104db78992052a6daccd91ab136ce28d85669b630c1415f4d4f99b6194269bc4a70cf5193e029864e9a6b151c67c4d058e061b0256fc4a30845251607280d68f2b1e544ae80f115bd1e5607b80f3128902b61598284800b00140564789806e1e0628f83428d7708e406b40058d7600123bec4230ef3124c1ed4777868614a4212476980ae0d4a3a3c0570e8d1d8626381428e2f0ec404342238602088a198c71706611d7e0e280788ebb14941a1475b99b6191a3a9ccd91a9d1d462a4819e8e8f15041ab474582b23412389cd371a691a1625b8684872f147c1cb4169829e05a2198c31f06610cde18f8336831f05440c7434b86420d2a0c5c15103150d1e1908346869b0c841a646d58e261b52365c7130d951c063a987008e5f1d4c3a847058ea61cba35fc7530d7d1a8e38286a28d431d1c350472d8ed21cb2394c7690e511b963b486e48e4f1df439346f58efa1bd2377c7890ddd1a7e3c4869e8e571e2439547038f2a1c0a37dc7950df508c63b082308e871d843bc47358eee1cd234bc7810d2d13b63af84ec8e831d74276473f8eb6) (ReplayFast.packedGroup 6 0x1d9c3844fb39f6619f2108c2fd05b208427f9c2ed1fd13e7e17c8f9e9fe306441808cdc9f270bb47c94e81844e3a027f7c30709fe14142dc8f9097f32f0c5fc8115181d3fb66568ca91a113a462b184791d213f3616181868407089c1014cbb997632d406c8fcc9fd70b3c7224fe99b42380a6e9c4ab1ba53f9e7f38b7c814305b405081f69fcf16cc5394fe589de16ea7f1c46d1b093f863cb86c31c05080e30c82029fbf0b9c1768b029fbb03cc08f4fdb8ec23cce25685990c0219ea3a1c3051e6517be2568d2f0cfe164c2cc87428bcf179c2f784ec9ecf180c33d4e8986063d9a0f4c1e91e3a3a22111c19104453f362f18f6e9ee70bc437d8cad04d204bc0c080a504311b167b986c48f333f347e446f985e6188c3cc8e008d7f1afc37c4fd984720afa01cc1d119a607d401c852102f908460e887670f2e1b3c684420d84220ab41064fd7867e3e8a7eac51d0ace13ec3094fd38a4207da7e8c5c70ced3f3e7cb84931a893f36365879119993f2e30385f71dd13f262508e029f8f1c2479d476785aa12843618cb10ecd342617c8d089f8b1b047014ed985e23b627e1c78519c51d9e75d87670ced3f067008ac29f7f1b0c0944e1d8082371237ac6c50dea091a136c0fb097209b470e81329f7b1bd43684fbb99ca092a7dcc4a11f6f1e3c18c8e029f6b181c285467989420b5433c8eba9f6707e40fa80391b9d3ec6196832708413ebe6c78ed29f5b0b140f24ee98b6a3ba27d5c10307a53ea625d82f902653e9e16f860f09561a0a758c2f91d613e961a080e719f53e8e25483e1092610a27d0c03707b93e7e1898caf1e793e7624781429f3703dc078897a8a03140427c864c9f3311ac1fe8f97867233ea7cac5230b453e4e652868a9f23056c0ac821a9f1f130c34a4f8d9c3a09a2703ce4b05f212ec7034f8b8a4e168a7c4c3fd08d612a419c84209f0f146c2b384f90b453e1608180fd00453e0e7be8f8180be08627bfc4a91edd3df610f82190a9206827bdc2df1c7d34462548d109ef312b469785931ec937fe30d8dfe9eef0b1418a4f758da23dce35e811e915322a445580229db708cc76d4f718da21af408e4e3d8f361b4c761426585ee1bb4132418785da0c520c2c187030a38f2101c2ef19521bec10186fe9edf11b46594f6d898a050a7b5ccb91969375e1dc8dd69ed312a41ec4f67898a041c0a141e39e3a078a33cc6cb0cf1309e36386eb03cd30762638cc6972f2e5c60e8c2717512e5e5cb81ab035a305a7b2cebd1a92131c2a28f2c9eb32eac61581a7183d2e6e16e824f1eb12e5e5cb81a917353d8e27e85030b7117e616e860d0b3619f22f0c2d51975100e201862d0bf21782795c2f909763cac7254f618ae63bba7afc361176d32ae17c8caa9e9b02247a64f5d97562fd47adc11518113c8e16a84a11e4519e63c886789eb307bc15f4f57995238027aac2bd03e53d4e2b38d590a7e1a3a797c5a91e5d3d4625c82f91c0203ec7954f4f8df61b027a6c3191d75339e2a88ce69c37014c0884cab83a2086466e80a50b5232ac758419d9c3606743474f4b843e08642a48f4980aa06827a3c0d904c132ae6558e4a9e170c247854f458c6a3af27a1c4b71c693d061838cbc9e7f03c41364f3d8976350224ec49d077a19da79dc2e706253c2606c8f088d0f03643434e278952389a79cc1d503e9016e263830b00b53cde15e82609e6b0b2433a4f338c8a1a52343c0890249080e10186869e6305ac0fb4f0b8b6e16d47854d798c6a35e433f4f2f8c2a1a52796ccc70d39085e04481fa80b7016c10b8eea839b07342d6820e9e5732ac0994f298916124c1f04f2785d63682792c15d1e1934267258d091d613c8e33b87931d7538be2448e2e84d7075415f426584ca082a101c2af040609aa790c23519793c7e25082d502521e4c65a4f1d8dd61b1a739c3391ce53c6e2f186589de712a47794f1985d61d167568ec283470ba4175892880b7068c3a2805b07a536562778d94842f085c3a2805f02853c5e07b811e9e2b0af415b8dbc9e272be4079894c8bc308dc2f0403d807a05ea402c803100a142a788c6bf0e1d3c3e2c58a169b4b18cc6d24f0d846a008a785c2dd197a335411b850a9daf12a419c8ed708413c262f182608c7f190c31f4f0784363c0c10f4f05875e0ec40ed4dbd99aa36f415f4efd85d23bf2781c05b03413c0637383169dff05ac0e34efd85ce293277dc237057d3be627984ef0c993bbe16e8eee9def00640884ef58bbe142a662c1d105ba33140f94ef386720f62041c08303b53bc675e8eb51a913bbe0fa8eed849e0afa775c4c706161a523b8c5f30ee21cfa774c5b70a153b9e12781fa8c7f18fc28543ff87fe1082772c1d50af918e623c86389dc70b9c34c4ee18d5e0c4a76fccb501b2178c2134edd8b6a15f276dc303057d3b6607d84b902653b5e24983d89c8b162472246398672109a317c62f0c72142a76ac1d103e91d8e17b87629c130b547044e8585923a1271ac2f71c693a3625c8e8c9c070b34701423182aa08c20e7c153039d3b4e1688e888d1312ec3444e0185e63802705c2df1c153aee16a8eba9baf00c46eb4e8b8a563a2a6bdc3291af519ce34c86728ea301043a84de5838637923c4c39b0f11144e02085129da30be46568ca909761a24099861501d61132767c49707d6134a744c49f1d11))) (q (q (ReplayFast.packedGroup 6 0x19e644786792186432e23a88c2a18f0b5472250c38cf21284863874b2185431e3618cb107ca0c9c75d8eaf011215fc1ee90c4a187115423590cb09a131ce03b85668cf3431c84a83e50ce2140c27a8021002e003c193801d0cf2168445490c30b1231ca865c4b1117d236e232845b11b5432616a86c31962127475d50c787ca19e4862c3eb11493b7e3618cb11dbe1782861c3bb07723c8a860c7931d5d4256193832d0946425421190bf8bc6036478f5095864e0cb484a50bd897e331a85dc0891e4542e626d8cc68cf30cac193832d095210847b483db0bc615fc0448678a16f0ca4193837f06da317a82ec4931ed1369e0638c4084ef09dc6d345778ae615dc10f4e9589de3a5282dd05d20b542d6169858b093219da3bbc7770845375e1f58b349ac30d746b08dd69fcb15cc7f285a0937326e44e78557169d26e62aa855313711dbe31b84488d330b5434c8eae8edb0e2c3b446e380a2175c29b876d0be51ad62f984ed8ed61dbc3ab86b50006024a0c7c1510bae099c27686e3031d42ce16d867ea16314a465950af87d6162467b50ad89521de63bc8428a1570bac1618227061e04bc38350a99a723cea853c5b31a51429617584b51a79428e169858b19ed1a5618086949c7f0b7c2538e3ea1430bfc348509f81e23dd46a041698a3205a284ec2dd197a09ac2de4c8780a63662637cc6f190e2ef21a2c34518f231941b88c7c990f31941bc8c7c98df321c5e3836318dd321e1af836d17690d161a28c6f06ba321a1a2c34506ca31ac1af8c78984f0584613509b9b42328a506ce291419426625483e0a12f329471c509589461082759ceb31ed11236249848d0841424e25e8e0ca123128c210908f891e138a846c4a90841422e04f81f6a1130b6c33e46738586162c339508781e20bc40f54cb3894611a46594ee785ba0af47734d8f8bc2363c09950859c06363c761505389660b248294e298592162c7148f76a107181482b50818ba241fe355874e9fb73d9c75e85931fb541f623284d4a0670c4c819870ea0f70c2434750798a820d422adc4790ab60e8a2bec5930af941de2cc860b0d0541d61618312a0e712c422c84d0a0e30bdc75f505da0ba0dec1b78c2e9f2305dc0bc800709de0682300c2e10c013b760ec8edc9cf70b3473d4ec185f23b0203fcf9100fd092616582488c5319543144cf7893233da837c2c720d1269e6a089a6a0db0b9c742463b8c7611223d2c2f70f49349e2598d2709a1294e17682e905ce294a628cbb106e62f12612c46508b6289a5eecbdd18a23092835c2d10255242e25984b5121527be76989eea0d336840955067896612d42588980a0cb30c45d283631871418e3c98590a0c30bac761477b85d61dea82fc6cd09a52d4e232846316a5417661a8363187941168218bb1208a2f1282dcba917420d845d1505989261234212505785be1a0a82ac4b320a70bb469e505189aa413e69c8316a08f055c823433b874e0c9c19d850aa09b0bb46944235880208d2610c2371841412e1bd8c66a0930b1c0955043a08631b41b18c7aa08f056c0fa504586c22ee2821c36f06f63182820c2c9030d17f616f85fd0d053afe2598ebea07f12b41ec4eed868600342854de39db221da4a2c09d004508d611a89449b63149c6f14c2d84b610a212fcd0f04bd30862ff8d689693119422d84631691104e3a8825f8846097c210440988261022502cb191da6281260cc6c31da52e7663a8c8506de2efa366c6cd026507ae25a81eb02651a5631f869484a7094c7764b99846636c20d3c1a7173206a40d68b9c97332e640d58c18834f30845e281a7185926ee2328463137540f615e82b704c140ee1739028a073126424b8b1a9e1b335478682bea06f32e418b4c51840e3142716c2c91c59293e1738a4ea06b30145d3811517e140ce39784d4a063119432d502f88b611945944ef780223bda816c50709fa1932684cca9195a07441808d08a057363c76c412f85ea04ba7dac5f71f6940a676986e71eed3de61858f789ecf12ac7b34c27812216346138ed283d302442c681e89f1b03cc22f82f51f193fde0b08c1e9f7b12ac69f867e9ee3089c0708fbd0402069c7b84fbd844e0b340708f3d1f7a091a100c2f901e20802755c2d50d8632c475d8eab01123fda7c6cf751d85335e71a8cd71c8909a624f8e0284033e3479e412f995a1bec37f812f040209a2813c3fd1da1409666b8676a04712847db8cc09f370afc13982189e273e6c78946d185e21b42810c51b19bd407e1468293047940762e58c4ca0370c2c7a28e5b0221406626186929deb331c77a8494a02f057400f8015021a0a12300c59b0c0219f27bcccd51ef109b6178826ca02b05844e946f98956108207dc0fb0df13dce0788f72a02712847ff5011835630aa807c4c51b0940366f58fa2a01737d4721867c9ee30bcc25d80f11ee204ca804c2db1ba53cfe1038c2a8dfb0b2433b46199e7a1864368c6d10dfa3cfa803c2f105f22c0a79fc2271e7d38f617c8e3d1c2540166588e44a0072b2c6fe8a8ea0031ba434f824103c93c3e7878b6b0b1a28ba787c5891e1d1e0e17087829fff3c047014ffd85c217d433f4ffb85c20afa7fcc1f30ae6149c2d04f65861633547b286809fc718cc7f14f658b2a3d927fbc57f03ed3c5e22f8f1699cb339470146f5859a038437a8e029feb) (ReplayFast.packedGroup 6 0x349a434ce611cbd1fb628184f50b4a3e9c3f647b786560c9c196840b08123ec222cc50309fa16e4051845911520f9433c88c30d4a225425683f3183a21a485287b6912b19e445480c5018e030428184fd0b7a0c241fc8e97112a13d44548d93018a22943ff858d01222f3a44ac017001e0b840e881f31b8e086222ccc7311521a940b3845907e6226a22cc679118631cc45486a50042005c2568f63105e307466384c307e6225c3db889508b2043474cc0f3182131ce6398021001e3a645e941e985a207a2639c6791186126c45483e502ce22c40a287d118e612d416c84d311e22022639c167116219e4461850309ea168424d88a907ca1f4425a84d30e961b0c76988091152140c27e80c51d491f5e25984b50fad22a633c88c309fa13d419483271ec620bc45483a518e60e8a871c4ad0b4536e6010800f064e0cb46dc80e8905f20bc868c5a7183942861648e4490b70b0c79d47c5893643423d7c7c510b603cc3d7482f9b6e0a54010800f01d2438c8508489064e0cb44178422a1c7003c01080e9064e19943308426a14b126c16390a4a1bf0ca419390df1cc60d84870c36f175d437e194832718be0cdc63b50dd861a052a86dc72d0e9d436622d80f303d5306607988be91e330643a5482b82ce23c23e5c89721b220aa3d5c14521a61f2c3d590d988ca4342417c021001e0c9c19682950cd61994074882ea1af0c2c72d482f8852122485047ed905e3b4c3f648139cf6204a86ac4c32059434e25a87c0a1a3133c866ccef1cf5432e23290868fa3059c3e850c982c2089c37a50b781c2047a7bad06101e63dd23c5c78b0f220aac77050a98956393a704c1cb1c1141961618f18a0bf0c2466e504385923c627f9c327065a183c7d8c4ab08513d7e113861b04d92f5e19583270b3e027c6754bd3864e0cb425584228dcf1b9c09448cf85923cea2d3c4ab01450ee61638d528147059c467401d82ce22c428184f5001e0c9c00e80a30b4e20240488ed317a62f5c36183b921953cde67784d49d4b334c2de4d2585ee349a455c2ed1d7d133669284cc838712fc6d1417d838605f233cc6790cce22aa473c2cd1fe522ae45584fd09ea0ca419385650ace0fdc4734e999a9603a26adc4a71a0712fc27148e780ee0e9233cc6a50cf2233a455c329064e22a474c83a891531a9444747f78b12162c3fb444b897a112a41fc1671109201617e8d5a8d4b1a94194832706891a9606386a48f8b03c407b87c48fc7198c75e47dda0860db41c1837918c51c7e26184948df30d7c1b58bb28ccf180c3334169806205a2352c327065231ba333c327065a1be228ac3771775137e25a82f120bd0f4685484d482cf19e40b383bfa1720ca41958327065a0d1426f84db0929059e33c8329064e0f443338167077e1454352837106fa071463146a5877e0ca41938c5f06ee071463b45158cf20efc193836506be0dac0e28c68877f1f7419483271009059e33c87e302ce0d741948c3e82cf1f8c33383d102ce230a19bc37b1ebd059e0d2867906520c9c26a874b0d8632c41df85e11d7632d475780290a2a0cdc38f86a502ce306c61c906506c2070c62147e3864e30da333c67906b6005c007807907a219e433387e2900b20145d68365175d20161b8835f176d1f8e5e183290fc60d745de47e3864e2ed2333c3d10cf20ca419387e30cce1d2c3ee84d506ea0da463247dd86f242da333c679064e1b0c65886671d763abc044857f07ba01ac3ee47e38cf201ac3f14667864e43241df8c6a87a30f44063867906b613f427a8329064e15a482d43d1818e433433c835b0ce2140c27e84f5002e0cac1938fb111ce1e6441f80c51152178c65a878f0632201445584a91d4a0f8433385a31dfe0f4468148058a0613f427a8507076e3b4c40285a11e61340e1448d029153140c27e84f50042005c0078507003a434445490d30f1e0c642f08ed301b2201416e816b1e6e332a869c50309fa13d42838eaf0b2215fc7988804a1a30cac193832d095210a41f080d90afe430686085e09f63433486990d10bc21b2c3c88cb50bc60b540108017001e0c9c196801d047e03a421484a91f61434e86680e121a30a5c41f5063a0c63b4a866c67906b60fe4866874b19623abc2bf80c521330cac1939098a19b0f9433c846309a9432e3a584d48d3f054c0aa869e8e0b12843828eaea173136426ec4dd198d4256195832709520fcc1ed4fb19c8a22a2752c327065a33ec85f8fb0915b178c78f4679915a19e4865888e915b19e484a88c28cf319e444784a11d4a22b4452888f064e1d2c3618cb11d763abc044857f07e60f72456c8ad21721d2c1dfc6c319623aec1df8eaea17319e444784a11d4b13542698ea508ca2322752c4af1d493b7e0528e8c915b22b433c90b9111e128419390cd1dbe1d2c4618ea509a53ec62548fb0a19b0c9c257867909424334269874b111e3b7c45650cd8cf242e44614ea586520cb425884b3117e3a9446a4edf88f23b7a752c4731d4922b633c90b909420cac19388c321a2433475d86c70d861b2c396874b0f22134c75784830afe0f0c7b488aca19b0224868888f065643346a288a4a19b19e485c90cd1185434633c90b91186223c1f990cd1149433e83e88c8915b41f445650cd85aa12848578e450b12120c38250b9a19a137c85c50cd864e31aa861c0d90bc1)) (q (ReplayFast.packedGroup 6 0x20260078ee88fff003c7e547f7801e3c2a3fac00f1b791fb60078f148c7f003c31f407f801e01fa3b0c00f0ec11f6e0078e9a8c5f003c31747d7801e39da3e8c00f1c651f2e0078e188f83003c6b247bb801e35723dbc00f1a7d1c4e00787128d3b003c34e450b801e142a011c00f00451eae68584f907690e26686800707111e9602b8dac82fb00d40be46a7893212cc35347a385923b8c79a46798f1e0c6473d46678cce162c2c489e08ccf2ad42c689ea8c53146c2d141bd8a8606f47a445a79a020a246ba41b98372372227ac0310c5113765bb85b314e10ee60e2856c865b0ff4234842086530bfc7c7432780821d446e68dc483cf05840f3418b801e025c4a2417f801e149c74d4167801635fa0a0c3ed1bad04fe05b814a81471c1c747402189363b2400bcd390655003e00784550316051c46190d10f46126c7368016801f003c2d38327065a36e421140178316051c461849b001e169c86887a3064e0cb405186670c06115423684291d8a03643a586c31946059a007c5a70316051c46190d10f4605fc66384c511b63b143a48755001e32a4357801711160ee4412401782fe21d445f8e3b1191003e00b818b0b4e028c6638141027e33f40a390d1098a13d41948021001e0c9c196874b0eaa1b0c3578d4b01d2108c23e84dd212a0fcc10e80c306620e9a26ec17f09ba1e947e687ec877f02dc1838cfc83170efc0bf814b031619e21dfc3bf0f5611a40bf814a877f1f0445f87ab0f6e230c23b8475077e225c71e88a08f6f05fc6db47ab82fe19e40a54507860e37e20b3c16702fe00840078327065a21ec4458885095610a406c80e91c0204a47a1884f05a2206465f87f4866b12fc346432b858e061a0bfc1450f821edc3d581491186051419587d709a61d24654817f066a38d446a417f8f6e1eac0a488c3028a0cac3eb84d30e961b0c3a48cad02fe3b046a08e7b10ce0a1c425433599522094283833486570cac3d5c1490936230a195c017065612bc698432b8f6e052446184d30e961b0c3a48cad105e05fc00b8d31033e0cac261828704fe1eac281881305ea306409947b782fe052446190c517ae028a3d7c4b31c691b6623280bc8d4b0bdc853468f97be3cfc62c450385fa337227ec0f109bd13362668dfa83230364094417f8ffe0524461849b02fe0f9428190090d1e1d2c36184ab09fa13d4194832705a204a406c8bd31fe6064446a84b30d4a0fcc2b287cb018e416a352c50309360b4409480d917a6115405e87ec83230b6c0bf8149002e1a046988ea303211a3e0bf83e50292433c46145038936140c27a85a302ce202434786c30e9641f4269882b096620bc47d468f9da641ac458808921310f6617c8ec28657005c17f869321aa067e17f868e82ff1ffc0bf819f06560524461808906520c9c0618145074a1154869849b05a2399c095432b911e05fc19584ad01450cae0bf87b70f5e1a9428184f506560c9c1ec85a305b61b623d7c7af21bd1b6627e86d88f6f05fc061819f86560c9c1ed819f07b91ebe0a483ed11851e8e25988d482ff140c27a85a50f461ebc0bf8c8a8f5f140c27a85a521511e9645b8ed3101d1e8e0a490c511851a9e35386768a330d9c1c08bac8a0f16cc40e4459816e3a2219ace4b0f4a1a2a141c2f31a5102f679b8e7a803b4094725401786560c9c22c84551ec6005c1f288a5118602f405184ad207e30741ed859f0112434c00e40bd914a230c8628016803b126c268874b0d8604ac16887fe802f3d8c22c818b003a0a0c00b80bd08b2115446184d50eaa1abc19a87f50ef61e8a19ac4d50eaa1abc3a581670a0e1b0c19583270a320cd42568eb28a330cac19384dd05a2126c639812a8a0f20fc3e8880905d63dda00ec0bd1ec6116422a8147118630742548c1d0956007219ac4d50e961b0c769833489bb1fd4769886e866b42943dd4283817a140c27a85a31ec60a0c5e788c285073d8c05e819f183a005c6db419f8a0613d487185a4831712fc26e417f8fee20242c688b0802f005c22c87b7017a116422a817f094612a400e88c282ff331c00bcf63097e230c24480bd08b2115400b850309ea1694727801c802f140c27e8f63098e12fc461882f08b2130c23e835b0042005c08680bd09ea0ca4007832b064e0fcc6a28f690186168c1d38d4b0ace0a340bf8331034a306c0cf8c0b181a146419a8715031630020cfc4c709861eba0c8c4c308f902f67b184590a0613f445288c3105e0644452814b033e07447b18309017a2294461845908aa16a427a8329064e0a0c28383a70fb602ec19882188fb7154416c81f90afe135483f85cc8a0f02fc16c81d10a0d0a0e16c81d10612230c41784fd09ea159414190df017e141e06188a904310a0e41780210a0e225c64482bf0aaa407c3ed419f8a0613f42de40bd9ec62294461882f08b2140c27e80bd03230c2c2de81d1016e0f4c10c8ebd08860a0c81640bd9ec6229428184fd19d616f418488c307e6116422a8d9305c202f42bf85a9113502f60e882bf09fa13d40108017001e141c0fc81f5017a08640cf819102d608f26c9c50309ea1f442d08d93214a20fa6c9c1d105b203140fc4ceb914a3d8c461882f08b211f42618cc709520fe2639c08919d52f3e25390bc915313f427a8017001e03240f981b5033d229685c84589137420426a489585f2) (ReplayFast.packedGroup 6 0x178c65a88ca8f633dac79d45838b061ec4440884d028e399c250887d110e1ece2328e6e8b070b1c3d981471cce160a3d9c7cd0f5a3dac46745838b063cec3848cb1196a23a447b835788ca0082120c45f0c3619620c2c1231b7213fc0068015003e090440f81850512052c07487eb0f4e1f0c070845f17e2138420b847517de2fac1ab87b306ba2fb23f5c7ef030a0a243f5881f05d60c3c3838cad20c222ea0c2c1230ca636e40c2481f8482048c6dc814b0c1e003400f80e91a5109066dc8871104e141427f824110070c2c26385bd0d2509066dc8123028e0904413800d003e160c14480e9100620f40708bf490071fac232849b10223b24468458390ba119473042418ca6098c0c2c60f0539048e3f78123030a160c3f5800d003e055c0a38827100620f4074881f01c20ba40e58be917e60c3c1208d568b07048c0c287ef02ae0a240a3882710063bf418b87090d86352c47486991b7a3aea0c2c5831a960ac46dc829d0fde1fac0c2812302b205740ab8303104e20446e2849b17ce041c7448285017e18540e385510992119441182e90efd37163f588110ff6126c5f3d0730b1d20463a587550d861abc18982e91cf620423fdc30302b205740838eb68b1f3ffc41b458382460ac46dc8583053a0b8c1818cd48b07048c41387ef05122f9c3fd849b20de371434c88ca830b048c3f782b102b205340ae8157100e1e741628147104e2394410849b03960ba418787070e121b0c6588ca3025639ec06c80df01b6022c420828904c2217c16f88ed1d0a3cd437f858f0b0607842ec81849cdb0bac17387ac8f7b2fd462d8245183d048e09187bc918b12f423484e282470ac409188c49b270c3c3838cad20c2235c694c4691b25305e2c58e84912312d4232849909a1048e6dc814b02460a246a587ef058e3c6474787070e1232b436188910321229e06c8cb2912322ec40bd0c31965064643088dd1a8232cc23f819082471fbc3f5801f001a03a46dc814b056232cc0918d291cda3dd4400412399660bac40b80e10246115422f8891084e0ce481488a6902f3c6441b412382b2055c7ba88170246019c0e38f27196613fc27b8ed3024a229c04483f10ac9205e35e870b1d1d1fbe6dc88708e37081c6114185830a305a158cdb9052e0a4442187ef0fe620a4426887d0596089c38d87b11cf60c64413881703960bbc158482782b2056c1838db08fdf0a5c42187ef1b72052a3f5c2c3058a1faa3f7c29710860a4441387ef0fd6200c173849b1a7d209e74f829710860a444134ea599523a8e259868a904f0b144138fef107a21747ef881f20ea089c0e58d569d3f056400a801f02ae406c75e83d30cc602fc0e34827858a3fbc52983130e0e1c243618e7b104e211c74d881091d720f447488a911d53a6e0e585b304c93a5e3328ebc9cef1264716489191ae119c4484e6d900e117c4004e6786163352730c86500422172411c81f0042208a3bfc3130efe196a71dc0e1049536e618d8db89c6716a43474e198f2e37e63618e7a8f0f072c3c34de3880e0f2a6ebc7c70bda1e9a6e3c68b0b8e134a6e2c1571b7b078460f4db9863a33526d8c0b7043136b60ab8c1e9aff12846b3cfb71d5d1f660ac8157038e2e5c82d87d890ef141427f869110ee1a326b2ceab1f8d2f9e17382e9102922be17582ed0fa522661738d3e90ef0c242de48439086038441948438292051c00f800d01d23594421889911021ec42f086c1195a11dc6c98d6710ee18d476182f9110d2266166814711321f3445485e10fa61b0c31a87091e761eb244cc2eb059a051c00a801f1afe11dc6c988dd021a418407990850d9e2f9c24f86c308ba22bc092889901120fc26c9c4a30a0a13fc27b8509097a0ff4271842307ea0fdc4154d7f85d62292456c4a308ee138a421cd6510521e9c42184a30bc21b046569061106e22b47b74d6588ee35926b3cde310993596253800d003e3594271848f0c06359a6b2c603094e141427b867b1c460fd42d24d5d8c063dba69fc2cd1fd134e62618fe2928b251418b4d2981c21faa68ec4b509762df2675c63f1a39331e32088b0998712d48574c73843e1f6c10c4c1d8df22eb260dcead02650fc6251833907e211d4249842298330ba48144c0d8a8e0fdc685457d83b215f2605c6310b6e41ea600c45b09a12f5e34e8690880b101407f844c97a7190431e850a979f116c76349459a721342364ce130d920caa47dc49b1d91236e1648e2a82ff07440bf48d583a233f40bfc21919a605fc0f948c98afe3e9a373c2c70dce0caa461c6c3196232ea45fc4251d3e108245bd0db078122c6261868c91530bb4452c2c309423fa21c3c4a7097a138c7b3860319660cb4706803f070d22863618cb10bc2330c33a489b85be19fa44bc4bf094e1a4434e869283df07bc0f882be911f128c84884e3091e3a7c212488b8cfe12243488cd50ec1221675386631df121ee3a88db107b921d60c58fd690df1d447d1486785c23ff430086810b2a142a34ec5450d0215cc34e46358c6a044a427c0e11e020492425c05d06a520fe2b985470a151b361648e8e83fb12f40fe44cf896a1b34267482f8c9a2e6432340818aea02041da400f801e3f6a34ac00f0d2920ae0078eec8bfb003c2fe4825801e3c9240ec00f1e1920660078fbc9027003c7da480f801e3e122f7c00f0bdd)))) (q (q (ReplayFast.packedGroup 6 0x1b2416e80e917ea055c60f84f70a12184c2b188328057055c3ef8159001a007c0ad812304ae332c07481f305c220cc2e181c7017e07dc28284f70b420edc3ef812303ba055c62a8bd1183e2f7c287802a8b87055c33487bc8ac7091462d42578fbe048c27b8159001a007c0ab80c3013e071c14b85630cda19a40748343084d006e00d82570fbe048c0ab815b05c207cc05d814902ba3fec6a5850509fe0a7442683010b86198462c401b9052052400d48298fbe048c16e86c88037006c41448438c663baa414c8811086211c41448619a860a8242fcd41195e327a42ec6031f1100ae03d802a90b3397c4348c8906f62f0a427c5890d3121361828cd4908f1e6443f45ed8bda38b2420c2dd173120f61fe8469089905be0b78ed4906f05c44124005808e01ec00246878922123c6a286871f2d208e1fe8e82904312ac28e851b0cf5207e12d8dce9037002c0038110806b00d46e4427384fa09cc06b481785a640dc33b414d829a39ea40ac4b11389204670e83dc9017162479148078602074410c819705c2201c7ec87d0900f0b8418081d11a362352400c3090d211fee16387070e1232b43618ca1022e04a211dc301057a08ec63946f986da1be219bc373066d1fce25188c48fdf12ac6ae41fd88d207f2202c4c508090cb6251832c8fdb12b483b47eb85761fb2040c3cd010105f6290817c8fcf165c77247e5859640023ecc2d519751f4e1808f9a8f9b0b0c740461985e218623e3c2e11ec91f0e1f689b48f63130c5e986908f5b130c3d3c2db05fe1e7e5eb8d308f3b0bfc72d477f893227223b8c6dd10091d1618482be8dbb02ec0f946d7858e3592364c50509ee056c0ab81f30dba411a015c02b0dae354207dc22701f519ae24f906e8cc30564719881a8caf05646d68c2b035231522e0c5c11c99191e2598e648c3b0b1c84d455982b230ac6048c5d0d1e099c40a43f18e963b3a13dc2c7109d095e71f884283f70b1c24f8128836316cc795414d8d861d2c5e7401b829a11a400d4191894a0fd4271401b8362006c30a814d04f606420d8c14d09ee003400f85090c3a06c40a3814d0036185425e8015003e0ff4226810b04f2056c128815b1966095c5cc41b1828e053416388af06261c2436181b111ee163c10b85e08363053416383130e0e051c25e83fd1da2191c3e6401b803605340fd81b104f7210c1458843094212f4163801509460ff43048f6f1186113406c8d010e121b9c86b8f3b10c906c60a684f7001a007c284861d029a07ec13d82e50362335213dc2c70626163c38485e30d86205a0fdc01b029a13dc006801f0a12064413d81fb0c3909ee17582ed05ce1f3447b87fb10c107ee25e82c706261c2436183fd089a03ac0fd8289020e1f3460d847f07e204a410bc5e3114d07ee25e83fd089a005400f81470215064616388430516218417383131086053421682c70e0e1c2465686c30c1206442ac401b829a006c421828b0c66198446584a102b6055c0fd88650c420b9c40588db20de0b742bf821683f707ec12a8cb28037232c0a684f7001a007c284861d058e05740ab801b0c8a06c47338e6d0626163c38485e30d86430c130401b89fe1424324827b0036191e0fd81b184aa095c659401b801a056c00a801b11e606c440582dd1039187630980e919650fc616383130b1e1c2c47687e50d52155432b414d8c3a05340a383f109420b1c32387910cea375c1758f191fd220da323c2c70d5e1b2c74785e101c21e9a1f8c15b02ae191c75d808919920fc2323c6cb0f223abc2bf815b02ae329c1f8c3f105d61e7c310d03719810fc625082c706261c2465883f11e3238a43cf414d829a11dc25f850509fe13dc00a85091b46188433180c707ee0fd467c882b0fb1188625f88768c3b23741638f190ab3051c3e643f1998220020fdc2ed07e105360a6884305160b1c0fd8147115e15643a287d28ab30c4c3838ca91c023c643d643f1858e05740ab84a10b1e3c2437341fb829a210c14582c710b223847cf81470f850536163814d0cd607ec17683f10f3a23b446b84b711520cac34c858f0e0e1444654868b1c7215c4310861d0ee10fc60fd82ed07e21b2446e43f183f60bb428484ff0c8e0b1c0ac815d02ae1284729858f0dce178c2f680d9106e09841598147202d07ee47b88f30942056c0ab81b110160fc43618cb11d763abc67180890afe07ec42343f1858e0fc20d8c2c703620fc63848e8f0efd06c625086c31962178475d8ed31d5e338c06c808903c222cc423831707e20a24386889d0fce1b942ac806b036119ae33588e110ca327c3838cad1db21dfe0a387d28cd70bb41958707195219ac70988ba8cd7235c700885e8b0718543bf41fb85ba07ea171cc0904ce3172158c4b51a81061624c8f348247048c6dc818505c60ac4403860f10fe21042c182c5028e209c47288211cf60ba46d04583803e0034074887f058a1f1c0a582eb1b250b8e09182e309ee142414482910c250b8e6dc81230bc606142c182c705c60a5c47687b110bd163e7b5831285c736e409185e3030a160c16384f70a12184c17186610cd6210c0a588271cce23ac4088cd50272403c24d8bcf0b1d160e43f87f311020a5c14882d1094220a44268e0301c2089c7dd41858246178c6dc84f70a12194c0c286130512095c2c18871058e0bac18987091962) (q (ReplayFast.packedGroup 6 0x127442947b591261ed441188508d170c9419181131cea1e5c259868b09361d2c5e7876109a61c043c785c71d5e1ffc80488de8fff044c24d832506461fc43658e03096637043ff84630f3e182441a48078c123e223ffc11309660c941918e7507e11d864398113064a0c8c73a87608ffb12ac020867a8fe3044c24d8325064612cc243435999f20d6402e83d28c5b18dc31680228fbf03643f74695864a0c8c34a47d79d2a36423eac4ab0cfe19ec15a85990b2605742848d6904a1114e24f809105d641ba0adc6930566056c24a85750d01113677583fd098e0f4c229844c8fa3131409e81428f9f07540e98df28f97180c7b38ce70cdd1f2625586031ef622fa3dec45b11791ede18f8323092e0fac45b8ece8f630ce41f9848d07b51eb622d88d88f53162c40b478b859212643c581848f4f130c1fe830b027a3bac0a1900f08a7114c2358d628f4311ac212479f91463e24446477d91be1e744414113822623023b9c325064612d46e0472789aa1c9c3a6473b816602bc00f4731864a0c8c6e045178956145a394c18304dd044e089814910e51b261d780228d2b17842508d04842f32c436185e1042e32d2343c4bd10790f0e3078cce82271dcc34381130fe60f0c45e46878946044c22a8687097a138a343c687111a117445e411382260fd445144358c0622fa20dc35106a613bc00383428783127c69f42e590723dec46c411385ca0edc08983c108aa0f0c24f82eb1a7e11a46a58838878712e421a873b20c10f0634382e507820b1c1db811308d23c6446f43c1876e16243be42e58d0e0f04172849f0d0e0c7c1908695028e1f3c3ea87b505da34fc3d48e3f0f92154c23386c906550b96172868707830fa40a387b485cb0b1c24f831f06461a541e182b305ca0c2c3e784a70d020f0418a43c38d2a127c18f83230836114439482e10f3e1cc41e18091028e1e823cfc2c70d5e1b2c7698f3b0fe11a5618f83230d291ca609181470f421b8e7808ed28837051c3e741138f3e228c466811308351b2638687290709106e36486e28227127c1638d5b07ca044c6a5830d063e0c8c14e8e8f1ece0f06384857f0781044e25f8687063e0c846a183050246044c3498e0518ca3a7420d46e3893e0b1c37147a5861211423cfc6870efa1624451477d911a228c18f832307d21c12343c6870ee7051c3df47618e120caa153c2a71bfd176e19c85db0bc63b5c246857f2176351234ec5e30cee15fc76b46878d3a11d434383f71ab51a1e46983f708ea1a7425384e3097a1d8417c88a3117a1e0c3fe82d11d861b3c361868687831cac1e0476188ea1a741fb84a709c612f40a4876109760c9419188790656127c72b476189760be4079849f0e411a761fb88cd09421fcc3b084750946138c25f88e301e612bc39082eb0d391d863f9876101e622f23b0c4bb05f223342508721864a0c8c24386d502651c7638386cc8e2b01dc74847138c8a3612377c57f19d11b8e192832301471c0c05146c98976234a34ec14911111a562c48704886b0c9419080f308690b5e16b8d5e8cc30b7c3028d788caf152c3d2464988ca2c8a31fc46520a118be7018f4f196d184e19183250ddd17f616180e11b4204922f7c2d519ed176e2548f1f196a03643c78f4d0ef9170e25386828b7712ac287441b894e12fc340867b056635cc30585fb083637842a28579105514de17f82db095a14da2b5c81b1b05158e387872f0e0e32a417684b30932371c7424559816e08720dac14712c500d60da8034801b00344034537801a1e7a28bc00d0f4d143e00687ac8a1700343d84509801a33aa282c00d107d13fe0068bd289ef003434e44f5801a219a228c00d112d11060068874831700340c5400f801a003a217c00d0d290d2e00685fc8677003419d429b801a3bd2140c00d103109d6006881284af00344074255801a17ba128c00d1011091600687fe82bb003431f415b801a3cb20acc00d0ec1055e006862e827b00343eb4139801a1f42091c00d0f95010600687b6805700343894023801a142a00fc00d0045006e0f7817a802b010440f400d9b72006c0d284ff09ee05640ad81570056005400682a30542095432b8f5904ea09442b583a1072a09e4227400d8056003400f812301d1005609e802b0036069427f84f702b2056c00a801f0a12055c67c813905460a84086825d04aa098c60f8c2b0cae3d6461f8c5b181220bc29d856b07aa31741ad83a1186e10cc27a8c52827313fc00a8cf90036195c015801b034a13fc27b815902ae19a4331866d0ad2307c6158f59027230fc62d8c5d18a60d6c29d839b04c610bc27a8c36827b00ac00d81a502b61104015800d003e04f414580e8827b00ac09cc01b034a0a6c091c25d047e194c00d81a502b200540ab8c1f1856195c7ac866318b6145c3368d99072a3174629835b0dc630fa017c11702362e52015c01b034a0564006801502ae2fd460f86571eb200bc01586530cd2198c62d8c5d048a145c2eb85f30ee61c7403c835b0736114461b402b803605640ab8f590cae30ac60f81a509fe13dc00a801f0ad60f541ad83a1072a30dc6298c3f1bbe014429d87150e42176c1a58537181210b41408c5c803736e4015801b0fbe048c28284ff02b614240ae814b104e095c1708ffb1cce0c0c09c813d0b7619242ac425780561f7c091800d003e) (ReplayFast.packedGroup 6 0x1e7c2de481980a6015c70643a980820d3c2ae83a88b4307e440485a0835330ac62a81a9183d205e0e882d91c2233a2409c4ef1b75203e17e81d105b233a440485770b4120366f781f6901307e429381f28ed7346c3b547ff844e38ea019c0331ae91fde1c18377175d1fc62328b308fb3130c2ca859b0fee13fc69147c989fe22c23d6c6110e811dbe1fe844900c23612201c46d08060ff47d387ad0e020d3c3b747bf85da0ba453c47bd85ce0ba4524434b895a0d2a3dbc0d91f311ed67c490bf1f311eb623683fd09560b8430187ef1a66333c6f6463788da403c13ac46d0c6e09d23d5cc890b8a322a3d3c2c706b11e7e0ea81f88e8b07443a2423d89de13cc278823d1a991df630584fe80ff1fdc03f41099d6a1a4a080c1090202007a3bac41505091dce11e84fb03410a1611982848ed716742cb80228ecb097433747619cc60cdc8708c5e8eb3041409e87c1010d1d5e3d584948c5b39f43f3427587fa09d43168741867e423239fcb231bf62b5a398c2391ff51c9e2f18e228e430b846e940d381a60862381c60102b118c60ac907a8c57352475e8f330c5513d630084f51ffa0944318907a8c5718ac12847018b36165401146d589e636ba368c57f1e5109962d981cb04ca1e1235bcb3d0aae271227bc4f7057a427234dc4b512e119ce339869a8d4716242c58a148d43057475e40059dce4272000c0010009063e000818e8bcf00042f3469d80021a8a34bc0010d2d1a6e00087408d2b00043ac468b80021cfa33dc0010ead19ce00086a08c4f000434d461399f20cea2eac2c905d20c3c384858b03961f9433945639dfe0a2402d41119e4232fc088454b88ca2dca282c33908fa416227bcefb105d13ae34e867489cf380c54644e5850e2902265c5550ba912766608cb91eed1186052880487a30b8422843bd8da23502192c2ed194a38d2069c0d306490e162b18d1686b30ba469e432580be0442191c047014e0c7e3618cb100020b5425085e10256391406680291ba1056e2b19040826f23c4767411385921d92001c3411f450006001811308ca000446340a38a960d62001c001118e044c24d83250646370409b8003077a056c089849b0146233443982d5063e215c79d82e70e121c3c74287a320de1b0c658872f0afe178c04485e109aa03641f2849d11463e8c68c833f06820ebc1d8832189fe1e9a09bc113064211841638385026e028c18f879f10ae0fac1e84487811241ba230c15b10e50c86089849b0e62056c43984610642028a230c11309360b9c3078d3f10690c8642b831f80060ef4172c645020e113209bc11309361cc2001c68b11a5000634588d30006233400083bd026e34e4083815b10e6233c42b41378226126c192832301461ef46e040a388c2044a001c3bd063e0c847b384ab001e352475e90d70f8e15cc31885a50a4a0d6463240018e121b0c089848719460364387872f0ca6126c5e78e030002000c3f788cc8007237c25582e48003044c387872f179e22f4273865309d6044c387872f179e1a2c27287090d86126c7018cb1196a17cc3b587750c4e1adc19183250e0e1c0c2438ca3077a028c00180010c6634e4236813701562f8c265811b17c2031c5c844878e1e1cbc3848cb10d86056c0898bcf10f234e41fe846d0f92220c86387d9095221b2230c4b111790ef605187be870b044c18f83210aa60fb4393838482b7028c0a287be8147044c24d877302b60c8c1928113093612d4380878f077a028c2f18cb511990ef608984b50936184c3a58323064a121c365846102b6036434a8ca3179e11943be88ee8147044c24d84b506460c9424386d502b6028c16382cd05aa220c42282871a82218a051c0a306460c94089849b096a1c043c7857f1d5e056c46640a38226126c25a8323064a121c365812b0112115482c86130e96134c1f287010f1e056c68c80a31d5e2332051c113093612d41918325090e1b2c09586130e96134c1de80a310da13dc1788853050e39ec41644f78226126c25a8323064a121c3658129022e1c82051c323064a044c24d84b5014511860ad8113096a1a2c24d8325064623e416a8695090e1c04309877301b21b2c3c7874b08aa04ac65a867709a6022424e85e30afe0f9471388b482b7044c24d87730ec20ff4255845508c2130c33d8e870f5a19fc2fd84f71162331c0ad44f789ee141422447ad89861eb233dc4c307fa12ac33d86810c161eb6159850b1cfa1a4a230c4ab0ec2044c25a868b0f5a23d4230889f0f6a036473988b50f6e393c340888905c2114c40647b7822615fc3db47b58d16352c42482cd0226126c19283231a0a04a23d6c68b1a9621241668761022640243f7888901b20bac84d47618f6a1d8408987ad0f6a115408984b50d16126c19283232012121c36a86cb0fe2222483088e28fe3180c25581130936374c7b382b3058204a406c8427084a149424786910d2615cc0ac47b58226126c3b947618226126c3b9846502251a2e08984b309360c941918dc108ca231c089849b064a0c8c2598dc108c61fc43658e031cea1d2c5e784550d160be417987b50226126c3f886cb054a04ac044812901b21d842598325064639d43a584d307ca370422a87010f1e40247e787ff050e211424e882c8fff044c24d87f10d960a9409582f309660c941918e750e96134c380878f10c6))) (q (q (ReplayFast.packedGroup 6 0x1352431cfed1f8519061f588628bf3130c17f86910c8218f42fc870103aa3bba42fcb07146a3ebc6a047139c062782267cb6f1a862ba2002c85f099e0014389849911111c4e42f84cf000a1c4c43ac79d16bd1c4e00284cf10be21d4389888996ba16ec5af471396b6119444890870e962b8c658871290bf133c53484cf000a217c43ac14512c9217e42f84cf000a16cc79580f1051e2b8a42fc4cf14d2126c17b8b5b105f16cc43b47739c0628f2396d00916b91c4e1438e511559133e1f584ce878b1cb41e244cf8e26133c002814512491c4e00287130f3a133c3b98145092e20bc2698849896625e2417c4970e9632c435288488e27133c3b980050e26051423289890b121ab42f74713899e1dcc002814509aa1d2c65890c712ed02f686380bc899f133c3b98497096a134c3a58cb10e251ef624b90c711111c4e8638a76899f125c25a84d30e9232b400284cf0f3a350414786a515ed133e3b98005099e313424b84b509a61d2465682f5026603ac44e871308aa22bc2618d850c82217c41784650f79217e24b84b509a61d2c65880c510be21d416c879f1a611c4e22a88af09861c4a3fdc497116e164445a44cf8ee600143fd88b3099e125c25a84d30e9632c445b8591105e22d2267c0050ee622cc24b84ce905f130c149882f1a6122de8438af4916b421c4f948b39a861fee09687fa915f11945c048a788c6248a451c46312c5227e73d8938913b125c3524897931a3fac4a14889a10e2942443d087161121f6232846312bd21d62c887bd1ca2278a42fcb7f0db22afa3fdc4970d4a1fea424d0c713191c6e623871b17b5133e17a9087099e2a2c3cc8af4817b02f44a047c1817a2472266c4971256133405e891f050e24720bac1390e0207e40fb81d50f8205d4011481f817a250a3ffced313f51ec6769891a8ee70fac00290090ee61ec400247fb92f2421c05e8af7050e2b023d8c7fb08ca051424b87b1050e1ffc35280bd147d1ffe05e8ac08ff7125c53a86a517011ec640f86a512f2421c57b47738b7600123acc7011e3642222c7c0070ee5149e25487b08037149c00d418f89361fea026c04d031d0bee16687fe85af0bec16b458385aa230a29cc2c70b1d11ce1758c1a831f14e40c7438788ee0e1a202c96b06ae25ba19ec2e905da0bac4974005800a050443e833d12ca21d453485c110be0c5c5af86450e0e130c6568ca101d621221c2c5a91f250cf6444887d10ea160c19e8a6916ba0e145af433d94d22d7417484991c52284c2e68e2d0bc611cc31984050c3a036421390591a720cf43ac458390fa21d42c1888709360b1c5ad8b5f0966224a2c1c88910fa21d40028b5b14d22d7423282e91d0a2d741648b5b1d7a172c2c1489388ca351a446c2c709660c92444c87d10ea29a4174849b1a7e352c556488785d20bb4537488385d2220624d82c71a8d21fe69f8ac090fb0fac00243e796260f9c586487981c2363a43bc4651a4d21d6002887387d62c4a267c4cf01e22bca438ced3140d21b62c486fc800b00146db485f896a217c5714869819a0002433c5891d09215e0e981d5076917e62fc84fe8f4f380c4994563893613543a4874b19521b0c5028563163a39bc56a45639da627bc6fd8a0682273b4c70189dc800b1e9c2b1800502262d7c42b8b5c822700140898a688f7f284c60b8b5c822700142b182e9058e1f1c86b8b5a800b158c3d38005092e21a41748497058e213c5c184b31a790016002811313b2418c53b4113858e0ba43e387bd108616a460c811314411ef650f906316fd00160028a7705ca1ef442740058b9a1efc42185a905d2125c1638d3f1aa61c3438786ab0e5e135422a800502262afa002c8430b5218cc18584c50ba215fc1fe84490a8e00123e3c46520651efe31f8d4910ce2dfa3d3c7c70ac613143df8a690f4e126c5af887114251e9e174849b0f4d1efe3e385630f7e125c4368868830f0b140c34871858a4152436c4971832005c51147bf892e1f1c2b184c50f7e1e9c434ca79002f12cc00b84d28f4f21a469f87a70966100c56048698c7e2e0425987a68f8f435c2b1884d21ae158c3e388690c7e29d2434c63f1832287a428c755058e3b823e3c4ab0f8d1cfe1628f3a8ac7158c81c873f16262c9416a8e450b1242bc3c7848306321c1423685e11c060cbc06c8e7915351cfe2b18b130c922c9426a865b85aa40143a545cd8616026c04a80bb0fa1158e5898a570ac6435c24b86a5164d158e52b8563092e17343528b308b9b158c2df8851191a0304744846509aa1b643a48ca90e7e352c55045639646192483e86d903d21d3c3a68a9b13fe1aac35485630b9a16a477586150cb5173646485cc8ac715442aa8553135a2c3403b856290cf16a40894865858a354a3acc73b0eb1218e23284cd8966133242bc49920a5214e2c48a3690a3295c2d98b26909b18fc5ad484988d63612423cdf1085121162a08448907f0b5485741ad835a307a41ec5b31a4920e66878ecb03e920d6231846514c9113e227856690671f040f945238a4609821a6c53b069920be2df82ff04420a7c0ea8f60905b0bfc28542218b7e3ad41104773801605b43b9482b84a607ca40fc81f14e920a628d8fd2889f0d3c29f844e904f12246c3479f9b221e7a3a1c4c30e85208e4b7908715d9207e53c8e6f14910ea623583a88f3f) (ReplayFast.packedGroup 6 0x1efc1738ae28e7f0c1c05b8f6d020a03fc0758e8903a204e410c8f7d0302332c55687cd15c50e1626782c70e5a001418380b71eda050400b84b3070a15d417687be831f0b1c24d84b505d6063c6a344cf899e005c58945259c062a620a0c49b002e133c39688890e7e149418b87090d86380c65180d9002e213455683fd0956050430787a08a4b131458c846509360ff425584950a4a1b0c3a5887309a9149625589fd05a2380c0948a9901b2183c7d3852508511cfe00284cf0e7e1cb2444c72d000a005c267873f10eb2c4c509862116b91cfe18380b71eda041407f8e8903a204e439f4385870a33f2202c49b210d01162028952804f0114013472d9b6e133e0a28017099e21d400b8965099e126c2598005002e22241478ae31a8203c439686cf1e560b546588fd0911312cc2698ec10e96284c6588cc10e5921fe448887199da42d2267c871099e3274232801712ca126c8438ae3193a119400b849b12ca12d4268874b19622224666887e899f21c400b8965002e12d424d84d30e9232b46a08ae3099e0a1c36c8d43156d21c600b887112ca32746fe8ae309663b3443fc287155921c600b896516b621c46fe828715c521c636c8aac90a739ec54447ff9c0624da1f8ce0315650f9e49b8ecd12d5005e1f5801707e2435c1f383f1000a02dc74487ff10a618fc81d8af290a702dc7448a1f08ca13543aa86af193e27ca3ffc3f1002e001405b83d3020a0514744830703a2173439fcf7d0b4b332c14e43e787ce0fc486b80168ac7431c54f43e7802e0fc40028145016e0f4c75e84431646119462943c589662c9a00bc3eb000a0fc41e2856307ce0c1c05b8f6d1d12005c39f8575898a0ff423684ab0c06125445f84212106149629285750b491cfe3ff8ed320c61b0c58487090e7d1ffe42989fb20da28da00bc497002d158e18380b71eda041407f8e890ac5191e2a48f6d01fe041443f43c587d600141f883e70c8e051424b87ff140e21c42c6813701220f1436347ff800a0fc41f38647092e12cc269874b0d863b4c0a289fe8c8f0c1c05b8f6d020a03fc0a28e8903a233f409c8f7d0b52332c1f58e89092e1ffc5508e7b0d961e44390850a87cf0fc40028307016e3db408280ff028a3a241f388c507d6191a462c00507e20c1c05b8e89028a3db407f810507ce158e0e88cfd02723df42d48ccb07d6158a43fc2e119b605d22b1ce89092e413443f43e7892e0f9c1f5856287cf074467e81391efa16a41f3487f892e2bdc173887e87cf07446658497164e1ffc1f283e7116f01dc06447ff89660a0c26990cd150d191e24b8647058a22dc3ff8b0701220b9c83748b7858a125c82a4647802e28d44fd82c7116d158e2b184650fe2191c50248c389660bb444947ff88ca1f1c26a82e70e961b0c3ff48b785ce1f1a44bc9d52146266a3ecc3011abd18f605880b5003d0fc61f88db68a17431c592418f858e063c747416f8612130c72a85b50a161a4431e85b703a20b843ec870102de3eca3ecc3091e420c240e887d91b9a329c04d807f82e601fa42fc97720c6244a32ec5e30cb9196e3a4874b195a1b0c6a08e031da6276a2fcce031da627aa1f8c3f10f3a196c00285f910be40244c6485f8bf2190625990090c811ec636186788c833b3c14a874b1bf225022fcc79d0bf212d480484971d9e1d2c14a86c31c062b4a2fcd009096a0bf42fc8cad1fda35040e8828f118517e625a889689bf380c76989e887e3196c00283f105fa125c32084df0bf211941f5907d0e961d3436186a90f623b4c33c84c30d220a4c30a8e1f11f917e6356885e89bf190417e82d903a225dc45b846507d641f43a686a909be17e440f48b78b76262a320c497096622dc32088c110be11947378137121d230625982fd092e0b640e8897508ca39bc76685f91261190624b894f0c82262245bc4b3092e1d6442f846509a21d2c3618ed31225217e09b89188eb30bf424b82d903a20a1c3ac800d016a3fec1128239027207cc0af885f1d9a24e242fc6f5127d1d664a08ecd131113f61f584fc84931bcc37487e504910fc625a865b000a0bf424b88c107e222dc3ac885f08ca3b3484384d10e961d3436186a91da61ffc4ed84c305261a444c886151c3d217e25a85bb10bd1d6625a84970eb2119484388c3826e27e245bc4b5092e350c45b846509a21d2c36188bd850e22f245bc13714691d6609b8a3287e312d400282fd092e0b640e888c3116e0fc423284d10e9a1aa426f889d0bf33c84777859b198a3bec09c80b518e5137e17e84c31a621a442db86150c7a1d621f8c49707e2380c2fc80f1193a137a2fccb070bf22a421f8c4b507e122de00288c3092e231423288b6918b327427e8b0487e31b0c1f848c383a20b6417e8497050e230c6a1800d016a3fec1128239027207cc0af86f51581230e25a88c308ca2b448668ece918712d424b84d10e961b0c7018abe918312d417e849711821d243a58cad1fda1b0c6a081d11c063b4c4f1828713e5230625a8ece8cf3380c769890c8cb719e432d48978e923b3a33cc8b50f3a19c414a883f0966225c33c8942917b380c76989ec917703c41788878913b1d243a58cad0d8635047018a948cb7001432d889c916b0b54661489d913a418c41f84b51231227624b82d90d5a327426987670e95196e232865b113922ce232889d87d6)) (q (ReplayFast.packedGroup 6 0x380c3338eae826f1a6c09b8a1a85031fec42f41739436418c5ba40bd82e602f41408283092e00146db830b065e120c14f84b108b613443a58cb10a15120e16e86051c1618042ca888a865f0a0c6db830b000a0cbc1cec1d1016e22441e9432f9b6e0a0c0028ebd1a920c662808eb4853f221c5954281828a0a04002810f053e352c24b845b096213443a686bd063203dc08f8f5b02410c6624b845b096213443a58cb10d861d2465684e70f7d0a7e6a58005021e125c140845b096213443a58cb10cc219043df4281828a00146a584cb12fe0fac2c490c70bde1e3c24183190e5e1c142f0907d09aa0cbc06c897d08aa39e205ec173000a02f424b8b1f0962116c268874b0d8632c42b18721053902f60b9829f073a125c258845b09a21d2c3618749195a074416c8283000a051408780bd05020fac3a780f7181e1d1406280c119d207cc402858f0366383a140ce8d014a38dc2da85b7050102f60a284970962116c268874b0d861d2465680bd09cf436474682a5014a203c044812a873b00140a2869b092e3b3c3a4874b195a1b0c2738d410f610a7e0b98497000a0a0c27e845b096213443a686a90d7a1d2c36187490df60b6417f84c90d0a0514087854b07d61f043a780f705de30440908c0f00ce40243a780f7053e2274120861b1bfe178c137822508fa0e7433e818103de071a3a7ce0312611a1600284fd0cc2051405ec49708b612c4268874b196202f2330c49708b612c4268874b19620e143de454b88b60e14843868501c228e227ec145109a1a6c76744cb896a13f20b9c4c90a9608cc0b982871e82052a0b9c7a70a960a0c002888905ba0a0c3ba84cb1db605c40e982330c1e05cc13044cb85061dd4330849708b612c4268874d0d7a1d3c355830510e63e9c2bf860f04660b7414488c104c203643428957099623fa460c1ef1f4d1dd624b845b096213443a58cb104660b741828775117b09ac7784775892e431c45e417182d605c20b9c0e701ca095c39d83d282e30b7476d81d3060a08cc135817302e2057412b8eeb0eea0f4a45eca5d070a2562444c3eb110e2cac330902f165213546db84c7060a0a242aa89ae910f0fac86382d50b121e3c85783190e5e120c2f0907d09aa1c1406c8b2908aa0cbc73c47a7850e152e44380050a962c7c24b845b096213443a586c30e9232b444480a5016e3a343d3488999621b0c00685628a97221c002854b028a0a0c444800d01820fac6264889892e116c25884d10e9632c43a48cad03a20b6418280bd1d1a029410c880f032e04e411c8744817b0fac05e454b8a96051434d454b892e152c3a586c30ba5221e0028887117a22222b1ce7b0ac522f644381451536125c258845b113f43342684889828a2c7a443c887092e12c422d84d10e961b0c444889e913b380c49f4889892e12c422d84d10e9a1af4342838501c228fa443c84d0d36152e24b84d10a960a3c58f484d8e961b0c24b85d39c062ae22aac74d0d521d3c35585550ba63cbc818433d867a41d241fc45b1a8d1cf68148a2a85071cf4141800516ee207e24b868b8962116c4a2423184621a2a39ec2830e7a0c5a3e2c2c9215d1d6665487ae8e7b12cc387872f1d9d1cb616181611f5a0abc12346b98c461cf2281c1990a051a1622d8fdc89cb3d5c3a444cd8c4e1ae2141c005050613347358b2d179e116c1f5874b0f8a32c455090c71a962cca266c005092e051483384cd08b613443a58cb109ca431c3428d4b0e961b0c701889d12851a16443898c8c8303dc60444e5892e419c266845b09a21d2c3618e0319621394863883f117a0a3c24b845b09a21d24656800d1dbe1d62272c49720ce133422d84d10e961b0c70184e5050e2912272c49707d6116c1c28287103d1336833849713023b3c3a4874b195a1b0c6a08e0315fa0a1c5644283892e001426484b3099a052c141845b09a21d246548e0115ae0c0c24b84b308b613443a58cb10d861d246548ed31c06139405b90c713fe33f400685a9153e1a141458b2e89cb125c1f586a514ad0a0e259849707d63b3c35281370e9629645008cb1060e02dc8638cfd165616a4006828315b113362598497028a139422d857509a21d243a58ca90d8632c470084cd1da60fac35290c7121e247c4a786411181133624b84b308b613443a58cb10d8615d476990c7099a19043ac8912899b125c22d857507d61a9414784cc89cb0514259849709ca213423283eb1d9e1a9409b87490e9632b4658872d218e23147608d4113e91cb6493888909f913960a284b3092e1394767874b0e5a1b0c14387b08e5b1d243a58d090d860a3c39644e58966125c1f58ecf0d4a1d2c3618e0309c922467c08110907f0a1c56944fd892e13f441f484d892e21343388891129639bc462c64112f9224624b84d10e9232a417c90870552392c05285a907d61a9409b8a4b1ad627d2426c49709a21d2c658883f210e213241fc83f15f522268048a7c909b431c4bf47bfa18e253a3d8ce0312751646592859113fd1e8603880c88e7f11945c3465b8e96196c3d8472d892e380c7698c25144e2794737828713e915d617c90d8899f40240a5440389622dda1c2c2f521b105063838f76802f40e48438ad4800b00143968307016e3db474484c5099e050400b849b070a1cfc72e8aed05ce34fc55b84030ae91cfe05b8e890e7e) (ReplayFast.packedGroup 6 0xbce0e883010e610a9e82287dd18390a0e2a3854f043909061d68541074906ae00380b8826f30dc5e883bb1899048640682bd0a4502f6319833480db0fac70140258502352c00bc3fb093601b40128137017a05cc3a48755195a1abc00b81210356327c58d41ab81ee05cc3aa86af0e9632c436187490df6194c140823f008a02f400288cf10d63aec2f08eaf196a022406f857f0a22137c2c58581065e3cc452a89ab09021ca2090c0bd026e01b41fd849b02e61d54357831715a9005e22d8017073a121465088cf128d01b601282950501009605e800503562d5c17980f7093605cc3aa86af0e9a1aa435e874b19621d2439c86fb08b612c408f8121004a0a0c12082a70c362c6c4358439206209bc75785e50bd601b2141c28316310bce05e8137093606ac0028b5709622b540888ae88357051424d8005017a04dc17981730e9a1aa435e874b19621b0c3a487390df6116c258839d07ce421c3dc896d12d60b542f086751d5e186c06f85e50bd609bc21c9031024201b629d805106de06ac03686b10b021a521f3c49b02e61d2c65886c315d6251c5748eaf070a3aec2bf8a47011233a443f89f085e72b945b18465210e0bca140c137017a0014140814507e2116c258814d07cd0fc6572849b155e226458a43e795122a64141c2e711010a061408137000a02f426484cf050612c422d83e707e2038484f8ecd15d10fc62028a888507259c5578b63096a3b32140c49b050604dc05e83f102e61d2c3aa86c30d5e05142928281119e214a1f8c005017a04dc1418b6515ca2abc73d86c30e12233c21b439d81ee03cc4a34017802e254a141c137017a001424d828308b605cc3a586c30ffe421c429428396ca2b944b38283155d0a9624c86fc84771cbc0b94137826e352c09b80450476131c05e8005054a3d1424d8b57096205cc3a586c30a4a04441f842a58a2e011211dc4c904760a1c0a5423b817a001424d823b054a05cc3a4874b195a1b0c701839c854b2c540c789668477126c09b8045060a02f400282db16ae05cc3a4874b195a1b0c3ff83851d1a1dcc05284ab2166393c2fd860b001a08ec74a87f4826f126c00280bd008a0a945ab81730eaa1abc24b84cb0a161d2c6588137209e137e85a89fc8997126c00280bd054a2d5c0b9874b0d86380c3aa86af062e2a6224bc2a51b6d12164b6906116350e7654c90610ffd0a960a282870936001405e8b5702e61d2c65886c30ffe43641c282a50ee6380c0958ab5011242d433b86ef0e250bce0a28966808b02f4022800516ce0bcc1ce8b1c85e7001405e804516ce0bcc22d849b028a208a240c61f0c4a1ad2179c045017a00145b3849b02e61d2c3618e03050e2ada022c045017a00145ab8117017a2b8a08bc45b09660bcc311849709023afa022c3fb008a045c14580bd093605cc3a587550d861abc2928fcd1559011608b8045017a00146a5849b02e61214677852487f702f40028b56822f051402280bd000a045c1fd80bd08b612cc26f84810996125c4a344cba012132a26fc57502e613944a343fb92ce2b946fe900916c5045e05e8117093615d40b9874b0d860a1c3ff4117817a12cc002849b07f60a3c5b140458936001405e8045022e05cc3a48ca91c021d54357874b09be142c280815b15a9142e18b8b1a8a0332c436187af216a056c2928a55197e27f226fc1450089045e5b2814502b62c52022c49b017a045c2ba81730e921d2c65486c31c021ffc4a382870516011208bc49b017a00145b2896705aa063c58a84df09ce380c2f08aaf022e0a1c27ec10f1811139e25986c10d861b2c654874b0f22392c7e884d289bf0b5444a86a70b661a8c1088a6a89973d4471e8ae8892f380407b86b8890b121422d817311561d5430b86af1f9a2aca242caaf16c60b0c461448383ae007a21bc14516290fee2328e6f1d9a2b941438aae87d703843624283896a22ea0b9c4b1180104462328944817b05cc08880bd050600141f582c7092e0fec7a28437179e1d2c3aa86c30d5e3b4c7018f3b1a96276a21bc2c714363b4c36187091e762bba1fdc18f092e25c45e7874b0d86352c33c43eb817a0444002839d14363b4c361874b11662dca1ced04f179d0a7e258889282e702f40888005103e05ca088c497000a02f4088868b053d0a9e17382a71e750a7e39083eb053d0cbe185839c853f18fc5b94111817a0a0c002881f02210a063aa86af0e961b0c1638e031e762a4a089c2e920e9044624b811306160a040e880b707a6086402f811116ea174c3c9886c85032dd453882e910cd04de0b88eaa82271a6c3e2818f12fd02f605e8283000a044c140829f163e04dc24b84b108b623c42684137826e0b7c24b84b108b613443a686bd0e961cac36187490e72374c30784ab1f4e28142bf83eb065e27bc07b8f170c36036421b848507f6211a197c4c706160a242aa8992853f36dc140c145022602f414f8d4b092e116c25884d10e9632c41438280853f044c05e8d4b000a1a6c767874b0d860a7c76988b514510a7e7698914826f125c258845b09a21d2c6588590822702f424b8005026e051458f84b108b613443a586c3022504de264814b017a001414f8137092e116c25884d10e9a1aa43a586c30cb63b4c701900909560a3426f90b30cba263a14fc005026e12c424b845b09a21d2c3618cb10bf2))))) (q (q (q (ReplayFast.packedGroup 6 0x2ac07b812f151e2b3c0a2808b127904be0aa80ab025e05140f2813f16f107960f28928827f04fc16682030c321b041348968827f2b9c156894c825f055407b80ab150a2db4581849f028a089c16689871c0603c409786c081ef055405581450b763c4c55d80e1027e127c07b806d1306117c4bd4155815605140aa8aba855b127c7f08e4c82ab2d644b98155093e0ab40aa8b7c855b380c3608ca91fce392a131c00701d1055605581451a862aec070813f01ee25ca09fcb6914da25a47c68b6081ef127c5bc815516e102ae590826300d20ab424080ab027e03dc5588acf093e327c373870701b232a43f78fc081ef01a413182ad090202ac09f81d10296141c05b83070432060432387cd01ee2dc209fcfdf027d0ab613180ab053904fe54783c115cd02ae034813f0019012602484cd015509ee2df848484c72c845ac82631486127c7ff426395760ba41e04125893e0492126c3391b95092605480a70ce5091e0c5850a839b0d0412b418d950a2c0c0c189d280d301a40a2818c812311e42934069943a25cc0c68069052a02440e6824916f1022e79e86d30f3637f47268a8080d302440c680692012091c80190070596092457f8f3d01161b3a124cdfd15e1091e5818acf048e40245c6424781c234746a083bd213e1b3c32a824683cb29345218619150102460c68287012107360348b7c8123063455d828d05b6402c7fb89c680d3352c50e809100d2073455d84ad16420b6c28790b30bc607944a680e105f61afc27241e5895a42cc2f1850f03c9091e37982fa84573d7c5b841e58a021b3c37982fb15e1073655d8091095a0b2c0a58e4f21660a342bf85e3039a241c0708161049a1bdc37581e5039603d449441cd895a42cc2f18e4f0afe0a3428780e105962dc44e38161049a1bc437b8cad0dd63b0c15681e4831b01a4590409180d202445018a17122e279c67f849f1c061b046568d4113ee350c1478a25145a0556079812588be01b2048c0691576024459082ff12e62d6424f843b15e2130c17880f11cb218ba048cabb060a01a459082db051e0a34805809116d2270c67088211ea502462c68ed301221b1c4e386eb03cd047617382c50a4503d628b87d50b2616642fd82510a1101a650e82c700d203d46a58fdf1eee1c240aa8af081eb437407a8069058e133c092820904aa02dc1e980eb031a0b9c57f83171e2204720c6c255016e0f4c075830f0e121c2c04586bd023a05562a58aba823b2a3c07090b704f6047422a84670112019c0e68ae0824b0b1c57382e71a9614ea07ac069058e03d477e8f770e0e29cc5be8e9b15e103d626f90dd0616131c03480f5024a055416f80af01663e9c6888f05078e0f340c6415587a6041407f818b1f4e34441d883c702aa1f42114c3f3116d077e3078f88824b0b1c16f830b024a0f4c04180af016602ec060818d903a0556256860f01ce0d043bc4125895a3dec1858b791dee3bf418787070df60b7c7d3859303b60afc1128b711dfa37fc57840f589be43740078069061a0a72045caff0a962b2a034cd4b058e43742678b5902aa063405b8e8904c60a4418b8abb01c21c24379806905560bb480a824680d32aec05b8e8916e2038438481df045208ac15786c31c061a7c092808b011a11fc5be8f93052216bc2d589c700d2092407a855484c72dc45bc8e5316f9063618184c7031a0b7c1198d8d09ea12b482b834b0c1a16dc217418d862e02dc1e9810301fa062c075862b1d1212b438586bd031a2b0c5c290b709ea2d1c1f9850a831b02dc1e9810301fa062c075862b095a13d428583f3031a42dc55d418d88ba06320aacd4b02aa2aec53982e9058e34fc23f84aa82ab43742678b59058e0554104c2df1ef1020e78284ad07a6020c05d80c10b260f7a0c6c45f169d05560aa82e914e505561728abb1e8a0c3c384870b0d7a1bcc38386ed04c603842fe81df0112022c04682af02aa08a45b880e1031a42dc08e845508ba117c0338b4f039b0fcc6a283390a4e0ebc1208040831b03ac07a83d30c4e1a7405286df14e635bc0e682090b622de42f38e47031901a67bb870b0d7a1c2437986e901c2077c2fe811d0e5a08a4045808d00d215562c386728a97038411381de8a772ac4573852381c241d411385228a4b0584483452383be1c2228bcedd0faa1ff430585b70a1113d627a8ebc8a170f741ef83410762007a125c0d919e50786305874083bf1bcc3618125048e092c0f081df0fc912e625c8b7084ab0c24799850b04aa0ad428b82510afa008a28bc5f51a55142e27c85b70c6114065b88ed915e113d62c9859902b913964a6897b1e2e374c4c144df96b2133e3718a1c899724a43ec893c823f3d1c08f44ab864a2df215cc2b9046f0af411b8c72892f05844d14473858e0bb419587090d3e12ec163849f05da0cac83784730dce1c1c04780cd195a000409a44858b66316203fc2e103a207d466983091e4201fa240c30909ea122472a86910b6a1c0a228c1d106120b8400680bb19a6202468d870104a2066482f443b943a2dc4578902b1da5054e0a981550dfd00762d9801c88731a4c3488cf10a8a3ad4326843b1cf910de16f845087f7128c21243f19fea1b321f5c2d511410a0e141835083c702440f18ed287cf0b842cd851d0d050e766348c8506f22f0219ac2a30fb20a82141c84b0505) (q (ReplayFast.packedGroup 6 0x25e2110c98908ca076a106c1e5000a126c26183fd095225dc3da887d031213543a583eb050e0bfc21c41eb893620f20f2c005095a143c002884903be3e9c0c4857f0ec625e20edc83d1319073685a89088397072c720401d8b160b4c00e40a789360bd425a81eb0552134402380a70e9632c4660831e83130fb44ad40f985e212d424c84d103d60aa43a580f90d860c7c03d8eba823f28fc08f82950089047e007804514ea2494232811f0932421c1438a48823f352c53b40459b6e003e0078045028a295a083c4ad1ef501160a28045001e2a6a051c1890419020e6048c3f08663172024c0a31a6a3baa022c045001e00941258025028a01241108233020e40bc11281cd05be183c7d387ed1732164c04181db01d60a7c004874d05121af40bd811e839b08240c584a91a923af40f28eb5048e15ec2bc80c10e2e0f840e683d28443012401284c70616352475e822106310a7e5e78b1e84eb12a43618cb10bc23aec65a8eaf01b202242f1857f07be05062498274809305140248141164a2c7c24c81730e9632c466089fe828305040124285818e3e82140cebb1d5e022436842758952141421440459a960112055c2f7105e287a022c045001e09d4140814509662c940558b1f022e0a2c56b40ab8952126c2c188070e9602ac5864281801e09d424d814505ee20bc5914275828a2c9a00bca2108c61ed4505400f802e28fc00b8281002e003c163849b05d209d414f8ab884eb005c00782c705d21f1c1f6861d0f6e2a920a8c341067e0c82007c0170502005c0a88275001e2af213ac01704ea2afc68b870f0e5e2f3c55c427582a2131c00b83fd1a220ebc55e8633108611b4134c5bd0a8e11220a8c017111a2b02055c46309a1005e00b80ab02a20092104c0b31f5505460a88465209e09d20a8c2cb06ae29e2055c025002e09a40558a750516003c0a882750eaa1abc10442759d8e29c20a8c28507e6116c18140ab94ea182414582751946036431c815101562f3c181c46314c50a1622a845b08c629fc2ed8a6281ab08d407280d51b3d09a600b8269028229d2134c269051629d2134c2c714a609a469d80aa84d309d465180d904d23e6441a42758d861c24104cc9f149105465298850815723ec53c4017802e0094055820901560544125c09f05ba3af46a481af8a8a1e7a0a8c0ab1d7a3524163849b05d205446a181af0606224a0d7c5451d6a364413a857907e63bca0a8c0ab0ca63af46a485451b2e0b2c055c045058e126c17483570f8e224c18984b10e121b0c65180d901563e641f68b44815702ac2598b7681570ba424d8892802f054401280170786009400b8049058e02ac17483150e1e1cbc5e78b728157005c26384ad05d2183c7d383fd0c3a09c4125404985be181433e8d491ef21f5a00bc01700920b7418580ab1a923af42a282cb09ed02ae055828b052e05041748d170c3a39dc386870f01b2178c372872f179e18e44e28aef0d6e2cf40c1806b035d02ae04f814105d2187406c827507e611e47e74049802e0a140968d490b520124174849905960b1c055830307ca0d62165cd49098e0c2c110cd11075e0882024c2c705d228cc0e5849b0c3a0c5406f80db0e0e1c2437686c31ade412403d8048850b005c174849b02820a141658303896238a450d42cb89360ba4441845505960bce1f985da8597116c2318a0c850b0ba430e80d90c1218e413ac27509622dd213ac2e9058e0c54387872f0936351c5e7846316950506263863310863444403846d0ede36ac39240ab815608ec0a08882847712c45b9422581fa08d20a0c49b08aa30945a488650bb61c3c11d8b86820f0c2c74487430c8a041c1428289082902ae163849b098e0c2c17484a91a220ff41d88a1f16fe072c0a08e2d0c3a1bfc2f180d9044a10a41a0813d015505466a58025111a05445c185bf0fce09d468b870f0e5e2f3c5bb427584ea2e02157c1d30e2d09d6262860908da18dc1fe880704ea19bc08286db08910ab639d80c91c36050a107c47909d50546163802502a20ab41928a2282a3083c0a88b80841f21943ac870682a32194387872f179e0ba430e80d904d22dda024c20b041e054402442ad8966288a136c4991c52278a134c6091efd08ae4038b42840712c417382c9093220fa0f1c2cb093e078c15786f483cf0b340e58cc102c2162c6b841e59b2213bc66f412b83ce3c7409541ab85d612720ccc3dd1a320cfc364413f82de04fa056c2b5015905be0b787f7073905be1b8837d06fe2eca0aacbc1173a0dac5db413f98a22efa097c03f06850496292891681ef018408640d7801206aa045c07500e2007a034c0690f06022a017d035005e2f9408c8b928157035c39d81428117352c0558145201201a404582e1025e03dc5478acb127a37f4567816f1586186c13682250e8903de07b812f0156022c17e806903a22df40928227027e2da44c1849f1ee63f1209fc61912e50496573894d093e3fb47e240f7825e022c034816f1e2625cc0928b6915fe03dc5c2412584562b9c0928af8825f02ac04582fd00d207440ff82e1001a114405a82f31a3605d40cc812f099632ac567412f80d202ac045845105fa074400680b51ff6089417082f3027207cc0af813f1a3605d40cc8cab025e25a209fcb6d025f127c37a408b8156402404540f7893e0bc4842408b82aa) (ReplayFast.packedGroup 6 0xec404b8086827702d411b4127893613443a586c3024d045e258869a809320543bf84d10e921d2c6568cb1009232d44e58ed9134903567c4825d1f31006e2a6801a81073d4c4428dd50a36209c3484049839a23f2022ccad1fda269a002c025047e005c1068005004900867df874a800b001401087e3047e005c0028247016e00841e9828b0c123a5c06a8e1b060e0a5c7c181451a96352410a85b50092010c0228159020a0cfc63789b7134226a410189bc808b08fc00b80b700420f4c002824700923a5c021830705160a5c30480d51c363e0c6a58d49042a3084128833f084e0964297857f0106011406480890442045c22d81a6822f3c8c4de404587ca0112041d045054e1f7437c8514808b2e5c40a85ef1379010e19c83f3074500860028297051608fc00b8247016e0c1c08182690042076c33685431a3e15a40a1848f0f59008611f8017000a0a2c1838247016e040c13481450c120a6c14b808301aa19bc0218d4f008a15640bd8055035a045c010845718a5020e11f8017000a0a2c1838247016e040c13486090536352c14b80830ad606e40a1821d0186031c66c813a810708fc00b800505160c1c12380b7020609a4304829b052e020c1f2801b035a0fb408b401b8952093c12c801b0ea241742144083810603146264083800a199411f801705160c1c12380b7020609a40a2860905360a5c156829f035a045c0418020853f093c14f42ad847e005c18380050c120a2c14d829701a63e0c14f903d035a106482d8116853f096400d886e853712a41a080e710363e74214426988f20ce41f983a3074a06f40ed4021935e27342318020822f045c4db42618966100a123c46d015603fa112c36918f508867918b4a822f268408b89be843f122c7124213835a0414109825283b702dc1838559043214f40ec85b8835b31540d68baa820b2eac8088c5481ff02dc1838f6d020a03fc3e8818b03b5065e10e82190a7a1faa09dccdf1c5d010e2418f7c804f0b4424d8128800b08fc00b80b7047e005c0218005085a0c1c01383d302860b2c144864b1a9604ec0128489060e0834134413b885a13240cb4027847e005c02181a5000a10b4144821f1a923af42da85b70c9a17fc012842d0c9a177c77c881b0276132418383b70952089414d8141019e345415683cb084211f41ad8026843f0094002842d047e005c02184c9044a087c22d8c52843f12a4144864b18420c1c23e807706720b2c1d381eb0aee135a0f5c55d0ac2008a013cbdf1756009c61b410399ea0a7c10e4043847e005c05b804307a63af40a286e0808708fc00b80b7004a08fc00b83070206050c2488005085a0b2c6a58145099208341128043056e087c3ad8cd919be3bcc0cbcb4908fa304463e84331929010e11a842d060e083411281430922122424782cb09920a841198d8d032e168c743833f008611f20cbc2471a32065c06180648207009411f8017060e040c15b8219043e15246ee4103847e005c002842d1a9612a41068225060e0b2c15e8233020603f46c68247031607ac7c582210192321c130422589920fcc23e8224857b051415040d3857a034a002c145000905461fe84a90e3e0ebc0a842df937a33044ca40e588d63e6405580e5003d0b4e09482d1133226443d9899a859702dc1838cf50ab20a7e10c8cdb19b2151c3f542698672010a106c0b7060e074416e83bf013e3bec0bf41eb8aee3e52002cd4b041a00140f542218672076c6a283dd075e1b547ca85a3215a13bc28d80e701ca0cec12b8e1a80870fcc248882707b6030c2bb8629074d001611f8017016e0c1c26280051eda041407f818b03b61f4411f8017000a062c1158043044108ae0e882dd1d25088668884a9048e039c1a083af1f2a33ca021c005018e12a4073834119e6096c021420d9a9608fc00b820d09360cbc110422587e62d24629422196ea2c7c3d48a1a841b02dc1e98ebd1a9216d40028443088a1eb427f41eb963e2ddc1ab8b728093018402441db83ae1c5a055c3fd1f49011627984ef0ca1005e022800f023e005c055810789360e12055c287085a043c3208948802f047c0078045002e02ac0ed8971004a0a540838b751172029a0edc3c3004902ae0078045002e25c40128d4b143602ac14a810788aa2d241f985db0e7d02ae24d84b509a21d2c65890b516e9005e02281db023e005c0558225000a12d42318107053e3504403828715b9077e2738128820f1b3c22a849907fa12a41f540ab800a02ac0ef83c3020d077e05581eb07860012055c005041a02ac083c46508c608ac5bf40ab88aa001408381df115e1e5c1fe860f09361b0c6cf80d902520b44055420d9a9607ae0f58b8283bf001408381df1c9a2d4a00bc0050986005c1068221044b1264143908710aa029a110c45507fa12a43168220841b0014261853707fa12a4316822108aa126c106422187fa130c3d684ff04d20ca200bc005098614dc11082250ff2005c0534225844200143ce8225053f1194125c4630f6a2d02112c499096a21c426842218936001426185370f3a2dfc232820da10e0a1c57a41e58b6625e20edc045023e003c0f2879d000a041c0ed849b041a1a944038188841b00141068807114508362548583109235520edc49b000a076c231880712c10796022811f001e0794002849b041a08843da887d107a))) (q (q (ReplayFast.packedGroup 6 0x3245528229011603f47c140a180da0c2401280b707a6074410c805f04fa3df405084b115162ae407f816d0dad028605b83d303a20c2410c805f004a0b2413e8f7d077e13242698cf70e9615fc65880a1030a03fc2f1819282a301b40538111831e24e2041c0f9004a0954053806d031e054449c83ed157a2a9424d811109622ae4235808282a3009412a806d0c7e2af2053c0a700da2a6a07cc06d002e003c07c8938822f09b455f40f9831e01b40538017153501b673d86c30e120c5c0a680f900da029c86b8b1e80db076c0f881db00d9020e26383fd1a2207841d783b109fe05447758725091a151c020406d804a03e408b84c7014e119436c808d09363b34036808301d634447c4844d075e1df20edc49b1ffd01961758064819b0bac0664117804a076c0f281f1022e03e41068ebd012e02dc1e98443088a130c6888151091a080c67d420d83e212641728d3f05d2293a101c0d90bc61e2a08bc1e50476045a0f8c0a7164507963cc81db814e05345ba80f9047e0b9414e40f99b6e029e0538025028a03e416c809f00361e0c0f2815903b6126c0f887670d9e24e41588a8a83e32b4454990cb1281056604f81e503a20b640fc859703e6202400d82ff0532056434888171c3a1224248800707b603047be41db81f2029c012809f03a20b640fc857f0f06126c1668e7b1d52076a0f2c2ff020e16dc28140f9814e051401280f904aa14dc26181f1000a126c0f28ac51276119484380f51519079624d80a7028a009407c82db04aa34bc0f884ad2166164c002845b179e1d3435481e5127e421c07a8a9083e303e40128537098612bc0538255022d07962f186590c2a41ec2db8040822f053408b40f983ca1e7410180f90253001455c40f9814e051401281e5040600140f882d50936302c22d81730e961b0c6588ebb025242d433b8675011203643f4890d0afe178c7d180f91dba0cfc4ed81591b7e008a0f8c1f1040707943ce81db029a39ec3658791216a286a0f2c00503ca051449c89e3157e21fc0028abc83e3001455f410783a20b643b58ce8814f029c0f8800f023e009400b853709862ae4083893883e3029c80480a7004a053429b84af0986045e7668b72814f005c08b800f023e126c053879d03e22ae40128385179e1d2c3618cb10bc23aec65a8eaf216a036404485e30afe24348458fa3053238720f8c941070a2b1a053cabf157a119449c8831014d045e0a281e503b639ec36587911d5e15fc361874b0932053400b802519821e7408b8a1b09a60a6404f908b07ca20420f2c1db029a00940a28e7b0d861d2c3cc81df89321ab45b9824b09a1076e0a681db0f3a2dd20edc14512ee12d47668b7e83b3167c6e541938d86178406c8767056a3b7404f81931f460cfc19c87bb1a5611f20ebc5e3050210a20e6c09f0b3e0b8466941cb87da2d0a0c9c4a9012e027c3618cb10ece3aac1f581f108020a0419381931a2506e61f2820e80ff0c240bd8f2100fe18f42cd82b9197906b6161878c834f0bbc0e5416f88aa05ba0bdc09b0455050625a84b88277047c5214017847e005a04cc099055d049e2898e8b1c8635dc80641038fda0ce41f982410ace0eb206ac1e51249008625a802109a10336174892c804f12d424d84d1107a009a046c3ed1619009e3a48cad1f521d2c361849b05a2009c835808d019a000665682f902a60002055ce65025102761738a8a810712c458f406585ce253a000cfa900023ac2024c40704e1007e25a884880370c2479082dd0e8a0b740e8809f012e08ac0fc88090276007a002c4c9047e005c002801b004a052c16e81d105fa027c41540458a6a32c465a85d719620b547578cb50d3e1bfc28885710461006e00284c90036052a01ec49905aa077a00dc295004a001426484a902960a4c00d856d007a11545a489bb01560ff420981ad1b9206a201ec4c9003600f423e8c52807b08fc00b84c9000a052c149801b0ada0a1c17e8d4b007a02fc06180c710f63d2c0ec804903520112024c0c31e92015427780790b460a1201ec3fd047e005c264800502960a4c00d856d050e0bf4254803d2032130c2da8691105a184419f87ad085210fc12c905b035a26842028900807b08fc00b801b099200140a582930ada0bf401e80c1042601163e18c4c807b08fc00b801b07fa1324002814b05260a1c17e84a9008a00f462940458ada12a41f280c9013a1f0c0d6817b0a5a14ac750403d87fa15b46a58005047e005c26a87490e961b0c6588049085600f40038045035a05ec296852b04b233ca022c005047e005c485890500ca011201ec42b0ada08fc00b8f7d034213bc03281ad0ea200f461640658ada352c3bf82df05a6416c06c84170ea240f2024c4d50e9232a410e81050b52242c4828e4b112d006e11f8017099200140a582870526025c19c83f301aa043c11a808b0036115412083ad0ace147428d8ed68037314c11f80171a961324002814b05fa035404b8287021e08d404581a7013a02ec04483f306720a4c0328083022e0e9c67a8219020a012400d81270bc6036481e4065800a08fc00b84c902960a1c17e80d5021e08d46a580970116069c0c580bb01120fcc19c9067020601941d383310a3a146c779814101b2049a0d3c3f3067235141ee80c9075e1b542d1851b016a13bc309414387e61e8204bc1d70162) (ReplayFast.packedGroup 6 0x7d406280c3013e343c690885885630fa411d42af828e029a09ac5890269088e30a85a904450ab621a8386855303c485542a7831e05840ed420580d2027406f857f0942081414a8d67041108160e882d9013e07cc04e806905fa2e6c10480df0f3208120d1c2dd057e207441b809b034504d616a90c721823c8c3c28029195a054c099886902690a9606f90c7041d0a7e2c4811283470ad47aa40018002068a14dc0011fcd0636000818c824b00040924069800201a2142c00113710a060008f1284fb0004803426d80023c3a134c0011fbd09860008efc84ab0004494424f80022a0a125c00107dd091e0008b8a848700045b5423b80022d6211bc00116d108d60008a4c84630004547422b80022b9a114c00115b508860008afe842b0004580421380022c0a107c00112d10836000894c8413000449e42058002260a101c001162d07c6000883a83cb00044f341e180022ac20efc0011539076e0008aca839f000456641cb80022b3a0e1c00113ed06e60008a2e836f0004501418f800228b20c5c0010fc10626000899e830f00044ce41858002265a0b9c001120d05be00089a282b700044d84151800227420a6c00113a504fe00089c2825700044e7412980022dea08fc00115e1045e00089c6822700045364111800229ea081c00114e503fe0008a5a81fb000454040f980022aea071c00116f1037e000898481bb00044c340db80022db206ac001171d03460008a848157000451840a980022d42053c001167d028e0e88ff919a5028625384e2812711ec1fb81c2811b060c614408b8232302203ec3091bc101b629081b6808b00047558acc80870acc6e1403d8d3a1cda013c4a105921dec83785390d321c1c38485e90be216042c486ed02a61b0c2f080dd01c6090c37f807d01261acc34b81cf0cf602a42d880a2804b000450e4021800225ca00fc13f02de007c1ce837518d9007e1c0904a802f0004590400f8b523522002c001092e27da001cb7d0003001400081450006003c0ad80171535003e0008145002e2afc0018017001e2a6c1768357157a1f7c30e400f802e003c22d8ab8801f000c259800f004a073400f849b002e13443aa86af030e2a6a00fc01713c50006000801712710006001801f001e008410884b305aa126c0128017001e07fc01e84e701b2037c06d8ebb000202243a4878509a2134c85a845508c60f947e789de8043005c55f801f002e00842329009157900860018021002e009c4f14021804a005c00781cd157d000e00180171581007e00b8939002e063c54d4017802e126c012802108aa003c001845b08c639ec07086c31e3e1d2c2f184a905e6010c1fe8425084200fc07f801f09a6062401e80031689010e73d82cd0936000c5a688a909ce2c3c0a2895c802f005c010849b08b6119473d86c30e96011425984d3039639ec3618709008a3f343608025001e0fcc19c8b751f122c9417e814516fe010c30385f70fd63fb44bb404580062e0a021c34f0ab5005e0229009008a009400782db05fa008422a814d08ca118c5b98b41008612b41f983391f1201dc1d480170af9010e3f680971f323e2408185fb0116033c06887f5089e0d3c021404580da01140078025039a028403684b30042126c166829d08b6180c05387ef1f12036404680aa814f126c0128ad908c62c3c50090c907e61c544d740a180da126c473800f004a073424d806d0966008422a86490c06053473d84630d861d2c26983e501423e2404640a1859a2c3c500829101223b5c4d780890afe04aa036c021004a126c22d84631ffe000c3f88b1110ba2cb2010c06d0042000c24d8e7b0d861c243a584d115ee216c0508145003d028600183c480430084036c4b300d9027604f8ce8810701046df4021859a126c00780031cf6038436180210e961344041845912f1020e001826080db126c44f40178ae6135a007c09d002e003c041806d008b01147e6406d80da295a041c08300db01b400b800f05ee39ec36085b31d4902760a2801680db005c0a28017001e01b408980459bf21c2200bc003004a011400b811f125e12cc24d8e7b1d9a1b0c49587090e960cf4268892108aa229c80482f31259005e02280171272027417b80450006035470c8ea2813b01140018978808b0094022811f013a0be40508499059e4364070802114e2118c3da8a608143011408f84b5031e3b3452b8a75201229da04ec0450107000c53c4045896a005c01282f50106126404e82d50aea028455c87b5154a118c0108d2709a2421c83882a901b61d243a582050089028604e8083096a12642ba818f05aa0bd40128e7b01c23b343618d8f00421d2c078845508c6077c1798add051e2c3204ec083093212d400b802500060b541c2809d1cf6038476686c30d9600843a5879108c6134c0ef81b9168902760018ac08107020c25a8017013a38d470c8abe813b063c24d82f5013a2a6c80485b310ee2af204ece7b0d8232a4726408380062e0c25a80170006063c593900900062b047668b8080db2c9c001c0050106029c03680a10006027408b400381f2029c041806d093600940a88111016e0f4c04b82091d1203f412b8129031605cc3a586c319620a940c2857f0bc6328c06c800282a301b455f40a1804a03e404b806d0106126c0538309013e07440a880b707a62afc05083e507da)) (q (ReplayFast.packedGroup 6 0x282a03fd0b1068501960a3800e80b7128400e831e803702ac0a4817b06123c8431e81d1043201fc00d82dd010e068c02f83d300b62d744b280b31625016e055814902f60c24790863d03a2086403f801b05ba021c0d1805f07a6023467e80a30112127c02d8b2500ca41ba02dc17b06123c8431e807f00360b7467e805b014502ce16e83f0815705ec1848f210c7a01fc00d82dd19fa028c044823b101604a2002c0050461027667282fa81330bc437f81c91ee502462548202810705541828225061e2ee2005c1490106026400582870122072c07090c10afe162404e80da812302ac3cb81450122185434480208157026416c876700150266147800b050e02ac07c408380d2024413f80b30c860a34005828704fe01a404180b707c604f40d4400b80d2002c1468150801701a414381cf0122069404c827f016606e46fa8e431bd605e40bb800b000e110461382428167024417e82d903a2201466e80bb0a8a33a440481071b510266048827f00d202640dc82d903a21dc204cc28700d23fdc0e74091829201a404c8287051a051406f81210372074417e809101aa02cc655412182a2073c0ee816103c6090c0938ff6815f129c034409981320a1c14684a1015e054c093812082a719c407c826d1afd04f6338828d051e37a47ea83d507420bcc213826d059d04861478671051a020c60f82a701cf1e6407c40b7820a379c7ac40b3863a09da057c287051e0a34180814503a20b6405780b304ee086a059c3011b6a09dc10c80bf020902be0c48173029a218c09540ab81c21e64165818e813319c4146828f050e067c04880830132076c811818e813319c43cc81e50b1639248108c568123074416c83011a36067c3e9825101762022046c3011c2d020e0a881852046062203ac0830f56171c2e48c96808b162c1328676801f09640698621001e0092014c58b0121003e0a2801700520114069807505d200a4069800f008a213c13d80da80eb0a7c191403585ba07dc09081f2801f034c2508035008a0234130800f0afe236a007c0d3008a00a401a807509420234130800f011212841649068801f0b74022808d006a098406982c900523cc40fc81c91c560c4414f85890e0e08ac09f86ed0306003c105408d806a0c2c014804501a601d416e8233117901d625083230b1209aa01ac029008a00d4263830b0d2601a416f4035828a00d406980290406016e2c490ba806b07dc06981450052080c2c4804501fe430407081df1e6205c40ad822900b60232014c259008a034c2508029006a034c0228145051605fa01ac4a104c202aa014c0d3008a027c191857f211616142c0807509420b241db81dd028a08fc16e8f3103f207240ea809904c20c54716906f0e0e1c2437f81530d8617642f082a10052194c2f984ed006a14c4401409982e200d203ac0450586011406983f300ea02442bf824c81231284164867721821e4407086af1a2e04ea03ac0751a9221040b8857b211616743504075808a0984185809f01a60fcc25080af0132032403a83171c5a1f4438485e307e6024413a40af808a0c2c05780b303460754778404583ae00940228259060e034c1df81d119b2336c6d887db016e32fc25080e71ffe072a073c8a901f102de2508269090e09a46e680ab9a7e03e2022c0b701ce075c02280ab0049011606984a103ae039c12c8045038608c40708d3f21820aac2bf85890dea08ac0af908a808b034c25081d701ce096416480b707a60c1c03482e71132079479d83bf03a21a643d187091b623e0c2bf85890bc601140f0816d012e04f40c941d784b2188406940e7828a034c12c84a105ca039c3d481e50f320a2c0c740e7816e0f4c069825905ca0c9c04b8257062e1c243618cb109520d0407381d719690c9e034826d064740dc75742e581a6128412c8cbf1ffe03e2135cfff03c109660a2801682ff0b24071810305d217b47168e2b01f2178c2bf858905ba08ec04f908b00863b9c12c826b1f463bc419c817e826b0b54172813486431704239431f8b6639347958e0706461e5a09ac4bb0269097e1fe825e8483159c120856c8633304c5e4811517f50c3e182836717890c160aa822506fa0d945dd422587020dfc112415582aa2e741c1836d18ed0c0e150884105450bde0b38d8285a70b4c3b083370a310b9625d8cd685bf36546d442db8a52170a169c76105a60dd41ae8bba85a72ecc1b48c628107326c64c85cb1919008e0418022810f074c04a808707661682156ce3f08e2129c1fe82ac83fb128c25f80bd0c66340c3b78c0d03f9042625f82bb03a207540848de0859f0364860415d887205746f042cd858e3c6215ec617056b0bb484b42b3894e226a158c60919650a2e069828b01f2404c00b40d380d204a2055c3d30616074465e8f83199617340694035828a0b0c18380b7056a336466d80ab03a20864639854f055e00d484583f90562313201ac0351a420aca055c17f00d20ad466c8cdf025202ac2c58c5681570af405542cb8b16430215ac3bf05690af60f288a9036d05fe034817f0b520a6c1df81450252128400b87a9004905fe0a2817f05790b0e2df82bf8006121408142bd8b7e31620bfc17f18b10ae662b901d18a905fe1578307016e336466d817f056b009403480170c4204a2159cbab187e0dbc62a417f83a20b74639817f0432) (ReplayFast.packedGroup 6 0x2bc170867f00d2005426d800d0c1e0104034801507ee0fd405782e10f9e20e421180630b2a12541da8009003203a2031c0af05c21a02006c0af05c21a04056801500d20314390800d024604242d28302801b01a400a80410182051c2ee8701015a0fdc00d8d4b07fa1004208840d053a0a8c00681950b7e018c233845d0d1e29f2031d03501ee31ba020c06909c2005200fc1391065005617080af00d2007c33f878309b20054061804103e6215c204404185c202bc33f81bf0029007e0348015015e0b843c184e3097a007c039807700361da40528344803f01a40a487211a960a8a00ac01500c6007c05783e70e42021404d8041010241e4054cc6f0035026e2fd83fe810b090400f40818fe601a2031c0af00d20b8403180c909b21a0433f80810811018e04280b100d200540ec8721015e11a423a828300460f9c2b284f9076a136405782e100c50216034846908ea212c057806905c202a40a380b9010a026a054c0af002a008c1f3806908ea1c842b284f903b20b8400883b501371364031c4090cfd005600a80af05c219fa00ac4170a52005404f809b083e0d0c206860f0bf602b439082a3053a010403e8063036602a409c8061005d02a635d823904f202a2031c2e1038e39c4031827302e902b60a48068815301040e381ed1ff5010617081c103d6165479c401580d2051c39082e10192052405481f303f200540b5841f0b2a070414e80410fe601f42a3805d1fe202e400c810d005d02a60348149019202bc0a3872103a2074c0ea80d70172017403e82e10d021e0c3ae860f0bf607ac151401f803e0eb400d40a787d2006a052c75d05b60d0a051c00f0295020e0c488bb02dd00e605180e301f21e740d282ff001e01a4052800b18160a040878083085606847a48f030026001c05382d903a2056467e8817018a02a401c81f51c3a008a054c23d1b51029e0d2800f1f22029c0a08bfd11760012053c1a5024a2ff2041c79d001e0294005810f050206940348083014e04940708bfd1bd62f92053c1a50282029a041c80502b202ec04140a789423f2445d88790d820aac65686f50262118400240a58f3a069417f800f051e0a04087819d014a095411a8141117502965ff8183023d028e14a80e2811b072c07082f101e234746c7408383a20bf416c8ce90016028c4098f0680d701ac00d407d8756020c00d404384e21d72011c3a705a6006e011801b1619008e0a480a68037006c03e8b35055e256c02180a700460fd46ad846908aa3dd459e407d81c22a946a5804280370b1c02182af00361b8c48882eb062a1c2436181fb01c2352c4ef401b80860b841db80a700460f4415d88391c42178c25386810b2a166c2bf812315ba127c25f807d0e121c3436186f30d56412404481f302be06b400d8c370776174462685a901821a3434784ff0839006e02180a705c2388400d825b147501f60218023014e048c64f8adc80870abc00d807d008642843c886af1a2e1b34491404380862cd203ec0a7055e258400d8a6700862ce406682c703d2127c3358315141e02243838709195a1b0c0fd80d9094634fc7618aa9169600d4234825e80870b1c05383f5094a008c25f82af003601f417483150e121b0c6588b430942127475d8eaf011a02242bf83df043e010c8458dcb075e0fac296847702b901f6530801b814a006c05481ab00460c2405380a9025a006c16281dd1e3202b456e811d00fa10dc55240ad9a862d2c07a8b36814b02a4229801a8047008c5a2401b855e008c186801b1422258c0e882eb014a2d5417081cd167602b40598aab0cd60224665833481670bac01180a516aa07341e08b3a815b008c0538e3f07822aaa052c2eb004602cc4528aaa80370c24053801b07a2282a00dc01b0e120abc3bd895a80372d0c157808d0036029405682eb004d02b6157808d0036029416380a7042e02da052c6c31f9224d2046c08d1221008e01180a5015202b41908a08815b02a416380ad1f3e2b72056c0ad01520b1c1768d090e2102b616380a909760c94052832114bd02a6157895a814b008c16382af1416256c25d8f9f064a2b7453081cd1a121c745a14023855e0bb40538f770e0e32a40118b411c2602944ad8b3d097a409a052c2ed1eee1c1c65480231682384c05384691679008e05286e305da127405380231671029615782ed1eee1c1c65680a707ea029c4ad8ec30fe62cf2015c2e31855008e1868e3f154a0abc15684a71c7e3d9c30184771c6200ac0548107014a2c3c6e9895105f2421407d849f15ba2c2c1fa8f330b26223c0ab8023015a150c33740a59c62282c23b802b055a02a46e982c10dce11fc15a861505da0c4c38686ab0e121bcc3748f670afe1cb43e5811d07ca2b7445680a505221304480410781b20384212842713be2a5c04e83cf0dc62a8a05bcf19154d029617c84bb058a3ddc1928707195a32a47588fa907b21a2472580a501d626dc1118a6281532d3405b8b1101520b340da40b7829202a204ec48b211d01f64ad808d168500ae6ad807d1c620fd4015863515ba0bbc71f809d023a34fc24f8a08813b277c8148aa2805700ac586407d80562c346ad863515ba0b1c173814707ea030404e83090f4a397403e82b70f2a185410c81811cfe09ba04ec2e71c7e28ec52f849f2052027439389d6815712dc15e408d8356)))) (q (q (ReplayFast.packedGroup 6 0x4ea001c00300020a3c0aa4003804a0b4400780690006037c06e858b09420114860820d01c20a1c1044003804a0134250801d00050136147817680730c3405140318b923162002c03103760012019ce4d000500c60518031051e00c40518295000a150c0d0805f037a004c7ae4031800a150c6d9806d014601a401882d903ea07440608df6806300142a185670a3e14346d9802b00da01a460f8c57186e09b401883b707e6048c62687190e6a0492015c56d009a1592002c0bb013202ec01580050072030c41480bf0066201414a8ea702fa07dc6c4819f0d1e03fa05dc02b015f0a3c051402b800a00e40618829017e00cc6ac802b043a01a4051868f050e02ba015c0050072030c41480330ace13e405f8d59043a15b41d080bb0f9200aa05dc21d001e0a040878c0502a6044422f80fc813300cc08f8179054100ce0e28038800b00e40e2800480571a3c09f4005807200142b6839b072a0e7c0c98de5183e30dc6158c57189a358461f40058072071401c8de5183e198c05186690cda0a3c14a8155000a049c019802a810705a40694039814601a405d831b030a002c0788187007205e406a403981760c6c0c2800b01e2061c0b980390106084a046c2d5044e02647e44083852a023201cc00b0ca6000401c829502820a6404141738ca6003c03480df01ba00e414c8172830f05c40348cab1f521b3c6588129198200920c2c0bb051e0612095c00f00d204ac06f418581760b0c0bcc00102a905367d4800280b7003c0b9818b030e016c0a64177801e01a406f8177025703540d8824e81830a1c07340bb863604ac0d28f590a423d4c16181a50a42159c27d8d5900d2065c66e80c10176064c3a883dd02f1034600780d1034a30ac62c85b3031904fe00780d082570c6c007815105260a1c0b9812b1ea6146c290813f18ad054603480e6827f01a40a885890b1604fc8458184832701a47c34175816e313a0b8c00f004105860ad8ba7017230ea049cba51882024c0ad9079188505766268bab012202e462a9079187d047e00b80d30592003c08f4155801e0a0427e414b81860662090c155024103de5d48c4301ee313a0a3c0f70166009c5d641458ada01342b7408b8312022a09ac2f90269026604c86c0823f000c00b811f1f3e0082068c23501fa03446fe825481ff061c11a813b01a205147b88254819b033401380ff188503366188085186902be127815d0275022e0ba8c6a80a301441a6401b8036319c5d780cd18bd006e045801b015e31d2045cbb7014a2efa026c51f038a15840458161028e31042af8c310a3a31245d281750722300c08a8bef0a1a146c0dd8c4509de35ec6b690791a16312c009804d05261d4c196844d0295022e0b881c50ac2022c62941718abe15840b881931b2a35ec83c88b109c20afa0c9d079087a35ec1c681bb043a20043a94171838a147c2b08170809b308c38d804d188d05a62c58024828f146c0a383e50a3e0f742b08192828f06542b080a70abe05a411b819d0b1628644148089028e128416a896b03462c6479390488347157c0b48561014e052411b419d8a36315a0b4c19d032a15840b480a70ce221d20b4c169032a42ec4144169832a158405385210a3e162c60f879902d230da0cec1950ac2029c0a48799052607820cac0d30ac2029c1f2851f0a36147469b8b5d07ba064e0618c3701f62eaa0c7c40f030713bc0c180111a1502060538081191106260c4809b01722ed20c4cbbd01f631920c1c4f1067e0ed20bfc1611866310407d8ba682f309b462b40f1801e0084078811e82ef037c078821481cf038c073812882e330dc61f80af175505ae0b58171019a035c6484175978602bc63c4171977a31e463f84e1012631f20b7cc09086230fa0b6c4bd08e218ea0b5cbc7179202f45de415d8f3203f2045c15d1bb2022c5d5416182c203dc0138ba082c32e9400d8c3082bf0034409415d987e03345d5415b82b62e940668c3882b702cc07b8ba282b3012c0aa811c82af027422541558e6604920a9cbff180e081c5ec412b825605346fe816e827b069c116822f049104e63c886af1a2e005a098cc43016630f2026c571009901fe01b807e825b128c3bb4127884e0ff46cf8788824b0d6c125412386b60cca090c35b069104761ad834680370de400d41098aae006a083c37b003503fe1bb801a81f70dd400d40f986e6006a07bc37f003503d622e801a81af0dbc00d40cd86da006a05ec36b003502e61b4801a816f0d9c00d40b386ca006a057c363003502b61b0801a814b0d7c00d409b86ba006a049c383003502461c0801a810b0df400d40818aa6006a036c54300d9018e1598068805338fc03440158a3e04ba009c01304c5000600a8000804f0dc400d400180c6130c3ce863300023694069802703be038423682451b0a0ff486088bf0b120242013c06301a6404c07c400180d204a4040800f0002018c01388a50411009e040800f000200a40ee8063004e03e2040c79d002d00a63ce801702060204014800f00d2018c06f81cf05520a4410a408180d2018c3ce8129010200a407f81b703ce077a014c00f0002018c452802903c902060c4815b030e17540c240638f3a018c051407385aa1e1c66040638c6611c41588765012602f429e8e5d052e367200ac47103f9003600a80c70019010633483b8801b) (q (ReplayFast.packedGroup 6 0x35f41eb805080bb00440014055962641945ab401b874a006a018cc4d00623152024c16f18a500ae2a0802a808302944b7403b9906323c05c8bcc8067183c06c8072804f016c04a4023976a0244638401780b201b200ac069009a00ca003c017000e005405c8bc8802f322463c80d71785005605b80068023016c02c856d002e004400e800500920ae2008c059002a004401c40158046001402f8059109600540644023802e00746f1805f00b2008c0029079004e008c002805900be007400b90790176018406183cd08162fe418c806701f22ed2011c0110186001400b801d1bc6008a01cc00500130024056809b01f230f201ac9c9135a241482189c4802f005c017c0051899005e02d80590ada017c00b802f02123152017c065014e0b1c4e08f191205005e02d80590ada003c0028017136602044d54017801e016c02c856d00ca017c03580a702122c544a980f317920284609401580ae02ea008c05b00b215b2004c0050012310a003cc7f01222ef2001c007005e1da400880150006001c0178769000a04c200ac005017a021463c4011800e00bc00187691b4e05d461d4003800e000c29e80110f120014010808d1a0e336c0a540038022001c3c4802f00421d1c01b8015000a023401c821d002e001c0088037002a019401780030c9e00d401c821d01ea3a644924039817e001a01ac007017e07fc003800500221e24010808d005e1d1c01b801517ba03d400b4003800e00443c48003091e01046cf40038022001c0018788805f01a40088007005e000c03f402f80d20044003803707fa206403280790b4e028c0038011006e01a41fe8065005e063c1a1402f80d2206401b80b3011204046804007804a001c83c800502c2024a003c0050022001c0648025007601f4013cd8b00e900960028018800f004400280251ac6017400386db109601a468883c900e9005e26e8016804b00140ad8ba7004a00d4048805d000a1b6c07b4025800a30ec05c8c40802300e40138011004a00ba01cc027006b00146204027804e00be002817e804f00bc0028355004d00be00280cc804b0014020806c802b01546cd4011800a02d407c8c32800b00e401a800b004a001400883891a1a41e4043876f07fa197c0584011800a0194063800b006a00e405480150f0200bc0b38d8107fa02740584005800a00940228035007203046c58dab07fa004469684948183009402280350072030400f8d0b06a200441fe8e150929030662b8c550b8a3162002c0390016031c002406780ce2fe40488318817700641a940ad986230d405b8c2e801330e40568c30800f106c1fe8069008a12540c18343025e001c00440a180ca0bda00dc01b028e006c0508bb101362ee2050c01b017203ec6304009808a028400487568167008466840b180d200ac0a28844814b1b8c48d40898162195c0444027814a02cc0138c2e814b30e40528c30816b033462740038322000a03fc07f000502c68498002815f055c00140a38896000a050c12d0005027e56f8002813b05b4001409987f6000a04bc09d000502560508002811b340c00140898d0e000a043c32d0005020e6ad800280e732cc001406da122000a034c4bd0005017e234800280b711dc001405988ea000a026c46f00050116251800280730fdc001403587ea000a019c4e30005009626d800280431294001401f82be3a5200ec4d9000500663f98002802f324c64680b31901003e0a48002801713840014005800601f41f2816a8007006405180050006003c034800b01be08241028fb90549002e051801900160bf400b8005000601a400e81cf01aa085465582270302080200ec0a30032002c17e8017000a000c10881cb011a084a00cc10301a605c400b80050006077400c80171f921b046548032803307c418f81ca802f00640578016803300140bc8150802f0544002c0a3050e007400b8177000a006400b800f00d21b3c3698cb10f36431c15281131c9a036a002c017003a05dc07880050032000c034801f1e46430404480d9006a0c6c5cd8c14803f00640078589029a083a002c01d002e0a4c075812b00b600640028069052a0a1c0cd80d1020a3f9406382b8803b007c007801d050e043c26182ff002e000c16e800520321a442a28443088e01f4061879e803f003c00e8287021e130c00b82ff00060b740629019035e1a4200cc0190526028a00cc0a3050e0a540078019002e007402c810f003e000c04f8019050a050c072401f800a315200ec28701e2302200cc0170006003c008801903a6007416b810b003e16fc14d80f1180d007e00e80110032000c16e8009003e074c17f8252803b000c0e982dd012a07e42bf801700d204a408181391d5d005e00182dd00d2005c04b80b1010d005e05182930006028c00580f105fa074400b80b51f06302200bc00301460bf4005817b03a20b744128f7d1dde07bc36e40038042028c0018069003a005a010c0e30007000c051800b02f205c4078808300d2347413e81330d9e32c475781288007000c081401d800a3922001c003000a01a400e80211c92091a010c00f0042009466087850dda0074704816302ca053c2c582d1000a0bd403985cf0b5a16c409e8e490146000c153828704410076051800300d2005e08b829301cd000e01c8017004a01a4001824f0b1601a412782951afe) (ReplayFast.packedGroup 4 0xeec03d80430056049201ac0bf0016302400383990742030c017804f17be00446388bd5005a0eec03d815900860494077802b89d200f2008c0050a6604dc021400b800e0e4c61f4007800e00ac008800a8057016c1dc401180a60042011c09f003b0064327401b98a62eac08c8c0902362fd403e8d1f0036019400780cf007e376c00c841f01d23d640878063051200d2004c0bf00032f7c0048001015e019400e807b1812011c0038c3f023a22e44b881590e4603b40478626803b0004024400981862f42000c007071e0e5403b800f0062015c1ca838f0572151c67c8eb900022182003c009000e015c008c005017500260028011000e00240e2805c8023001c0088003006e0174037875f00390046012876c8017007400140078006002c00880230aa2001c00c8350804700442a880030046041c048806718d5008e2a880070a8e2f0c2e48bca8023000c6048023179200ac2a185410a7e2e7c5de803b0866099c00881a500a100ae0118bc900062f0c030802b0311018601180611791008e0018023191201a420c8bf88057016c1cb4023804600ac034c061011500ae05c8c090006106402d811500562fda011c0fb0046000c033c41900cd018600c90788087012c090403980b2025c67d401d8072101c005801d000e00dc02182b880a3))) (q (q (ReplayFast.packedGroup 3 0x1b8c1e081fb122a00cc486401580060164002800b010600340048065000e0102008c00b00ca0034004800712d61b8c48c400b80ca25dc0328009000e259481b90c68013003c0328954800f001c00280030672005c12e8038800f000c19c80590042001400080150072004c73440038006017c002815d0003001c00180010736001404b80650046001c0028009005d00060028c4d18aa0014003800300ca02fc000801d0016025c008838b013d00460028003187e14cc02183b705720114018801f011a341a005c0bf17bd001e01780c3006a002c0038399009a0e840388065017e04345ef80cb009600446388bd5005a) (ReplayFast.packedGroup 2 0x1cf2005c001000e003c02a8d4b155d002600082c7000e3c64004832116ad002600082eb000e2d9c4278b888007000c002804500b20232000c00300b2001c002800b00123d9c00c8029004e180c00f848f000202640098cf900350026003806512ca002c03280150012004419587090d860bb416380ab001a)) (q (ReplayFast.packedGroup 1 0x240008007001e2c4c593849f05f204d471e9085164a2c8c0148a9a800b00240028019001e2c7a004c0250006000417582c71e320024006800b0642) (ReplayFast.packedGroup 0 0x3000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24002 : (runProg 6 (evenMask 217) (s24002,get4 s24002 0) p24002).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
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
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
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
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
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
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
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
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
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
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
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
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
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
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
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
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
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
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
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
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have u13 := (R (R (R (R Z6489 u24 24) u64 64) u88 88) u128 128)
  have u77 := (R (R (R (R Z6490 u24 24) u64 64) u88 88) u128 128)
  have u61 := (R (R (R (R Z6491 u24 24) u64 64) u88 88) u128 128)
  have u125 := (R (R (R (R Z6492 u24 24) u64 64) u88 88) u128 128)
  have u92 := (R (R (R (R (R Z7642 u24 24) u28 28) u64 64) u88 88) u128 128)
  have good : Claims4 f s24002 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4346,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1160,Z5458,Z1160,Z1160⟩,⟨(R u109 (R u106 Z2116 106) 109),Z7324,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,Z2983⟩,⟨⟨(R u65 Z227 65),Z4546,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u92 Z1396 92),Z5578,(R u92 Z1396 92),(R u92 Z1396 92)⟩,⟨(R u45 Z2298 45),(R (R Z7793 u64 64) u128 128),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z554,Z5198,Z554,Z554⟩,⟨(R u93 Z1590 93),Z5700,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2515 113),Z3591⟩,⟨⟨Z936,Z5302,Z936,Z936⟩,⟨Z1837,(R (R Z5836 u39 39) u103 103),Z1837,Z1837⟩,(R u56 Z2736 56),Z3866⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4410,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1199 u88 88),(R (R Z5486 u39 39) u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u106 Z2183 106),Z7546,(R u106 Z2183 106),(R u106 Z2183 106)⟩,Z3016⟩,⟨⟨Z292,Z4588,Z292,Z292⟩,⟨(R u92 (R Z1464 u76 76) 92),Z5607,(R u92 (R Z1464 u76 76) 92),(R u92 (R Z1464 u76 76) 92)⟩,(R u45 (R u14 Z2339 14) 45),Z3325⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z5224,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5727 u39 39) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2552 113),Z3642⟩,⟨⟨Z986,Z5353,Z986,Z986⟩,⟨Z1864,(R (R Z6819 u24 24) u88 88),Z1864,Z1864⟩,(R Z2781 u120 120),Z4195⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4458,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1316,Z5515,Z1316,Z1316⟩,⟨Z2224,(R (R Z7660 u24 24) u88 88),Z2224,Z2224⟩,Z3042⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R (R Z4631 u39 39) u103 103),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1500,(R (R Z5631 u39 39) u103 103),Z1500,Z1500⟩,(R u109 Z2412 109),Z3451⟩,⟨⟨(R u80 Z760 80),Z5245,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u106 Z1756 106),(R (R Z5765 u39 39) u103 103),(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R u113 Z2604 113),Z3735⟩,⟨⟨(R u92 Z1030 92),Z5384,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1945,Z6857,Z1945,Z1945⟩,(R (R Z2838 u103 103) u120 120),(R (R Z4224 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4506,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1358,(R (R Z5543 u39 39) u103 103),Z1358,Z1358⟩,⟨Z2259,Z7734,Z2259,Z2259⟩,(R u92 Z3082 92)⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4690,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u93 Z1535 93),Z5667,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u80 Z2479 80),Z3505⟩,⟨⟨Z894,Z5275,Z894,Z894⟩,⟨Z1821,Z5802,Z1821,Z1821⟩,Z2670,Z3823⟩,⟨⟨Z1114,Z5434,Z1114,Z1114⟩,⟨Z1975,Z7150,Z1975,Z1975⟩,(R Z2942 u125 125),Z4293⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4364,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1169 u24 24),Z5464,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u106 Z2165 106),(R (R (R (R Z7342 u24 24) u64 64) u88 88) u128 128),(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R u106 Z2988 106)⟩,⟨⟨Z247,Z4551,Z247,Z247⟩,⟨(R u92 Z1441 92),Z5589,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u109 Z2313 109),(R (R Z7807 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z558,Z5206,Z558,Z558⟩,⟨(R u93 Z1594 93),Z5707,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2519 113),Z3615⟩,⟨⟨Z955,Z5310,Z955,Z955⟩,⟨Z1847,Z5862,Z1847,Z1847⟩,(R u56 Z2748 56),Z3875⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4426,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1260 29),Z5497,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u106 Z2187 106),(R (R Z7573 u24 24) u88 88),(R u106 Z2187 106),(R u106 Z2187 106)⟩,Z3023⟩,⟨⟨Z317,Z4602,Z317,Z317⟩,⟨(R u29 Z1470 29),Z5615,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u109 (R u106 Z2360 106) 109),Z3333⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z5230,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5740,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2556 113),Z3656⟩,⟨⟨Z993,Z5363,Z993,Z993⟩,⟨Z1868,(R (R Z6823 u24 24) u88 88),Z1868,Z1868⟩,Z2787,Z4203⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4467,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1329 u28 28),(R (R Z5524 u39 39) u103 103),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2236,(R (R Z7664 u24 24) u88 88),Z2236,Z2236⟩,Z3047⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R Z4640 u39 39) u103 103),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u29 Z1504 29),Z5642,(R u29 Z1504 29),(R u29 Z1504 29)⟩,Z2435,Z3456⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z5250 u39 39) u103 103),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R Z1788 u39 39),Z5776,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u113 Z2614 113),Z3758⟩,⟨⟨Z1042,(R (R Z5395 u39 39) u103 103),Z1042,Z1042⟩,⟨Z1956,(R (R Z6873 u64 64) u128 128),Z1956,Z1956⟩,(R u56 Z2846 56),Z4243⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4516,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R Z1381 u28 28),(R (R Z5551 u39 39) u103 103),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u106 Z2269 106),Z7742,(R u106 Z2269 106),(R u106 Z2269 106)⟩,(R u92 Z3093 92)⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4702,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1555 29),Z5677,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2498 49),Z3528⟩,⟨⟨Z908,Z5280,Z908,Z908⟩,⟨Z1825,Z5808,Z1825,Z1825⟩,(R Z2677 u120 120),Z3830⟩,⟨⟨(R Z1119 u24 24),Z5440,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u56 Z2042 56),(R (R Z7203 u24 24) u88 88),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z2953,Z4317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4370,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1173 u24 24),Z5472,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u106 Z2172 106),(R (R Z7382 u64 64) u128 128),(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u106 Z2992 106)⟩,⟨⟨(R u14 Z267 14),Z4566,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u92 Z1448 92),Z5595,(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u109 Z2319 109),(R (R Z7822 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R Z562 u76 76),Z5212,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5716,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,(R u49 Z2527 49),Z3619⟩,⟨⟨Z967,Z5315,Z967,Z967⟩,⟨Z1852,Z6746,Z1852,Z1852⟩,Z2754,Z3879⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4437 u39 39) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1278,Z5502,Z1278,Z1278⟩,⟨Z2198,(R (R Z7644 u24 24) u88 88),Z2198,Z2198⟩,Z3030⟩,⟨⟨(R u72 Z329 72),Z4616,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5620,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u45 Z2383 45),Z3352⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z5235,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R Z1734 u42 42),Z5751,(R Z1734 u42 42),(R Z1734 u42 42)⟩,Z2575,Z3679⟩,⟨⟨(R (R Z1015 u24 24) u28 28),Z5368,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨(R u109 Z1906 109),Z6841,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u56 Z2794 56),Z4210⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4475,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u92 Z1336 92),Z5530,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2240,(R (R Z7669 u24 24) u88 88),Z2240,Z2240⟩,Z3051⟩,⟨⟨(R u65 Z440 65),(R (R Z4646 u39 39) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5650,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,(R (R Z2458 u16 16) u64 64),Z3463⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5258,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1812 u103 103),Z5782,(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2628,Z3762⟩,⟨⟨(R u93 Z1070 93),Z5410,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1966,(R (R (R (R Z6981 u24 24) u64 64) u88 88) u128 128),Z1966,Z1966⟩,(R (R u56 (R Z2864 u24 24) 56) u64 64),Z4248⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z4522 u39 39) u103 103),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R Z1385 u28 28),(R (R Z5560 u39 39) u103 103),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2274,(R (R Z7758 u64 64) u128 128),Z2274,Z2274⟩,Z3158⟩,⟨⟨(R u12 Z518 12),Z4724,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1565 29),(R (R Z5682 u39 39) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2507 113),Z3563⟩,⟨⟨Z926,(R (R Z5286 u39 39) u103 103),Z926,Z926⟩,⟨Z1829,(R (R Z5823 u39 39) u103 103),Z1829,Z1829⟩,(R u49 Z2682 49),Z3847⟩,⟨⟨Z1139,Z5445,Z1139,Z1139⟩,⟨Z2067,(R (R Z7231 u24 24) u88 88),Z2067,Z2067⟩,Z2964,Z4323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4380,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1195 u88 88),Z5478,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u106 Z2177 106),Z7494,(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3006⟩,⟨⟨Z283,Z4582,Z283,Z283⟩,⟨(R u92 Z1457 92),Z5599,(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R u45 Z2332 45),(R (R Z7839 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3318⟩,⟨⟨(R u12 Z574 12),Z5219,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z5722,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,(R u49 Z2532 49),Z3635⟩,⟨⟨Z980,Z5324,Z980,Z980⟩,⟨Z1859,Z6799,Z1859,Z1859⟩,Z2777,Z3883⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4447,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1292 93),Z5509,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2214,(R (R Z7652 u24 24) u88 88),Z2214,Z2214⟩,Z3034⟩,⟨⟨(R Z352 u103 103),(R (R Z4625 u39 39) u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1489 93),(R (R Z5626 u39 39) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u45 Z2395 45),Z3384⟩,⟨⟨(R u80 Z756 80),(R (R Z5239 u39 39) u103 103),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u106 Z1749 106),Z5759,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u49 Z2590 49),Z3716⟩,⟨⟨(R u92 Z1023 92),Z5377,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1936,Z6849,Z1936,Z1936⟩,(R (R Z2834 u103 103) u120 120),Z4217⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4490,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u92 Z1347 92),Z5536,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2248,(R (R (R (R Z7684 u24 24) u64 64) u88 88) u128 128),Z2248,Z2248⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨Z459,Z4683,Z459,Z459⟩,⟨(R u93 Z1528 93),Z5657,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u80 Z2468 80),Z3495⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5266,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1817 u103 103),(R (R Z5791 u39 39) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2648,Z3767⟩,⟨⟨(R u93 Z1083 93),(R (R Z5423 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1971,(R (R Z7056 u24 24) u88 88),Z1971,Z1971⟩,(R u49 Z2902 49),Z4274⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4531,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u92 Z1392 92),(R (R Z5565 u39 39) u103 103),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u106 Z2282 106),(R (R Z7775 u64 64) u128 128),(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R Z3183 u61 61)⟩,⟨⟨Z529,Z4731,Z529,Z529⟩,⟨(R u29 Z1569 29),Z5693,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2511 113),Z3569⟩,⟨⟨Z931,(R (R Z5291 u39 39) u103 103),Z931,Z931⟩,⟨Z1833,(R (R Z5829 u39 39) u103 103),Z1833,Z1833⟩,(R u113 Z2719 113),Z3855⟩,⟨⟨(R Z1145 u88 88),Z5452,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z7271 u64 64) u128 128),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,Z2976,(R (R Z4337 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4350,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1161,Z5459,Z1161,Z1161⟩,⟨(R u109 Z2121 109),(R (R Z7335 u24 24) u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u106 Z2984 106)⟩,⟨⟨(R u65 Z232 65),Z4547,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1406,Z5579,Z1406,Z1406⟩,⟨(R u45 Z2303 45),(R (R Z7796 u64 64) u128 128),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R Z3209 u125 125)⟩,⟨⟨Z555,Z5199,Z555,Z555⟩,⟨(R u93 Z1591 93),Z5701,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2516 113),Z3595⟩,⟨⟨Z941,Z5304,Z941,Z941⟩,⟨Z1838,(R (R Z5837 u39 39) u103 103),Z1838,Z1838⟩,Z2743,Z3868⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4418,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1200,(R (R Z5487 u39 39) u103 103),Z1200,Z1200⟩,⟨(R u106 Z2184 106),(R (R Z7570 u24 24) u88 88),(R u106 Z2184 106),(R u106 Z2184 106)⟩,Z3018⟩,⟨⟨(R Z298 u78 78),(R (R Z4591 u39 39) u103 103),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u92 (R Z1465 u76 76) 92),Z5608,(R u92 (R Z1465 u76 76) 92),(R u92 (R Z1465 u76 76) 92)⟩,(R u109 (R u106 Z2356 106) 109),Z3327⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z5225,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5729 u39 39) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2553 113),Z3644⟩,⟨⟨Z988,Z5358,Z988,Z988⟩,⟨Z1865,(R (R Z6820 u24 24) u88 88),Z1865,Z1865⟩,(R Z2782 u120 120),Z4196⟩⟩,⟨⟨⟨Z87,Z4462,Z87,Z87⟩,⟨Z1317,Z5516,Z1317,Z1317⟩,⟨Z2225,(R (R Z7661 u24 24) u88 88),Z2225,Z2225⟩,Z3043⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z4632 u39 39) u103 103),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1501 29),Z5638,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u109 Z2420 109),Z3452⟩,⟨⟨(R Z776 u77 77),Z5246,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1761,(R (R Z5766 u39 39) u103 103),Z1761,Z1761⟩,(R u113 Z2605 113),Z3739⟩,⟨⟨Z1031,Z5385,Z1031,Z1031⟩,⟨Z1946,(R (R Z6862 u64 64) u128 128),Z1946,Z1946⟩,(R Z2839 u103 103),Z4230⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4507,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1360,Z5545,Z1360,Z1360⟩,⟨(R u12 Z2260 12),Z7735,(R u12 Z2260 12),(R u12 Z2260 12)⟩,(R u92 Z3087 92)⟩,⟨⟨(R u14 Z476 14),Z4691,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R Z1552 u78 78),(R (R Z5672 u39 39) u103 103),(R Z1552 u78 78),(R Z1552 u78 78)⟩,(R Z2482 u128 128),Z3506⟩,⟨⟨Z895,Z5276,Z895,Z895⟩,⟨Z1822,Z5804,Z1822,Z1822⟩,Z2674,Z3826⟩,⟨⟨(R Z1116 u24 24),(R (R Z5435 u39 39) u103 103),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1976,Z7156,Z1976,Z1976⟩,Z2946,Z4296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4366,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1170 u24 24),(R (R Z5465 u39 39) u103 103),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u106 Z2166 106),Z7354,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u106 Z2989 106)⟩,⟨⟨(R u14 Z255 14),Z4552,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u92 Z1443 92),(R (R Z5590 u39 39) u103 103),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u109 Z2314 109),(R (R Z7811 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R Z559 u76 76),Z5207,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1595 93),Z5708,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u113 Z2521 113),Z3616⟩,⟨⟨Z959,Z5311,Z959,Z959⟩,⟨Z1848,Z5866,Z1848,Z1848⟩,(R u56 Z2749 56),Z3876⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4432,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1261 29),Z5498,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u106 Z2188 106),(R (R (R (R Z7577 u24 24) u64 64) u88 88) u128 128),(R u106 Z2188 106),(R u106 Z2188 106)⟩,Z3026⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4604,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u29 Z1473 29),Z5616,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u109 (R u106 Z2361 106) 109),Z3335⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z5232,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5741,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2557 113),Z3672⟩,⟨⟨Z999,Z5364,Z999,Z999⟩,⟨Z1869,(R (R (R (R Z6828 u24 24) u64 64) u88 88) u128 128),Z1869,Z1869⟩,(R u56 Z2789 56),Z4204⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4468,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1330 u28 28),Z5526,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2237,(R (R Z7665 u24 24) u88 88),Z2237,Z2237⟩,Z3048⟩,⟨⟨Z406,(R (R Z4642 u39 39) u103 103),Z406,Z406⟩,⟨(R u29 Z1505 29),Z5644,(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2440,Z3458⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z5252,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨Z1789,Z5777,Z1789,Z1789⟩,(R u113 Z2615 113),Z3759⟩,⟨⟨(R u29 Z1044 29),Z5406,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1957,(R (R Z6880 u64 64) u128 128),Z1957,Z1957⟩,(R u56 Z2852 56),Z4244⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4517,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1382 u28 28),Z5553,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u106 Z2270 106),(R (R Z7747 u64 64) u128 128),(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R u92 Z3094 92)⟩,⟨⟨Z512,Z4706,Z512,Z512⟩,⟨(R u29 Z1556 29),Z5678,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2502 49),Z3531⟩,⟨⟨Z920,Z5282,Z920,Z920⟩,⟨Z1826,Z5809,Z1826,Z1826⟩,Z2678,Z3842⟩,⟨⟨(R Z1121 u24 24),Z5441,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u56 Z2044 56),(R (R Z7228 u24 24) u88 88),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z2957,Z4318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4372,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1186,(R (R Z5473 u39 39) u103 103),Z1186,Z1186⟩,⟨(R u106 Z2174 106),(R (R Z7387 u64 64) u128 128),(R u106 Z2174 106),(R u106 Z2174 106)⟩,Z2994⟩,⟨⟨(R Z270 u8 8),Z4567,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u92 Z1450 92),Z5596,(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u109 Z2322 109),(R (R Z7829 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R Z563 u76 76),(R (R Z5214 u39 39) u103 103),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z5717 u39 39) u103 103),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,(R u49 Z2529 49),Z3620⟩,⟨⟨Z968,Z5316,Z968,Z968⟩,⟨Z1853,(R (R Z6752 u24 24) u88 88),Z1853,Z1853⟩,Z2768,Z3880⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4438 u39 39) u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1281 93),Z5506,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2209,(R (R Z7645 u24 24) u88 88),Z2209,Z2209⟩,Z3031⟩,⟨⟨(R u72 Z331 72),Z4618,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u93 Z1484 93),Z5622,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u45 Z2385 45),Z3372⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5236,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1735,Z5752,Z1735,Z1735⟩,(R u49 Z2578 49),Z3689⟩,⟨⟨(R u92 Z1017 92),Z5370,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u109 Z1917 109),Z6842,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u56 Z2796 56),Z4214⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4479,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u92 Z1344 92),Z5531,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2241,(R (R (R (R Z7672 u24 24) u64 64) u88 88) u128 128),Z2241,Z2241⟩,Z3052⟩,⟨⟨(R u65 Z446 65),(R (R Z4647 u39 39) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1509 29),Z5652,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R (R Z2459 u16 16) u64 64),Z3465⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5259,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1813 u103 103),Z5787,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u56 Z2645 56),Z3763⟩,⟨⟨(R u93 Z1076 93),Z5411,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1967,(R (R Z7000 u64 64) u128 128),Z1967,Z1967⟩,(R (R u56 (R Z2865 u24 24) 56) u64 64),Z4250⟩⟩,⟨⟨⟨(R u72 Z179 72),(R (R Z4523 u39 39) u103 103),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u92 Z1388 92),(R (R Z5561 u39 39) u103 103),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2276,(R (R Z7762 u64 64) u128 128),Z2276,Z2276⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R u12 Z519 12),Z4726,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1566 29),(R (R Z5684 u39 39) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2508 113),Z3564⟩,⟨⟨Z927,(R (R Z5287 u39 39) u103 103),Z927,Z927⟩,⟨Z1830,(R (R Z5825 u39 39) u103 103),Z1830,Z1830⟩,(R u113 Z2708 113),Z3848⟩,⟨⟨(R Z1142 u88 88),(R (R Z5446 u39 39) u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u72 Z2069 72),(R (R Z7235 u24 24) u88 88),(R u72 Z2069 72),(R u72 Z2069 72)⟩,(R Z2970 u42 42),Z4326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4390 u39 39) u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1196 u88 88),(R (R Z5482 u39 39) u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u106 Z2179 106),(R (R Z7504 u24 24) u88 88),(R u106 Z2179 106),(R u106 Z2179 106)⟩,Z3009⟩,⟨⟨(R u72 Z285 72),Z4584,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u92 (R Z1460 u76 76) 92),(R (R Z5600 u39 39) u103 103),(R u92 (R Z1460 u76 76) 92),(R u92 (R Z1460 u76 76) 92)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z7845 u64 64) u128 128),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3319⟩,⟨⟨(R u12 Z580 12),Z5221,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u92 (R u80 Z1638 80) 92),Z5723,(R u92 (R u80 Z1638 80) 92),(R u92 (R u80 Z1638 80) 92)⟩,(R u113 Z2549 113),Z3637⟩,⟨⟨Z983,Z5326,Z983,Z983⟩,⟨Z1860,(R (R Z6806 u24 24) u88 88),Z1860,Z1860⟩,Z2778,Z3885⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4449,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1293 93),Z5511,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2218,(R (R Z7653 u24 24) u88 88),Z2218,Z2218⟩,Z3035⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z4626 u39 39) u103 103),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1490 93),(R (R Z5627 u39 39) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u45 Z2398 45),Z3385⟩,⟨⟨(R u80 Z757 80),Z5241,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1750,Z5760,Z1750,Z1750⟩,(R u49 Z2591 49),Z3719⟩,⟨⟨(R u92 Z1024 92),Z5379,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1937,Z6850,Z1937,Z1937⟩,(R Z2835 u120 120),Z4220⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4492,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u92 Z1348 92),Z5537,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u12 Z2249 12),(R (R (R (R Z7686 u24 24) u64 64) u88 88) u128 128),(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4684,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u93 Z1530 93),Z5658,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u80 Z2470 80),Z3496⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5269 u39 39) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1818,(R (R Z5793 u39 39) u103 103),Z1818,Z1818⟩,Z2662,Z3771⟩,⟨⟨Z1091,Z5431,Z1091,Z1091⟩,⟨Z1972,(R (R Z7110 u24 24) u88 88),Z1972,Z1972⟩,(R u113 Z2921 113),Z4276⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4532,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u92 Z1393 92),Z5572,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨Z2285,Z7776,Z2285,Z2285⟩,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨Z531,Z4732,Z531,Z531⟩,⟨(R u93 Z1580 93),Z5696,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2512 113),Z3572⟩,⟨⟨Z932,Z5298,Z932,Z932⟩,⟨Z1834,(R (R Z5830 u39 39) u103 103),Z1834,Z1834⟩,(R u113 Z2720 113),Z3860⟩,⟨⟨Z1146,Z5453,Z1146,Z1146⟩,⟨Z2083,(R (R Z7282 u64 64) u128 128),Z2083,Z2083⟩,(R u106 Z2978 106),(R (R Z4338 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4352,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1164,Z5461,Z1164,Z1164⟩,⟨(R u109 Z2122 109),(R (R Z7336 u24 24) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2985⟩,⟨⟨(R u65 Z233 65),Z4548,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1412,Z5580,Z1412,Z1412⟩,⟨(R u45 Z2306 45),Z7797,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z556,(R (R Z5200 u39 39) u103 103),Z556,Z556⟩,⟨(R u93 Z1592 93),Z5705,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2517 113),Z3613⟩,⟨⟨Z953,Z5305,Z953,Z953⟩,⟨Z1839,Z5854,Z1839,Z1839⟩,(R u56 Z2745 56),Z3873⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4420,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1254,Z5494,Z1254,Z1254⟩,⟨(R u106 Z2185 106),(R (R Z7571 u24 24) u88 88),(R u106 Z2185 106),(R u106 Z2185 106)⟩,Z3019⟩,⟨⟨Z300,(R (R Z4592 u39 39) u103 103),Z300,Z300⟩,⟨(R u29 Z1468 29),(R (R Z5609 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u109 Z2357 109),Z3328⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R Z5227 u39 39) u103 103),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5730 u39 39) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2554 113),Z3649⟩,⟨⟨Z989,Z5361,Z989,Z989⟩,⟨Z1866,(R (R Z6821 u24 24) u88 88),Z1866,Z1866⟩,(R Z2783 u120 120),Z4200⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4463,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1327,Z5520,Z1327,Z1327⟩,⟨Z2231,(R (R Z7662 u24 24) u88 88),Z2231,Z2231⟩,Z3044⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R (R Z4638 u39 39) u103 103),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u29 Z1502 29),Z5640,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u109 Z2421 109),Z3454⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5248,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1765,(R (R Z5767 u39 39) u103 103),Z1765,Z1765⟩,(R u113 Z2612 113),Z3741⟩,⟨⟨(R u92 Z1035 92),(R (R Z5391 u39 39) u103 103),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1948,Z6863,Z1948,Z1948⟩,(R u56 Z2841 56),Z4232⟩⟩,⟨⟨⟨Z139,Z4510,Z139,Z139⟩,⟨Z1375,Z5548,Z1375,Z1375⟩,⟨(R u12 Z2261 12),(R (R Z7740 u64 64) u128 128),(R u12 Z2261 12),(R u12 Z2261 12)⟩,(R u92 Z3088 92)⟩,⟨⟨(R u106 Z495 106),Z4698,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1553,Z5674,Z1553,Z1553⟩,(R u49 Z2493 49),Z3512⟩,⟨⟨Z896,(R (R Z5277 u39 39) u103 103),Z896,Z896⟩,⟨Z1823,Z5805,Z1823,Z1823⟩,(R Z2675 u120 120),Z3827⟩,⟨⟨(R Z1117 u24 24),Z5437,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2030,(R (R Z7176 u24 24) u88 88),Z2030,Z2030⟩,Z2947,Z4306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4367,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1171 u24 24),Z5467,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u106 Z2170 106),Z7362,(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z2990⟩,⟨⟨(R u14 Z264 14),(R (R Z4559 u39 39) u103 103),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u92 Z1444 92),Z5592,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u109 Z2315 109),(R (R Z7814 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R Z560 u76 76),Z5209,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1606,(R (R Z5709 u39 39) u103 103),Z1606,Z1606⟩,Z2522,Z3617⟩,⟨⟨Z960,Z5312,Z960,Z960⟩,⟨Z1850,Z5867,Z1850,Z1850⟩,(R u56 Z2750 56),Z3877⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4435,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1266 29),Z5500,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2189,Z7612,Z2189,Z2189⟩,Z3028⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4612,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u29 Z1474 29),(R (R Z5617 u39 39) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u109 Z2363 109),Z3337⟩,⟨⟨Z724,Z5233,Z724,Z724⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5742,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2558 113),Z3675⟩,⟨⟨Z1005,(R (R Z5365 u39 39) u103 103),Z1005,Z1005⟩,⟨Z1870,Z6839,Z1870,Z1870⟩,(R u56 Z2791 56),Z4206⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4470,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1333 u28 28),Z5527,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2238,(R (R (R (R Z7666 u24 24) u64 64) u88 88) u128 128),Z2238,Z2238⟩,Z3049⟩,⟨⟨(R u1 Z408 1),(R (R Z4643 u39 39) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5645,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,(R Z2456 u64 64),Z3460⟩,⟨⟨Z830,Z5253,Z830,Z830⟩,⟨(R Z1791 u39 39),Z5778,(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u113 Z2616 113),Z3760⟩,⟨⟨(R u29 Z1057 29),Z5407,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1960,(R (R Z6883 u64 64) u128 128),Z1960,Z1960⟩,(R (R u56 Z2861 56) u64 64),Z4246⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4519,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1383 u28 28),Z5554,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u106 Z2271 106),Z7748,(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R u92 Z3098 92)⟩,⟨⟨(R u12 Z513 12),Z4722,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1557 29),Z5679,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u49 Z2505 49),Z3536⟩,⟨⟨Z921,Z5283,Z921,Z921⟩,⟨Z1827,Z5810,Z1827,Z1827⟩,(R Z2679 u120 120),Z3843⟩,⟨⟨Z1127,Z5442,Z1127,Z1127⟩,⟨(R u56 Z2047 56),(R (R Z7229 u24 24) u88 88),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z2959,Z4320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4374,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1187,Z5475,Z1187,Z1187⟩,⟨(R u106 Z2175 106),(R (R Z7391 u64 64) u128 128),(R u106 Z2175 106),(R u106 Z2175 106)⟩,Z2999⟩,⟨⟨(R u72 Z276 72),Z4568,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u92 Z1452 92),Z5597,(R u92 Z1452 92),(R u92 Z1452 92)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z7832 u64 64) u128 128),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u12 Z567 12),Z5216,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5719,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u49 Z2530 49),Z3632⟩,⟨⟨Z971,Z5317,Z971,Z971⟩,⟨Z1854,(R (R Z6767 u24 24) u88 88),Z1854,Z1854⟩,Z2769,Z3881⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4439 u39 39) u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1286 93),Z5507,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2211,(R (R Z7646 u24 24) u88 88),Z2211,Z2211⟩,Z3032⟩,⟨⟨(R u72 Z332 72),Z4619,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1485 93),Z5623,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u45 Z2386 45),Z3375⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5237,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R Z1736 u42 42),(R (R Z5753 u39 39) u103 103),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u49 Z2586 49),Z3691⟩,⟨⟨Z1018,(R (R Z5374 u39 39) u103 103),Z1018,Z1018⟩,⟨(R Z1920 u103 103),(R (R Z6847 u64 64) u128 128),(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2828,Z4215⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4481 u39 39) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u92 Z1345 92),Z5533,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2242,(R (R (R (R Z7677 u24 24) u64 64) u88 88) u128 128),Z2242,Z2242⟩,Z3055⟩,⟨⟨(R u65 Z447 65),(R (R Z4648 u39 39) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5654,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,(R (R Z2460 u16 16) u64 64),Z3467⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5260 u39 39) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1814 u103 103),Z5788,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u56 Z2646 56),Z3764⟩,⟨⟨(R u93 Z1077 93),Z5417,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1968,(R (R Z7026 u64 64) u128 128),Z1968,Z1968⟩,(R (R u56 (R Z2866 u24 24) 56) u64 64),Z4251⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R Z4524 u39 39) u103 103),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u92 Z1390 92),(R (R Z5563 u39 39) u103 103),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u106 Z2279 106),Z7769,(R u106 Z2279 106),(R u106 Z2279 106)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R u12 Z521 12),Z4727,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u29 Z1567 29),(R (R Z5685 u39 39) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2509 113),Z3566⟩,⟨⟨Z928,(R (R Z5289 u39 39) u103 103),Z928,Z928⟩,⟨Z1831,(R (R Z5826 u39 39) u103 103),Z1831,Z1831⟩,(R u113 Z2713 113),Z3850⟩,⟨⟨(R Z1143 u88 88),Z5448,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u72 Z2071 72),(R (R (R (R Z7237 u24 24) u64 64) u88 88) u128 128),(R u72 Z2071 72),(R u72 Z2071 72)⟩,Z2973,Z4328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4392 u39 39) u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1197 u88 88),(R (R Z5483 u39 39) u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u106 Z2180 106),(R (R Z7506 u24 24) u88 88),(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3011⟩,⟨⟨(R u72 Z286 72),Z4586,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u92 (R Z1462 u76 76) 92),Z5603,(R u92 (R Z1462 u76 76) 92),(R u92 (R Z1462 u76 76) 92)⟩,(R u45 Z2337 45),Z3320⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z5222,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u92 (R u80 Z1644 80) 92),Z5724,(R u92 (R u80 Z1644 80) 92),(R u92 (R u80 Z1644 80) 92)⟩,(R u113 Z2550 113),Z3639⟩,⟨⟨Z984,Z5335,Z984,Z984⟩,⟨Z1861,Z6811,Z1861,Z1861⟩,Z2779,Z3963⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4450,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1304,Z5512,Z1304,Z1304⟩,⟨Z2220,(R (R Z7654 u24 24) u88 88),Z2220,Z2220⟩,Z3037⟩,⟨⟨(R u72 Z383 72),(R (R Z4627 u39 39) u103 103),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u93 Z1493 93),(R (R Z5629 u39 39) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u109 Z2409 109),Z3434⟩,⟨⟨(R u80 Z758 80),Z5242,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u106 Z1753 106),(R (R Z5762 u39 39) u103 103),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u113 Z2602 113),Z3722⟩,⟨⟨Z1025,Z5380,Z1025,Z1025⟩,⟨Z1940,(R (R Z6855 u64 64) u128 128),Z1940,Z1940⟩,(R (R Z2836 u103 103) u120 120),(R (R Z4222 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4494,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u92 Z1349 92),Z5540,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u12 Z2251 12),(R (R (R (R Z7687 u24 24) u64 64) u88 88) u128 128),(R u12 Z2251 12),(R u12 Z2251 12)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨(R u14 Z465 14),Z4686,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1531 93),(R (R Z5664 u39 39) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u80 Z2474 80),Z3498⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5271,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1819,(R (R Z5794 u39 39) u103 103),Z1819,Z1819⟩,Z2664,Z3773⟩,⟨⟨Z1095,Z5432,Z1095,Z1095⟩,⟨Z1973,(R (R Z7111 u24 24) u88 88),Z1973,Z1973⟩,(R u113 Z2927 113),Z4280⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4534,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u92 Z1394 92),Z5574,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R Z2293 u76 76),(R (R Z7781 u64 64) u128 128),(R Z2293 u76 76),(R Z2293 u76 76)⟩,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨Z550,Z5193,Z550,Z550⟩,⟨(R u93 Z1581 93),Z5697,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2513 113),Z3575⟩,⟨⟨Z933,Z5300,Z933,Z933⟩,⟨Z1835,(R (R Z5831 u39 39) u103 103),Z1835,Z1835⟩,(R Z2731 u125 125),Z3861⟩,⟨⟨(R Z1147 u88 88),Z5455,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z7308 u24 24) u88 88),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,Z2979,(R (R Z4339 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4358,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1167,Z5463,Z1167,Z1167⟩,⟨(R u106 Z2164 106),(R (R Z7339 u24 24) u88 88),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u106 Z2986 106)⟩,⟨⟨(R Z244 u77 77),Z4550,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u92 Z1440 92),Z5587,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z7802 u64 64) u128 128),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z557,Z5203,Z557,Z557⟩,⟨(R u93 Z1593 93),Z5706,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2518 113),Z3614⟩,⟨⟨Z954,Z5306,Z954,Z954⟩,⟨Z1845,Z5860,Z1845,Z1845⟩,(R u56 Z2747 56),Z3874⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4422,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1255 29),Z5496,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u106 Z2186 106),(R (R Z7572 u24 24) u88 88),(R u106 Z2186 106),(R u106 Z2186 106)⟩,Z3020⟩,⟨⟨Z314,Z4598,Z314,Z314⟩,⟨(R u29 Z1469 29),Z5611,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u109 Z2358 109),Z3331⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z5229,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5731 u39 39) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2555 113),Z3654⟩,⟨⟨Z992,Z5362,Z992,Z992⟩,⟨Z1867,(R (R Z6822 u24 24) u88 88),Z1867,Z1867⟩,Z2785,Z4202⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4466,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1328 u28 28),Z5523,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2235,(R (R Z7663 u24 24) u88 88),Z2235,Z2235⟩,Z3046⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R (R Z4639 u39 39) u103 103),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5641,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,(R u109 Z2424 109),Z3455⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5249,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R Z1787 u39 39),Z5774,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u113 Z2613 113),Z3756⟩,⟨⟨(R Z1038 u88 88),(R (R Z5392 u39 39) u103 103),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1953,(R (R Z6868 u64 64) u128 128),Z1953,Z1953⟩,(R u56 Z2843 56),Z4242⟩⟩,⟨⟨⟨Z141,Z4512,Z141,Z141⟩,⟨Z1380,Z5549,Z1380,Z1380⟩,⟨(R u12 Z2262 12),Z7741,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3092⟩,⟨⟨(R u106 Z505 106),Z4700,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u29 Z1554 29),Z5675,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2497 49),Z3517⟩,⟨⟨Z906,Z5279,Z906,Z906⟩,⟨Z1824,Z5806,Z1824,Z1824⟩,(R Z2676 u120 120),Z3829⟩,⟨⟨(R Z1118 u24 24),Z5438,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2041,Z7181,Z2041,Z2041⟩,Z2950,Z4310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4368,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1172 u24 24),Z5471,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u106 Z2171 106),(R (R Z7376 u64 64) u128 128),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u106 Z2991 106)⟩,⟨⟨(R u14 Z265 14),(R (R Z4560 u39 39) u103 103),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u92 Z1446 92),Z5593,(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R u109 Z2318 109),(R (R Z7817 u64 64) u128 128),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R Z561 u76 76),Z5210,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5711,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,(R u49 Z2526 49),Z3618⟩,⟨⟨Z962,Z5314,Z962,Z962⟩,⟨Z1851,Z5868,Z1851,Z1851⟩,Z2752,Z3878⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4436,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 Z1267 29),Z5501,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2197,(R (R Z7643 u24 24) u88 88),Z2197,Z2197⟩,Z3029⟩,⟨⟨(R u72 Z328 72),Z4614,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u29 Z1477 29),Z5619,(R u29 Z1477 29),(R u29 Z1477 29)⟩,Z2382,Z3339⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5234,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1712,Z5750,Z1712,Z1712⟩,Z2574,Z3677⟩,⟨⟨(R (R Z1014 u24 24) u28 28),Z5367,(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨(R u109 Z1905 109),Z6840,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u56 Z2792 56),Z4208⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4472,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u92 Z1335 92),Z5529,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2239,(R (R Z7667 u24 24) u88 88),Z2239,Z2239⟩,Z3050⟩,⟨⟨(R u65 Z434 65),(R (R Z4644 u39 39) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1507 29),Z5646,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R Z2457 u16 16),Z3462⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5256,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1799,Z5780,Z1799,Z1799⟩,(R u113 Z2617 113),Z3761⟩,⟨⟨Z1065,Z5409,Z1065,Z1065⟩,⟨Z1962,(R (R Z6977 u24 24) u88 88),Z1962,Z1962⟩,(R (R u56 (R Z2862 u24 24) 56) u64 64),Z4247⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4520,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R Z1384 u28 28),Z5558,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2273,(R (R Z7753 u64 64) u128 128),Z2273,Z2273⟩,(R Z3099 u128 128)⟩,⟨⟨(R u12 Z516 12),Z4723,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u29 Z1564 29),(R (R Z5681 u39 39) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2506 113),Z3559⟩,⟨⟨Z922,Z5284,Z922,Z922⟩,⟨Z1828,Z5815,Z1828,Z1828⟩,(R Z2680 u120 120),Z3845⟩,⟨⟨Z1128,Z5443,Z1128,Z1128⟩,⟨(R (R Z2052 u8 8) u39 39),(R (R Z7230 u24 24) u88 88),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,Z2961,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4378,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1193,Z5476,Z1193,Z1193⟩,⟨(R u106 Z2176 106),(R (R Z7489 u24 24) u88 88),(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3005⟩,⟨⟨(R u72 Z277 72),Z4580,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u92 Z1454 92),Z5598,(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨(R u45 Z2331 45),(R (R Z7836 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3317⟩,⟨⟨(R u12 Z569 12),Z5217,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5720,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,(R u49 Z2531 49),Z3633⟩,⟨⟨Z979,Z5322,Z979,Z979⟩,⟨Z1858,(R (R Z6794 u24 24) u88 88),Z1858,Z1858⟩,Z2770,Z3882⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4446,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1287 93),Z5508,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2212,(R (R (R (R Z7651 u24 24) u64 64) u88 88) u128 128),Z2212,Z2212⟩,Z3033⟩,⟨⟨(R u72 Z334 72),Z4620,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u93 Z1486 93),Z5624,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u45 Z2394 45),Z3382⟩,⟨⟨(R u80 Z755 80),Z5238,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1737 u42 42),Z5755,(R Z1737 u42 42),(R Z1737 u42 42)⟩,(R u49 Z2589 49),Z3696⟩,⟨⟨Z1019,Z5376,Z1019,Z1019⟩,⟨Z1924,Z6848,Z1924,Z1924⟩,Z2831,Z4216⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4483 u39 39) u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u92 Z1346 92),(R (R Z5534 u39 39) u103 103),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2247,(R (R (R (R Z7681 u24 24) u64 64) u88 88) u128 128),Z2247,Z2247⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R Z455 u77 77),Z4682,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1527 93),(R (R Z5655 u39 39) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R (R Z2461 u16 16) u64 64),Z3491⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5265,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1815,(R (R Z5790 u39 39) u103 103),Z1815,Z1815⟩,(R u56 Z2647 56),Z3765⟩,⟨⟨(R u93 Z1082 93),Z5421,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1969,(R (R Z7030 u64 64) u128 128),Z1969,Z1969⟩,(R u49 Z2895 49),Z4252⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4530,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u92 Z1391 92),(R (R Z5564 u39 39) u103 103),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u106 Z2280 106),Z7770,(R u106 Z2280 106),(R u106 Z2280 106)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u12 Z522 12),Z4730,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1568 29),(R (R Z5686 u39 39) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2510 113),Z3568⟩,⟨⟨Z930,(R (R Z5290 u39 39) u103 103),Z930,Z930⟩,⟨Z1832,(R (R Z5827 u39 39) u103 103),Z1832,Z1832⟩,(R u113 Z2714 113),Z3854⟩,⟨⟨(R Z1144 u88 88),Z5449,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u72 Z2074 72),(R (R Z7264 u64 64) u128 128),(R u72 Z2074 72),(R u72 Z2074 72)⟩,(R u106 Z2975 106),Z4336⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4402,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1198 u88 88),(R (R Z5485 u39 39) u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u106 Z2182 106),(R (R (R (R Z7511 u24 24) u64 64) u88 88) u128 128),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3015⟩,⟨⟨(R u72 Z289 72),Z4587,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u92 (R Z1463 u76 76) 92),Z5606,(R u92 (R Z1463 u76 76) 92),(R u92 (R Z1463 u76 76) 92)⟩,(R u45 (R u14 Z2338 14) 45),Z3321⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z5223,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5726 u39 39) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2551 113),Z3641⟩,⟨⟨Z985,Z5347,Z985,Z985⟩,⟨Z1863,(R (R Z6817 u64 64) u128 128),Z1863,Z1863⟩,Z2780,Z4194⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4452,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1307,(R (R Z5513 u39 39) u103 103),Z1307,Z1307⟩,⟨Z2223,(R (R (R (R Z7659 u24 24) u64 64) u88 88) u128 128),Z2223,Z2223⟩,Z3038⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z4628 u39 39) u103 103),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z5630 u39 39) u103 103),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u109 Z2411 109),Z3437⟩,⟨⟨(R u80 Z759 80),Z5244,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u106 Z1755 106),(R (R Z5763 u39 39) u103 103),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u113 Z2603 113),Z3733⟩,⟨⟨(R u92 Z1029 92),Z5381,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1943,Z6856,Z1943,Z1943⟩,(R (R Z2837 u103 103) u120 120),(R (R Z4223 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4502,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1353,Z5542,Z1353,Z1353⟩,⟨(R u12 Z2252 12),Z7733,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3080⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4687,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u93 Z1533 93),Z5666,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u80 Z2476 80),Z3500⟩,⟨⟨Z883,Z5274,Z883,Z883⟩,⟨Z1820,(R (R Z5795 u39 39) u103 103),Z1820,Z1820⟩,Z2669,Z3774⟩,⟨⟨Z1101,Z5433,Z1101,Z1101⟩,⟨Z1974,(R (R (R (R Z7117 u24 24) u64 64) u88 88) u128 128),Z1974,Z1974⟩,(R u113 Z2933 113),(R (R Z4282 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4542,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u92 Z1395 92),Z5575,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u45 Z2297 45),(R (R Z7786 u64 64) u128 128),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨Z551,Z5197,Z551,Z551⟩,⟨(R u93 Z1583 93),Z5699,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2514 113),Z3589⟩,⟨⟨Z934,Z5301,Z934,Z934⟩,⟨Z1836,(R (R Z5835 u39 39) u103 103),Z1836,Z1836⟩,Z2734,Z3864⟩,⟨⟨Z1148,(R (R Z5456 u39 39) u103 103),Z1148,Z1148⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z7320 u24 24) u88 88),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R u106 Z2982 106),(R (R Z4340 u39 39) u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24002 ok24002)
