import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s37620 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375413) (lf 1098968476817162276) (lf 57349)) (node (lf 1062952877763674252) (lf 1135039058432458864) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1513262256791060552) (lf 9150666030031676768320) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 140203907735787) (lf 134150821412944) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5033271307) (lf 3309929) (lf 9076861042636729712710) (lf 5033271307)) (node (lf 12685058197) (lf 7896017206044386557996) (lf 12685058197) (lf 12685058197)) (node (lf 778333) (lf 1130485978969063432) (lf 778333) (lf 778333)) (node (lf 139104933028069) (lf 7305649318299359805448) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 100065692762246) (lf 963864889196724268) (lf 100065692762246) (lf 100065692762246)) (node (lf 2056347) (lf 9297978763947629002798) (lf 2056347) (lf 2056347)) (node (lf 1990885) (lf 1044920335231418382) (lf 1990885) (lf 1990885)) (node (lf 17249018073) (lf 140751985016844) (lf 17249018073) (lf 17249018073))) (node (node (lf 100617059360903) (lf 918839882200645667) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027736550504384708614) (lf 8265105214304626065460) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132506789404841) (lf 91269867372582) (lf 132506789404841) (lf 132506789404841)) (node (lf 3326211) (lf 738672807629848598) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409359877) (lf 3375425) (lf 1044926379994775590) (lf 1409359877)) (node (lf 131403384971431) (lf 8855211866882985787432) (lf 131403384971431) (lf 131403384971431)) (node (lf 1728661) (lf 8855446071655795523656) (lf 1728661) (lf 1728661)) (node (lf 9372026984762366017710) (lf 1071984265065775208) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 13758472325) (lf 3424633) (lf 1108015258624950352) (lf 13758472325)) (node (lf 12282388631) (lf 8855301941074556616748) (lf 12282388631) (lf 12282388631)) (node (lf 1728667) (lf 1130533257969762312) (lf 1728667) (lf 1728667)) (node (lf 69826975260759) (lf 74772159791112) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1279072875734794252) (lf 819750800632234030) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 12685058221) (lf 8265060175009817395246) (lf 12685058221) (lf 12685058221)) (node (lf 15906709733) (lf 1044920335634071572) (lf 15906709733) (lf 15906709733)) (node (lf 141304224719037) (lf 8781388847497343172622) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 57727112224777) (lf 1144019866924638272) (lf 57727112224777) (lf 57727112224777)) (node (lf 14564270279) (lf 8855301946572114755638) (lf 14564270279) (lf 14564270279)) (node (lf 9150666052578913616040) (lf 1130538757541249062) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3211535) (lf 1071939182068629526) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1543577607) (lf 3457357) (lf 1153052357631524902) (lf 1543577607)) (node (lf 35737416605737) (lf 8265042157312772997160) (lf 35737416605737) (lf 35737416605737)) (node (lf 12618104422856248573974) (lf 9298167931624653324364) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13577312604388730732592) (lf 1130537662861443182) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1171593) (lf 3473791) (lf 1171593) (lf 1171593)) (node (lf 16711606441) (lf 9371864818334892130348) (lf 16711606441) (lf 16711606441)) (node (lf 16980353229) (lf 137998104920076) (lf 16980353229) (lf 16980353229)) (node (lf 135805995245751) (lf 1062968268442927112) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1466531) (lf 918833285130780707) (lf 1466531) (lf 1466531)) (node (lf 17114341567) (lf 9298276001523035996206) (lf 17114341567) (lf 17114341567)) (node (lf 7449927751) (lf 118757658902550) (lf 7449927751) (lf 7449927751)) (node (lf 9445881521099733975230) (lf 9076861011850404134926) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3154485291) (lf 1008918473160097859) (lf 3154485291) (lf 3154485291)) (node (lf 1925323) (lf 8855401025763917086774) (lf 1925323) (lf 1925323)) (node (lf 68726792233005) (lf 138005084799024) (lf 68726792233005) (lf 68726792233005)) (node (lf 3440927) (lf 1153049058022850582) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208417415) (lf 3490139) (lf 1071986461069115440) (lf 11208417415)) (node (lf 16308936883) (lf 9371954888128416448552) (lf 16308936883) (lf 16308936883)) (node (lf 8191327264458147414166) (lf 9372081014206750490710) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880275) (lf 6051198663690790535176) (lf 16577880275) (lf 16577880275))) (node (node (lf 434197) (lf 1008898681950724136) (lf 434197) (lf 434197)) (node (lf 1007679) (lf 7084360467899201519662) (lf 1007679) (lf 1007679)) (node (lf 193520556818524) (lf 1130538755796418572) (lf 193520556818524) (lf 193520556818524)) (node (lf 206716307161192) (lf 972858892767887372) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 6641602578041397330052) (lf 1144013269854871604) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 581699) (lf 9150449850652492824628) (lf 581699) (lf 581699)) (node (lf 1908841) (lf 90170356006948) (lf 1908841) (lf 1908841)) (node (lf 141304224686305) (lf 891794095449096212) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 90671650296583557193433100) (lf 1135024764781297750) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 16040681671) (lf 8855337980866691924032) (lf 16040681671) (lf 16040681671)) (node (lf 130307497500845) (lf 1098987171132375110) (lf 130307497500845) (lf 130307497500845)) (node (lf 3244331) (lf 1044925280483147812) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1106053) (lf 3506485) (lf 1062968270321975332) (lf 1106053)) (node (lf 26941189349415) (lf 1135043453861691459) (lf 26941189349415) (lf 26941189349415)) (node (lf 12396716473473078755400) (lf 9372062987713613070400) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16175194343) (lf 17181925456) (lf 16175194343) (lf 16175194343))) (node (node (lf 7453250302387237781643) (lf 3244399) (lf 127557845188688) (lf 7453250302387237781643)) (node (lf 16443154581) (lf 9371756731943835041836) (lf 16443154581) (lf 16443154581)) (node (lf 12765696389844770111562) (lf 1130494775062216712) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 16712114357) (lf 8707601867903835865096) (lf 16712114357) (lf 16712114357))) (node (node (lf 117659959222406) (lf 1008900880973979692) (lf 117659959222406) (lf 117659959222406)) (node (lf 4362575917) (lf 7896071250339426730030) (lf 4362575917) (lf 4362575917)) (node (lf 1892515) (lf 1130534357884059662) (lf 1892515) (lf 1892515)) (node (lf 1024123) (lf 6051207674188580175886) (lf 1024123) (lf 1024123))) (node (node (lf 8486285992611741450374) (lf 963875884313002048) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127007083520135) (lf 9371909858729212428340) (lf 127007083520135) (lf 127007083520135)) (node (lf 132506789388489) (lf 91269867634726) (lf 132506789388489) (lf 132506789388489)) (node (lf 3514795) (lf 8781388851895389683734) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 3506497) (lf 9002902911963730853926) (lf 2483200005)) (node (lf 855780147877691534) (lf 8264925063722461151272) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 2007257) (lf 9150666034429723279432) (lf 2007257) (lf 2007257)) (node (lf 62129856946225) (lf 1130538761970434152) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3154239499) (lf 3219847) (lf 1062977069904658536) (lf 3154239499)) (node (lf 16577454263) (lf 7527172396562072010796) (lf 16577454263) (lf 16577454263)) (node (lf 1810525) (lf 1130538755527983112) (lf 1810525) (lf 1810525)) (node (lf 113038991888536552793096246) (lf 140746615554056) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 157236471513102) (lf 918829992434565166) (lf 157236471513102) (lf 157236471513102)) (node (lf 4362592311) (lf 9371864819434403758126) (lf 4362592311) (lf 4362592311)) (node (lf 16443613413) (lf 1071941933398343700) (lf 16443613413) (lf 16443613413)) (node (lf 9445872513900345131196) (lf 972868788506902542) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 11342766245) (lf 963880277192015939) (lf 11342766245) (lf 11342766245)) (node (lf 119310502125705) (lf 7896107283534492270646) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906726091) (lf 138001997414448) (lf 15906726091) (lf 15906726091)) (node (lf 3375385) (lf 972886381230080022) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2617368583) (lf 3244369) (lf 14496170032) (lf 2617368583)) (node (lf 11215908654132681343016) (lf 9371846801737359360040) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 122610110881991) (lf 9372026965513663807564) (lf 122610110881991) (lf 122610110881991)) (node (lf 141303419347177) (lf 140753864188020) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1543675923) (lf 774711505823563816) (lf 1543675923) (lf 1543675923)) (node (lf 16711688361) (lf 9298122878036193493036) (lf 16711688361) (lf 16711688361)) (node (lf 794719) (lf 137998105182220) (lf 794719) (lf 794719)) (node (lf 135805189939383) (lf 9003056017858387312648) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 55528357437477) (lf 963869282075697204) (lf 55528357437477) (lf 55528357437477)) (node (lf 1144019871287656622) (lf 7379517383576880857140) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 6912794663) (lf 1130533258909286422) (lf 6912794663) (lf 6912794663)) (node (lf 141304359002353) (lf 972859992816402452) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 15772000427) (lf 1117004868713644108) (lf 15772000427) (lf 15772000427)) (node (lf 59928551710733) (lf 8855446061760190873654) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507057873069) (lf 17181925424) (lf 132507057873069) (lf 132507057873069)) (node (lf 3178789) (lf 747687701318516772) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1122313) (lf 3408225) (lf 140753998102576) (lf 1122313)) (node (lf 8929043885775664726162) (lf 6641611587432091074604) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798001593970114710) (lf 9298276029010826690656) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007157) (lf 972858892499451912) (lf 2007157) (lf 2007157))) (node (node (lf 98966046916740) (lf 1144006675268616232) (lf 98966046916740) (lf 98966046916740)) (node (lf 1548467) (lf 8264952088618760306734) (lf 1548467) (lf 1548467)) (node (lf 15101321433) (lf 738675560569667598) (lf 15101321433) (lf 15101321433)) (node (lf 141303956300009) (lf 738667310071709708) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 8412526040113556504708) (lf 963870386754863158) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758963845) (lf 7896107282434980642868) (lf 13758963845) (lf 13758963845)) (node (lf 66528037642313) (lf 1044925283906158628) (lf 66528037642313) (lf 66528037642313)) (node (lf 141303956250817) (lf 1044916484390387732) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 90673421238057828838834188) (lf 1144031961552699459) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040648847) (lf 7896125303430559924288) (lf 16040648847) (lf 16040648847)) (node (lf 8855504637150434525356) (lf 140750777180230) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3457325) (lf 1107975676205858852) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204359) (lf 3473719) (lf 8781695104366632828964) (lf 1204359)) (node (lf 61026184060943) (lf 1144052852273938499) (lf 61026184060943) (lf 61026184060943)) (node (lf 1990867) (lf 9150503904843137646664) (lf 1990867) (lf 1990867)) (node (lf 16175194287) (lf 138004548747372) (lf 16175194287) (lf 16175194287))) (node (node (lf 42334217674763) (lf 3482023) (lf 135254426697808) (lf 42334217674763)) (node (lf 65424633258007) (lf 8855256905078282829868) (lf 65424633258007) (lf 65424633258007)) (node (lf 2056413) (lf 1130512367248523272) (lf 2056413) (lf 2056413)) (node (lf 16443547829) (lf 7305658325498614562824) (lf 16443547829) (lf 16443547829))) (node (node (lf 18790662152) (lf 1116987273641295907) (lf 18790662152) (lf 18790662152)) (node (lf 499765) (lf 9371810776238875213870) (lf 499765) (lf 499765)) (node (lf 1089999768121016482) (lf 140747891392526) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 2056435) (lf 1153003977508569102) (lf 2056435) (lf 2056435))) (node (node (lf 26940786663461) (lf 1080969474624847936) (lf 26940786663461) (lf 26940786663461)) (node (lf 1646665) (lf 9371954894725486215220) (lf 1646665) (lf 1646665)) (node (lf 136905372803273) (lf 1044926383417786406) (lf 136905372803273) (lf 136905372803273)) (node (lf 3211529) (lf 972868789043773462) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000375941) (lf 3211591) (lf 1071947978161913894) (lf 10000375941)) (node (lf 1071961176664227982) (lf 8264961092519480180776) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1810581) (lf 9372062992111659581512) (lf 1810581) (lf 1810581)) (node (lf 62129722695761) (lf 1130534364192292972) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1171595) (lf 3441021) (lf 9003074085033454960744) (lf 1171595)) (node (lf 135801968418967) (lf 9150485875051465343020) (lf 135801968418967) (lf 135801968418967)) (node (lf 8389369933) (lf 698139315498287116) (lf 8389369933) (lf 8389369933)) (node (lf 136905775538359) (lf 1153030365385375752) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1335331) (lf 1008901984982138926) (lf 1335331) (lf 1335331)) (node (lf 4228309039) (lf 9298122879135705120814) (lf 4228309039) (lf 4228309039)) (node (lf 16443547813) (lf 140754333892628) (lf 16443547813) (lf 16443547813)) (node (lf 2089087) (lf 1153030365788028942) (lf 2089087) (lf 2089087))) (node (node (lf 15637749927) (lf 1117002669690388552) (lf 15637749927) (lf 15637749927)) (node (lf 15638012041) (lf 9371846809433940754486) (lf 15638012041) (lf 15638012041)) (node (lf 15772246187) (lf 16846094384) (lf 15772246187) (lf 15772246187)) (node (lf 3375389) (lf 1044917583902015510) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4765048839) (lf 3408215) (lf 17180524592) (lf 4765048839)) (node (lf 11216124835161333661736) (lf 8265105207707556298792) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 135804250415255) (lf 9150593984532266614870) (lf 135804250415255) (lf 135804250415255)) (node (lf 140753663541484) (lf 6051162634893771505672) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 12013723795) (lf 864783498371137576) (lf 12013723795) (lf 12013723795)) (node (lf 136352328237224) (lf 9298167914032467279916) (lf 136352328237224) (lf 136352328237224)) (node (lf 15101321431) (lf 1130531059214909452) (lf 15101321431) (lf 15101321431)) (node (lf 9150697582724241866934) (lf 1153051256106614792) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 88255274414891845003001860) (lf 1080962877555081268) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 175926223028284) (lf 9150404814656219037748) (lf 175926223028284) (lf 175926223028284)) (node (lf 15638257831) (lf 140747891458070) (lf 15638257831) (lf 15638257831)) (node (lf 141304358969569) (lf 738671708118220820) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 1417261) (lf 1144026466477916236) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947084) (lf 9150666024534118629430) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091621) (lf 118760544624710) (lf 139104396091621) (lf 139104396091621)) (node (lf 3309861) (lf 8560036937906308562980) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11342520455) (lf 3514795) (lf 1107994367903793222) (lf 11342520455)) (node (lf 64324987297813) (lf 8264925065921484406828) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709622509769) (lf 9372063014101892137072) (lf 123709622509769) (lf 123709622509769)) (node (lf 13724918087124272316468) (lf 6124994647185017716744) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 450583) (lf 819749701120606252) (lf 450583) (lf 450583)) (node (lf 1564843) (lf 9371756733043346669614) (lf 1564843) (lf 1564843)) (node (lf 1153045214564942040) (lf 85221681004558) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 16712130777) (lf 1062926485121531916) (lf 16712130777) (lf 16712130777))) (node (node (lf 88859811120685952419553314) (lf 1116992774085738550) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1679493) (lf 9298059832039456702516) (lf 1679493) (lf 1679493)) (node (lf 108807751488355205487820872) (lf 1071946881670430756) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 9482770506747171700928) (lf 1044953870738718740) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 130303739125901) (lf 1117015863829921888) (lf 130303739125901) (lf 130303739125901)) (node (lf 130855441318030) (lf 9371864829330008408128) (lf 130855441318030) (lf 130855441318030)) (node (lf 1957999) (lf 16846094416) (lf 1957999) (lf 1957999)) (node (lf 3457327) (lf 8560181053094384680996) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335443) (lf 3440955) (lf 1153051257985663012) (lf 1335443)) (node (lf 91276186993368266130636814) (lf 7084324435803647606824) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16309182611) (lf 8855401035659521736776) (lf 16309182611) (lf 16309182611)) (node (lf 17114718439) (lf 17181638779) (lf 17114718439) (lf 17114718439))) (node (node (lf 9887797121270128132100) (lf 3252619) (lf 1099005860212703312) (lf 9887797121270128132100)) (node (lf 11437512784544503578646) (lf 7379562415175108132908) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2056415) (lf 138003205914632) (lf 2056415) (lf 2056415)) (node (lf 69827109511271) (lf 8707610875103090622472) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 156134677839884) (lf 1144008874291871788) (lf 156134677839884) (lf 156134677839884)) (node (lf 1024061) (lf 8855337970971087274030) (lf 1024061) (lf 1024061)) (node (lf 7047258149) (lf 85222083657748) (lf 7047258149) (lf 7047258149)) (node (lf 14020088513050675216444) (lf 738668409583337486) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 57727649128487) (lf 1116998268757762112) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729796874249) (lf 9372080995515052818484) (lf 57729796874249) (lf 57729796874249)) (node (lf 9150666052579048063144) (lf 1071947981182058534) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3178765) (lf 82468741185558) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1220741) (lf 3408201) (lf 8707908129171172032550) (lf 1220741)) (node (lf 62125695688749) (lf 9150449844055423057960) (lf 62125695688749) (lf 62125695688749)) (node (lf 65426780905495) (lf 9298122895628379537484) (lf 65426780905495) (lf 65426780905495)) (node (lf 13577312605488510992464) (lf 1130538762238869612) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11745222795) (lf 3359103) (lf 9076897092324469669996) (lf 11745222795)) (node (lf 12282405033) (lf 8265060173910305767468) (lf 12282405033) (lf 12282405033)) (node (lf 15101305037) (lf 1130493675819008012) (lf 15101305037) (lf 15101305037)) (node (lf 136905775440055) (lf 1098953083654373384) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 417827) (lf 1144009973803499566) (lf 417827) (lf 417827)) (node (lf 8523341871) (lf 9371954891426951331886) (lf 8523341871) (lf 8523341871)) (node (lf 7986815079) (lf 85222217875478) (lf 7986815079) (lf 7986815079)) (node (lf 141304358953199) (lf 140747018469390) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 128104447385737) (lf 963882476215304227) (lf 128104447385737) (lf 128104447385737)) (node (lf 12175328511995280900106) (lf 9150503894947532996662) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 68727060930637) (lf 138004547862576) (lf 68727060930637) (lf 68727060930637)) (node (lf 3490077) (lf 140747555340310) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355786375) (lf 3359067) (lf 17181638704) (lf 13355786375)) (node (lf 7717969971) (lf 9371909852132142661672) (lf 7717969971) (lf 7717969971)) (node (lf 135804653068487) (lf 9298239994716249522262) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986913395) (lf 1152998479547695112) (lf 7986913395) (lf 7986913395))) (node (node (lf 172051) (lf 918826688061136936) (lf 172051) (lf 172051)) (node (lf 499755) (lf 9372026947921477763116) (lf 499755) (lf 499755)) (node (lf 17114587351) (lf 1130534357749841932) (lf 17114587351) (lf 17114587351)) (node (lf 66528440393833) (lf 1153056753664835592) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 125905692598437) (lf 1135006073083625524) (lf 125905692598437) (lf 125905692598437)) (node (lf 1581247) (lf 7527136372163099492404) (lf 1581247) (lf 1581247)) (node (lf 16577781959) (lf 90170355744804) (lf 16577781959) (lf 16577781959)) (node (lf 141304358772929) (lf 118757188304916) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 26941055082509) (lf 1080981565829988419) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906611405) (lf 9372080996614564446262) (lf 15906611405) (lf 15906611405)) (node (lf 139104396091565) (lf 1062958374113345606) (lf 139104396091565) (lf 139104396091565)) (node (lf 3309863) (lf 1153012775078117412) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13490266249) (lf 3342691) (lf 1071975471858434118) (lf 13490266249)) (node (lf 11363716799950764670996) (lf 9371729710346070769708) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 16711950553) (lf 698134917183275016) (lf 16711950553) (lf 16711950553)) (node (lf 136905641320629) (lf 972859992011096072) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 47832446984211) (lf 900814488306475052) (lf 47832446984211) (lf 47832446984211)) (node (lf 1466523) (lf 7896026214343152943150) (lf 1466523) (lf 1466523)) (node (lf 843843) (lf 85221681266702) (lf 843843) (lf 843843)) (node (lf 16712114409) (lf 1098955282677628940) (lf 16712114409) (lf 16712114409))) (node (node (lf 100617059377319) (lf 1144014369366499382) (lf 100617059377319) (lf 100617059377319)) (node (lf 47833655336967) (lf 8855355988668131672116) (lf 47833655336967) (lf 47833655336967)) (node (lf 108807751488355205487591464) (lf 1107975678689460260) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3195139) (lf 9076861015148939018260) (lf 3195139) (lf 3195139))) (node (node (lf 130304812884109) (lf 1144037461594194016) (lf 130304812884109) (lf 130304812884109)) (node (lf 53331750395977) (lf 9371909865326282195008) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826438324271) (lf 129752774836304) (lf 69826438324271) (lf 69826438324271)) (node (lf 3244337) (lf 118758262308900) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 90117) (lf 3391797) (lf 1107975676206120996) (lf 90117)) (node (lf 8707709974640019669132) (lf 1135039055815114819) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1513271052884082760) (lf 9298239982621621616704) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 16175194347) (lf 138005084799056) (lf 16175194347) (lf 16175194347))) (node (node (lf 9597722763) (lf 3342697) (lf 1153051260267364422) (lf 9597722763)) (node (lf 16443220149) (lf 8264952087519248678956) (lf 16443220149) (lf 16443220149)) (node (lf 761939) (lf 738675560167014408) (lf 761939) (lf 761939)) (node (lf 16980582645) (lf 738665111048454152) (lf 16980582645) (lf 16980582645))) (node (node (lf 117657878806662) (lf 963864884029186092) (lf 117657878806662) (lf 117657878806662)) (node (lf 9224227824150015983770) (lf 9371765740242601426990) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1876131) (lf 1130531059349127182) (lf 1876131) (lf 1876131)) (node (lf 16712016089) (lf 1153049057351761932) (lf 16712016089) (lf 16712016089))) (node (node (lf 127005875364007) (lf 918839888039215168) (lf 127005875364007) (lf 127005875364007)) (node (lf 14430052551) (lf 8855401024664405458996) (lf 14430052551) (lf 14430052551)) (node (lf 136904835915977) (lf 137999849750566) (lf 136904835915977) (lf 136904835915977)) (node (lf 3416479) (lf 972867689532129302) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483101701) (lf 3408193) (lf 1062940778772693030) (lf 2483101701)) (node (lf 131403384971407) (lf 9297933724652820332584) (lf 131403384971407) (lf 131403384971407)) (node (lf 1810649) (lf 9150593976835685220424) (lf 1810649) (lf 1810649)) (node (lf 1974385) (lf 1130534363923857512) (lf 1974385) (lf 1974385))) (node (node (lf 13758734477) (lf 3449251) (lf 140753326932048) (lf 13758734477)) (node (lf 16577388723) (lf 9150449846254446313516) (lf 16577388723) (lf 16577388723)) (node (lf 2056395) (lf 1071941932593037320) (lf 2056395) (lf 2056395)) (node (lf 69826975162455) (lf 118756382998536) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 157234323701774) (lf 864786796906020910) (lf 157234323701774) (lf 157234323701774)) (node (lf 16980091061) (lf 8855355985369596788782) (lf 16980091061) (lf 16980091061)) (node (lf 16443580645) (lf 1130531059751780372) (lf 16443580645) (lf 16443580645)) (node (lf 141304224653501) (lf 9002749776382260445198) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 57727649128457) (lf 918844280247222307) (lf 57727649128457) (lf 57727649128457)) (node (lf 15638012103) (lf 9298023804341949300790) (lf 15638012103) (lf 15638012103)) (node (lf 7449976939) (lf 140748629696550) (lf 7449976939) (lf 7449976939)) (node (lf 3244303) (lf 1107967979624464406) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2617319431) (lf 3490125) (lf 118760543928368) (lf 2617319431)) (node (lf 62125695672361) (lf 8855337967672552390696) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311441748167) (lf 9371954907919625748556) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507192107241) (lf 1108016360619688046) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1155209) (lf 3506559) (lf 1155209) (lf 1155209)) (node (lf 12953493673) (lf 8265105209906579554348) (lf 12953493673) (lf 12953493673)) (node (lf 1826911) (lf 891797947766325260) (lf 1826911) (lf 1826911)) (node (lf 140204310323415) (lf 1071975467697684488) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1351717) (lf 918833290969448500) (lf 1351717) (lf 1351717)) (node (lf 12819292335) (lf 9372062977818008420398) (lf 12819292335) (lf 12819292335)) (node (lf 7449927719) (lf 1044920335768289302) (lf 7449927719) (lf 7449927719)) (node (lf 9445881521099197104318) (lf 1153052356020912142) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 90068884478223274941366282) (lf 1080976071694614604) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663115) (lf 9150548930943806783542) (lf 1663115) (lf 1663115)) (node (lf 110016382146554406048989228) (lf 135250333057072) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3473695) (lf 8781713111068560949270) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355901063) (lf 3539291) (lf 1108015258624950320) (lf 13355901063)) (node (lf 12282388627) (lf 9150666016837537234984) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061571222) (lf 9150666047623862812768) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880243) (lf 666607514862911496) (lf 16577880243) (lf 16577880243))) (node (node (lf 3556941829) (lf 1080956280485314600) (lf 3556941829) (lf 3556941829)) (node (lf 417835) (lf 7379508373079091216430) (lf 417835) (lf 417835)) (node (lf 1585320401457348688) (lf 140754333827084) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 206716307144808) (lf 6125057699778824273932) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 8412526040113757855906) (lf 864791194952532022) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 614467) (lf 9298023803242437673012) (lf 614467) (lf 614467)) (node (lf 62129454227529) (lf 137999715794980) (lf 62129454227529) (lf 62129454227529)) (node (lf 141304224686273) (lf 8560181044298291658772) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 90673421238059478307651620) (lf 1135024762163740739) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13624729743) (lf 9150485886046581620800) (lf 13624729743) (lf 13624729743)) (node (lf 139104127393965) (lf 1130537660177088582) (lf 139104127393965) (lf 139104127393965)) (node (lf 3375405) (lf 1062939679261065252) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 1071975469576732708) (lf 1204357)) (node (lf 26941189349391) (lf 1144050655733727352) (lf 26941189349391) (lf 26941189349391)) (node (lf 1728595) (lf 9372081002112122585152) (lf 1728595) (lf 1728595)) (node (lf 132507192058031) (lf 127557845606504) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1155085) (lf 3285391) (lf 129756868477008) (lf 1155085)) (node (lf 9002857884217955877012) (lf 7527091331768779194412) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827037) (lf 85221278351368) (lf 1827037) (lf 1827037)) (node (lf 16980549861) (lf 8781388844198808289288) (lf 16980549861) (lf 16980549861))) (node (node (lf 1543675913) (lf 1080958476085461027) (lf 1543675913) (lf 1543675913)) (node (lf 532541) (lf 8855301942174068244526) (lf 532541) (lf 532541)) (node (lf 1990891) (lf 1130537656418992142) (lf 1990891) (lf 1990891)) (node (lf 1040507) (lf 6124994650483552600078) (lf 1040507) (lf 1040507))) (node (node (lf 8486322021408760414342) (lf 963875879145463872) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15503909063) (lf 8855446060660679245876) (lf 15503909063) (lf 15503909063)) (node (lf 132506789388457) (lf 137999850012710) (lf 132506789388457) (lf 132506789388457)) (node (lf 3547567) (lf 9076536757075279380502) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3522881) (lf 1153030367398641702) (lf 10000343173)) (node (lf 1071961176664260774) (lf 8855220874082240544808) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1777813) (lf 9298239987019668127816) (lf 1777813) (lf 1777813)) (node (lf 62129856913489) (lf 140753058881640) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3154239495) (lf 3375485) (lf 140753059381352) (lf 3154239495)) (node (lf 12282290327) (lf 7896107278036934131756) (lf 12282290327) (lf 12282290327)) (node (lf 6510321741) (lf 140747891343368) (lf 6510321741) (lf 6510321741)) (node (lf 113039213249465437307715638) (lf 972886380290555912) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 1288081174635397134) (lf 918829986596020270) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 4362592303) (lf 8265105211006091182126) (lf 4362592303) (lf 4362592303)) (node (lf 1941733) (lf 1130534358286712852) (lf 1941733) (lf 1941733)) (node (lf 9445872513900345000124) (lf 1153012773601722382) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 92919941079177) (lf 1008916274136809507) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595147913) (lf 8265042165009354391606) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726059) (lf 10402529328) (lf 15906726059) (lf 15906726059)) (node (lf 3408153) (lf 8560181045397803286550) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4764852231) (lf 3227987) (lf 127550328799280) (lf 4764852231)) (node (lf 91882494649641645491191848) (lf 7896125290236420390952) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 122610110881943) (lf 9372062994310682837068) (lf 122610110881943) (lf 122610110881943)) (node (lf 1153054011731837160) (lf 140754334679156) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5570224147) (lf 783718705078321192) (lf 5570224147) (lf 5570224147)) (node (lf 105565331554472) (lf 9371909854331165917228) (lf 105565331554472) (lf 105565331554472)) (node (lf 8523604055) (lf 118757658820620) (lf 8523604055) (lf 8523604055)) (node (lf 9372063017957968363734) (lf 9076842994153359736840) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 88253503491431971867082756) (lf 1008905279020367907) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1581121) (lf 7527091336166825705524) (lf 1581121) (lf 1581121)) (node (lf 16040927463) (lf 1071941933532561430) (lf 16040927463) (lf 16040927463)) (node (lf 141304359002337) (lf 6125057704176870785044) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 11745452171) (lf 1117004865827602499) (lf 11745452171) (lf 11745452171)) (node (lf 59928820162573) (lf 9150593966940080570422) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639757) (lf 108862053679174) (lf 139104127639757) (lf 139104127639757)) (node (lf 3195173) (lf 7305658340891777351716) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4899020807) (lf 3440993) (lf 118760544010310) (lf 4899020807)) (node (lf 1482805) (lf 6715398563727063498796) (lf 1482805) (lf 1482805)) (node (lf 15101272279) (lf 9372063005305799114848) (lf 15101272279) (lf 15101272279)) (node (lf 68727597867123) (lf 8559955857719852957704) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1237015) (lf 783720904101576748) (lf 1237015) (lf 1237015)) (node (lf 1548459) (lf 8855247898978539700270) (lf 1548459) (lf 1548459)) (node (lf 17248821471) (lf 1130493675953225742) (lf 17248821471) (lf 17248821471)) (node (lf 17249018103) (lf 972867688861040652) (lf 17249018103) (lf 17249018103))) (node (node (lf 1368103) (lf 1008906378532012067) (lf 1368103) (lf 1368103)) (node (lf 1876169) (lf 8265042163909842763828) (lf 1876169) (lf 1876169)) (node (lf 66528037642281) (lf 1130531060825522212) (lf 66528037642281) (lf 66528037642281)) (node (lf 141303956119745) (lf 1062930883168305172) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 90673421238059478307602444) (lf 1080987066810892384) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16040845455) (lf 8855355995265201438784) (lf 16040845455) (lf 16040845455)) (node (lf 9298240007368015970476) (lf 140754334302278) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3506477) (lf 140748494602276) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1335431) (lf 3506487) (lf 9076843009546522525732) (lf 1335431)) (node (lf 25841409253391) (lf 6420241649148895789096) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728659) (lf 9298077857433082495048) (lf 1728659) (lf 1728659)) (node (lf 17114718443) (lf 130856380489838) (lf 17114718443) (lf 17114718443))) (node (node (lf 3020005381) (lf 3195253) (lf 17181638736) (lf 3020005381)) (node (lf 65424633159703) (lf 9150404810258172526636) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810587) (lf 85221278613512) (lf 1810587) (lf 1810587)) (node (lf 9298276040563618513076) (lf 747672310303211528) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 18790645768) (lf 1116987276527599660) (lf 18790645768) (lf 18790645768)) (node (lf 8389107765) (lf 7527172397661583638574) (lf 8389107765) (lf 8389107765)) (node (lf 1876069) (lf 738675560972320788) (lf 1876069) (lf 1876069)) (node (lf 2056427) (lf 6125057700878335901710) (lf 2056427) (lf 2056427))) (node (node (lf 22542605918217) (lf 1080969471201927232) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874311) (lf 9298239976024551850036) (lf 57729796874311) (lf 57729796874311)) (node (lf 136905372803241) (lf 1130531060959739942) (lf 136905372803241) (lf 136905372803241)) (node (lf 3227913) (lf 8707610882799672016918) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074117765) (lf 3227975) (lf 140748629082150) (lf 11074117765)) (node (lf 8781505959233624260750) (lf 7527136365566029725736) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 2007189) (lf 9372081006510169096264) (lf 2007189) (lf 2007189)) (node (lf 62129722695729) (lf 1099008061853302892) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11745222791) (lf 3473789) (lf 9076861061328427384936) (lf 11745222791)) (node (lf 135801968320663) (lf 9298059827641410191404) (lf 135801968320663) (lf 135801968320663)) (node (lf 761933) (lf 1130484879725854732) (lf 761933) (lf 761933)) (node (lf 140204444672215) (lf 118756383260680) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 303139) (lf 1008901980485607470) (lf 303139) (lf 303139)) (node (lf 516151) (lf 8855446057362144362542) (lf 516151) (lf 516151)) (node (lf 1876133) (lf 738675561106538518) (lf 1876133) (lf 1876133)) (node (lf 14093884496544902398014) (lf 118756785913870) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 128104447402121) (lf 1135017065582231619) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906121) (lf 7896125297933001785398) (lf 128107668906121) (lf 128107668906121)) (node (lf 9224444023324234301610) (lf 127553751547952) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391773) (lf 1062931982679932950) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9597689991) (lf 3424599) (lf 127557845188656) (lf 9597689991)) (node (lf 1466419) (lf 8855401018067335692328) (lf 1466419) (lf 1466419)) (node (lf 135804116164807) (lf 9298167937122211463254) (lf 135804116164807) (lf 135804116164807)) (node (lf 140753663541480) (lf 630578719991365640) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 14161207443) (lf 864783491928686632) (lf 14161207443) (lf 14161207443)) (node (lf 136352328220840) (lf 9371954890327439704108) (lf 136352328220840) (lf 136352328220840)) (node (lf 1843423) (lf 1062934733606715404) (lf 1843423) (lf 1843423)) (node (lf 9372063017957162926262) (lf 9003083039456151584776) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 88255274414894044026257412) (lf 1080962874132160564) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1441187619047702576) (lf 9297978767246163886132) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16577847527) (lf 140754333909014) (lf 16577847527) (lf 16577847527)) (node (lf 141304358969537) (lf 8560027921910960783380) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 26941055131685) (lf 1144026463994478659) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249124504285601153036) (lf 9298239977124063477814) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 132507057823949) (lf 138003206422598) (lf 132507057823949) (lf 132507057823949)) (node (lf 3162407) (lf 8707610890496253411364) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13490004103) (lf 3539297) (lf 140750776565830) (lf 13490004103)) (node (lf 11363464594523139899412) (lf 8855220876281263800364) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 136904298930391) (lf 9372081028500401651824) (lf 136904298930391) (lf 136904298930391)) (node (lf 13724936101522781798452) (lf 675614714117668872) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 712727) (lf 864785697394393132) (lf 712727) (lf 712727)) (node (lf 1564827) (lf 7084369475098456277038) (lf 1564827) (lf 1564827)) (node (lf 843877) (lf 137998239137806) (lf 843877) (lf 843877)) (node (lf 141303956283625) (lf 972886380558991372) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 88859811084653856798556166) (lf 1135007172595253302) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1876101) (lf 9371846808334429126708) (lf 1876101) (lf 1876101)) (node (lf 108807751488355205487820840) (lf 1130534359360454692) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 9482770506747171569856) (lf 1062968269248233492) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 103915460010125) (lf 1117015860944044099) (lf 103915460010125) (lf 103915460010125)) (node (lf 130856783528078) (lf 8855401031261475225664) (lf 130856783528078) (lf 130856783528078)) (node (lf 62129856929839) (lf 127553751547984) (lf 62129856929839) (lf 62129856929839)) (node (lf 3506479) (lf 9002902910864219226148) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 729663413244969092) (lf 3473723) (lf 891803990382477350) (lf 729663413244969092)) (node (lf 91277957943850287122169894) (lf 7379472340983537303592) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1777875) (lf 9150548940839411433544) (lf 1777875) (lf 1777875)) (node (lf 140203773452463) (lf 17181925592) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11610988683) (lf 3342711) (lf 140753058463824) (lf 11610988683)) (node (lf 11437512780695877238806) (lf 7527136367765052981292) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1826971) (lf 1044920334828765192) (lf 1826971) (lf 1826971)) (node (lf 69827109511255) (lf 8781397851398063046664) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 156136825323532) (lf 810743593928343587) (lf 156136825323532) (lf 156136825323532)) (node (lf 12953559221) (lf 9150485876150976970798) (lf 12953559221) (lf 12953559221)) (node (lf 7852630117) (lf 891797948303196180) (lf 7852630117) (lf 7852630117)) (node (lf 14020088513050138345532) (lf 972867688995258382) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 57727112241161) (lf 1135012670153392192) (lf 57727112241161) (lf 57727112241161)) (node (lf 1477237857751474246) (lf 7379562420672666271798) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 8855486620552901755048) (lf 1130534359494672422) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3195149) (lf 118757322522646) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1351813) (lf 3457353) (lf 1153049059096592422) (lf 1351813)) (node (lf 35737416622121) (lf 9298023796645367906344) (lf 35737416622121) (lf 35737416622121)) (node (lf 12618104422856248672326) (lf 9371909871923351961676) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 13577312605488510992432) (lf 140753327317100) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11745222791) (lf 3383707) (lf 1153056760375722092) (lf 11745222791)) (node (lf 16711606453) (lf 8855355984270085161004) (lf 16711606453) (lf 16711606453)) (node (lf 16980386013) (lf 747682759690207244) (lf 16980386013) (lf 16980386013)) (node (lf 136905775308983) (lf 1107960283043332104) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1351843) (lf 819754099167117364) (lf 1351843) (lf 1351843)) (node (lf 1040447) (lf 9150666020136072118318) (lf 1040447) (lf 1040447)) (node (lf 7047274567) (lf 891797948437413910) (lf 7047274567) (lf 7047274567)) (node (lf 141304358953151) (lf 1071975468100337678) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 15637749897) (lf 963882481382768716) (lf 15637749897) (lf 15637749897)) (node (lf 1679563) (lf 9298077847537477845046) (lf 1679563) (lf 1679563)) (node (lf 68727060930605) (lf 130852286480432) (lf 68727060930605) (lf 68727060930605)) (node (lf 3522845) (lf 1044953870872936470) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10134610055) (lf 3391835) (lf 1062977062656868400) (lf 10134610055)) (node (lf 92487031301390908245950482) (lf 8855446054063609479208) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 122609976533143) (lf 9372026971011221946454) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986896979) (lf 7305550239107557474312) (lf 7986896979) (lf 7986896979))) (node (node (lf 3556941843) (lf 963862690173468712) (lf 3556941843) (lf 3556941843)) (node (lf 1007677) (lf 9372062976718496792620) (lf 1007677) (lf 1007677)) (node (lf 2089183) (lf 1098963530625744908) (lf 2089183) (lf 2089183)) (node (lf 1693419988264583272) (lf 6051171644292049518604) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 125905424130181) (lf 1135006070465912884) (lf 125905424130181) (lf 125905424130181)) (node (lf 1581245) (lf 7896071253637961613364) (lf 1581245) (lf 1581245)) (node (lf 16577781927) (lf 137999715532836) (lf 16577781927) (lf 16577781927)) (node (lf 141304224751857) (lf 1062930883168043028) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 59926672416805) (lf 1117010363385823267) (lf 59926672416805) (lf 59926672416805)) (node (lf 14832738445) (lf 7527172407557188288576) (lf 14832738445) (lf 14832738445)) (node (lf 132507057627309) (lf 1130533262130511942) (lf 132507057627309) (lf 132507057627309)) (node (lf 3326247) (lf 891802890870849572) (lf 3326247) (lf 3326247)))) (node (node (node (lf 900812293645844612) (lf 3178857) (lf 140751985492038) (lf 900812293645844612)) (node (lf 12148170917) (lf 6715425585324827770924) (lf 12148170917) (lf 12148170917)) (node (lf 16711885001) (lf 1130480481410842632) (lf 16711885001) (lf 16711885001)) (node (lf 16980549875) (lf 8559964864919107715080) (lf 16980549875) (lf 16980549875))) (node (node (lf 5838921751) (lf 918828892922937388) (lf 5838921751) (lf 5838921751)) (node (lf 2056371) (lf 8264961095818015064110) (lf 2056371) (lf 2056371)) (node (lf 106994141370981130044981282) (lf 137998239399950) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16712114393) (lf 140746884251660) (lf 16712114393) (lf 16712114393))) (node (node (lf 96218610196615) (lf 900825483422728227) (lf 96218610196615) (lf 96218610196615)) (node (lf 12027664485213765386246) (lf 9150503893848021368884) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 108807751488355205353373736) (lf 1130538757407031332) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3219847) (lf 6125057705276382412822) (lf 3219847) (lf 3219847))) (node (node (lf 846771849111306380) (lf 1144037459110920259) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 62127843418185) (lf 8855446067257749012544) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826438291503) (lf 138004547862608) (lf 69826438291503) (lf 69826438291503)) (node (lf 3277107) (lf 1044925280483409956) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 90119) (lf 3424565) (lf 140748494864420) (lf 90119)) (node (lf 1062952877763625100) (lf 1144046255204073539) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1513271053890756684) (lf 9372026958916594040896) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 132507192090799) (lf 138005219033168) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11476770955) (lf 3244397) (lf 1153052359779008582) (lf 11476770955)) (node (lf 12148056213) (lf 8855247897879028072492) (lf 12148056213) (lf 12148056213)) (node (lf 1007709) (lf 1130493675550572552) (lf 1007709) (lf 1007709)) (node (lf 139104933028021) (lf 972867688592605192) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 117659959222418) (lf 1008900880973791267) (lf 117659959222418) (lf 117659959222418)) (node (lf 1548349) (lf 7379562416274619760686) (lf 1548349) (lf 1548349)) (node (lf 1925351) (lf 1062934733740933134) (lf 1925351) (lf 1925351)) (node (lf 9445854497302812360920) (lf 9076861010750892507148) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 6715398561535624495238) (lf 918839882200670272) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15503794375) (lf 9150548929844295155764) (lf 15503794375) (lf 15503794375)) (node (lf 128108608430249) (lf 891803996086911014) (lf 128108608430249) (lf 128108608430249)) (node (lf 3449251) (lf 8560027923010472411158) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409392645) (lf 3440961) (lf 140748628820006) (lf 1409392645)) (node (lf 131404458746023) (lf 6715398561528040243240) (lf 131404458746023) (lf 131404458746023)) (node (lf 16443482329) (lf 9298167929425630068808) (lf 16443482329) (lf 16443482329)) (node (lf 62129856946281) (lf 1099005862830047336) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 918828891447050372) (lf 3539321) (lf 140753461166160) (lf 918828891447050372)) (node (lf 12819292327) (lf 9298023798844391161900) (lf 12819292327) (lf 12819292327)) (node (lf 1663131) (lf 1130534357481406472) (lf 1663131) (lf 1663131)) (node (lf 69826975162423) (lf 1044909887320358920) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 157236471185422) (lf 864786790463569966) (lf 157236471185422) (lf 157236471185422)) (node (lf 16980091053) (lf 9150503890549486485550) (lf 16980091053) (lf 16980091053)) (node (lf 1908965) (lf 1062934734143586324) (lf 1908965) (lf 1908965)) (node (lf 139104664527037) (lf 9076536752677232869390) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10920940888539839889416) (lf 963880277192015907) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 13490512009) (lf 9371810780636921724982) (lf 13490512009) (lf 13490512009)) (node (lf 7449960523) (lf 140754334040102) (lf 7449960523) (lf 7449960523)) (node (lf 3293455) (lf 140747555078166) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4764803079) (lf 3178833) (lf 1107994367903711280) (lf 4764803079)) (node (lf 62126769446957) (lf 9150485872852442087464) (lf 62126769446957) (lf 62126769446957)) (node (lf 135804250415315) (lf 9150666036628746534988) (lf 135804250415315) (lf 135804250415315)) (node (lf 141303419363565) (lf 1130538762373087342) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 9530605704) (lf 3539327) (lf 9530605704) (lf 9530605704)) (node (lf 16711688373) (lf 8855401020266358947884) (lf 16711688373) (lf 16711688373)) (node (lf 6510338135) (lf 1130512367516958732) (lf 6510338135) (lf 6510338135)) (node (lf 140204310323383) (lf 140751984984072) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 29140078370853) (lf 963869282075574307) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325175) (lf 9372080992216517935150) (lf 17114325175) (lf 17114325175)) (node (lf 7986798663) (lf 1130531059885998102) (lf 7986798663) (lf 7986798663)) (node (lf 9408965512754617893054) (lf 6051207677487115059220) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11745468587) (lf 1080976068271767619) (lf 11745468587) (lf 11745468587)) (node (lf 15772246155) (lf 9298122883533751631926) (lf 15772246155) (lf 15772246155)) (node (lf 139104396091627) (lf 138005219033136) (lf 139104396091627) (lf 139104396091627)) (node (lf 3490079) (lf 9076861016248450646038) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13356032135) (lf 3318163) (lf 140753326932016) (lf 13356032135)) (node (lf 16308953267) (lf 9298239969427482083368) (lf 16308953267) (lf 16308953267)) (node (lf 9076770979996205891734) (lf 9298240000213807661152) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16309182643) (lf 7305577260705321746440) (lf 16309182643) (lf 16309182643))) (node (node (lf 12147925139) (lf 1116985077504344104) (lf 12147925139) (lf 12147925139)) (node (lf 11585104751533025017898) (lf 7527082325669036064814) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 193520556818512) (lf 698140415144149006) (lf 193520556818512) (lf 193520556818512)) (node (lf 141303956300021) (lf 738667307924226060) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 8412490009117514285188) (lf 918834384642424867) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 680003) (lf 9371810779537410097204) (lf 680003) (lf 680003)) (node (lf 66527500738633) (lf 118758262923300) (lf 66527500738633) (lf 66527500738633)) (node (lf 141304224555201) (lf 1153030366190682132) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 90673421184014633310388236) (lf 1144031961552699427) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 16040681615) (lf 9298059838636526469184) (lf 16040681615) (lf 16040681615)) (node (lf 9298240007368016167116) (lf 1107994370387132486) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3391789) (lf 1071946878650023972) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335429) (lf 3408183) (lf 1108004266595762212) (lf 1335429)) (node (lf 26941189316623) (lf 1144050653250650179) (lf 26941189316623) (lf 26941189316623)) (node (lf 12470512451469747699730) (lf 7896125307828606435400) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 17114734831) (lf 138004280311912) (lf 17114734831) (lf 17114734831))) (node (node (lf 3020005387) (lf 3342703) (lf 130856380121168) (lf 3020005387)) (node (lf 1499191) (lf 7896026213243641315372) (lf 1499191) (lf 1499191)) (node (lf 1810643) (lf 137997836484616) (lf 1810643) (lf 1810643)) (node (lf 139104664461493) (lf 1153011673687425032) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 153933104447496) (lf 1080958479508570156) (lf 153933104447496) (lf 153933104447496)) (node (lf 8389140541) (lf 9150449847353957941294) (lf 8389140541) (lf 8389140541)) (node (lf 1925283) (lf 1107970730014720014) (lf 1925283) (lf 1925283)) (node (lf 2072827) (lf 675618012652552206) (lf 2072827) (lf 2072827))) (node (node (lf 8486322024707295297670) (lf 1008911880586788928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430036103) (lf 9150593965840568942644) (lf 14430036103) (lf 14430036103)) (node (lf 136904835899561) (lf 118758397141030) (lf 136904835899561) (lf 136904835899561)) (node (lf 3383707) (lf 747680004737122326) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074084997) (lf 3547567) (lf 118758396526630) (lf 11074084997)) (node (lf 1071952929991475342) (lf 8264952085320225423400) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16443449493) (lf 9372026963314640552008) (lf 16443449493) (lf 16443449493)) (node (lf 62129856913457) (lf 140754334580840) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1215997189164187654) (lf 3391869) (lf 1108015265201700972) (lf 1215997189164187654)) (node (lf 16577388711) (lf 8265042159511796252716) (lf 16577388711) (lf 16577388711)) (node (lf 8389402717) (lf 140754333794312) (lf 8389402717) (lf 8389402717)) (node (lf 140204444672243) (lf 9002902895471056437256) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1843393) (lf 963865988708352046) (lf 1843393) (lf 1843393)) (node (lf 532543) (lf 8855401021365870575662) (lf 532543) (lf 532543)) (node (lf 15906676901) (lf 1130538756333289492) (lf 15906676901) (lf 15906676901)) (node (lf 9445872513899808129212) (lf 118756785651726) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 128104447402149) (lf 1008916274136809539) (lf 128104447402149) (lf 128104447402149)) (node (lf 15638143177) (lf 8855337975369133785142) (lf 15638143177) (lf 15638143177)) (node (lf 16040943819) (lf 16844980272) (lf 16040943819) (lf 16040943819)) (node (lf 3424537) (lf 1153030366324899862) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617434119) (lf 3342675) (lf 129749620490288) (lf 2617434119)) (node (lf 11216124826914795126824) (lf 8265060171711282511912) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 135804250415303) (lf 9372081008709192351820) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153054011731837160) (lf 140754334695542) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10134659219) (lf 810740302842593320) (lf 10134659219) (lf 10134659219)) (node (lf 136352328237236) (lf 8855446056262632734764) (lf 136352328237236) (lf 136352328237236)) (node (lf 778327) (lf 138003205947404) (lf 778327) (lf 778327)) (node (lf 9372063017957968363702) (lf 1153049057083326472) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 88255274414894044227608610) (lf 1008905283517022260) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1441187619047702576) (lf 7896026217641687826484) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16577798375) (lf 1130534358420930582) (lf 16577798375) (lf 16577798375)) (node (lf 141304359002305) (lf 738671705970737172) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 15772016811) (lf 1135019267223158860) (lf 15772016811) (lf 15772016811)) (node (lf 12249124504285802504266) (lf 9298167919530025418806) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 139104127639725) (lf 108859906195526) (lf 139104127639725) (lf 139104127639725)) (node (lf 3227941) (lf 747687703466000420) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4899282953) (lf 3473761) (lf 1062958370958999622) (lf 4899282953)) (node (lf 29140480991253) (lf 7084333445201925619756) (lf 29140480991253) (lf 29140480991253)) (node (lf 14564384969) (lf 9372081019704308629600) (lf 14564384969) (lf 14564384969)) (node (lf 68727597867109) (lf 8707529810309797806088) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 188435) (lf 810742494416699427) (lf 188435) (lf 188435)) (node (lf 1548443) (lf 9150395804158429397038) (lf 1548443) (lf 1548443)) (node (lf 17248821469) (lf 747682759824424974) (lf 17248821469) (lf 17248821469)) (node (lf 136905775456473) (lf 8560027917512914272268) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 30239724216359) (lf 1008906383028650038) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646725) (lf 8855337974269622157364) (lf 1646725) (lf 1646725)) (node (lf 62129453998121) (lf 1062939682415673380) (lf 62129453998121) (lf 62129453998121)) (node (lf 141303419248833) (lf 1071938082557263892) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 95119232770189) (lf 1080987063388209219) (lf 95119232770189) (lf 95119232770189)) (node (lf 130856783528134) (lf 9150503900445091135552) (lf 130856783528134) (lf 130856783528134)) (node (lf 9298226494919463764140) (lf 14496784464) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3359023) (lf 891802891542118436) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204363) (lf 3359035) (lf 1153049058962374692) (lf 1204363)) (node (lf 61026049810447) (lf 6641602578033813061672) (lf 61026049810447) (lf 61026049810447)) (node (lf 16309215443) (lf 9371864833728054919240) (lf 16309215443) (lf 16309215443)) (node (lf 140203773485231) (lf 138004682965102) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5167489029) (lf 3277173) (lf 1062977062656868432) (lf 5167489029)) (node (lf 11437260579116744491030) (lf 9297978762848117375020) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1827027) (lf 137997836746760) (lf 1827027) (lf 1827027)) (node (lf 2023543) (lf 972868788104249352) (lf 2023543) (lf 2023543))) (node (node (lf 1269907) (lf 1116987273641484332) (lf 1269907) (lf 1269907)) (node (lf 499757) (lf 7896107279136445759534) (lf 499757) (lf 499757)) (node (lf 7315726437) (lf 747682760227078164) (lf 7315726437) (lf 7315726437)) (node (lf 2072701) (lf 738668407435853838) (lf 2072701) (lf 2072701))) (node (node (lf 57727112241189) (lf 1116998268757737507) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120453641) (lf 9372026952319524274228) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789159081) (lf 1062940781927301158) (lf 132506789159081) (lf 132506789159081)) (node (lf 3293449) (lf 8781397859094644441110) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1155205) (lf 3293511) (lf 1062968270456193062) (lf 1155205)) (node (lf 26941189365801) (lf 7896071247040891846696) (lf 26941189365801) (lf 26941189365801)) (node (lf 1098999269854691476) (lf 8855401037858544992332) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 62129722499121) (lf 1130537662727225452) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1171591) (lf 3506557) (lf 1153051262549065832) (lf 1171591)) (node (lf 9076653868811560468630) (lf 9371846803936382615596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1024093) (lf 698140415009931276) (lf 1024093) (lf 1024093)) (node (lf 140204444672183) (lf 1044909887320621064) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 319523) (lf 1116988376039227438) (lf 319523) (lf 319523)) (node (lf 8523341879) (lf 9150593962542034059310) (lf 8523341879) (lf 8523341879)) (node (lf 1892455) (lf 1130493676490096662) (lf 1892455) (lf 1892455)) (node (lf 14093884496544365527102) (lf 1062927584633421838) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 11342749833) (lf 1144024267454660680) (lf 11342749833) (lf 11342749833)) (node (lf 1044953874296258696) (lf 8265060179407863906358) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1941613) (lf 138004279394352) (lf 1941613) (lf 1941613)) (node (lf 3440925) (lf 1071939182068891670) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10134560903) (lf 3490135) (lf 129756868476976) (lf 10134560903)) (node (lf 3691421747) (lf 9150548923247225389096) (lf 3691421747) (lf 3691421747)) (node (lf 118211661586583) (lf 9371954913417183887446) (lf 118211661586583) (lf 118211661586583)) (node (lf 140753663525096) (lf 972854494452875272) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 7748434236364146507923) (lf 900812295390167080) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516157) (lf 9150666019036560490540) (lf 516157) (lf 516157)) (node (lf 17114603743) (lf 1130533258238197772) (lf 17114603743) (lf 17114603743)) (node (lf 9372058511608756486326) (lf 1153052355618258952) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 99517413531813) (lf 1116991674574110772) (lf 99517413531813) (lf 99517413531813)) (node (lf 175926223028272) (lf 9371765743541136310324) (lf 175926223028272) (lf 175926223028272)) (node (lf 16040911047) (lf 747687708499165220) (lf 16040911047) (lf 16040911047)) (node (lf 141304358904033) (lf 747678907372978196) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 24741897609229) (lf 1008923970718318659) (lf 24741897609229) (lf 24741897609229)) (node (lf 15906480331) (lf 9372026953419035902006) (lf 15906480331) (lf 15906480331)) (node (lf 132507057823917) (lf 1044943975603830854) (lf 132507057823917) (lf 132507057823917)) (node (lf 3211559) (lf 8781397866791225835556) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11342520453) (lf 3260771) (lf 1044953874094161990) (lf 11342520453)) (node (lf 11363716799950764785700) (lf 9150368781461153497132) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 136903762043081) (lf 9372081032898448162936) (lf 136903762043081) (lf 136903762043081)) (node (lf 139104933028083) (lf 7305586267904576503816) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5838921751) (lf 864785690951942188) (lf 5838921751) (lf 5838921751)) (node (lf 2056383) (lf 7379517380278345973806) (lf 2056383) (lf 2056383)) (node (lf 876645) (lf 891797947900542990) (lf 876645) (lf 876645)) (node (lf 17249018101) (lf 1153030365653811212) (lf 17249018101) (lf 17249018101))) (node (node (lf 88859811120682653817520134) (lf 1135007169977540662) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125358017413252) (lf 7896125296833490157620) (lf 125358017413252) (lf 125358017413252)) (node (lf 108807456308923179341512744) (lf 1098968479434702884) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 9482761497348356702400) (lf 8707908119275567382548) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 130304812884133) (lf 1135030262339436640) (lf 130304812884133) (lf 130304812884133)) (node (lf 130856783495310) (lf 9150548936441364922432) (lf 130856783495310) (lf 130856783495310)) (node (lf 62129856897071) (lf 127551604064336) (lf 62129856897071) (lf 62129856897071)) (node (lf 3178801) (lf 9076689887159191650340) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1089541) (lf 3506491) (lf 91264834207782) (lf 1089541)) (node (lf 91277957943850287122169870) (lf 7527046293573482151976) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16443449555) (lf 9298122893429356281928) (lf 16443449555) (lf 16443449555)) (node (lf 16040911023) (lf 1062977065811017832) (lf 16040911023) (lf 16040911023))) (node (node (lf 13758472331) (lf 3375481) (lf 1071986461069115472) (lf 13758472331)) (node (lf 11437512784544503480342) (lf 7896071249239915102252) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1728715) (lf 1130531058946473992) (lf 1728715) (lf 1728715)) (node (lf 69827109511223) (lf 1153012773199069192) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 156136825651220) (lf 810743601377476654) (lf 156136825651220) (lf 156136825651220)) (node (lf 12953559213) (lf 9298059828740921819182) (lf 12953559213) (lf 12953559213)) (node (lf 7315693605) (lf 1130512368053829652) (lf 7315693605) (lf 7315693605)) (node (lf 114852565098911132447113276) (lf 8560027918612425900046) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 26940786647049) (lf 1135012667535679552) (lf 26940786647049) (lf 26940786647049)) (node (lf 1477224663142154248) (lf 7527136373262611120182) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 9150634525732254580904) (lf 1130537658029604902) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3244301) (lf 1044917583901753366) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1105927) (lf 3293515) (lf 9076861025044543668262) (lf 1105927)) (node (lf 62125695688745) (lf 9371810772940340330536) (lf 62125695688745) (lf 62125695688745)) (node (lf 12617996332616565440534) (lf 8855446073854818779212) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 13577312605488510795824) (lf 140754334613612) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9597722761) (lf 3408255) (lf 9597722761) (lf 9597722761)) (node (lf 12953510057) (lf 9150503889449974857772) (lf 12953510057) (lf 12953510057)) (node (lf 1810637) (lf 1130494775330652172) (lf 1810637) (lf 1810637)) (node (lf 140204310421719) (lf 140746615816200) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1368227) (lf 864790095440904244) (lf 1368227) (lf 1368227)) (node (lf 12953575607) (lf 9298239972726016966702) (lf 12953575607) (lf 12953575607)) (node (lf 7047274535) (lf 1130512368188047382) (lf 7047274535) (lf 7047274535)) (node (lf 9445881521099734106334) (lf 8707908115977032499214) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1044928033423917192) (lf 963882476215304259) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15772262603) (lf 9371864823832450269238) (lf 15772262603) (lf 15772262603)) (node (lf 62129722466349) (lf 138004682096688) (lf 62129722466349) (lf 62129722466349)) (node (lf 3359007) (lf 1062968269382451222) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208351879) (lf 3440987) (lf 1071984262045827120) (lf 11208351879)) (node (lf 12282405043) (lf 9150593959243499175976) (lf 12282405043) (lf 12282405043)) (node (lf 135804116066455) (lf 9298276023513268551766) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986896947) (lf 972855593964519432) (lf 7986896947) (lf 7986896947))) (node (node (lf 3556941843) (lf 1008898681950502947) (lf 3556941843) (lf 3556941843)) (node (lf 516147) (lf 9372080991117006307372) (lf 516147) (lf 516147)) (node (lf 1843297) (lf 1130537656284774412) (lf 1843297) (lf 1843297)) (node (lf 206716307161204) (lf 666609713886167052) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 99517413499013) (lf 1144013269854748707) (lf 99517413499013) (lf 99517413499013)) (node (lf 17248559293) (lf 8265006135112823734324) (lf 17248559293) (lf 17248559293)) (node (lf 15503777959) (lf 891802896575283236) (lf 15503777959) (lf 15503777959)) (node (lf 141304224751841) (lf 1098959680723877908) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 59926672416781) (lf 1117010366271782998) (lf 59926672416781) (lf 59926672416781)) (node (lf 15906480269) (lf 7896107289032050409536) (lf 15906480269) (lf 15906480269)) (node (lf 139104127590605) (lf 1071965573368102982) (lf 139104127590605) (lf 139104127590605)) (node (lf 3375401) (lf 90165322580004) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1138699) (lf 3211625) (lf 9003056051943247773766) (lf 1138699)) (node (lf 12148170901) (lf 7379508371979579588652) (lf 12148170901) (lf 12148170901)) (node (lf 136904298930377) (lf 698136016694919176) (lf 136904298930377) (lf 136904298930377)) (node (lf 139104664576181) (lf 1153003977105915912) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118209782145171) (lf 918828887084392492) (lf 118209782145171) (lf 118209782145171)) (node (lf 1400987) (lf 8855256906177794457646) (lf 1400987) (lf 1400987)) (node (lf 1892581) (lf 118757658837006) (lf 1892581) (lf 1892581)) (node (lf 141303956185305) (lf 1044953870201847820) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 127005338443943) (lf 900825489529700416) (lf 127005338443943) (lf 127005338443943)) (node (lf 12027736542807803314182) (lf 9298077846437966217268) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 136905372803303) (lf 140748495478820) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227907) (lf 738672805482364950) (lf 3227907) (lf 3227907))) (node (node (lf 1062952877763674276) (lf 1117024659922944112) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 62128917192781) (lf 9150593972437638709312) (lf 62128917192781) (lf 62128917192781)) (node (lf 110621361578709332567834670) (lf 130852286480464) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3309875) (lf 1062939679261327396) (lf 3309875) (lf 3309875)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473717) (lf 1044953871812460580) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 1135043456478969976) (lf 1433647) (lf 1433647)) (node (lf 1513271053890756680) (lf 9298276011418640646208) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 140203907735783) (lf 17181139024) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 13624270987) (lf 3162479) (lf 1153056757825585222) (lf 13624270987)) (node (lf 16443154597) (lf 9297969755648862617644) (lf 16443154597) (lf 16443154597)) (node (lf 1007711) (lf 747682759421771784) (lf 1007711) (lf 1007711)) (node (lf 16712114405) (lf 8560027915313891016712) (lf 16712114405) (lf 16712114405))) (node (node (lf 963870385950048390) (lf 1008900885470511148) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575925) (lf 7527136368864564609070) (lf 4362575925) (lf 4362575925)) (node (lf 1990887) (lf 1071941932995690510) (lf 1990887) (lf 1990887)) (node (lf 2056315) (lf 6051198666989325418510) (lf 2056315) (lf 2056315))) (node (node (lf 8486322024707362447522) (lf 963875879145439267) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13490512007) (lf 9298122882434240004148) (lf 13490512007) (lf 13490512007)) (node (lf 136905372803301) (lf 1130512369261789222) (lf 136905372803301) (lf 136905372803301)) (node (lf 3482023) (lf 8707601875600417259542) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483134469) (lf 3473729) (lf 972886382303821862) (lf 2483134469)) (node (lf 131403384938639) (lf 7379481348182792060968) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832836757) (lf 9371954905720602493000) (lf 14832836757) (lf 14832836757)) (node (lf 62129856946257) (lf 1108013062084804712) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1171471) (lf 3187075) (lf 140753998102608) (lf 1171471)) (node (lf 12819292311) (lf 9371810775139363586092) (lf 12819292311) (lf 12819292311)) (node (lf 9224371956932425629850) (lf 1130537656016338952) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 69826975031351) (lf 1098953083654111240) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 157236471513110) (lf 900815587818102830) (lf 157236471513110) (lf 157236471513110)) (node (lf 1564735) (lf 9298077843139431333934) (lf 1564735) (lf 1564735)) (node (lf 15638241445) (lf 1130533258775068692) (lf 15638241445) (lf 15638241445)) (node (lf 9445872513900345131228) (lf 1153011674090078222) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10920940892388331913224) (lf 963880282359513160) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 128107668906183) (lf 7527172402059630149686) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040960235) (lf 108862053597232) (lf 16040960235) (lf 16040960235)) (node (lf 3326223) (lf 891795194960723990) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1543626759) (lf 3211601) (lf 140750776483888) (lf 1543626759)) (node (lf 62126769446953) (lf 9298059825442386935848) (lf 62126769446953) (lf 62126769446953)) (node (lf 119311441748119) (lf 9298239989218691383372) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303419363561) (lf 140754334629998) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1204243) (lf 136350381572163) (lf 1204243) (lf 1204243)) (node (lf 16711590057) (lf 9150548925446248644652) (lf 16711590057) (lf 16711590057)) (node (lf 8523620447) (lf 85221547048972) (lf 8523620447) (lf 8523620447)) (node (lf 140204310192311) (lf 8707908112678497615880) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 24741763391493) (lf 963869287243235380) (lf 24741763391493) (lf 24741763391493)) (node (lf 17114325167) (lf 7084369478396991160372) (lf 17114325167) (lf 17114325167)) (node (lf 7986798631) (lf 1062934734277804054) (lf 7986798631) (lf 7986798631)) (node (lf 141304359002361) (lf 675621311187435540) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 11611234443) (lf 1117004865827602467) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 9371909859828724056118) (lf 1679437) (lf 1679437)) (node (lf 132507057873101) (lf 17181138992) (lf 132507057873101) (lf 132507057873101)) (node (lf 3522847) (lf 1153051257046138902) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7305658333200028598407) (lf 3375457) (lf 140753461166128) (lf 7305658333200028598407)) (node (lf 16308920467) (lf 9372080988917983051816) (lf 16308920467) (lf 16308920467)) (node (lf 9076798002144061472918) (lf 9372026976508780085344) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9224480056519836713138) (lf 666607517010395144) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12147925125) (lf 1134999476013858856) (lf 12147925125) (lf 12147925125)) (node (lf 1564861) (lf 7896017207143898185774) (lf 1564861) (lf 1564861)) (node (lf 193520556802128) (lf 1130485979371716622) (lf 193520556802128) (lf 193520556802128)) (node (lf 136905775554793) (lf 7305649320498383061004) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8412526037914533249156) (lf 918834384642531382) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1679561) (lf 7527172400960118521908) (lf 1679561) (lf 1679561)) (node (lf 57731139051561) (lf 138003206144036) (lf 57731139051561) (lf 57731139051561)) (node (lf 141303956250849) (lf 118757188567060) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 90673421238059478307651596) (lf 1144031964036055126) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14966907023) (lf 9371846814931498893376) (lf 14966907023) (lf 14966907023)) (node (lf 9298240007368016167084) (lf 1130538759688732742) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3440941) (lf 1098968476816900132) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1138823) (lf 3424567) (lf 8707908128071660404772) (lf 1138823)) (node (lf 61026184060967) (lf 1144052854756982908) (lf 61026184060967) (lf 61026184060967)) (node (lf 1761491) (lf 8265060189303468556360) (lf 1761491) (lf 1761491)) (node (lf 140203907735727) (lf 129756868862060) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5167489035) (lf 3457393) (lf 134154915053648) (lf 5167489035)) (node (lf 30239992635415) (lf 8264961094718503436332) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810635) (lf 891797947497889800) (lf 1810635) (lf 1810635)) (node (lf 16980549813) (lf 747672308155727880) (lf 16980549813) (lf 16980549813))) (node (node (lf 18790662164) (lf 1080958476085649452) (lf 18790662164) (lf 18790662164)) (node (lf 4094074925) (lf 9298023799943902789678) (lf 4094074925) (lf 4094074925)) (node (lf 1990819) (lf 1130538755930636302) (lf 1990819) (lf 1990819)) (node (lf 2089211) (lf 8781325797102559870990) (lf 2089211) (lf 2089211))) (node (node (lf 1384489) (lf 1008911876090257472) (lf 1384489) (lf 1384489)) (node (lf 1035945575462789254) (lf 9298167918430513791028) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 128108474212521) (lf 138003206160422) (lf 128108474212521) (lf 128108474212521)) (node (lf 3178761) (lf 747680006884605974) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1122437) (lf 3162439) (lf 1062940778772955174) (lf 1122437)) (node (lf 1071961176664260750) (lf 7896026211044618059816) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 2007261) (lf 9298276015816687157320) (lf 2007261) (lf 2007261)) (node (lf 62129856716849) (lf 1071986464089030764) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11745222795) (lf 3416479) (lf 8781713156148537688168) (lf 11745222795)) (node (lf 16577388695) (lf 8855337969871575646252) (lf 16577388695) (lf 16577388695)) (node (lf 794717) (lf 698136016963354636) (lf 794717) (lf 794717)) (node (lf 136905775538391) (lf 9076689871766028861448) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1835200) (lf 963865983540813870) (lf 1835200) (lf 1835200)) (node (lf 8523358271) (lf 9150548926545760272430) (lf 8523358271) (lf 8523358271)) (node (lf 2007269) (lf 140747891441684) (lf 2007269) (lf 2007269)) (node (lf 9335178535360133824700) (lf 140747018207246) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11342766217) (lf 1080973872671359048) (lf 11342766217) (lf 11342766217)) (node (lf 14564270217) (lf 9298059833138968330294) (lf 14564270217) (lf 14564270217)) (node (lf 16040943787) (lf 14496784432) (lf 16040943787) (lf 16040943787)) (node (lf 3522841) (lf 118757322784790) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4764917767) (lf 3359063) (lf 130849266335792) (lf 4764917767)) (node (lf 11216124835161333678120) (lf 9298077839840896450600) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 119311441649815) (lf 8855446079352376918102) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507124990184) (lf 5460866824533992112136) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 12013707411) (lf 819747502097350696) (lf 12013707411) (lf 12013707411)) (node (lf 136351657132200) (lf 9150593961442522431532) (lf 136351657132200) (lf 136351657132200)) (node (lf 1040479) (lf 1044920335097200652) (lf 1040479) (lf 1040479)) (node (lf 9372063017957968232630) (lf 9076861008551869251592) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 88255274378863047984037892) (lf 1008905279020490804) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441187619047702576) (lf 8264961099116549947444) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638257863) (lf 1130538756467507222) (lf 15638257863) (lf 15638257863)) (node (lf 141304358969585) (lf 7305649324896429572116) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 8633859947400709554314) (lf 1135019264605519939) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12249052440094493458444) (lf 9371954895824997842998) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 130307900154029) (lf 138001997496390) (lf 130307900154029) (lf 130307900154029)) (node (lf 3260709) (lf 972868789983297572) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9740205152082650513412) (lf 3490145) (lf 1098987168514834502) (lf 9740205152082650513412)) (node (lf 64324987412517) (lf 7379481350381815316524) (lf 64324987412517) (lf 64324987412517)) (node (lf 16711885015) (lf 9298276037806919712880) (lf 16711885015) (lf 16711885015)) (node (lf 68727597867061) (lf 6051207670890045292552) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 188423) (lf 810742501865848876) (lf 188423) (lf 188423)) (node (lf 2056381) (lf 9297969756748374245422) (lf 2056381) (lf 2056381)) (node (lf 17248821465) (lf 1130494775464869902) (lf 17248821465) (lf 17248821465)) (node (lf 16712130793) (lf 118756651433996) (lf 16712130793) (lf 16712130793))) (node (node (lf 88858040197222780681601030) (lf 1008906378532118582) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1876173) (lf 9150485879449511854132) (lf 1876173) (lf 1876173)) (node (lf 66527500509225) (lf 1130533259848810532) (lf 66527500509225) (lf 66527500509225)) (node (lf 9482770506747171700960) (lf 140747421122580) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 130303739125925) (lf 1117015860944044067) (lf 130303739125925) (lf 130303739125925)) (node (lf 122059348295822) (lf 9298077853035035983936) (lf 122059348295822) (lf 122059348295822)) (node (lf 9298240007367613317292) (lf 14496522320) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3408175) (lf 972886382169604132) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1335435) (lf 3391803) (lf 9076861023945032040484) (lf 1335435)) (node (lf 61026049777679) (lf 6715389554328785485864) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430134419) (lf 8265105225299742343240) (lf 14430134419) (lf 14430134419)) (node (lf 16040943791) (lf 138005085618292) (lf 16040943791) (lf 16040943791))) (node (node (lf 5167751181) (lf 3162487) (lf 1071984262045827152) (lf 5167751181)) (node (lf 11437512784544503578662) (lf 9371765739143089799212) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1827019) (lf 118757658787848) (lf 1827019) (lf 1827019)) (node (lf 69827109511283) (lf 8560036922513145774088) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1269899) (lf 1135001675037114412) (lf 1269899) (lf 1269899)) (node (lf 8389107757) (lf 8265042160611307880494) (lf 8389107757) (lf 8389107757)) (node (lf 7852597349) (lf 1130494775867523092) (lf 7852597349) (lf 7852597349)) (node (lf 14020088513050675347516) (lf 7305649321597894688782) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 26940786663433) (lf 1116998271643877440) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259986953) (lf 9372062981116543303732) (lf 57729259986953) (lf 57729259986953)) (node (lf 9150666052579048063176) (lf 1130533259983028262) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3326217) (lf 1153012774138593302) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074183301) (lf 3342663) (lf 1071975469710950438) (lf 11074183301)) (node (lf 35737416622125) (lf 8855301938875533361192) (lf 35737416622125) (lf 35737416622125)) (node (lf 1761367) (lf 9150548943038434689100) (lf 1761367) (lf 1761367)) (node (lf 62129454063665) (lf 1108015261108060268) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1433743) (lf 3539325) (lf 9076870070726705397868) (lf 1433743)) (node (lf 12953510069) (lf 7896125292435443646508) (lf 12953510069) (lf 12953510069)) (node (lf 1843421) (lf 738675560435449868) (lf 1843421) (lf 1843421)) (node (lf 136905775440087) (lf 1071931485487497224) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 352291) (lf 1135002774548742190) (lf 352291) (lf 352291)) (node (lf 516143) (lf 9298167915131978907694) (lf 516143) (lf 516143)) (node (lf 7449944167) (lf 747682760361295894) (lf 7449944167) (lf 7449944167)) (node (lf 115457101795695841518534718) (lf 1071934784022380558) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15637749925) (lf 1144024264971190339) (lf 15637749925) (lf 15637749925)) (node (lf 1663051) (lf 8855355989767643299894) (lf 1663051) (lf 1663051)) (node (lf 68726792478797) (lf 129752774836272) (lf 68726792478797) (lf 68726792478797)) (node (lf 3473693) (lf 1107967979624726550) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208302727) (lf 3539287) (lf 130856380121136) (lf 11208302727)) (node (lf 3691405331) (lf 9298122875837170237480) (lf 3691405331) (lf 3691405331)) (node (lf 135804116164759) (lf 9150666042126304673878) (lf 135804116164759) (lf 135804116164759)) (node (lf 1990771) (lf 9002641686692668473352) (lf 1990771) (lf 1990771))) (node (node (lf 1220629) (lf 918826693899681832) (lf 1220629) (lf 1220629)) (node (lf 499763) (lf 9298239971626505338924) (lf 499763) (lf 499763)) (node (lf 1827031) (lf 1071941932861472780) (lf 1827031) (lf 1827031)) (node (lf 2039929) (lf 1153055654153191432) (lf 2039929) (lf 2039929))) (node (node (lf 95119098552453) (lf 1116991671687995444) (lf 95119098552453) (lf 95119098552453)) (node (lf 175926223011888) (lf 7379562419573154644020) (lf 175926223011888) (lf 175926223011888)) (node (lf 16040911015) (lf 1130494776941264932) (lf 16040911015) (lf 16040911015)) (node (lf 141304358904001) (lf 81369229557780) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 59926403964941) (lf 1080981569252753494) (lf 59926403964941) (lf 59926403964941)) (node (lf 13758980237) (lf 9372062982216054931510) (lf 13758980237) (lf 13758980237)) (node (lf 139104396091597) (lf 1130531063107223622) (lf 139104396091597) (lf 139104396091597)) (node (lf 3227943) (lf 9076545771971115532324) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13490004101) (lf 3309923) (lf 1062968272603676742) (lf 13490004101)) (node (lf 11363716799950764785684) (lf 9297942734051098345516) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 15101272265) (lf 129752774959212) (lf 15101272265) (lf 15101272265)) (node (lf 16712114419) (lf 675614716265152520) (lf 16712114419) (lf 16712114419))) (node (node (lf 3691175955) (lf 900814494413422636) (lf 3691175955) (lf 3691175955)) (node (lf 1466539) (lf 7527091332868290822190) (lf 1466539) (lf 1466539)) (node (lf 876647) (lf 1130512367651176462) (lf 876647) (lf 876647)) (node (lf 136905641238745) (lf 118756651696140) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 88859811120685952352403462) (lf 1144014371850010678) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 8265060178308352278580) (lf 1630279) (lf 1630279)) (node (lf 108807751456828358694338600) (lf 1130537657895387172) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3162371) (lf 1153049057888632852) (lf 3162371) (lf 3162371))) (node (node (lf 130303739076749) (lf 1135030259721961539) (lf 130303739076749) (lf 130303739076749)) (node (lf 1071978770662473870) (lf 9298122889031309770816) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 69826572574767) (lf 138004279394384) (lf 69826572574767) (lf 69826572574767)) (node (lf 3211569) (lf 1153030367264423972) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 872488965) (lf 3350935) (lf 118758396264486) (lf 872488965)) (node (lf 96218744414351) (lf 8264916056523206393896) (lf 96218744414351) (lf 96218744414351)) (node (lf 2007251) (lf 9371909869724328706120) (lf 2007251) (lf 2007251)) (node (lf 17114718383) (lf 1130533264412213352) (lf 17114718383) (lf 17114718383))) (node (node (lf 11610988677) (lf 3408249) (lf 1099008059235991632) (lf 11610988677)) (node (lf 12282388647) (lf 8265006130714777223212) (lf 12282388647) (lf 12282388647)) (node (lf 2056403) (lf 1062934733338279944) (lf 2056403) (lf 2056403)) (node (lf 66528440148023) (lf 891787497708060680) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 156136825651212) (lf 819750793317302307) (lf 156136825651212) (lf 156136825651212)) (node (lf 16980123837) (lf 9371846805035894243374) (lf 16980123837) (lf 16980123837)) (node (lf 7852564517) (lf 85222083919892) (lf 7852564517) (lf 7852564517)) (node (lf 141304224719085) (lf 8707601871202370748430) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 57727649128485) (lf 1144019869408149568) (lf 57727649128485) (lf 57727649128485)) (node (lf 12101532530700077023240) (lf 7896071254737473241142) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 9150666052579047833768) (lf 1107976778201088038) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3162383) (lf 1062931982679670806) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1006706695) (lf 3391821) (lf 1153051258119880742) (lf 1006706695)) (node (lf 62126769446959) (lf 7896107275837910876200) (lf 62126769446959) (lf 62126769446959)) (node (lf 12618104422856248672278) (lf 9150593979034708475980) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13577312605488242360368) (lf 1099009161364930670) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1171597) (lf 3441023) (lf 1171597) (lf 1171597)) (node (lf 16711688375) (lf 9298077842039919706156) (lf 16711688375) (lf 16711688375)) (node (lf 2072797) (lf 85221546786828) (lf 2072797) (lf 2072797)) (node (lf 140204310421687) (lf 1044953869933412360) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1400995) (lf 864790088998453300) (lf 1400995) (lf 1400995)) (node (lf 12953575599) (lf 9372026949020989390894) (lf 12953575599) (lf 12953575599)) (node (lf 7986864231) (lf 85222218137622) (lf 7986864231) (lf 7986864231)) (node (lf 9445881521099734106302) (lf 1153049057485979662) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1400875) (lf 1008918477656555596) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 8265105215404137693238) (lf 13758980235) (lf 13758980235)) (node (lf 68726792429645) (lf 134150821412912) (lf 68726792429645) (lf 68726792429645)) (node (lf 3408159) (lf 140751985098774) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355835527) (lf 3473755) (lf 140753058463792) (lf 13355835527)) (node (lf 12148170899) (lf 9298167911833444024360) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571270) (lf 9372062999808240975958) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577896691) (lf 1152999579059339272) (lf 16577896691) (lf 16577896691))) (node (node (lf 172037) (lf 1008898686447255592) (lf 172037) (lf 172037)) (node (lf 516139) (lf 6715425586424339398702) (lf 516139) (lf 516139)) (node (lf 1585320401457348688) (lf 1107970729880502284) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1693419988264583272) (lf 666609716033650700) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 125906229502117) (lf 1144013272338382900) (lf 125906229502117) (lf 125906229502117)) (node (lf 2105537) (lf 8855301945472603127860) (lf 2105537) (lf 2105537)) (node (lf 9076870068535266164902) (lf 1130512369127571492) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141304224751809) (lf 140747420860436) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 59926403915789) (lf 1117010363385823299) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062970472097464460) (lf 8265042170506912530496) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104127590573) (lf 1130534361642156102) (lf 139104127590573) (lf 139104127590573)) (node (lf 3457321) (lf 118758262046756) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1006739467) (lf 3228009) (lf 1153049061244076102) (lf 1006739467)) (node (lf 12685058213) (lf 7527082324569524437036) (lf 12685058213) (lf 12685058213)) (node (lf 1117015867454570696) (lf 1130481580922486792) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16443662517) (lf 738665108900970504) (lf 16443662517) (lf 16443662517))) (node (node (lf 118209782145159) (lf 963864884028997667) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056363) (lf 9150404811357684154414) (lf 2056363) (lf 2056363)) (node (lf 1925349) (lf 138003205963790) (lf 1925349) (lf 1925349)) (node (lf 17249018089) (lf 1062968268711362572) (lf 17249018089) (lf 17249018089))) (node (node (lf 127005875314855) (lf 900825483422752832) (lf 127005875314855) (lf 127005875314855)) (node (lf 98531217821732469624815622) (lf 9371864822732938641460) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789404873) (lf 140754334023716) (lf 132506789404873) (lf 132506789404873)) (node (lf 3293443) (lf 7305649325995941199894) (lf 3293443) (lf 3293443))) (node (node (lf 1062944631225090188) (lf 1117024657037197379) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192777) (lf 9298167925027583557696) (lf 62128917192777) (lf 62128917192777)) (node (lf 13503521126143666995246) (lf 138004682096720) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3326259) (lf 1071946878650286116) (lf 3326259) (lf 3326259)))))))
set_option maxRecDepth 524288 in
private def p37620 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6349248ff8a49f1bfc802524d8f661efa925c1cd060549262a783a7071e113c923d2411f01491609a8547052605d20c6cffd1fda3fe40c68ffaa46f04d42a48174a42b15448b345fda42a3ffa0c6d243031a400c1bdc5452349063691b8fcd008a490c0378797103e223441b86ed055a154409e8361031a081c7ee90050bfa15047ff87390d9e10dc1bd45fd86c20dfc21b86cf0e621ce47ff85a30c5217f291bc045248648dc0375243804248fa920c10b247f10ac7a8523d8042469291dc647200948e61068172a46f1e5c40f8837237d48d64418172a467103c234523189de11fa441c8830fb548be2149000a45b1b5c2289225a44a11fa915c0f506fd48a643287d8a44f1c04802522589de4012911c13502ea483c0b9828d2006081c910c5530e72472c225c50b0c41111e2258447094d487e8de921da31e21ea90dc20f02e548663cb9217903e20dc8de52158e724012233c36106f51196232849508cd484e2078462a423197c2978510a41f0a4c8f94883903e220c2b9520d8a8a10e41bf520b90ca1e52904c05500f5481e2ac920580b20e3a901c5230df21672900c04700fe001a8f9c13523e547fe016805900f547f63eb91fb91321e8a8fcc44f071d47de0058009020147d60048102a3e714f40268174a3e31acc35a8104a3df1c2c263833b0e6647b68648126a3d7135c1c1845ea2470194891512d89b6183439e4109868e44b2082c109002204128f4c6b522c1479e19684c922f947961dd83ee8bdf033407445eb8bde13fc2f551e391661fa644887e8a3c314ec2bb51df8a6605a28eec421094d476e297869285530aa41518302a3b3033408150d589fa13fc310421d843a1c2c86a51d7903e220a8eac52b22254136453882f2379053e099802703be053a825c65f23951b4e387870d0ee51b3e36785070da51896826904f0c4a412a8cbc2e5232e22aa8e9c55b0319474619f9130a39f0a648e6c8bf101f228c40751cb8aa61ce436651c98822199a8e3c8a91125471613e80e8a38704fc0e3801aa3831ce431051a5808a46928dfc549237b0d841be51bb86c201441bf41538a3e054c33991b98f9e22564458894a36f097418151b5827a155c28851b3a1ae1e3a8cec395233946c626983eea35f06bc2ab805703111f2e03787cb11521e428d6c87f0ff322643fc51ab8aea05cc8d4d0d710f5468e45387f4a33b46748d1806ea34f463c42251a586c20df4037882f2347229c3c751a187320e4c648519f838a08a2330c5110e221984253519d86c204d43e9882f02ea1a7c1bf519b875a165a8ccc54b0b31465e45d8814915b0cac1a74783915a1e0c8cac86909c1464e1858350a32322c4450c6dd0f0b1e14450518f914e20ba8c6c133029d1c5e3848716a3171e743e651898d1e1caa8bed17d09c1461e38784d90d8e1d028c2c73f055a08c28c1c33301e2049a8abc32b22ad4606345867b0a2145fe18b85c10e3545f61a9886f10e220a28bdc3410e8545e621f911d0f811cb6260872ca2ef0f0438984db0c261d0c17885b2a2eb1c34395872d0cbe14a42885173827600b42988287036a059a8b8c0070ef71dec3bc516f89c61cd48b6c8b910cd1eb645187aca2d70d1c3a251698a4e06b42cd5167827a0aac0d8818aa2cb18b429b8578a2c714640a75161868a1cfa8afc44d071d457620f842f094d456e1328302a2b312f41ef5157861a0d4a8aac0150205454e453887aa2a3033408347458e1e1d128a7c13b0076006a8a6c40f094d452e25e84a6910f229c4434d079a12341c2535149a28a21f28a3c53300760dd28a2c8a90f95450e13582cc8113045c0445133896a12bc56847bda2661ef28a0c5f1045d1e363de878d10ce138a89fc35f1f4944f6387818d0aae156c3a2513b8ab6062a89cc13d031944de0688100a26b033408051339176219a898c1c5045d44be88f84e2a25b1c3c26d861f0e8544ae09e855d03191e7644c879ca25344a43a58755188d44a661e87491881221644c8884a24f1d342f18a9ea24b1c3439651238aba062a427c8bb109d44863d988688fcb22bc3f2511fa19e21a242ac87110a944763c28852a2370c748825119900a228c3da473f8e1e1cfa88bc66f06261c6288ac56b028a3f82889c5a70bcd444640288a31161443e0e2822a8b4315342cb459f8b3e13f42d0510d86ae22d2885c08b0b6a4412447c5530d991e1e3c3888ea1d70c548755109917222aa87fc31121fd08ce15a82f70465441e09f8141060544160e28200a2070efc25351018e1a0c942f1872e8c7f15ac31f50db8e12436a87fc709096a19bc38c50fda1c60d4287dc8230f6722bc3d950f9a1c60d3a87bc15521eb0c840fd50f3861a0c2455950f19046200e4578802a1df09ec87350ed81ae19a421a50eb896a16ec38d50e984ba439e0e283210605439625a811ca1c7433c41150e18f1a213c21f50df86560ca457a50dd84aa0a6286dc4b50e3143663e490d7914e1f4a415c78906a91e2e3c5882aa1ab1cd446087f191221fc23f6c8bb0fd9434e066801aa1a3103c21a50cf915e22b2866c821219722ec3de50c991861f1643887c4917322ec45c50c7864207f2862c3530f1322e445d882086af1e243dc435586ae0b541aa50c3895e0c2c08e44e789920cb409344e589ce120427250c186520d5285fc5b305fa129a85ec3c107d9) (ReplayFast.packedGroup 6 0x21728d5c135041e18b48d551a9a35215d2961c02f075e4822960c5a721794afe0c692178a76485a95ec28d253144ee1af82d0856704f4159913aa43b48742ba52bb893a11a295ac2ad0de20b42959c13d055a156c0c352ad87760fb2923c13d248d48c63809230a3bb43ec1a6443188624772950c135042e05ca94bc13502e94a5628b922e86fb0d84146837d246d496629d921886fb1f6c40f837c90bb21747ee437d906e0df28e9c061027a0acc8e95251906e0634927c53b2379489e27a8574a24704f489140b98172006a90dc4b709e121767fc922710b93fee2ae85551f9a3ffc741c135243521767fd8ff91d0649247a8885d089e4ad242ecff91ff60e8491248538876122442988a310b949262158ff8a2470aac89151f98a7a48e27fdcff91d0606340d18fed072e3fec37886fb2006400492792509ff73fb40c68e83072e47e40d18ffb1f024924801924f245e494628b86d923c1493e022818d072e487e29d921ea4934a5493e52478ab64962920d22d1f0147e60c68561037a3fec7c082ab23f248fe2278104a3f306342b08ffb1f0206f474191f91fd948b61558104a3f301140c683970a760d841558105086e0dfc41788a70f1e48fc022818d072e068c8ebc02100dd457e91690028f2b21943ca806e9ff74904741488d8f2e475c2ba4459a3ae1e5a223c61f22d506367fd924f031a3a0c22392a11ff5063692492511ff6111c0c68f8100c647e47fc418d831a4924149915f2005114e22c8452831b3fec7ee852503191e8e03191f8831b06347fc442787ce129a0c6c447248e492409a804322be400c2a381750fb6207c446818d07223fec223854f0b2e188c6b18d61071e47e426b84431f02042c7a88427094e0f8c1f08f191ffe08343d1515fa2be3fe2949c06308ba0e3a8afcffb088e457c923c063248d49267e68ffb249e111c7fd81b124c148ee25e8434a2df00e41ba843125712226263916e8f471e8c2ff4447888e493c7fd4447a49200f47f683611ff6111c741805500ae014c7c08fcd1e3204d42a488890a9615347ff9003042e10e414992b291133f742238e831ff606347f681bb072216742908ffd0b3e49240298f1900ae3f3402a8f81007a48ec1068549026a0d8494b8889113220cc3eb929307014a5e2d186290bfd1e8e80286470c924ab2223d249007a00240c683911ff6358c6b08ff90a4a10ac1ba8f51097a106c94b85350aa2152c7e68fff026a3f740cb820f021605cc7c087d700b6226478c87a3015a01fc77483d7088d4a5e7f6818d1ff249240048ffb0a4a0e4420d8375097a10ac7a8803d1ac635842ce8597031e188c0d88fdd1f9a15240858f8100b63c6410692390fa6229c3fa824d088e0f5c1ea92971dd149267fd924f24914ace9598176a5730eec25343f5805e06cc03d43f187e2125c1fa52499fda49247fc479f914e1e7a94ec899111149260c683911ff64a740c683911fba3a0c7fd8525257615447e6854b1ffe10ac7a8819702163e0495c800b0a6a011409a820f02e61f6c40f883724914aee74192471ff606341c885250b3a06c40c780452572002c7e6854906c247dc081828d086e4acc91b52b99ac635841ba84bd08360eec22352b7a3460932223c44724da129a95ac10b1f014ace3ed881f106e0e02942c13525094ac6015807aa55f17fc953c7db103e223292dc20d02e61f5c44c87a3015a01fc953524986c2040c21b8380a48702dc0c4481591762054172418d831a490c02c8e8300c6492292bc54f24b5490e0c68fed2486495c7fc52a781863ba292bc0571f9a014c78c8fdd00aa3e040618ee924ae48fa94ac35f2009495e06480252529490e0c68fed254e3f342a48e8324863f7402d8f19007a065c91c87d3114e1e3c92b806ea55b3ffc2d18ffca47304d40cb9238a4873a0c7c08ff924864a9c7f68fcd007a4944037854906c21e5c3ca881f10ca20dc3ec837f01ea48da955c4d309e14aa632f86caa54f3a0c7fc8061248d4a9629085a70c8617a2951c13d2245226e8fe80ac8d531aa444d87daa54306ec930529f863a07ea0c6c18d1d063fec1d8929d83764a6e017807aa53310dc082529783ba3ff294ac54900a204d41b0820d24021e043bf881f10ca20dc3ec837f252703ec0bb5291815a4a3e8fd8832a51b127424b845ea5170bdc11452898b3214440e68605045d4a1e0608f18a50b05cc12791a3a3461f4a941c2eb045148ee91d8ffea4bf0ec492f5281893a117a938c03524e149fe22882af020949f615782d084fb0a0413e8302a4f70eec1f952798b46170a8fcc54f074e47e293bc509003549d61b08293241a48dc914d229106949ce2908035074649c61ee837487b70f6c1eb84a6a4b7149492d445388a6129a937c4d7094d49b6274847ea2bf15341d3915ea4d715048de5217a42e1f6a934c4db0e89499e27991a4a2cf13bc3ba418d9ff6459c0c652658746166a44dc81f1135498e09e818a912f229c44b52618a9e0e8c92fc5250b39497600180aca2cf459c7e69251832e3f728b3c55122ce49267c092411ff106367fd818d24a249247fc525b8746165a92cc2ad031549262a783a70e0614849245251a4a23f347f6925324af490c7fc5255886e0a3408352519ff6493c7fd8551031a14849285249a492165a929c549234949460d8859924931924802418d9ff6)) (q (ReplayFast.packedGroup 6 0x469c20350118c6e18bc80851539fba44f69148ffea25b083403f854921d53d2e78b8ee700fe3f2c7ed820d00923d2c05680cd23f6041c3eb828d02dd44ae06d8f1b1fbe445c7e751278096445a874d0e91fb93b6e29d857910f621fc8c78849237a100c02583c71db60f2c78f91238a560dd2376c6370c6a403a2c6c58d0dda1bdc33385109e9f125424e83ee9e973f6c78b8fcb1e9e3b9c09a820d0092009403f80ad0f4247ec3eb816f02e60a3427c8107018e45c2783c0db1e9a3c1c7a591179fba152410690e8a20301fc10b90eb815a47f40b950079fde0e4c80350e9906e4b440b950db8aae0622453c48b114d226e44d8176a17f3f6c31b8ff0a00b134c8f25003851a04127a9cf5307263d3a45dd29d0bfd22be2ae838e9153153c1c748a7891e0fba451c5472339054e099815291330d148c248918e96449a3bdc53d0ef5222e09e913c90f31c4c85f4877807e47e243ac043247121c6028927490df0d849064865819e4712431c13322c52186384917e90bf1c348c4485b8a4a466a38ec7090e390536099814c829704cc0a54151826605420bbc13502ed05be09a816e86ff0d841bf4173826a05ca0b8c13502e11cde38587368e671c2c39948598e1243aa416c709222d1c66384871887030d841c0471b8e121c6a39ac70b0e691f1e41687c68f7720b43dd47af905a1eba40dc8711035210e438886e903f21c442147e1903e1f823c0c81f0f011e9e40f87a68f2f207c3cb43b990ca0ee23bfc8650efd20d643288348f4b21943d248419122210241dc89110751f7e44887de900b228c4024819915e20623fdc8af0ff520fe457883e903b22ec40e480b9176202a3bec88b0ef9070e44c81c290932264424479b91521e6a3bbc8a70eed13ee43c84fa909b21dc27d484b90ea13ea244c863091120f642f8488903b2164244481b90c2122240cc85b09111036426840c902f212c20643b9907a0ee2172c81d05c91ffe40c82e48ffb206c17247fb902e0b9212dc7fd04b51f863ff825a8efb1fec12d41c38fc2070a003c77d000d1dde3bb80068eff1dfc00347818f02001a800c04b24d53ffe02892369ffb04ec8ef4ffb827a46ba7fcc7112391053e28e814e9fdb1c3c8964fdd80a246fa396c70d0e593f36387917a9f0315448b440d5822a0352333c7110ccd073e09f81ce8e7b1c3c39e47418e1e1d023a1c70f0e85062609e8188830f04f40c34169827605a20b3c13b02cd058e09d816282cb04ec0b24185827a06122d9c7130b651cae386872a8e531c3439447278e1a1c9a134c14104d1058609d81608e5f1c343974f518632436a159c0610565111e26d84469e3315649494d6380c24852417c345230d10be032912a8753130488040db80960144789404f90ba013c7f680db00964a1a0c6c40f08bd013e42e804f031a1b5c7fc83a9105d063642e804f040a21741d28fcd031a4b34962804f1e32358c22a845b085d358e78c8049031a14f442e804f00aa0e3c6b185551fba13d47ff820d0c5a4abc7fd482f889e4892217c049085e063429e81351fba083441792349ac721740278055071e15547ff818d0a7a3c640248fdd033218b44418ffa9ac313d42ff442f9ac221740c68d630a2e10bc8004205835e448a0ffc1ff05d60812774c48f07e510be017852f06ea10bc20f92b891271844327482f90ba00bc6b0818d1ac618cc3168ffd1ffe14ac1f0914b06e9013e42e882f00ae06bc7fc804f01b60ea494d404f90ba20bc0d78057027a3e0402780471fda3c642ae9242905f3e047e68fdd258a3c640c6819910ba013429e813524b51f6e1d2807a8f7301fc056477b833246aa2fec3a9089a481a06dc18d01b61dec2fe83911ff210a480086d922bd17f67fc8fdd01b606342fe87b88fa7169c2f245fda52a1dec06d86d7031a3fb429d885d257e11441578fcd0d9e06648d585fc8ef7036c36b818d1fda14ec1b0885d1f0249247a880c91ff21dec1c8856f0852400436c9003200a4afc7e681350182030c78c8ee9004a48043bf8fdd10ca1f64964477b9fba3e047fc929501b6063442e877b1f9a4afc3dcd0030db248ba3bdcfed031a066406d86d70a760d84928881f0fb648dc07a837f106a2194440922320091de629d925522a6478206dcff91fba10ac06d8f50831714ac93840db90ba06347f6877b031606642149001252a04d429d8361018603047748f19004a01fc10681730faa49fc45490030ef2196400380db11251dee0c5818d033204d47f6853b06c221747c080c90182030c78c8ee9041a00940b992010ef61f520bac1350a760d848f0887b114e1f4c417922b02e91c8e1a190e8831721747e6805703160e442b8c02f035e01ea1aec7b905ca21c440e418b9f9a06347f6853b248220d443288811ff23f340c692950ae23f7480287010c4621740d78057027a06346b18d610c6618b47fe8fff235e155c110822503160a7c181835d0e46459a920c85d257e400c0c68fed0a760d841bf920d086e490294ad2950319224e4498670a59306348f9828d25914afe02b81af248d488e0c6853b033246ac2ba8fff0c464afc91152d1903e1f6a967c7390d9d495609a83610fa620bc0ba925506fd4b360cc8fdca5970a7c18152c990ba00bc09a818d02e6083c1068fff1e32488c8e586450a020dd405e8423258f0eec1ef52c58182) (q (ReplayFast.packedGroup 6 0x31a0bbc177018e0e44791837700964afc0618f2120263bb42a2807f237a20cc8fd80ad040e3fec1f84f219e46031c0bb83af00960e4429d91bd106647ec0618fdf1dd601fc79080ad2016081c7fd4fd1878e17927bfc4e1103221a2793c4f50bfd3c86025900104224a4278fc2651ff13c760e685109e2b125424e83f29e27126c25283ee8bff08442ff4edb8a0a1792042c5af010a073a0bbc1771e26013c0638edb074a3c5c78a8f1f07623c7278fc3911e3e06647ee9153231e0a3443d8f270af21b5c89d4f1f8c6e18d43178f1d1e3e3c9c79086ff1ef505de0638177075e3f3a0bbc0c70762031c1c88f231fba20dc968854900960ddc7e8820d02ee3dfc07891ae9fa3031c1d78fde9f130d7c7c24f239e46031a7c2c4dd025d3dfe80181769ef7152c29086430b313c9629085989e470ebc1d28fee9e133f748d384009dcf0d141814ee5914e4aaa76dc079018d06ce37592ce820f46f4315921c81f321ec8c78fdc81b7169c90840c78ae2031a06ac0e501a9031e76d8f15020e3d2c78b80c71e1203e4027900d01b60a340d94edb820e03e4063804f03763b6c7728f7b1f92220c0618ee300fe012c0798467106647ec42480ad047a46247fa4ee59db6013c07c810703763d2c7ee883310920fc42a585251fea166c1e3862308053b6e0838f4b1f963f6c10680c71efe011c02780f90376030c773807f201a02b43cf88450806188c7fb86ff0b3d06ce07980f11751041e07c80c7020e3c247898f1d1e2a06644418107018e3c4c07c8f1d1e2a06cc02748bb81ea0dfa0d9c1990c6e14f4784807500e206cc78b8fdd106320cc8c7884910f63e220d9c1990a7a0134903917f1e4a3c84907820f0ef61f5c27a88ba820f03e4063804f03663b6c06191af008e220c08388311fa23b8c7e4853b00fe18dc8de883323f62124056840301e608d41e383cb18322aac0178fd30baa0dd2418c361008e04d48cd8fdd106220dc07880ed25a205dc10680a91dca45c40128f4d08563f7a76dc1b301f2031c02791af008e063c03a80c31db63c8c2338833231e212443d8f851fa23f2429d86371f13100c2ba83c7237d3e1607891529e47011c21c912b1e463f447eb8fc90a761bc431b91bd08fe20cc26e91849e4703ec8a94edb9fe23f2c7ed8ee70a7a401a0d9c05903664a6a441c0f3147d06ce02c838f0a6a45fc07c80c7009e063c0d9888301863f9480892310ca603cc60c4883831e013c06380f900b245fc1c785350366011c27e802f06ea0f1c0618fe52022100c42290d71f9e0fd6106817283673e147bd8f890092085c31581730fae435c94e887b244e17fa07cc04f01f206cc7898057115e0fd48bd41b3818e03e478481b3009e01344418f4b1e2e15242928ff5078e3b6c38191c908fe167c79284dd0c4610e41c091a708093b6e06380f91e12013c0d981bb110745ec78e8059240e45fc29e802f08523c94790807b1e460a4c36c862b031e145c44191f281f303e42b8c0570ae103e60d980c701f23b6c381847f025a0b4c8b382d091371524106889aa2cf0974214852508564724145916385ce0ad2875d163015940361e38ff5805e3d4e29283749db706ec07ccff50366031c0278edb008e43ac09a919b238a030c8069167020e01fc1068361015a47ec41987d7070205dc07c8007004a10ac7a951c5a336013c0638edb008e030c8069167200f01fc803519b8a7a15247f850eb9f960e4c7e8500d9dda0e4c7734ff580b24a6c0d9805922fe0e3c27e8ff4a00f08348754ff5805e0dd41dd83f309a611fc7c1c2c9025d06ce02781b31f063c6a0d9c02f00ae22bc03d81b3200d3e0e02780c72336401c7c185250376011c0618fdf1dd601fc8e48ff51f9e40342a4820d087202b494783809feb14948e480471f9608348e28ff50526226a8e4c54d0dde16728e2c5350a8e16743778ff4a33700bc02c838f00f614d40c780c3233546fe2898374a35f3dec0248f7f1f0a3df40cc9116a357191c2cb46e78a9a1b9c954519d827a006a8b1d1fb000d457e1ba857b8a5e10d22bcc57b09e615e2880c52b258d42fe3538f8a9e9701644544f079aba357c2534edb9f0a0e4c7bf4233868608ca06dc0db1e26454c7ee8549106620dc42492d1080608f40bb40c780aa031c0058102820f3fc47e581991fb5031e02a807b03760154034804f00f6030c8ce9101035e063c7a580c722be041c26e86d708fe44aa063cfc9018e454c783828d22a1041e0838f1d0c6e3b6a083c0db217e445c76d8fd0818f036c1b08f151f923b9409a8fdd22a601fc0128837051a1e040638106a203063c075804f071e22bc8bf85351fca4044880916309de04b43298c1917c20444266832d0f52432c09351019f9e440478d5189878e100a880c18f23123f9678a8fc91fca3b940249100a33b015403d818f0186013c8ce81af22f6459c7a5839301b63f448968eeca33b0154061807b031e22bc1c78535233613f48bf916309d20fcc1dd8374a3373f7c78d8fcf2313012410681730fae47ec056807f1dd5457e8c48f1d1e2e3c4c31b915f1fb9462685f8407108a435c8c791891fe23f747e85189a30e3f2c06d924ea30f0124106853d02e542fe85f86371fa2400c8a951859092101a8bfc555071d45ee78e83931e2d45a636c8572a2cf3f6c1c98fe0a2c711fc1608104a2bf) (ReplayFast.packedGroup 6 0x1e448a290b9202e00e492188631e0a074444d8ecf034603a400a90a1014a18dc1b38a42a1734a5444d8ecf1e8200fc83181cf1f8a0894144803720250a2685c851711363b3c0d1826b24de1e448a291fd02a20a228fec89b23fa3b3a937c89b1d9e01bc8fec023051347f480b4225851200e407481cf00fa155c71c8e370022033c0c4822504420c0c144835b05a61bd485d41cf80fa073c9499080839f226c76783970a763d0401f92192521058644d8ecf1e8200fc3118161031e073c94d908109fe49ba94ed23d1ef14a6e03e92939c7238dc03290ad074222bc1f0842323354a460c7889b1d9e01bc011926f8352405a921c519240d073e0e7807c82c33d04831807d02c2073e85986472175058644d8ecf0346188c03e8557007e38e471b8161030e4a8c931822504424204008800909fe405c0e7830304f609a4280816682c3226c76781a30c4601f43088160a16f208c1a841f38ff209320e7c89b1d9e00fc27f901703e6073c78244ff8a760e5c27f4161853e0a9403e855711363b3c01f8189001e00240329081072e14ec0b0901709ff008c28c888c82c338e471b8161039e3c140f9926e839f14ec44d8ecf072e490a0b0c16102ca09fc27f81cf060510b6011806e80fb42dc90a807d21664a6c9489017085a146429b9292885b4a747e2889b1d9e2204905842ca357146429b862d2356481a964c01f007e01ba948d2c90f1e435c85b921511363b3c948903d00863a0c831529180fa42cc85b92912592482c440929b216e01f48598537242a15d42898517007642e414381a902cd4b2694e8fc511363b3c216c42d007a010c022903d210242b4962c44f074222ba216d29b11363b3c2168f05003e4aa690a806ea53b4a6c44d8ecf085a3c1400f9215008201bc954901700fa42cc2168f05214200ec44d8ecf216e485494d8041253a145c85c85130f1e435c14381670352418c741903ca553226c7678041253610b478290b700fa42cc90a851921424a7600f85370c562236446806ea53701f4859929591364a5476744438892110c253442d80fa42cc44d8ecf085a4a561cc90a0a52715d4948c62b21413c9e90a889b00de3b3a216c42d242a226c76780bf1e8200fc03780bf1e8242dc03e90b30a6e48543c7920b110e2204831862d1e4e15d2947c2171fad4a1e1f183e7086149be0f68302885b428403e90b311363b3c011901700423de421990b90a2e10b484090b70a6e4854315857510fe212420183c7228e0e848565255850a03a2216d0b700fa42cc29b921511363b3c1bb8045234a00740108f79214218ac08388310a2e10b41da41078a6e041a03ec89b1d9e4a1c840921d216e4a1c8409063242a01f4791903c80fb42dc94390810a82226c767807d242a38e471b805d2256405c01191a4a25700ec89552518a3e481a895c1ad225549062929226884f0f8c2134e838a863a0a03ed063242a42dc44d8ecf1e8200fc108926f251e435c8c7879f24a240f42a881b1015a01f403f8f0524aa420403292a303120a9411781c5252200c405283c7214218bc920806f080621243c952919e82226c76790b720c64a3c86b9251207a358c91a528fa4de226c767803f242a1e3c037922321024a1e91792759ef249c621590aca4df226c767801d0046008480b8f7924d706dc293925b850a059a92ad223200149462a188748de7148c3798596a473150c00f9238a4931504921c01f2349490644d8ecf07220e5484090ad24c2019423788a8a473085c0379237a36605ca914c5412349485690a92292166226c7679063032e067481e90171ac600dc91acfe51f8948c62a78703074e1672917c89b1d9e042c7e287a3215948ae90e9080a3fb226c8fe8ecea453226c76781a320c5489e1d18374a44b15740c4521591363b3c90a9017033a418a911c89b1d9e48761ca90a0a42b226c7679215207a065c8315215831e226c7679063034642cc2938d6302ce3f148fec2851fcb042c7bc41f384fe07ca44dc0c31136063c0d7903d20c63f947e2804d037642cc29e81b5202e3c1401381d910c61f2486b83f51e8205cc10790b7228a21f48fe83e921024284896c637072615d244dcf05215a226c896802f075e01ea896d063007a016402b8053210240f48968f409137418c78290ad005e0ebc03d803d00b2015c0299081207a3d040c8819900fe405c859889b0a4e1c0c2cf828d0b3a0b442a5835f0ca11e663bb879901313f9678290ad1fca4b0a906c84908053f96831818f036a06ec0d79017216640f428c81d90a7a481c3e487cd228a435c3fc887d230e3d0485086370aea09341c98fe4a00f01248035207804e07648c6442d885a42e2900c437070147f68568517085242e28fcc53102cd46b612691ad0af1477e016807aa38b0c8488251bf80ae01ea8d7c52702c946ae8a2887d0ae9466e207926ea31312f4963518580a21524741517b81f215d28b3c049041a14f494241f383e6058289dc54b23553f961078fe5210144ae2a8852724c606240b3872302c9404e2998166a0230bc410040078f3a001a806c53302c9402e01681609fef135c93d4ff189ae117a7f2c3e9216d3f5e29e819b02e53c8e2a48051041e43a2790c55d016e0622418c53b072620c48de4f1b844e155c89c4177844e436a063c1771e360ebc0634eed8556498a0bbc1770762)))) (q (q (ReplayFast.packedGroup 6 0x6c28785030a121434464890d06ea01e40ad5381822a045c8a7537fa36601ba9bec32d06a14dee08a811711f6006a9bcd3790322067464353799aaa065c6415377a6ee067c0cc8d54a6ef35a40c88d90a6eb0bb417e820126d6045408b8cd31b2a006c09d85031ada07640c888c926e237642a48cd3027635b40ec88c9004e140c9b983750722469403c8c9ea6e7129424983dea6e31294249936f07be0dd29b7c3a5074606f29b6c07903794dae08a811723394da629d91a4a6cf045408b88eb00354d960ed8cb6a6c703cc092485f897e0c8c42f5361850e058a2e9c097023d056e2ca81bd0276006c0ad85108b8f171c2e98510a6bf0ca414a8351101e20929aec7130b5a129a9adc13f027a08a29acc4af24554d5e0bf81bca6ab072c117467d8cfa1a342885353898e47f48b684e0a6a313142638bf8a3fb0cd48fe534fa24213829a6c49d092e118a16cc12903d71ef427041e583d60b640f2534b9172432c19d931b025217c405383f6a577135c95d83f6a3df103c26b838308da47ac230869501d647ba9a4c17904594d1e05a838d07e14b8638492e0a66f0c2411b9336a68b3a24807819b1fa54d0e30f822ca6830d1c118c6b309b21d02116c23105e208b299fc0b70c2208ba99ec74f0d663fb299dc6b3088d4ce602f838ea66f07040f353358eaa4cce307932ea5c34b8438d53318f161222997c3470e854bf634e8b9a8e2f19bc18b85bb0e2e22c445988050fd24bf2996c7890e65061e2ad8186a65712b44165329871a4792993c31f22494c9602e8184a647025c0f35321838205b410d531fa5460fc298ec5f726370cec2678734a633095414a53178ad6090c82f531589b23f32989c30f028a09e2988c52d02c94c3e25a85bb25f61c6a225c50708954c36258871aa22b090c88a530b82f606041675191a3223d42984c6dd243a1cca8a0c0a722814c1e26d8fcca60b3fac83293038a5a058a980c6b50e814bfe3fd880d05291fce3e287f2843305b410c52fd848605140f182e304e94bee0e088ab11661fb43f487870436078c0ca863a82431fac1ab81208fcf1f9c13c51fd898e47f297cc1c10472079a430c4b110c11f9e40287e6a5ef184405b83f2a5eb1d74342872aa5e717c439a52f1878602c404452ef8d7e1b14976c5d50b921442949c4cb25254bae1978732a59b12ec19284d50e960d1489287410e8617349665295864a4a52972c09f25c94ba60e280b70c3e0d1c11752e78bee1cd2972c09b00354b6e34192daa5c7125c1ef52e1903622d287cd0f90e314b7e2679214869f0d3c96ed0e30e354b6e192875d25b312ec395481f903e0f3296bc56b0dc1444618991110e314b5614c92d3901e1f0294ac4bb25294b3e2ab8186a59b154c8ba52a991721cd2810c19320414a760c080b304514a6e3c588a4a52b1d8493252938d361cca948c52d02cd49d618c84b50b6a1c6a938c40f08c149be1c58510852f05b414b4ecf8a023b3a935c7f1102149962ec9124a3c716ec42c91e303c51ff612a816d0ffa1fc410d523d86761ccc91ad0c9025148be45c8732a457038408e5111a22209da911c28b05ee07f290ec785117d107620e84a6a4331a9c3995215866a47f634e8732a287095440a50d384de07a2850c551030d40f681e810c90ab2154461481f903e22d2840c53102c540f63d987aa9ef307ec0e485e49e9710d4793c03922453b3e28585e49c7305e4114489b8a4e058a289c527005a05921f5c3ab1e9505d6292926482c3016c869407d82c201f444d8ecf1c7238dc1f583e502ea00842188f7882eb05d403e816107d2420444d8ecf21420e5428992a882eb01f40b083e92102226c76790a1072a3c9c0ba878f231e3f740d8903ca177016c85cc0cd229d42ce3e592068a2701f40b0889b0a263b3a793c16100fa226c7678f270a2701142894f2782c201f4289889b1d9e3c9c01092749e4f226c76790b3072e14ec90c8f26a15b1b5c2bc501780ba3c6a7e2c0230f96490a0bac16100fa0fa40ba437d8a7a146431b857482eb420403e816102ee40f42a48fc511363b3c0ba901700460df2831c4d50e813f160b0807d07d2488c840417582c201f444d8ecf02ea0fa4915417580fa05840ba851387d242020bac89b1d9e05d47bc802100fa05840bb903d0a920df690a91a482eb05d477690b282eb01f40b08177207a152444d8ecf242a05d4142929c82eb05d47e2807d02c205dc81e854911363b3c02192150a66059c1be91f682eb226c767807d02c205dc81e8043242a042c7bc803702ce144c0ba86d705a60d7c85d417780ba05da0b0d27102c13f96293919882c33de40b090ac9e83450c0a8416191363b3c0858f412166226c7678161207a066c94a853d247a420403e8fc500c6113c1d0917e9e83226c767802102c240f47a0803f1fca405c0c9922f2102152483183f50fb2482c90e806e9fcb418c0db852700fa152c44d8ecf0042058481e8f41007e065c9179081215a152438188750b3a3c163ec83910f29058644d8ecf02c242cc6b18fc524e23f92776c03724d50a2601980c4839f0624391926282c3073c03e8557044a226c7679235039e01f42ab8161044b01847764161a52a073c44d8ecf1e82418c01f8fc5044a0a240b0801d0046404c80b416191363b3c7a0803f20c605840e792951f8a089414481a300de) (q (ReplayFast.packedGroup 6 0x45c09d801b006e32c408593ada6e632d29d5c115022e453c9d54e33803e38ca9d5ccb7198613fe02284fea753129424d83eca74f01443bd53a5833e490a9d1cc79272e056c17e811505da045c8a781fb190607640cf91ab1946169c9d1864519554e8e2958115022e17a46498637155e24349d0c36900354e7e01c85ee9a1b068c66f8d791f8a46ac022803f1c8637941f48d0c9b3f4e7c2ab85531b3d4e7e721855b1b314e762d391b4a6e704549b9539b82ba07ea9cbd3971b5d4e660c781a124b635629cbcdc7272b13bc9c3c35f025d20d637b8834a70b1a0c39553658b2e1a0c37f872aa4ef045408b9276a6c314142f6458d8c86169c2cb858d0b3536fe1ca91a4906b1bf439543818fb220d41c04189875a1c0c2ce415b82b606246d7803b007232fc6db8d5903be346417682fd0402129424982f907be36ac1e584291b7e0a2c1388a7ea513029c789490f89360fba0c4c189121e056a719c1a326d1243e00e803b005e00e49b28d6d193e34940ce890f1c1e042c6a38e331c3a218c3e490d7022a47dc081828d089e0aac6ec8fff1b2938ce00e810b1a8e1e8c6ec804500de0e546fc490f833a1e448a2918d0a3e38cc2148e0e8313056c017890f0312325a700c07f0131243e17682fd0402056c48781891c0207742528493005e0f7c649863507962aec062938525122aa41f48c8f0726326c3238caaa51314741d683a11936323c0cf853b225a45240a74e01805e31e237bc5230dee165a0c4ce010312330c0349389121d0626700890f02b600749ca888d199e152c0c49289072a331a944c01d008a01bc3c89145270232dc28e93868313333c0ad800d05da0bf410082f3031e065c0ce8cbb196e4d840c492630a4e058c28582bb25114e5600e888d199e331c1ca9395031e065c0bb8cbaa72b011403791a50f2213cc2a49145197605dc0d69387a6ca463465b488d808a18cc28a81a3072e14ec4464e0180d2243c9c38e0107964e4e6e5938987d20312700d387094a124c1ef8e0100d2243c0ad82ed05fa0804062938903ba4e3c9c6c39907d237529c3c4a509260f7c70081dd02b60bb417e8201270e4e341ca938f86da2aa29c6c045022a045c6f98633034613fc8a7804ea70f01141e58df3007618cc0d184ff009d38060ee890f02b6007417682fd0402129424982f9270e050c099851d033a481c3e4938d07be4e3c1b0804521660e5470080390516347c1388a7f011e03643bb538fa71a152c03480c507d24e3c3238de8a71f4e3c42d86fd1bd14e3e24984a1271d4e360ce851d240e1f343ce81dd003a4e3404c800521660e442918069018a0fa49c886f72276381c1ca8de8a72337441ca8deca71b0f2c2148deca7130fa46e55387921e4e1c0db81dd05da0bf4100938927194e3e01c8434a71b129424983df009e18d455d86471af94e1e9c381dd00d2243c17682fd04024e049bc8d7d0c8e288431a804ea70f06c4487817700d203129b0c2f9094232dc66785270aa2491c28893610ccd243e17e82f3121e02dc1175385807600bc64153758072344c8cec115021634cc1558100921f056c9c0936526ea18a49c2890f190646749c3904d1aa94e1e9c09385121e4674641815b26ea18a400e9387271a44e216cc4c905b14e3664182ab1a66042c9c5c0391a254e261e5804ea70f14d42ae85511aba35a40228515072e22328cecc83031e4de40d181890aa235a2487d3852702243c0c79379033a067c0c485511935243e28e919d270a056c9c093750c52168c9b2814f0f9a22142e183cb192646740ad938126ea168c9b286290a3a053c3e688850b860f2c3fc87d1049a083c6c4813326ca056c00e82ed05fa0804252849b0072347c1f6855d03124e1c047890f07220e8c8d58df2921f243c55780d900d61dfa9c3c1b10c9d46769c2815b27024dd43149365003a32dc63c851d033a46343e490d7233a4e1c65d80431d054e1e3148cb70a3a00740ce918d228a21f49c381b1199d4e1e29b8575072e330c6658039258a468e658810b1969467617682fd0402467451091a319754e16017815aa70708441265375805e00e46518d29094a045424d810b1c26352c1f69373889e040a9b8c5510311468e0c485510c9d46761078197142541361078543008609348d1817282b7045408b914f02b60bb417e8201022a0bcc08b904d26e64dc48ce822aa6e34d9408a811726ce4dc49ba8e2f041e46746ca5375a6ce4dec08a8117079637f4107919d1b114dc69b38115022e335c107919d19754d969b8936519a54dc60ec81dd1ad94dae9b58211041a36629b5c4a50936124c2508ced1a0f083c683504d85da0bf410084a5092636dc8268cbe82b70bb417e8201094a124c0ad8db7197e4e04826c3df1ab2077c9bd83cb1b55056e08a8117229e0bcc17682fd04024dac0ad822926ea045408b9371209a006a9b8ccbb195e32dc10681db26cd41369ba81dd05da0bf4100937502b64dac82688c90a06129424d937107dd41369b584a509264e0c1ef904ca707063c9c1415ba6ea0bb417e820126d6129424983df02b6063c8269383997606440cc8cb7235e333a826c115022e07749bd83cb229e36240c8804e82b70fa408a811702b607749bd83cb229e36246e5801b009e15240288503029e0dd43e483912099056e08a8117198e18d49c08cb703b6) (ReplayFast.packedGroup 6 0x143447581d9011a35746aa8ce900920fcc05687a50fb235e46aa9377230e35a265bc041195f045408b8cae82ef010408a811702ee32be017801a82ef056c24d84a50082328c17982fd045226bc6618d0d196e4e5c65d8191195e08341f985a702ee0bb40fd84930a06232c03c917f1a6e333c6bcc64324ae179c3108d618d061d1c3954d378c6e459c665834b08d604ba699c6110455243e2528377121d34360208115022e3432694c0c10081328e0208115022e328c686c13b005a006a651cd89198e01049cb82fd05da0bcc0fd804f03b20644060822919f20834509807526cd26be1bb8041110f129424d86e981820fba1b4c115022e232400d4177808200bc93b417586ee4ea2020c041192605d46e580450dd24e5c66389af1946129424d83ed07de0da46728d8902ee06b40c78887009d0da60ba804119264e5c4d78ca302b60bf408a82ed022e0e449c88369229e07ea672c19724a51ba608a8117229e33f2020c041078e4e5c4d781751946056c25282fd022a0bb424d8117229e07ec6724041822a045c02086e9229e320a0d6c1ad02ed1e6e3cd8098906b02dc06246e982ea129424d83ed05da0bf40a181fb272e056c4d78175194614842d386430a964a942f3836705da124c9b243698a421ba2020c15b272e26bc0ba8ca30a420bf408a82ed022e01041c883952722453c0fd83691bba1ba62d386430a96179c41a859686d3129424d85f107d901069cb89af02ea328c08a81170082330c1b4819d0dd10da608a811706d21ba68a78cb686d301140ad8521272e0bf41768143004607ec037878f0f26463c4248d1b19ae169c32192a50bce0da47ee8cba808301049cb86e9033a0bb417e814303f63434694938f26f534a617682fd028607ec9cb815b135e05d46518521022a045c1b8801b027a143447b85950bce34a40ce801f1b0a37a4021871f2166147c6f04d29833a007c02288869a1b045408b88c9143a4e8450d46e9a72e26bc0ba8ca302b6129417e811505da126c24984a1022e4e040fd8f070dd24de409e919d2716006a374c045003e1484924806f1ae21e3c2d38643254a463c6864041a72e26bc0ba8ca303b201043c7918f27021ba268dc62f08051ba6252849b0926128478380450dd206c46b192471a6621bc6bc4d0d8bce0da4374cfdd1aa90da62a5811505da124c17c84a1022e04f48da801b06d21ba42cb4ce5a54a0fb2020d397135e05d46518ce5008a010c0208d851ac634ea672d39703b2007c4d78175194601bc0cb8ce51b0a35746b18eed1a76042c68d4ce5a72e090c0cb81d9135e05d4651815b022a045c2018845231e46f429a8541229e35546728d709947333c64d8df31baa01141ca801f022a045c8a78d69033a221e93390b282eb26bc44381751936045c08a813d003600e4690810b1a864b147054175822e0454443813d0036056c17e82ed05f212842908ca30b4e190c8da8175035a07ec2f485e706d2495c45786af0cea199a0bac6430aba05d2672c13d03623432651c88705fa0bcc0d892251e4208ba63cc4cf2479221e9cb8115022e339463c8c93190e34a49c48ca3041e150c317914f1906009c0ec824d0fee1fd48a288871ac24632694d397022a045c8a793789a1b148417c84a10b4e3dec28886f90dde199a672c15b1a1a14849cb8ce5031e065c9188d8c9a2b01bc8d98e8299cb33946868ccb08561e8c8d14ce59a1a33946c6842b0f4634540858d3699cb34a41c88d0d0a9e4e241c78da31c2610ac3d18ce49b47010c17682fd022e04548a781fb003e4e5c17985f1041e150c741822b0faa1f5c8a287f91b4618bc942824d06960764097846b1ac9368e08b8115229e013c0ec814b26ce038401c8d1e8dd319d433386e90e5534a69cb8d0d0a9e056c17e811505da045c8a783a303f64e2469480431b4534a608b8115229e14846948da39b1236646aa862f03b22abc3248da29a53007c037879310921e3c86b8791228a045c08a914f026a3a0c6b881d92166052c47c88f70a3e006c71f80390df234a42cb80dd0c4645c404784031bf934364d79397199e326c6f98d911a1a4e247104d0d8086065c08a81170c5e083c74187d70ff209340ec914f1ad120d61768493106933f6011801f196d26be67e89af1a1a324c1c99389191d34364d78cfd07320e5c9c94cfd822a045c8a789af272e33f463c8ca3190618b40ec819f24861f3464b87f904a20d2c09784ef195533f608a811703460e641cb8ded198e37f40278dcb0c5a076492187cd0ff209341078d89027a4b1400d8d3f0072042c68f4ce59a52042c6a549afa72e4e8c0d189af1996331c31b8d0c935f045408b914f272e4e8c7198f1b135e339467e49afa72e4e8c7198f1b1f8a068c2b08115022e35940278637074226bc521801b26ea06f27e2d3972746068c9d5801f275a4e049b48f1b8346129424d849309423c1c7e291ab008600fc0208ddd1b0a33d469d82ab1e354eb69d193972756045408b93ad19fa453c6b24cfd83463f148d5803f1c260fa467e53ad82b64e5c9d193ab0ac24eb49ca8652a75f142c2f653ad99ca045408b8645229e35f2672c1a31f8a46ac01f804126e6352c1f48ce4a757188c0d18ccb1a1b4eac9d78cb70a32008c9d6920b110215d429b85390742335c686844d22fd4eb6037804127594ebe0d193ab022a))) (q (ReplayFast.packedGroup 6 0x56c08b8da7008a331c0378791228a336c1ee80350149336e1fb815b03a207dc4318d58998f045c6634cd787ee4da2667c1d1014932ee08b8cbb19d1331e00e80231ab232ee1ee81f701491e761fb80411a3234e402e879d1a7e331c65d8d8524923662663c3f7008234e402e879d1a3234fc6638ccf003e008465f8cc319ae32c49d385170866336a667c53d008200f41fb806f0f1e435c7eb8ccf041e46946d34ccf808200f41fb853d00de1e3c86b9297051a463c179805b093637746a58e1310e20dfc72184370de21b3c9ca8742998f010401e8db3199e3644710801f1a291e760208d3900ba346466f879d1b6637546678d91196b007c672479d9a3234e466f8041007a0fdc3ce87d9241601bc00f8021196210ac665479d87ee346469c879d19be351c0ad85a70082016c02e803d00260bb42498d950a7646948de801f106614ac65f8cc7196a212431b85531aba45d47e884029b2b0fdc68c8d391a8e056c020805b00ba361469d920f1bca154c6ae8de89a8f02cc0204cdf9c7e37cc1cb8dca996b333c65a8cbb19be0e5c438479d808200246a3801f0f39351e0208d191a7201740ad86451bd236546d98d4719ca36426dbc49b05e60be425086670e3e1d026cac53b072e0fdc8d24d5d8b4e1ce4322862081b7036c7124d3f9a7e0e5c6a3c3951be534fe6ea83991b9534e668c8f129a43150c7418173042e33c268cc0690082320e02f80c481ef33e469f8cc71b12320c00f807f041a03da641c06f25921e72204d12f0e350fde0ad818f1a8e10246ae8c83193e0104032818f1a8e10246418c9f0082357402e83f69907320c6d981a11ab1320e0d1819d1ad10fde20484a5093634641fb44099a8e10240c789af1916326c64f819f190534666a3818f1aba155c1128d19034606746a18d690a5a327c020800902ce0a140858d209a33351c0c78d391b6606846ac852d193e01040049399021634626a3c18f1a8e327c6b04d6d8576041264fc033193d351e204818f1a6e15446a381771955351e2048d37031e351c2a88d7d02ef14840bb4d478aa214840c7819d1b8e05de37f81769a6f4de46c08d590326322a692c3dd0149334e6828cd3193534166828d91032635a2682c19b03423552669cc87032a320a64fc52d03ee059263bc3ab0766117a513c1830569023608a8117011922ee08a81170a1a006a204c40909f3030c0204409894a126c127c0531a6d03de07b878e82df43648c6415b9bf205bc0ad80c319a505be64f8d47022e056c669803505fa22ec17681fd014a0f1c6b68db7033a13e4682803f004631dc03787910f1e1e4c8a290d70ff221245138dd91a4a102470e8d9507ea0834279816f049e09340a8825506120ca40e98815095e1ec408f4e1d822a045c09e80650035383e1d1913a9a4b188c31b8e1d1c761bfc92b4a27917635b40118db7033a13e4682803f00de1e3c8c79117234a40042338d950a8a38bc21b8e371c760ab40d947cb8f96463245dc115022e453c0ad8cd311764a2405f8d049177017c6828059193e00f478c88bb1b2a0bf41798d251b6e08a41068197144e0e847074d259a0a3c6445d8d9502b6334c019818f036e38746db820d10ee18dc3eb87d90ff2482c126806f03a200847fe82851a493c6678d8c9f1a8f459c7078d4708563c6278dd3810722056c669803300b237641c98e1d037246bc0518ff49177129424d88bb00ba467278cc10b1a4922ee0ad8cd3006604ec08a8117003513e60ad80bf19a5056e0458f191a0a3f148d98f1b193e13e478d8c9f1e323414045815b003e010c037878f231e435c02f805b1bb2351c2a488bb1ffd46ce6ca805d00813f1678d8c9f01163f128d1c19300dd3c6e78c8d0501163c6a78cc4a501163c6464f849b014e0fbc02c815a9e33029c252808b09363c64020919d80ca0fba859c0610556061278ccd9509f2022c78c8fc5894a124c1ef83950732376470e8525244e00240ad4f1980fe00fc6ca8f191a8e007c964878f01ee08346db4f199b2a00fc7e2916725921e3c8c78fdd1bb23c6486b9297051a42ca78cc53d0a8e387471b83a31e31459e1ca83991bb238743d18e0ea1671e3c8c781151fba376403181009f8b365427cc1971b6d03de09a90d702e605bc27c80f70eed3c8626781289e37014c0ad4e3f872a4e32719c515033615d2715c4b506321c6a6f0d0cd06a1368e03292249af3208c1a64d61894a126c0208d611a6e03126b0c0b5008135766ae8d81034636426aec197033636ca69bc05907dd34a626792df2192460a688c0b5018934361068a12996f007c4464caf872a49224d7c041135e02d463e4ca3841e4adc741458d8a42004c17c84a10a9616324d7c0a7018923de0ee86330499224614384348f3b04540108cfd24aa32c2046c50300350106020808d027a32ba1b4d3a503e707cc3e641778c921662046cd29135e0bb417e8d0d03f6328c020939702b60bcc1148177011a4dac65b93771a6e009c0ec8d5d274a1f343ce852b005e0da403c8375078e380467a802f24ee32bc29583a511ee22443228d109abb34041068d909123169c2f38621121a18dc11f83ff112238aa69bcd55041a33a265bc5a7094a0bb424d84930a42190c2a585e70c420fbc6b09256811b4e5c0bb82f305fa08a44d782ed1a1a07ec0ad84a50936124c65b85030a12) (q (ReplayFast.packedGroup 6 0x9ec1014df98d7e14426f2c32921f937763c583509bb30cb40944dd58c1e19326e5c0fb1b8713340934c8386420554641828a9b7716e49864db3838a431a35cc2f704051ac635886b90a2136be30186090a2136ae26b83f29b4f07140fe46058c0a182c2884d9f8632478a444c70b11110e9e1c983a69b3314f4719437d833e0df2083c393020d365629d912c9b230ce497345778a2e15da2c6c51f0b1936362928e0e9b1313349b141898a4a06226c2c311245535d60cf91aa89ff068427f4d7180b6040a6b4c043251d0fd602483f4902f0d9440b440d86ca103212dc13904b51f8609c87e08efb04e43be41c3826e070a1dcc3630771359618a85d299eb133c67a4cf1866a33c26aec4d324f535562698cda8d0b0c8c3424c7d863231f26a5c4b9258d351e03192c49a8706648c341698a5a05a269fc03b2019144e0dc85129a770ec47fa48af80ca22ba69cc03b1ff9348619d90cb1172133c67a81270d2a03ac2314d19868e186c0be910e9a2b12ac1fe84e28ba712cc2e94d13896647742e94d0189660d4487d85d299fb12bc18884e122424d6267cd147031607ea67ac33b0e6533c6265921899db132c197869b265a0d52674c4d5068a1d0266fc68908691dd699d87750211333626284af09c1332e6668ccb094d336e25c84f099af45e40934cc785e20b9c0fe4cc387e6123c2784cbf899a03cc0934cbb847e22b2658c4c90e16138c44488670be2432c8e880a70251323e2708c8ba2da1cca643c3431c711a16342872899070bdc174815503f931f625a811e935f03c4091490f823e1eec45b871a910f11ac27848778bc61cb243ac6130a210f663c6812885bb0d1c307873e82d300cc0fb8168853b0f541ec84a685370a7416e829a87570fac26b83ab1fea12f420792b890df12f442ec3bb23351e5622686ce8aef14e436c85768b1b09c40a843a780a2041a1bdc06326e505d68d48172807f00fc2c68175191e0e9c1bd89ae82eb05d448743a78b1a00fc1d389af02b61e541da818a8f2b00fc2c68c931936322c31b817518fa26bc1fb815b022e1e5470e8c87041a461c3eb83dd0ff202943cec1d104991e5601a89ae82eb00fc2c68174874f0e9c2c6c58d00b213e23c9c0a30bc90e9e1d383a10b190e9e01f83a7135d1636443803f10ee26ba252c0510f3905d605f89ae81ef045408b88cb003500fe0ad803f01ee05d49c883910a421294321854b0e06165a252d3a902eb217401f815b094a0bf424d82f31c3a1634020805f045205d41f9458d81ee0e441d3c18b02b503de1d3887701ed0e9e07b803f06f749cc0ad41758026153c29085a70c86188428883870b1a165a07bcd1907ee21741bd8175008203dc3c9803d0026056c01f85211986007c037878f21ae3c4c02e8d851d0637742d386430a9617941d3851081ef00f46e58e1d00c6017c07b4793878e0104034886f1906010401e817506f600fc1fb815b19861e5400f806f0f26212443a486f878e010401e817506f600fc1fb815b0746330c00f806f0f1e1e4c86b884910ea152c789805d00b6361469d8de910de49146f248759a3637720bac03f02ea007c010887519fa3bb4658417582ea21d61bb8876874f0e9c2d382ed092636dc39c917482eb010401f837702ea3c4c02e837b19ca0eb46c6417580820ddc01f815b02ea1e5600985210b4e190c2a585110b2e0e9c2c6c49b05e60be425086ad0e821bcc33343a7894a126c3ca862086f700fc1fb815b074e369c2c68cbf198e36ec65d804110ea0dea663c15b197e0e9c6d3858d07ee48a265fc01f198e32fa65dc3a710ef129424d80bf07dd0dee1bd8dc290eb152c6e3886f894a126c6ae879581760fba2c6c3951b550e9e6d783a7072221bc02f8cf110ba38746c08043007e0fdc0ad858d1b76348410b87d723f649cc3dc8cbe874f21bc02f8cf110ba38746c08043007e0fdc0ad8daf074e16346dd92391a4232fc3ec8cc70f2921be01f815b24e6010242ec009006a01023e8c0bf00811e762a490e88ef7038408c403f82b61e7401f83910315036e09d8033003500fe01f879d1b660fdc0ad8115022e00d41ee818b014a07440fb8d6900461dec6c8813d1c3a006c6ea803d00ba01840378d011a861e443c79145231e4634800886f0a3e38847138d9f01b51dee0118069008601bc3c8878f228a435c8c68e8309e6147c71088751c4a340421483e9076900fe3ce806902b6045c01f877b003a008c1ee885c8ef700fc66b879d0ef61f4443b477b8f3a335c3bd87d1806a38723bdccd7007e1f4408a8117229e013c6fe8dab1b1214643bd47d187ee00f4032805f1b561f446c448779b12010c6d583f707d21f4667c937f10ed1dee021877a807f1e7401a879d02b60f7466b8e1d19b61e741fb8117014a074465d88630fa2482c0378043007e02fc6764cbb82b6045c05281f703a238741fb8d591aaa18dc0218ca300de35c43c790d710ee32ea66dccd70f3a056c08b801d00460f740c580a5074207dc6b24cbb87d232ea66bc79d00d2056c66d8cd7003a008c01083dd022e02940fb8d13031610ac1da485d814a07dc42e4cd799be335c6e54cdf806a0fdc66f879100de011401f80bf19e9337e8a2806907ee056c252849b0926128408b83dd031602941da842903a207dc4318f071aea011429d851700de11648964cdb87ee) (ReplayFast.packedGroup 6 0x4392a34d469104152761978350a937175c3935499904222e4949549781e6043aa4ac7b30231522e260948aa927133462a54918b6a18eaa47c5b5264d52364058815052a06fc0b58228a91717743408726a5c70d1497154898a9e1442a43c4c10bae4b1a8d7c6830e4d174e97c91af0ba5521625f91748fff20143ff53dfa7be2bec19a8b38a90716d42de872d16ed09b62da84bf264d078618a87b30fca1fec08c826d03c108ce0bc8232a9030d1435a87530e8151fe33493e4a4570d14915547d8666202c8658295024605ac0538228a25f0d1435a8753225d4d263089348a80350043da53eb81164faaa2dd45b28a951ee19a86a7239e33c2a3ccbcf18d60954337947781c209daa3ac32d069951ce1318302a8e307f4a37c03328db149c0b3546b8cee3fe2a34d0cb1e41519e5c890ff18d551960e2910b117a1efc8a05463896a515c631503d81c240f2a30c52703fd517e4378b80a8bb189c38d545b8f7622dc87f5459896a2cd4a2bd44521fd515625a8d84a8a7208c9b15451881e5142885c319096a1ecc867910aa2830cec8a054518d2a118aa27c7b11b09372e1998dcaa21731f4885871aa89b1ecc08e52d38076404a878c7b5100a09ca14cc0fb099a0a64969812684eb0d348788274a89720143e05449a23209daa23c4b5288b22d41ab8d84a22312d488846878d0e14429dcc4b506324ee463e5443840207f4a20c03323f150fe9ba943da49a3592a1dd37518cd4fce9f98820a8730c240f14e0f8c2a383aa1bc4cf0676049aa1ac3230d1e50ce25f872e9e430cec790543186a243349ba542f8c2249eaa16c5c1187950ae1dd861f07e550a61c1936989ae4da2a13c5f1014e08b298fd31f045950963d687c0a847495439a5411827e04f411540b981725042a10c3c12335507e9698294a83b4c6c19d84cf2469506e5478ad31a522b3aa0cc6a70e6d492e389924aa82f185c30e8510a82b21bc2f5429191724f1c3858333219622e47908291014e20540df822ea827503c0308228a82308b49aa818100350a4619a84cf19ea0a4409353dda7ba4c6a78cc7111e31503e1178229281b155c931514d897a4532a05c35f10bd502642a843aa80f105c253540586120d4aa01c7c128031eb4087526f87e60fc41e0926e937f26fc00d53ff91561c6a980c34526014ff634a8468a7f70f042f653f98f821eb408653f786662bea9fad29311861f1465f53f3917233d29f8c76310bd4fbe8d781e6a7db022c2da9158a7d716d48c453e9865e0d4a9f3c05b02014f9623790d0a7c7438c7a846418ad219029f0c5590d994f7e1988339179d4f761ab88c2a7b7164c32a53d9a35e07829dcc7bb27714f3e1a0875724e507963db87e903c94eb62a593aca04343ec1a84cd7899a335a752d3cf1fc2408475253cfa79e066c0d08fc8a7af014c02b8228a7ab1c341908e2503fa124c143872ea7a715ac82f53d181864ede754902503263faa13dc32104f64eda9e7ce7f032a3a3a9e6c74d10bd4f2e2ab8620a793136c3a187410c2637e2346c3210d1a177c39453c78be24c6a800d0010f814f1618c90e4a7870e141f853c196722bec6948b349e2303c47884679882a1abc33c90eea3db0cec26791ed2635432619d90c8a77f3a7475481991d993d7e7548f5f02163e929ded0cb26e9243e18c84b5121d4eee8f18c7ca77322dc38e53b783de0c0a9dac64707e14ece02a8100a76346642cc93ad8a9a1d129d5c3832753135c1f6532d85ee07ea7fec4d71ff947368e6932ca74f05b45e453a38b3246642a6873ea743153436653998f8a230c67a5397899a0cec67880fb23d940f618c903d21c94e4e40587b0a7231a5439b538f91861f149ba50c9838a08a488780a70be24324790538da59e061c39f538b81ae0a2a864d0c926354dee5e48bab0ad22f2a9bcc0f105314b2626b83450d8e4b229bbc34524e54d969679364a6eb133c8c1537389620f2c38d536b80c24aea9b4cf4f08c14d9e0c3842f030a01842325365885e4c941f8536386520d42996c0f50d4e0a6a8dcd1b90ce14c3617b828aa5cf0c3438c52e38d8e1d12964c60d0e891a162ec875b0d094b1626b88aea54b05540ff528f8c3645aa944c5db03fd3ff67fe8460a4ef0f0430985b2a4e7183491452698bae1cb292acddd1189494e1c183f08c9b164c3265249828240327ebc1c5068e183c16e8fd70ab6443a8a0d31b22823c82923c48b25c5490e38981c9060548f62f89239814e3fda918c5f10c9d48ae35a912ea453136c3a151e98e9e47a2913c1bf03f9489625a871a817302ec05c50e7822a097c8735219896a0c6408e91e3a21a3d428d9d337235f1fa43db51ab8cd21b7271bc32d1c6e32fa8d4c32d1bc232fa8ced0cd0251461e2d381fca2f30d14934516781ea043a897c4db0e8144b617b82eb05fa3c7288bc0f3177d43be1308666a1d316ec55c500d84be006a800c7ad022137e63628df89ffb12741f64fd784563f5c1174f1da20e3c741814ff5806646ba7ebc05d24c53f4687d83549f8b4b4c14d4f1b85a205540de4f1984c20c0a721c26105151ae635c828a9c7f0c0c88381c90a2138961908e24911701844454e3b82be07fa71ccde1230538de866834c9c670714190803f21de07ea717c2e30435389e0ae81fe9c4b07f4710c27b0605384e33888951095383e30d85109bfb))))) (q (q (q (ReplayFast.packedGroup 6 0x2dc30e913327f235f43ee53f991be1c340ed803f0fb944ce3868dc70fbb53f43bdc1cd26f107863858d910472070445e8dc703c2025c4378a4c834b25b410981a5063a0afc89941a592da0cf410982bf27f2515ca239463028651e4a5080b728ca07148648c69296605ac2b587b10fba06943bd947d80d2022c0625479899e0cec188823d1b2237246e388bd11861ecc3e28cbf01c2361487284b318a621bc6205463899e518ca5081c503f652cc04587b10ef5518e2fb823d1b2222f446087b3244a1e1c3bd8c69011615aca4881fea8af074453088e111ba297c003946514514fe615f896d042644ce4f593f928ae090c89954579a7e3faa899cad12266515c56753f9828a53b4a8049eb8622287c52f80e12a0925b619e821318ce0cec267896d27f221dc61e84b31b0a1ec48658cbf1e42049c62780a701d627ac019c31f0e1a050ca7a803325be43c400481ef04a6010418149eb867a0c7c386821314b627aca2cd4150392512e26b9379081e1b241c58468a82b07ec0fe80c30b6a0fdc1818263053e538497253f9867a0c7c38680e10622084c52d89eb29de2b343f38b33016e4b7c2da83f727ef53f40e6861d26f312fc8c0872a8c3b060c30e822ca5bf0c7c07083110e524c9c33484a9297a09e23f3c31f046a070425f93270e5616d433487e703c525b663282bf28c5038e12a80e101ba02640c993f881bb095418880e126ea512c1394099867603c4a8440078bee0c4498d88bd11861ecc86787c518fa43946dd8f2100fe038c06e80990156001a109c21309b60d043a08fcd0c32184c4b6894d057a0b245c692df169e03c40848ae9066e25345c586950c32184c3878b8f26f24fdc35e851102b248943df880d02460a6c1069414a44b0c643d990cf18fa489404594c0a82b3e9493f9058a7ef0c645a780f1170204146e58fa50f7e1f048678785244a18cc3705379971e2d3c0788b8b150608e42dd8fa51b8e4194a0a810492db084c26d83410e823f3430c861302120af41649459063e25b419b93f692db1a544b6825526f2202ca85496d92da5212a2cc69528b22f3459b833126f251e440984810f8a460aa2cd459066e1a5425a949f28f3530c9bc544f98a64f06070938f81e6500c65f537b896a36143d887bb219622dc65f90ff18a14b7e18f948484270af4164821329a54b566c891091b754446337911084270af416492d5179e0954a6b80f1062251e418f950b2196202c8c18123052a121c40a81bf04262ce419f947ca5ab0af416492d505920af49bd92df063e0954a8652df899e4e3c6c892df27820c4c25a833f0522513a9bdc2c9057a2f2c18894d7293e4fd418f8bbf09ae544c05b9515067e4deaa8ac0b712da54441dd84c10e5a17746d5872b0cf6505a9bdcbcb27ea2efc267870b0f621ed486588b929661e14093931b19ea06fc07585f10d2a205411692bb035206c41c1937b202a09be13786e2aa27133c57d8d91117a230c3d987c52a223c841dd872d014e47941f985cb0aaa1882a85c7b11002542aa88cbb52a1f12cc6c2550da6ea1efc3d988032a170c440708d8504ee12a4334872aaa13507c9ba543ba196202c40a812304260a523f7c5f7099e095419a870b047250ec0e088bd0f7e1fbaa83c40f1a415416872910d10b1540e884871aa9cb12d4a2288588fdf1fbc39b94e5043554065c68145159d53fe0e294fd86060a7c11454fb95d22beca798b2aa22f03c488b51138a42444a298c5310d254e9e59993a714b553e63189050a9ef0e448a940d185620342a7ad1f902ce14b43944681828200640098103056909a62ef86810e510346068866304d153ce12a829986660a6290ed21d0dc151ee07d947a9ef7066c81245239ef646642918728a9e303c45185419866a5062a77ca5b028a2b32a76d45b15a1420684093030e514fe619a84cf01e24fe409354eb863e4e12a74c21720494b7e5e692df18d1539e26b8d20a9cb0a4c09354e388de1c12a70c38d00cd537e1838352a9bb1abc20a845ea9b71abc35b92ec8413082414a46618ab21982a6cd3750d3a1f044079378a9af0ccc19d8bcea877070418787faa6f309549bc52d597162f24631943b04aa0cec34e80f125a953561e085e8a7eb0cec9fa54d3a96a2e42a16c7e50ff609bc0f150e9a1d2310456885bd18c943a6a1685b921d150b6a168acc90ef0c9443b54d1864a19d439554cfa20e0c944fa54cd864a0c0aa65c0d3094d532629685e4a98f0d1426d94bb0c261d12a62c0e1021d519e3599466a98720343d98d84a98316d40ff51438662450aa5fc56100d206f23ffc0e1062243c413984850ffd52f688c8d8486bb09541ae50f1862203848788d84a977136c2888df90c321d12332d10b1045105e332841704d1519619f831d28c952e634e93f2a8630ceca1854b782f20d0c8644ee989163ba2a11c32f2845106620c8666a6bf09549af54b5971a34a45a754b3a19622e48a042f985f23fe2a58c31d0bb21d8c25f9124a9470c44a518c648ef70c443bd549fa93e2f2aa57c30729395066265941890bb21745df54ad87060ed2a3fd0e51ea2035ca3f427584aa09d2a55c3131b7552a62ed8654a94f40846c25385897e4e12a52c4fd0c41519e2379212a88f31b4a239466a9470384872547981c251e2a50d459166d527ea2d8bcca8f30c4463694792232) (ReplayFast.packedGroup 6 0x3a947108db5191a066c6c153018932128c1f64d75873235d206ac41301a91096036811084c309842124d01862a3402979c30b023d4b9e7598faf02163d9a96fc13f03f94a0618693e8a44716d401f51f18aba171a35cc03b0d71344e18a82411a25474e1af87728fd7122c3f54c8f898e323a8d7cfdf203e064c751519d8a024eba7e7cfcf1d2a06447424fcf833a065c7e75177a3a6117a8a0c3371ddd1e36264878d024944561ba800d0a21097e6e589888143028400d40d584be035287cc4fd26c107ae26481eb024943960178374884b19fc7fc441d884a107271fc3211c7d43165f68d65154542065d18dcb17ed415e00c8100a06f1ecc6b2500da0d642241cb8eb29fcb0c849114f9ba5020fb27acc2e705151ef63de81269ddf13240f581269dcf0cb48ce4e2184fe3882717c70f04ba3b9a35cc321006a00e435c49f185ee0bac14549eb8a5617b24b6c4ad25cd25ae25684ab17dd217686591829017441c80683028fff132427147fd8422083481b47ef842e415a3f5c48f07d91f9e18690f88fc73bbc0ef8fde8fbb0cdc16c47c39f363a8c0858f588ef722e486581c506864502343c337287519de33b86868c830eec05191588c2f0fec32045d387e6129c20894168a47359487d9404854312fc26d91770e4e44948c082e70c321d0a14bc4bf235d079604b85bd03ca3592109d0c51b21078604b85bd0ba5001e10980070212136c1a0874103c228b45c58ae9047a4acc14b82cf105e0abc5c080f31f490a5e1a082bf046247c45a7911702da3e320f0c0070212084c1a0829703c2136c3a08695059e47c41189117054253ec11e8fa4854328c4a798a50852f001c26d9301105e078410981091f9a184c30c83410e821a543878523063a0a8414b871507ee533ca4242978c2e15ac3bd8b37052e314a3bdc66f0db6227c86790fe8e2f0cdc65f4617966a0cdc30b452383c2084c003810909b64c04291877b063e20bc38b477b8426001c08484db1f9a184c30c81e126020d043a08523105e1c3c38b83f7220e521238bc77b066e29c459b871716691dee9bd944e8c2f4dec6344523905e0a865148a51052f0cdc9e041e1800e0424599821309b63f3419b8a5b06821d0434a85f103c22f249d38255052e2034408880b0f661fc40198acd063a542ca514033846a00ca0f0c00702122ccc19b882f2782313a0d2d4252989001e00381e115062e2c5c88213145a06945a794d7099e4dd43e288c305422ba405b92f323a10a869ba87c30fe217dc11e816d1c5e02620f0c00717162e441098a2d034a2d3ca6b84cf26ea1f0c3e287f11186078457480b725e64c7a0f0c2430bee4c82019c1c10435001e0d282130542001c5308bcf29ae00cc18e852304aa03c40f082948a4705ac0b68b39067e02dc8cf41e181c20c44406880b0f66542c8728c6c806729845698145179e0954a6b831103c20cfc05b80e101e209cc8788801090a5232003c52301c6185c10981a50542148c0038877063a2ed4a8884b30f62432c79080a70ef60cfc0e291d1006608a40fe82cf2546177c9ce88a729a11dee0d294d70c2e0a84291800710ee54443d890cb197e2efc26b831d2a25001e07181d112d625bc5e6800728ca2bea30bc523054206941098617063e4e14167461781c62f3454785bb028a090c98241e183c208f41218a708a4706941098523063a28c412a831101c24dd43df90cb0f66542c8728a5e8a47084c0d282a114620954a6b83110e16148ca7889eb067e02dca46831f2a150a860d28213054107869ef81e114c22b4c59c8bcf028a070412a87fe83c3148c0f086170e1617dc3bd80e3151d1dee1fb870d062205140e087fd25be16d40f187e30fd6432c1ab8cbf2a22130442e41e183c2185e0718afa83c3078456889051212001a0f0c5f706221c2c0f081c10ffa2f32291ca1f14521fbc51842a198ce296c0718bc8834b084c19e81a517162e4451682a10e1a0c7c15f83f7171a15ac2918ae9016e18743f38a830486520c98b8f2520c90a865c58b8f099e0cec1098a2d0542519415f8ae9171a17dc11e8d910ad6419c45e905f1fca4892150cb8f17162a0c12185bb10b237246e39065115617ac8658cbf28bd07862fb8315261d06960d281e110ee0cf418f870d12da084c30b83f7220e1f9c3bd8c431672038425983371b0a00cc3d887b521961eb465f8c5505420724a2580eb021d0a86883830303f60a8405f94148ef70cf40d2870d063e0784109896d057e21dc30b83f70fce1dec2b585230fb91f9e05b94fe87ef124ca4783f68fbb21dc19e831f0e1a24c4590833b099e4fd42598b2b1b0a00cc3d890cb11723c8409387350e66029c07585f10d2a505495d82f71b460ad23bdc213067a25b40d282bf063e078443b86170e1a27c461f833b099e12cc6c280330f62432c65f8f21024e314405380eb28b1185e5308a4d0676133c2598d850f62432c45c8f211b221cd40538a290be244c20f0c213034a0c7c840833d057e25b418881e10fba185c5698145222a038496f87e70a422ce42cc80b70c39185e2b585232266241c53880b70c3a1dec483822f0c2e4de2899c14504863faa291c5f7047a419c291905e8fbb0c4419e831f057e1c344f88acf2a02038412187e71ab22cd405b93f683c342043868a6111be287c52e833b099e4fd452881e11452)) (q (ReplayFast.packedGroup 6 0x20c6468773031e1b5c6918ca70db232a464c87958f2a0a3415791f319011e56388870f0f2a223c6489185194933ee0da8083191a1dcc29e818f0e26128c1808499092204ec2998cfb0dae14c46918ca70a2e1b642ba8ca90cc234ae8d08c949a471c443868e2899f7020c0da8c8d0ee614f40c785310ae6145c6538285193114c631b8c9487bb156422686ca81071dcc04183dd072e010c90b43dd8106435c43d87730a7a063c388870d19f63424143853107ba1b5c6f8951907324592684d50d0a6604ec67985171c2d33ee04190d710f61f6490587730a7a063c09d82850a66543467980430a2a145c22c8dc11bc638d41cc94ef0742062c66e4cf399e60e642ba86372a2133ce38984a3060212642488dad1b9e380c33085551c0a37fc36c862d0ae5020e0218773031e020c1cc83970deb36b46a18e831bfe373c1f48cfa88b3145c70142858e221c3414386fb0a61020e3b9818f0e26128c388830109321244386813b0a66020c14281070cc237142bb8dc1050e14c437a8dc8820f0a14a8680431b52041c1ee8dc0820f145c2bb8dc50aa636f40838dac87bb10a46d84285aa1a010c43d918f050a36f42aa924f1b510a166b48cf31102482c021806f003e02fc660408380861dcc29e81b7031e3a0c1ee8dff0c6e020c14382851c8234ac28b802102d315d422c94f08107010c7418d431a1214cc29e9297051a1c4c251830109321244387813b1a4639143308ddf1a5a53bc66c81691c62366443d918f237603d46a6805b010534b63c7920b231e22048dd8579086e1b5c3674d2380863a0c6a18d092a1a1c443868695241e157c6a6805f01063364a77920b110215dc2bc8e410dae14c2041c04302d2020c718914f1b3203344408d2b2416475a1eec7731a8654340c7853d00864a5c388870d0aa6351492c94ef1a5a353c691857707ba42e40b48cc9215a337285cc7110e1a37ec71a90ad8c6e42b429843dd8a661c4c386828702aa38d466e83dd0bd9353e3b9818f0086487c6a24d2d808653bc1468d0f1c0a338431b806f004234b4142816900fa366443d918f237610dc07a91511a9d3516a8685530aaa350c388870d19ee379c6e7920f0c6e34f46a2920b110215dc2bc8de30dae38a614385309a8b016c02194ef00de3314010808321723472691c6331b3133961af86d28ee74a6489381b7036a32746c980431b6a063c388870f1bee545c3b98e2307d2375c8a98ce5051a007c010888f19a2348c7148083052642ec6a247738e1a1c3c2a1820f1d0618bc94287d70696212420384dd0ee638b2a8bc4a309324fe4a8b83eea53306dc0da8c9d2532549c0db8d93036a32740c78491093e548c69c828705720a1491f8434a53306dc6a281b7036a3274706842b0216348a893c1b71b2606d464e818f058e449c6a292991a72548ca93cdd7072a37da94cc2c7036e06d464e818f1a72548c6eb8871253238a2893c2c1058e06dc0da8c9d031e449c69c52998dd638b2893cd932a46375c0218db5224e33446fb839529de1e3c8c792992375449ea918dd7007604ec6da8df7072a449c681805b0106006c0668d2300423392a92c6291945548ea8685551c4607440218db5194618bc6fb515180b6454289ec7110e1e1b2c3668437051a44f2a90c69b1c9944f689e91baa9131c4c3889488aa3f0fa4652551d872e011490f551b803e008465955199ba63854a8bc5552a1954568c7924eaa272b5459d8237180154463158da90aaa36f2a86c7130e2204ec2998510aa17076c8c641758092066410681749dd7076c77555058a5e4342204c3fd0b7210220bac53d02e91a1e196830704aa0d343438820aa0317dc44454ff8bb61942a7dc31d22154bd619184bb25e9510607894032305452e1dd914aa54f0a1ca2045ffa54e17faa7ac28d21ae3ffaa77c01f29dd468e01191a2a9e3010ca77c19700dd46ee2a491ba83cb05140f25255a4aa4baaa76d4ef171553ae26484e322da33d2a70c4d124e1534e24a84f09917131c64554d1814607fa511c5bd1445533e18f8728a98b03c41998eeea1a312dc23590d09bfb0c8417b8dfca9874f149268126a97b36149268cbea8d351a41aa5405848a50126eecddd10e54b7618682450b764b74a0254a38bae5242a50c31f0ec649a2a4fc75f29d552463ad8296a91f1774345872ea91b0cec9495485860e0d42a41c74d105d51e626284e0a74f0c4408e537180ba4dc2095c33b02554d669d383f0a0970ce46474269864a09a2372c6e520951636014858c88330c449ac426784ce106217ec2fd007e16d41768200a8c7008c027477980a21de2658c33b19614bee11e92faa5c30c34970534b899e4d2aa27c05b23b1228e02888a2881312b420452a9854e4d328f8c36d01aa006a8d7c30b289d3f3e7e791ae9f37131c95484e09e77113c9f44f2d89ae3e6a794c13d23e11ff63f78f291e76083c79647ef8ffa1fbc80f545f862a047aa2cc5db0c81515e00780090149513e810811ea8973a840c9901ca88f12641f7543ba21a2182a0bc32d197d5056264934ea3270cb48c953f98932128c1f953f789ae11829f4c063071d1ef63de84e2a7bf157428853af806a0dd29d3cdab071d0ace159845ea6f712742478434a6c30c8c3974c8b9916138a954d2a910cd4c867b981dd1dc14c3e0c8819d1d254b7e09d92dea60b) (q (ReplayFast.packedGroup 6 0x20c01d84a3093200dc02983af049e01ea07cc31921fa38aa029c0370a66020c248849f22e642e201bc533010603e401b8459050a159ca86853500a6375c68e854b0aa200846d48ddf215a361a142c459010614cc01b92d3050e03e4a8685351a7e074402987130e2204ec1428de31a3a145c0108da9034618dc0b48cf31b0e21fc8da87f91bbe09349c1810b040e33dc69e82ab26490a1609d85330f3a158422c808325a642ec1f682851b050fb6a8685550ee6020c9698459027614cc3ce856121760a1c07c83ed0a6a34fc0e880530086349c037920b110234242ba85790a2e32046518dc088b3020c969828701f234fc0e8950d0a66014c09d8c91194e2cbc3ce8555191a32746448773194a400c0cc8e17235903e61bb87130e2214cc69180f8820f13bc67240f9aa1a03e40838c8d0a6218bc64e854b1949041e07c83ed00a6020c08386370c5e11647188d9b1b7a327c65a879488b3543402980830a96387c6c98c9f196a3342083c0f90c460fb4a86853501064b4c0298db9193e353466083c7003e041c6da90bb2349041e6c186230e1a1c3c6e48f090dfe13743b740f980a603e40838db51b063f744198849080636c41e3855e820f014ca8680f9020e0fb429a808308b2152c70f8d93193e065c65491a488b30114a86853500a611646c98d9b237a20cc4248d1b078e363c2afc3ad228d11661f6950d0a66020c69f80530e261c4409d81971e4638c47118c9f0a9a1e54722801f114611648a385db1485041e1bb8a63193903e602980f9020e32346448ca503323c8a083c56106ee54342af83ed01064b4c029870f008a42ec0838cfb00de007c3ca8c9f1a2e36e267dc78f29ea34b23caccc11e463362083c3ed0106365c6cd8c9f195e32f207cc56101064b4c07c90bb020e360c3ca8d8e820f020c9698561217601141bb83ed00a6349c67d937f020d33ee022805319f653c2693c533010600846548c9f006e349a67dc05324b132a62998083006e546a07cd50d0aa6020c9698053191a32246548199050e329c07c857687db543429a853300a6020c2518499027616d46a2912722a2327464686310a2a33ec64883ed0aae32240cc917a99f7323464e82ff05ea1e742aa8c890c9e3294115819919f545460418d3f0b6a0bfc177820122a2128c24c80bd07dd339e6778ce70526343a8a8c0831a7e0e940519146a24f4594a864dbd9b7a065c6cd4d459a8a01a42da950d22a2159c53183b5224d461602181972a4945965978a62a2a3351403485b52a1a158489383850769449e29980830946124424f914707be4a9c01b923aa17300dc21a4d45810642e469f85b505fe0bbc10083a1017e351285dc06905fe0c0417a81a3260942e62da80831a7e128c248914701460f7a0b4c19b0a7a18dc0b450ad841e374a801c6d9195206d464c4e298dfe166270bc207041e368c6444dd3832e010c91b94f09b331b6470281b51be1353e38087709a9b1c4c38694c89a8b128ca234d2b8096493a531c54b26011166695845914c534ae2bf851088f711ec23b8a5c9a4746d49804d179e4638c2672c70119c91986388870f0ab60ab43664037806e496a2c1ce2d0db2392a22cc5830a21014e1c891470cc2014c22c842b1a56374a330c6610a4e0e4404184910e1a1c3c24f8d230b3e16742a58d17193e51bc3288287086a13bc8e94d2b99320e546f84d178106345c69f4d238cc2020c9698491093e1a2438184349a2f128c24885db07bd1986330805308b2549c64e466188b2014c2b1d1a1192a0e5c6e740538ac6014c24c845909460fba2b1c3910106477a22cc39108b219842b14cfb841e28aa330c08323fd116622c8567965e04ec299879d1b26020c69f8db5032e548a22cc39908b219842b3819b027614cc3ce8d8a8cc31b5c33086d91a46380a330c4990276124438984a3060214cc3308e0499031c4c25183010932124409d85330cc210a472286d91c81159e09d85332a1a1e742aa8d8b1bfe543429a85670ae618b46d64567808621ec86b83770de9116604192d3050e11622b1cb2f0722020c64e8d3f25a6451c64085670a2a145c2b185651942329c2ed868914c5320609d85330f3a3224a868555194a1264248871309460c043308ca9165e327464a950d0a6a020c969826b0c5632642148ca70db2196433891c710fa15cc0cc8c8c965f04ec29394888f3b1c4c38893de810706a404147738c6e18ac6de43dd8e221c3c2ad86ca836b1c4438786f107b9020e0da80831912360c3b9818f0f3a361c6c58285aa1a15546cd862d093204ec29984910e26128c18086611b420e646c78285074236748a38577078e483443f479d807606d40418c891b061dcc0db818f06ee01143ca83b51b1618dc41847959b160a146ce8517072e01146ca8881241601bc010842b1a2d020e3b981b501061e546958083036a1dcc67d887b0f2a324402895148f2b020c0da8c8d0ee633ec43d90d71a8631fc1f48083036a32940da8083191a063c67d820f0ee618b43ca82c710fe1fe43ce8d388f2b06d404187951931223e388870f27c11e563b981b50106063c29e8c8d19f621ec86b8d4318fe3514447918f0f2a32a49078c81165e3244028920120052cbe22783e9191a0bfc17a870f045632941078b430d4e2cba6a2c1711ffe083ca8f8c90911f33ec43d90d7036a) (ReplayFast.packedGroup 6 0x435c43e86f51b1604f4032855d1b4644e43ce82c10a5e15dc701853922d11bd602186f482d3235401b87130e221c34295818b0bce17b431186451e5206f44d88169009e33246ff93df1b1505a617f82f50456284c0cc8168942700dc6448d571b3635d465e4169806e14f45098169190a35cc65c8399041e007c6e941698a3207640b48c7a9427286c5098399041e32924d8c0371ad632746688e231b263a5c0ec904c91ab00dc17f82ef03f6062c8e948719c0a1bac2bb4779820e359a37dc2c1227105a61cc802302d115de70286611b150e9e02b86ff074e06c42cf857726e2128c24c92f68de3077465c457780ae0e9c0d886ff0b3e191c9fc43a780ae1c4c17f82f50e1e0e9c2bb854f07d2191c11486208aef1bfc93081070e1a1c3c0dd85771b62385401b8d671b1e326470881db2309160e01b8d831ab6064c64643a780ae1bfc386870f2602191c1d345778dfe19241d3c35f0ee1015e02b818f074e38b401b8d7f1c3606242a88da507bb06446e44057874e38b437d83dd1c36015c6f583a71c5a15dc43883a71c5a015c6f585770a4a1264387849f239239343bc8d5308d210e452c43dd874e38b402b8499093e0f742a693830b060abc23086f103110f762bb80571bd6126424f83dd08be11a43788779a5861de2378c0571bd615dc1d388711c590f7672683a71c5a1bc46a98e1b07ba06ec656810b26ed0f761d38e2d07ba39343788e1b05ea0bec52a869d145e0ad42a881888de30f742bb83a71c5a015c6f58d631b4a235452a869d1ffe1f548a28e1b006e1bc46bf48d5874e38b402b8deb10e306ec3bcccad072a38221eec3a71c5a015c6f580371afe10dc1ee8da50b0639343538e1b1ffe1f548a286f1885210ac725858d1a61160e388870f0a9a1b2a1eec4371ac60f749824577874e38b42bb86fb0e261c4438785831c8e152c29285110de226d237dc7031c351bc621b87110e1e1b2ca9089b08b07015c2f893008aef015c98083a71c5a015c6f587130e22152c2bb88d526fd15de01b8d7f036206ec6d28cad1b9246ec01188370f2e53c21d3ce1b00ae37ac90183a68ae3083c53943a78ae21bc43308da523b600dc6bf851900ae37ac89e85531c8e0e9c704457180ae37ac2b88cad072e00dc6bf8e4d23b614642b0951d23c210a42c145719c9a476c2b88577035e0aac8fb92088aef015c6f58da523b621c402a80371afe14642b084291c96160c2bb877910fa03348a286fb1a6121c602b92031bd515c672680571bd6354c2b88da510e2480e1c98e08a3b700dc9018d7e80af00dc6bf91db00ae38b4901c19f1b91015e8ed8057031e153c9018491093e062421a51db9c36476c716854f0f4610ac0c48d531a6206ec0858caca3b7386c9d08e4d006e35fc2b085190a724f8469886fb228a21f470484290b0615cc31b8dc88df700dc6bf80290e221c340a8858d04d6392c37d91daa7c310ac70d53df841e0da29d0c1b51c354e0e388870f27414dfe2928510a6ef10ac69840579b92063c01b8d7f033a064465680571b49404e01d8d3f238a404a1b4c19f03b20da26a7c70d0e1e353a050c09d014147d6296939c8017002c8fa530f86164d8a986c82126f94c166a984391c994b2e3c5937ca563135439e52af86165272953c3450e854a6619c95009e5f3cbca749066a50b164c32951fd81e2345a26fc4df23f9499606b811ca4b71d347e652598cd21b8a91bc33b197d487e1a0873ea42f02dc116520d8b22194a3c1c7830e3536b601b804f03b636b28e9c2ff23a5481e027930f28953a5e0ce8191033e3a5a900c32f235d47fe7f59015a02a06647ec4e019c0210628f9c0a72839477ea81931aa3af0cb4a02463f847a18fa8e9c03703f946b619d8f9aa34b0c540ee811e83c30c540f051a1861a36ea8cfd0cd26f9462e1a5812ea2f703cc7775173a06e21a28b6c74926ed459619b94bca2a3051412a90f08e530c942ec8728a24f0c94932512180da044a886d41701e6500a884c74d000d43f63b185d9264d43ee71591092635369e2ec8da69b3f070411c8d9ea177438c9be50b9860e46a2791c32f1e4542b618691a89fbb18343284f23860e5264a4e4f0984aa1a7c14c4effa1f6047270bc30d26c5380689084e49bc70ce47cd4dbd835e498a6d4c0eb09cd137e8b684de837308ec8ee41678372059a6c3c4b32979353624d84f09a8b12ec26a874b09e134f619f919e9a5b1474a854d278976348e26884f09a1315046844d1d83b23bfa68dc4d9094d345e26483330f793426028820f255e3a0a67dc2c3025d33de1908155261a43da451c8a3278933cea1d8d6499cb04dc09c87fa996b08fc8ab481f896a207c7154ca98cd2486264fc0a71b11320606b93c498430c64597c7b3219e298e9b98c7c9147443471548818df21a4a2e1cef7009e076482442a5854a4b2a2d5c5a70b5608ba282c4fd0a0a17a227bc63507ea13dc2e145ff8a6e05d46a184f50bfd015e02b92b08f97011401187ca8aeb14642ba4795862e16ec256871a8acf076401383cb029e462c700455f8c9e07fc557453583ba5492298c51f03b207cc90344598a32067c6ca43ed8b4e52942f24285850a2974631856d18450a161428a5b0ad22902142c56b0ade3082041d125097604ba01bc03701064b4c2998491093e0a1c85c40538d6e117a01bc1071c12)))) (q (q (ReplayFast.packedGroup 6 0x12d4a53457589764aaa2b9d403024d15c63d990cf278a43b438c45638e960c8c39541f589aa12ec3a084ff0e8505be30c88748087008c0c9804302de4a5a0f7c1ef03ea0c0a2afc4b709e2125429cd39f086914de2a686630a21145e2a686ef0b2d14567a791ea89ff154c89285a722e913de35a8ce88947169c2aa8510874f133c1d344918f6222ac22c4403896a46bc20180f888b331f4715840381160fd62da8d4a874f0cec86588b91e421cd405385f11ab90636268818c85f713243de425189b60f0430983f2849f00bc02c83a5071e21bc1ba424d8a72145c8b44167805a059a125c4ad098e1e0a0dac0bf020d05d66f28f5082e322d41ab841882d305a40b88a7f0b722a120b8c5c10b762de20b4cb7d150e16f45c94107806e1bc46ad8cc103be36e2015c02b0bdd019632485e680af010c8d14027806e067c0cc8d56800b32641cc8df08003000402b81071b6100061d380570e261c3446a8001005e01942da852b0316448c2f383c70c4619140b4824f006e0bfc25182ef09320bd424882fb093e08ac0028cd1197232f466c8251041e332c38081b5085210ac670828b19ba32cc36c827115d9001617f82f5045600dc1fa8779017a009c0ec81711b26083c651824d000a1e6c3fb41718e1a05d49d287cd0ff21f2486b853703b2083c53b817104960ca407c43f5806e388c6ff8d731b36067c28c8393274a14f470a8ddf228a06d4214887d1c8a45a4720425199a233241c98cc482d30e9c032818b00ae1c4c46a870d0a56179c3228001005e093c12882ff05ea08ac31180c107ea05a453781d900ae0d7c582870f163e1c3458e833b096a46ba0b4c21102d233ba1fac0371ad6355c2ff8cea86fb44d415c85ee84a300dc7118dff1ae633646cd93a522920df2127c1af237d02f60cf81911b25019600084a30932093c02b83a70002019425184990dd10196017807b00ca235417f82f5031e06bc05e8df71c3e364c0ed863504a20fa43278e23045615c2128cdf71c3e18d428e81db1b26340c1068049049a1fdc3fa91450f3e49748c640bd835e02f40bac1071b1d02f603281af031e235438982ff05ea1c3c17d80bd04524fe42aa917f0c42188c0ba8251041a33fc38081b50852113c6878d0b056a339c36c8a9284a31c4c38888eb0a2214bc1288d0b19fe1c040da8a750db2343a128d2b71a8505d60ed817482d3128c24c8491093e083468340bd85fe0bd41f4864f045602f40b487730c6637ea0b4c4a309220f7c3788abb14e6083c7188dff07963362032c02f11aa00dc25184990922127c02786ed1ad635bc28a80651e0e01646b38701036a10a403d8d7b1aee063c0d785390db2355c2b9887b21ae0fd49078ceb1a6a0fa405b923f0c9e0af4a894065806e01940c78199237e355a032c037009e0e4c6b785151b2a21ec8c78d2b19d6019405e86f080cb00dc6b7804f0946124405e83df19720f2c554400191aa0e9c02b803700ca05a41288001009e1bb46b58d6f190a357c0d18045111a00744184001806e1c3c2018563033e2ad450d81bd08b221f443d9145231e218c0008023249e324222cc19f08b237ec6e786330a7615d222cc19f0c6e11642bc85750dae1a643308de6880737dc70f8c9d1bae14740ce83950f95094646a87130e1a14ac2f38645260105a646a80370e261c340b4852b0316179c311864504a2013c6b58c851abe32e46b981a3195d09460ec8cd118f613fc6624169806e13dc20181691ade387c6ed863709fd05a620186f1006a00dc0ed86351ad6357c0d18045106101961d38057006e05a4128840300ca35ac0ed8e1e880700dc64281db1941019602b83a702d20944032805702eb041c708406589ee0e640d18637006e14540ed8065037a355c52181750c9e0fa4675406589ee00dc386813d00ca15743ce852f1aee100c36b86d90cc235ea201c57910fe212420185c11856291c61788930df513de6d68dfa84a305a41bb803704a213dc0278dfb192a067c28c80230c66218c3e4914521ae21f437a8d8b027a1e742978e031b3215cc29c887089ef094401b88d502d213dc642819f0c6e157c02f83e90c9e28840de8c990aba353c05b82bd2271157e128803711aa05a427b8c85033e15dc457855d00ca157a2bbcc7f006e0bfc17a81bd04523434644455fa7f21c4c38891b50a5e329c80185772272157c6d145778c6e224c56a87011931157e24c849f05820ab415582bd0da613bc23144f78c6e00dc24c849f0732068c50d8aaf037a193c03288af0aba184489c8107055a0aac23142518abe05a401b8d6b1bee387c64e86350a3a0674011918d0f921f3486b88850ff22124128824d0696081c47d83c724f2388c1f485551a0613dc2028d9309ba01946d18577227123ee01a837509fa23ec05f8d0291f7081c1068d9300ca22bc6d191391c1a11ac2bbc2c10da5157e0b488d5094612441ef86f10abe37dc70f8cd10c6a0f2c55d93890c9d157e0b486f10922128c1ef88d5006e15dc4d8819f0abe328463d83cb1426287447d852f0f3a06f22afc6370732157a509c6370de2124425183df006e157c1cc8ca1194e32641e590030e022af24d8c0371ade321465c83cb07322aa2378c03713621bc46b749b183b6076466a455fa712157a2bbc377006e013c6fd8c95199214740cf8633274a0da43e49145040e) (q (ReplayFast.packedGroup 6 0x221e34782cc8da30e9c410428f89a2221a0dac6d1093e019419681b512260c24097828f140e24d43a5937d1a02282c41083a7139124d625d8309065a04f409f813b0e4e1cac1738323059a32e41a68245046e27f449a8c870456030432181bc99732084865941713ba31fe2358c7e851f12d43848309065a04f400980190276529c9be80f9235e255441081dd03be075c15c8fc9102a04044b8828f1ef932b626484ad09c1223e15492a8836b1b44032850d0a06003409f8013028204ec00b812f111e0ae425b8cad0e1a0c8c9b0885f051616d43b0874b01ae00fc2f4910d101606d44b48d2913cd32b6368830b23524df4410882321961ecc6568ca49967035c8684cad8da20cb465489011a02100c4dd4ca999024342652c97313c2460c868848124c9223e3688921003200340748065025e127c868888f10ff21fc8868900911f434465280e1111d32968d48946911f04f409d910d111e044c03481bd194a329e3d98a2e994b434425b85090a0635949e289bb13c20d9c2cb87612935223e3d6882526f91b4624f8065001a004c00c813b11e63e144c683150da20ae449e80e901c243444c4810301e63d1c7a2810f03b252543d546d180260064166810112c603c4281813d02761b4406b8ca509a211ac207927108c6223c9b78d4122dd32964b1898904be50948b346d192c6265c284850f028204ec14590d106461b444c4825f13361a7c3df84b51f463e2c3d981d928bd31de10b82112039127e163849e92430c1c18488ee920f10644a148cd8dba4a6c1aa48819e9a3b740ef8f5a8e5b0d1c09e813f1a651c1e80094368b074fcc957449f80ca1266456812e87bb004c82b406586b20192189c0f11f2d0bd62f88f2f0422083c79541d38382465a0dac2f505e6103c268829c81ef106c1ed40bd88ee4aaa032c0f700ca0d7c006813b002e35fc6e481d903b6338c6928e3c80cb0194281850f01ee1c3405e86930a1a22146e08e4b036a1db42f3890d1c6a18d470141b582760194281850f01ee1c3405e8693110a35dc6e0813d1b3a06444648913122e1c3c48c88ef120e12b4263882d11560af445c921511e102f607b82c906be02f40da88c8817b03dc1af8065115a0b2415f80bd036b04f409d8da507ba35fa05ec7070e1a1c3c09d88cd11ce23a446f88cf062612b412a83351afe37240e981db102a4ffa032c2c505861cb428485030b3a166407b84990e1e127c09e850f056e1b3405e888100ca244c50589710d4e27740da8c770b0506d609e813f046a24d4114822b0c8606d2440c13d027637146bd81911b41019607b80650e1e25dc48c85090a06166409e813f002600644408235127208ac323810101e2354a032c50f0e1e142436685030b3204f409d888100ca36940c88d7e80cb1c342868503027a04fc09d864700ca08ac6528d731aae35ec107869d1241329609e81911b42365c34e81db11e12206284813d24be160a396c2c301ee0b1401380bd856e2394467850f0e1e142436688e90d3a0d7c7264027827a04ec0138db51ab606546c14027827a04ec01380bd1ad503de09f814101ee0c7c181803f0b6a003400b8013008202941af872c81ef03dc09f801302820d6c27c830281ef0d6c07b435d9d1a065c7ec40f786be3294281813d001a04fc009850f028204ec18180411a6e218c096808b01ee0d740de82c3110204ec6e38d7d1c92076c442435d91ce237c25a941518f903de006801305920afc16288e7119203dc46788cd062a1c2463e81c1066e0d72652c03f06b6441a650c13d027647fa64ec13d0276403c81c819120b5325625a94451c55324609f8141063a4b7c9118302991b178c19292de991324f44c894ab1305231626988c494e7003400c80e894b34894a2944598f66433c22c49f98002452a4a8c6a721b9247623c92aa918b1d9c27848ad915a04b446280e1127a11e463f830b128e505c8658821123a4abc4af491d927a13dc9b1893a918b22b409687510ece038449e895f12a20c2c48e931b2596231248ec13d0be217dc90b891c915b04b400c800d01d227e452c88ad133612d49e284b70f62432c53987512432267c334833b27ca52f44c44a7388f231fc12f898909ee32fc19d899e915b0c441968a730ea213ac277937d11aa46a441084b5115a541c4f04a7380260064539847918fe278408180f31e9131fe25b8d2294e70cb42ff84b5297a29cc4f38c7b89aa2aee25b847909e129ce2688473243529664fc893d12b212dc9e287b12196505c4a38ca927c928be411937c93f311e44fc4a138eba15d24fcc019001a03a43ae84bb0d0626c6a69843491f71d746aa425f84be258a46ac311294d22b625784b513f21d74507489389b2519a442c91311de19bc48b487f81c223ba43dc4d5266521d64dd89c9130633b44e845b38d8e111a247c5c5091e1d0c2458497224a0bac2d9448f85ce0bc4892848f0b6521c66fc916090c7045408b801b0fa24d6a418c22f273a08a23fbd40127891fd66f081268f9b0cac3dec2370a451e7ea4e879d9a4220823c4d36907e21e0e07585f123d91de611b88ac8ee7187c8e846fb89fe1d0237ac6c30d7a1442378c32f0ddb4a4c3c492ae869f0c341a746e987064fda369c1c5226208a488291f503f5198e1858eff255d19863d990cf28fd191626c873c8bff0cbc2bcc3070aef) (ReplayFast.packedGroup 6 0x1f6e4aa88b6834f12bc666894728fe12f40d3890684fb24ec1859363104620a4421827d128612f433083dd999a251a13ec30b027633cc52c88ee834f0f2c3ff4131821a25344ac832d095e0c2c44291e6821b04c4235810d034e1a541ee8130821b04c4281800d0032143c46388a10262069c34a84d10a12140c0098019081e0634466846301d6040415c82a70b320cb415c870f061604f409f813b06a2208c41287b30f5a1f6c06b827d278a043468288e68fb70ae4185813d001a04fc009813b21a219a414186df1c5e239c3ed8cd2914304c4185832d06a2208c3d988a1141e1b7c3ce93c4914304c4185835110421344a8343dd915a0aec45684d1002612dc207868927ca44d423141a78262069c140c32d061606e61a886df104619a43d98ca8834f06e40988503001a00642878281065a231c268830b06a2208441187b3081e118c07583dd057234843fa8a0f0902069c08e879d8cd232ca1eec4d1081e0f742314281861622b415d897306520d444568131086e0c2c410882321961ecc3448ca4837306e437584b7255506e609884d1061606e414088a101ae1e743638973065a03c498787f510461204a26479d881e1e72450ca070696434433488a10ee231fa450c6c712e64c3c4508824850304c4281800d0032143c463830b028204ec140832d06a21b7c41186690f663204145428185020a0c86841b98262134418581b9122e19a4207879d065a1b7a3ceca0f0f3a4aba48bc13121a2035c48b8a0f065e4abc3318821090248ba48bc30b194e4f12463c69301d243420dcc8cd0261069e398830b06a21b7c4128a0711ce1e1436d856b1402097c1858a0f11ce069c4478321126e06e448b4885896a0c2c09d83510dbe03e48d7882303ba489444246ed8ea208c2098c131118e1bb43aa86ed12be0c2c0a0813b065a4df436f88230cd21ecc9e280d71eb249ca376c6ed12bf12d4185832d2352529c4a3495586164b2a376c13f0276255463e808b21ea1bb24aac7bb116e38ac2da813f0276431c376c32d06160d4441190cf23521bb249cc75109aa486a49ac75118f5245e4e684b3061604fc09d811f011607ea463c9e10def0c2c8d446ed920221644eb46cb81f207748d74131861646a409841a7922e239c68989cc826304c445682bb061625a4a1889e682630c2c0988935034e0cbc36588c7140e277426585ff255e03e436f88210a3622e439a92eb0b461a8c3508e128d97069c19786cb0dda2782365c1a7065e143c28486cb061604f40a0813b096a1bc436f86630cd219bc06b894705160b9c34041a7941e282c25a813f0276069c48c87df0f66433c63e8e2b105a022c2da86f712bd1f7e1858a2e834f0c2c51784b50f66433c63e8d651c5620b40ee81df13a2257c1aa83670572209c4da88e90fbe15bc03681a6926b24d44f38977261e20848658dca926b0c2c0a0813b065e4abc410882311721ecc86789352526278407c86df278a31f487f85b50cd2035c04589470516352c19089bb012e240249ac9dd19e225c212fc4d504bd24b62da864092431b1c23148cd896e11ac26a889d8eaa13c2447c4d52669221e35d91ea90ff208486588b911011c86186937c8def0c84101449f861a42ec416425f8eaa336a0dacfa5052641a20bac4c92305020e0da8065010605d424f89130d1e265c184812f04be0cb4275874b09de46a41a88a0b13ba1266a83882084bf25540708997025e31fc88689dc82eb06d40ba85030a1e0ae4160869282eb01940da86690106097c1858499058e281c0ba89708dbf4f8c1a8449980ca06d4281850f09321a4a12fc99711e6266c16382c1062a12d449e89631b0a038412a9448810706d433480650a06004c00c850f0dae020c34982b9025e040437b88f31336258c694899f09aa3d444b180f1066622ac45a90cb06ae097c0918d65081e11ac63f80a713061b7c23146f786160cb41a891a91042208c86590cf065a19a47a8891712e6278468080f1081e13442358c7f139a048c23180a70dbf1b946ae46dd8d3e1b72041c6f7110e0ae449087210032004c0818065025e1b5c0da86690a1204f42878141065a21fc04187610e960d448d486cb1042279c4eb82b51172133c6c883431259020e19680190026040c09786df05ce0d141a180830b6a223c11b834d1042208c86587e5282e4cdc4f38097074e26ea447c93927ea24b236fc6d70a1204f4287814102760ad434a86cb09aa1d0c447889d046e2334a0b80f30f821eb43c28111297e1b7a466c9d70c1e24b244ec32d069a2084865941724e6275a447c2451199221e0da86d700ca221a390c065025e31fc0da868f0e4122067909427263521ee4788d2912311c8637b8065036a1b5c097832d09de1d8439084d109761c34334813d027e004c09d8921059a0d4420788250f0a21ec0de80c30082441c44784a690f71b5c2b092570db61a540c646f7836a019437b88f28e4b1ec46b246f7825e1c3436b85090a0604f4006813f00260064287814102761a3c49e82cd01d2038444e8923190e0d0c43180c1017e3c740de87210e4a31fc44086810dce4c8443d84770ded227649e80e10e1a19a419b889d0dc604f409d8561037a01a403c811312fa1ea42b490cb132232fc3b08c7f1311227619b83150026227444f90cb0f6632fc6b281191312260c045804110dd))) (q (ReplayFast.packedGroup 6 0x1920c9d345034240e40c98ec6834306840ca8e989307266c2e089829997460c86690c08d6b221408643dd905e1ad41ee449b85e6126c3a14cc9812e46cc6b24cc58b7203e2660c46d0a2932f64798097130532e6258834e9953516c4cb4ca7896e11dc2784ca5864238ba4d3c47708d6269a650c0eb27f93246207846b08c50dce26894508567164400040b988620dcc04640538172184402984d7016e103c237822d19224a8c1599270992308b423786bb044a484a029c40f08de135c1c58052991312dc46240bb82f602ec11640b98b26184405c86eb0ca502e626b80b907824bda05cc4d708de484c207845f071a32243088019001a02e40804c89881e135c237845f0716164c33b8705059232163b3812e85674a8c1594c81a59e061c39e4a738d3648749494a0f808e01fc8754a0b805e0ebc8df41f389fa0dd20edcd2d03b607ca503c4bf0d061d6ca4885d10b8a1cac38282e90afa3fe42884a018822452a44ec4d5096e16742cc847711390a1e14391f893fb00b48df49f5822a4b9417e427d84fa1062369c343038a08a40c0870d064a1b4c972811528e51b4e192870d0686071417e915b0da523be1a182f704ca20c213ac30704e902e61a180b8892f125c47741ef806e07ba4f3c4931a99278601b912a93bb12dc05e448f8e92123a29bc1410a6d17be3219112831b11ac0c64031806217ba4ebc4c1291d04ae267812a85ff0bc417f44f78ea213da0b3c52702cd274617791d2939b00dc6ab49c9806e32124e1c0371ab526fe187942c93770d0ca7e4275865209d205cd411017125de26b926e92e70c1c9af4971866653624acc345297509ee01b827a928700dc7104937868a4f2217fc2ff225924c64378f13022e04541c68371003524a626c86f50e81246626c890d863e0d0437d490784ca199a480c40f08da1ba237dc74d0df6496a43dc4d7285d20a63a492688d030d043a982308aef377427043dd827a1a020fac74b03e90d26192894283f3028c944413190f604fc0a0882902620c7496f85b5007e07e41ac848a86270bd47a1820d208107e609f813b063a07ec04592df0b6a07e4189890f126d0c4e18e92df0b6a04fc09d81fb0116243c09f813b063a07ec04580a3139a12cc1a4811f05aa0b5c16182b711ce0f74409884306250f764b9816d01e20a520fcc1f912b20c4409f813b063a07ec04580a3139a12cc08f83498f6621a4189c901025a27d20fcc13f027605c618e81fb01164b7c2da890e826321ec0b892df064a0f7409d81ff01164b7c192899b18fa1eec45b813f218e028c6448131096a20b44cb922510d222b44c6850d0a12140c2878ccd1312103c23791150b22195437591ea82e320a443d813f027616d40fc834905ce0c9c0fd808b062605c4646897112d224a2189c13f027607ec04585b50bb2176c4b48312869316d401f813f0282122c1a4817089171c34a6641718f260c14190813102e20cac11f8577140105c60868937126205c471543498b6a04fc09d85d90bb604341898349126e24c44878e2b011622d40fd83570642241a1a4c5d9027e0c2c195823b0692122c473896906a2022c41190f70f66241e20c813086930cac2da80f8862704fc086800d0026006400b89cd125226fc4878e2b0476022c45a88d706ae43dc48341f98b6a20a443d890d011607e4487899a83f307e449185b5007e04f409d85d9132208f405f80c311a206f409f81410e1a0c0c19389230a12140c0098019025e22142cb831312ee0d143a5896302023c42189c885132e04fc0a0870d0606248c2868509027a08341088313133e18841a493f520823c54154898909de47aa189c13d002600641a2874b12c60404189490d8b6a21ec09f813b03f60c94190899b192a24f2414c82910f604f409f813b121a0c74489c8eb1a79243609d8913133623c448687bb130622dc05194c11c55244e09f81410e1a0c9496f85b5007e0c0c1a1834712c6267c0978d29110a265a486c13d02760c6491288f1117a1efc3dd8881116e267c6dd872d132123c625a813f027631f46c2808b21ea24f2414c87b027604f4185832d10fe4df44118829244a210c478848b095e240626484e091e304fc0a0813b0e1a0c9464692df03f616d4045803f12d20c0c1a389d091d702fc0fd487b80ca23cc04188c9048e08ec486887b11d521fe43f937c914304f409f88f090f70194479872d065a246409e813f1142244c43d834311e308ac11485f123e5228637b8901099e04f40a0830b28621fd447880eb0d7622824dacf2104224c6a3c9c50d0a0604fc09d81fb0f264b7a4bec25528f525de4c8899f099e48d498e4971847e25a44e1496d8046054a4b4c4b3235d257e09e8ca112aa40940ca905e92ab06440cf903a929b14242818e28928f324403247ff847e1ffa4a1c5d925bd24ee1928da6922f0cfc64848ef893a0f8422f48c7827a04ec9e8451587061452450c3430569221697a88ac90570c2c259811c8fff133c4158d908fb717dc8f6448b821a27d2098c13112790f76086918a84fb1ecc0d3c869199904c6086894d12b204c413e81a710ce21a486587b3219e430c4b680d70cd2122ca0b8946834f29cc0d386690fb625b20d3c27d095e0c2c0d383dd023d069e13e81a707bb1ec486583dd0917103c23793e50d76122c6d48462834f0c2c3ed81a71c55) (q (ReplayFast.packedGroup 6 0x1d644c58919a7561ce48f5481b899e206a48bc3c10bcd24362dc8e2a91e716e440f481b8e120d941b1848910364b843c588c3250218a439a48f1814e1e261c1878891d313543a884f090ab1a7c19980fb19ad10ee21d88552919239e26688e510ae1f1c91b48e586ca0d84079843c91c70a4c021426383da250a06dc1c505d2098c0fe80db220921fe0bc887e91bf0aac156934c91b7432c45c89b48c9b07140a0864d2885235e6c2939321b923461b18365103110ee24184810d3610ea467c30701c2408408c48cb80be22a2464c4bb0e5d231e25f8692915b21bc69d48a1a3ba047a35ac341063e130435a48858ea6487a43ac751256121c62dc8cb88f27134c956472d84e246e40a841ab835627f237dc5290b52009a37ad047210e18b4319865f210a420c9ae8529004d00360068a068da7003436946d5801a27d235ac00d0df51ac6006890c8d27003448c467d801a24a233bc00d12611816006887089470034251416f801a05ba2f3c00d0de913fe00684fe83eb00340fa40a1801a02820b0c00d02c1174e00694888b8f00348f84511801a4de2287c00d0ba50a8600682a08a1b003433b4509801a2562281c00d29b5139e00694c68693003470742a9801a25da143c00d1b5d0686006893682ef00346fc4171801a4bba0b2c00d25d905060068604827f0034358413d801a171a09dc00d0cf904c600692e4821b00349664083801a4842032c00d230101360069174804f0034288401b801a006a00cc1ef02c9005e0269244802700ec143400d80ca04bc00681410106063c4a687610a1205dc09d813f00ca1bfc16990c70a0616740988016801b04c403281410106063c09e800d002604ec752807b02e2139c16981a10ec200641908017821a0d9c00b401982e205040d087610eaa020c03284e7027604c409e8ea5004e006409f8013021a267c4cb84ef018613ac9fa80411312441c15482a724250686041818f00ca05c427382d3003204fc0d081310026003409d813d1d4a01ec0a080c3008238bc3b8943500ca139c041818f05a60d24286850306ce17a20d0c083031e019427382d3026214342818321064604342f388f31322266c2dd81a089cf006415d88ac86bb16d49184349827e04ec87a417180ca04ba098c01900ca1e4c0b8813106861cb4450899e80330194041818f05a2050464280188343020c09e813b193a3f8c0ca90228263068409840198106063c03282d1069204c41ae80188693020c0c7806505a20d241aec0650d6a04ba1a4c1a1003301944b181410106063c16886ff027a004c00c813b020203c47be8f8d032a3e720d0c06501061e4c121899082e31e4c27340658282020c0c7850900ca0c740b892df02ee009a0a0c1410a120d24041818f0a06257c2cc8885034204ba1a4c35d0106063c0a0834900ca122e42f82d286bb0d74041818f001a004c03d859112bd0d76041813d02764edc041813d06ba0644230c19d1d390d76041813d02760d721eec1971d1908a605f8228828305040d0c06503a206840418131118d05061ee80830d2621d44cd8141131a12b4098824313221cb44cf94c508c2258a0a0c8750d26122c1ee80830a12140c2878141115a1b54387872d068e264423c824313ce38fc47946d587ba21d424588ad0576266c4b1899f066a22b428480130032143c09d810101e2133c9ba94c30f7e035c3d988f118fa1a2486888f303b2262436a90be90eb0f743c9c79301051a4e1ee80830d261e4e12081308d270f74273c083124608d4098448b87ba122c041818f0a12140c098895f048208d42cc872d1245122e1ee80830262090411a899f1246020c0c782d108c30d0c45040178a1a140c00680170bda029465e88f313063bc21eec083031e04f400680130276257c9db83b100f5020e041835f0106233c6e4817186b2251a041c12f027604fc0b8808307ba0c940fd92df110a0d2409e800d0026030c0de84e709de13ac38f848b21a2103c92b837d08c1122e1ee84e70e9604ec0b8813d027e020c19281fb191a030c0de8561110a04b40a092df0b6a00fc24583270116233c465896910e9139e0b8808307ba04ec09f832503f622141a485090a0604f406181bd13ba165a1eec12d0a06143c1ee88ad0d26233c086899b127a139c006801901d203847ae43dd82e2020c1ee813b027e431c2ed8503001a23241ba43dd8f2604b41ee479382e2020c190879287bb04341ee48cf82e2020c0e88130843b0ce410e48cb933e265c5398988919304f409d859526d9139e4cb866f12790f764cd88ad195224f20b8c1710e1a0f744688065128e245c6468349064e0d04465812d11ae238c47488df09560ff4a8043dd827a0c2c1ee88e909ce04c411b887f1195139e1ee88e9099e05c4185832d027a0d4c41090cb11723c844408735014e232c17a85f711c61d8447343dd82e20c2c196813d11ca0d4c41090cb119222143a383dd11be409446784e70526372c83486b311b523260b8830b11ca23243a588e791be12bc8f348e5826208dc4d388cb0e5a238a464c8c911be12bc264830b065a45f2464c8e50a12140c46488e30b32239c4d3c2450261239e0b8905f0ad20c2c8d489a71a8923260b8834b0692232418491a911b620bc16843dd868a0f720b8c17111a20434097417191ce04fc09d817100c9068609f813b253e) (ReplayFast.packedGroup 6 0x11ac48b89a886e71d8442f42a189a2324212fc32d04be0a842698373083a27143f384b709e21d543b089d3139e1a444c189bc86e30dc400d441d86e602f420e891713b211ac00088f8883b0eec25c84d3017a000424c8cdb075231fc49092690bae0bb420e872689331d54277876109a60ea44908499142112461d384908cc31b448eb437391a20dcc330830b017a0004196835110420e9c47c89211a8a1ae247cc4b907760d848cd86771ba2017c3e848d18fce097c36b86230ad213bc33088f908d6248448b885f1292038446848f986c21e4c83f854b10b5234692b842b1eed1f9e150846b126d198625a87e707530cb4201425f854219844e583a9141a1c3c4688d4504be28244ff832d124e12d496e894712290ea61d488d18cc213bc63f892687530cbc15086611396249c47c84d1141223444ff83a7104252148eb8957122a1a3c1d44927922e277a330c2a1124e11e425b88e913a612e44938660928f21bc05182fc8cc30cb4185891713d231fc3ae8a110cc242da49bc9171379249e1508927122e23e44de89cf125f1d7463f4927817a249c23c891711f223ec4f1492b817a249e000892390de19dc481c0b50fa123e626784b5120523464e58a090ec2336a258c491096a2072150c8d111f212c418582a10e96280c19691a90dbe27649be8669104643443d980d710550a8625b84b109aa0a8427848f989621d5463f84b1054202f43cfc75509aa18347f68cc309e21fac2ac933889630a8446884b709621e7c4918a048f3f12c415088d1078e02f4197892711f21d744ff869113b2103c495943512a61344183879e92571c7c79390d091f323e4493c4b1096e0a84491c761255523e646884b110be254c19788f389662352258c4b70542234426988f909e223cc5088709096224c44c689e891e70a8426988f309322482481c70b12ed23e65028a0311e71c2c26788f8854311ac47982a10d73245c4f442a192461ae494a84ef08d60a8448b8902854312cc1b180971aca1edc42083d30b6a0a8235cc46b08f2135427789232666245c18583c706c224bc4f189df0656516c3e6896901f21b7c4a489030b6a0f2c33490730d72490432a492391a211ac48b89d89243245c4f148fd899e2072479c46b11e523e61b283630962258a479c34b124123461e3837311a2245c27784b3065a2354235885f1291234605e88d106160f1c1b9846b2352278a468c4b3078e16e446848d98eba4e1240dc36311e51fd61228fd11ac90e6e18591dd1b090dce40d83730c4602f418587f51a8a23e43ae839b11b21c2c4db8a0d07f615a41b08dcd24ae37d21cdc75d065a02f41b084cf136e28341fd856906a2209c41d839a91f30cb425984b710be23e446c84c309e123e638588d512c11fd625b80bd13660fec47c87f511b21c2c50847f589aa0c2c8d489e3081e1fd247cc0bd1366188c1b084cf142223a450485692112495c83548d989660c2c1b28363128d0dce40d89cf06160dcc2678d4513a50dce19688d906a6208486588b9065a049c0758d4506e610dc49b48d9847e24ac123824511b223f419288f913a652dca18896691f30d1c0fa481b896a1f9e19680bd11a216e43f3881b13a51f9e47c832d017a23442dc830d0e120d941b1823f0fce32d247cc32d25ba02f446885b911f11f9e3f38821104619a440e87b3099a047465989bc91a30cb496e836506c64b841a784cf047e234440f89d311f324ac97488fc903f0d8c1fd881e91a3249c4db92e911f1214641192ae8d230d941b084cb0d365024949443d91a2214421e40bd8d2202f449184bb08ee35144d087652555248e34884771a8a02f4348847709a60cb44918cbf061627a41a8838310461ecc93880eb024e048c24080a71b0a04741f7896101ae1a3c9bd49238616467a3c4c82106a102f634880bd0eba1d9449189990e1611dc3c489891315248e05e86910eba248c23b87891322272c37889bc932f178c3204991874e24f641092ae817b1a4425d80bc926f32fc4de492388ee1a4425d92ab0d221d9423b878912432484267870b06ca0d8c4c592af09664cc2490c4cf06761c2c07984b309130d941b184890f8e049a348c9dd12461a44508870b1242278c4c48a090ed6267485c939712b60aec4ba492192461a4450884770f13133c19d87598f12029c0948c790f8a1a5446193c707064a349d5449989324aba348c9230eb2267448b869113c5245e26694170f8244744724691881e12dc4918759133a135423b830b26fa208c3d987f50902047406b869108691fd69be882121960cb43fa918301d624844ba4691881e0cb424088d512b647ac48c8691122d248e0968923127a133c26689e9131a26841968936931b0c643b689a103730cb40dc498986c210ec498493d924624f24c1c40f1a42257a4bbc36506c6258e40e895f90421c824acc30d129b0cb43fa437393a626f41b992ea927b1c241b28363096a0c6440e88190f62208445587bf278a1c6406b866906be24f4079937d21a2262a49ed437024e0cb44d049238e120d941b18755096a0c64491893d128f2074986493d865a133449bc3190dbe0d4407c866910461ecc1b393c501ae43444ec85b91379248e25a8709124624c61b28363099a206442888e492471d644c5840f08ee248c8f583c106d6179a2bdc57b0bcd24a62da911a9247)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13ea425c0bd10951dfe05e877e907b02f48b848398836452a40fc001084d207623e88e890370d143ccc75524e51dd65638cf3186d1d1e1b3847f26f51c9e20c8b828e470adc573471990b2438ca0240db82ca036a104c7bf0f821fec407820883eb0c940fa435d8b823322109c32f047e084a125c4ad04960d747cd46f58f66433c63e93ed1c551b6e02380a90da31ecc86786b7817a0c6425a93c5023e36ec06480250f3112c663e8365a7d638aa1b1c1c506861c8c8648f1913a2060c0b2434fa2e6345216dc4791911080e3d88867115631f49b984e2817b080c25784c9017a12c4270870910ce21a486587b3069e26746c282da85c314940b742db92b60adc8c18974817b080c2648363095e1384433886921961ecc05e8d85230625844bc82db056e268205ec2e1097e1a4c05e812e869f02f48c542e186c6080c25780bd09620b84777812f069e03cc4f4434f897e1d341a784291c310d8e10184c7095e0d941b1870b1efd184e309867c8d630c7c2884645897e019439345dd8d6e1abc0134203817a080c0974489881e539a101c0bd040627ec24488e713a9122605e8489096a12cc4fb89c10e1a248a244c0bd040627ec19d84cf0e16177424487b101e236144b782b7129d177605e8203107227ea1a7c31f0e9a1caa101c0bd069e27dc26d843b131e0c2c10191a913a90d86259809704eb0cb48d74203817a0d3c4fb870f09b20d8432287470e921d344f989ed131e0c2c2ee916b0e8a4b8c196893305ce0bc4179896f047e32ec41188270f661e1c25f919b10de27043e6882b12d2242406b808b0d6219a438f868f0406253c0a182748d6312fc05e872f26f616d423686171359177605e834f13ee177434585dd02de02f41a7867b13ed17762f880bd069e27dc322874d131e0c2c1b086b10bba05bc20a866704ca25bc36893628bbb02f43588645069e27dc3a6898f0e9227b41b08857061602f465d9433104616d42ef85dd0fca24244e0809725f11b464138787017a0d3c4fb86450e9a263c3a489ed0e8e27cc1b084bf0e5e16d4368823f10ad1b4620780bd0da218ea358c0bd069e27dc322874d131e1d244f6870f05da0c944848245065a148c3584645817a0d8426c874105e60b9c322834f13ee1c3c20784bf0e564494253868b0cf6128c214928c809b1c3c3a1849b05ce013425385a92249123e300848e86c302f4363896f069e27dc26c843b131e0ca435984bf081e1af436183610f8e472c176832526ba242403285e71a021c9c2ee89c086c302f4363896f069e27dc26c843b131e0ca425f840f0d861c3c49189c11a022424192836100ca179c2ef872e86c30f042e68878869f02f41b0898f063212d438a870f065a0d3c4f986db099a27541a886df01f246bc41186690cde16d43d9894f278a035c49189c119e61dd41e589092592320c974896f11c24d94499823b02da40721a7c0bd06c2263c19684b50e2a1b6c26689d5267a4cec4f68933047e32d43ba834f104627042da87b325e6022c8c446db896a0d8c1b28709103a208405e83610e42263a1b0c4b50e1202f41b2836306c227cc34089d5099a20643df80bd0d0227543a9922b10790d8605e8709096a0d8449889d486c302f426c870f06c219a4337894f0db64f1406b82b712de1c6445590cb279e27b449186f51382207c0788333135a048c2368383014e4dec1f74719863212d438d86f58e1e02f449193cf10a6270236dc0bd063212d438787bb116e4f3c38d89ed0b72248c4e04361a3c602f426c84b506321c6445590cb279e27b463e808b278a035c4668785081e1b5c3878361124627046b2881b12120fec97482fd135a24cc2368383066e47ac93886950d8e1b0c35e80eb0246029c36d83ef07e2229c9bd91cb0de923364588f5090af111c4994775817a27b44c789f70b720d3c11f87751265214e2dc89ec907b372c4b7483986ca0d8c38588fc8fcf4d346d547c78e7213fa35cc40f0d711e762f892391e411b462b489ad0d7311b48f546b58d8e4b8c1f084688d6321bc4e044b186ca0d8c2648f7e893302dc33b42db86ca0d8c270849910ce0b6c40e449986ca0d8c2bb82e11efd10ee25f86b0883b136c35a43cf89b61ac21cec05922fd097e0b6829a817b02f412f812d131613341ce89a101e6239442b87c7197e0b8419b841d124a12d44ce83cd8e9604221cec12d073a097c4cc80bd04be262c265836306ca1c2c1e68985096620643df9236879b097c23c83cd11f626721e6c0bd04be262c265870b06ca0d8c258439d879a04b41ce836108750f3605e825f025a262a1cec0bd04be262c385836506c20d8c265869b10a502f6235812d04be0e744d083cd025a097c1ce89a11a8a26744958985103604b412f839d13421c3c26880bd0932261205ec12d04be0e744d080bd12fe0fec1e6c8cd13250e7612f80bd025a25fc1b283630e1624ac4c286b9025a097c49589850e1602f44bf836506c20d8c25984cf103220f440e883910821ec41e683cf1aca36142da808b11ea24fc95288d300da0e7235cc3fb132612cc267881d0f6222ac6b288f5252a267418c8a628933103c33b8903229510f61de8026883b0d941b0843c84bf02f412f841d065a245c18583511352208441184d1081e1a44690849913651a4686787b3278a1e747a844999a8a26da20ec25f017a) (ReplayFast.packedGroup 6 0x2b8a1c5c38b1f0a0f443b1831f095612fc395833707b2029c345438b9f0a0f444bb84ab190613941c588668cb7380448d438b8ec6381c4c583c10d620e2c3c643d188da12ac7c28c8d098e0f441fc83fd298a2eb415b8cfd16d90f462558c8d1f0a0f4432d8c848f4f3594548465b898e138443388db06be41421e8c31f019712ac94c84c709c2219c865870b086e46b4a7588a7286e3c841c58047014e196c1db83d101963dfa32dc5f11b550f4625f84ab09c221a441f83b707823dfc032865b0e5e10342da87a70f720f42646c97708da321c7c284ab194232446464ca18956320a64ecd65152d27564ea82bd058638045aa4c9192ee11b464384bf1f0a0c7c7c48e07224a1cac4c589cb0cf61bec8288c91214a0f949e589f4992318b4107909b0aa240ca30bc5690c2e084431c4c8d9c0253145ca82b717a9322615b8af0990f0fe41fe8c2c990b26f470082b715d511b623684ffa93e3e12236cf85095625dc236838309fe131c270878d10cd13fe25584ff18ee132415b8cfd15e113fe2558763063e13fa3c6c8b92196135c9a594370f1a33d2453c4c709c6219c86584d7269653aca1b878d893a3282236c46d098e12ac270846910cd11b67c28977063e12ac3c6846d07fa13fc59f446d88da424a27fc383066e13fc16c80a7114d1e364bb84ab0f1a0ff46428b3e8f1b0e0c255890108da03ac4ad80a70f19321619b8962827704ec8774c8398ee0adc7008af08b6316c41814c79a11a41241088f3298ef531458149bda98a2bf24bbc8c71f0914b63a688e12356533a251c03912ed006629680188897112c251446588ca4d9a4a8c7571379251e31a89468c27184c98349278622249a35ac49d0d691a1619a895084d31a141344c4b838a321a505c1af14151b7e18586de92a303d44a8486385e6218a591cb1307fe2c8a5cbc5f1014e3c54690468b8cf61a2c5024b8598220ffc6224937a4a624dc2a98514927b122449e4b2f81d624023f3d04b1f360b6477786950be2029c07587e694e713248ca4a0f88ea283a234c33b08d115ee1c184d7120211b402d91350af6117a531c0e1298528966568a1186322cbc43444ff85b23bbc05380eb09fd11a61c184d7219622e40948127014e03ac9298f4f0be24e4423449df85b23e6c05389de92c73bbc16c80eb014e258a507c40f09ae0e0c8f594dd06d6177414390bc89ff135c1c192531e9e13fc2344a0d9ea219642dfcc7d1c56025404785b70b7e234a3f3c46f0fcd282646d9050940f35945534a05850e0aa24b7c3831e2625ba4fdc0a707e210bc63b89fa93ff032405e473993fe4892346c7390d1a179a501c40f08de279c500d0491e66083481649ff82aa0b424fecadb19e6312a4fdcf37209e0fc4106842f206127de5538cf317e127d679c89f3a066083482849ed9b0a2d5a31ec5bd0c791de618487788c7b08e431e44df898e137a4f4cad90b722b72251d0d50945118e375870108c5036e0e280da911b008444649e789ae273e21789cf27ed278e2a7845e93bf17c492949d986321022232cda325660aac23249d5830a135c6d192b3055611a24e9c5f71bc5273e217917693971c4ca10498f931e4f2a49bc3831e2624da4e2d14719f207f249bc38309ae494c4b08f4f126d238e2a388e29383068c0cb903a937b180433e49b78c66428a189c3131e5d26ce01b886e935b05944e849a99c022e5a4d3c6530ca20fc42908383071616724d0cea11f32042c7ab499f8b16009a4cec5a70a96190c310499b8a520a2a4cccf6f1f72042c75e499393a2389233ec3410cf9263e0e491868c270d043094181855a48ca06dc18101b64e04181426580b644da06dc2650306036a4c6c94303f5262e38684bf233526263878d1a930b05d451249838a4251824bfc3b50a4a46624b1c3831e26258a4bcd4c51779258e4b7896292ef448c219872e92eb015402c927091f7135c97186c711f605ba483c415120d25be26b896107e20fbc7a784690d6a1b2449b4967840224cc2f2496389ae0fc47a7922108d125861c188a692b7135c1f883ef251a0f044ad49078d82241a4adc5532381255e23284152395254ea388200832b409482f81951fd5253e1c5854b2751105e2508416929313f476d4625929218922d5c33f038a0c7488d89330b5617924a4c947212a18b484e49478c5218cc84b45919ef207fa0c3c4d708ea16441c186530caa53743048164830b10bc99292cf030a061c9b5493f85ea222249bd35d0c4124ce100852d03f524c642b85ce925712b42558b26882f105420b9243004d249e12a9476924b194c328857d02c924862ac854d0769245e1c18ffc922b00bc8914909822a501a170c38327560b841da490380b644d21ecc4c907b11ad626c86b481fb03fc07e801a91e323c463c45e184ba0ad22e7c5e10b9e009a47ec41508c523ee20a91ea91f307140fd446188c23f6247ac419170919d61528857028208aa326c6090ca509a63ad83250bb21ca413486750c99239e1e0806491430c2c45048e581e22eca470c5df0b9a009a2c9cd190c1e0d1c2c9874f1baa1cfc3568164909b1d5c99943b987722132469c77f109923462dc85bb156d23363678ff884b7096c40a48798a3619c633888951095215e388915a90a71c4450040bd817a283a3c0c0bd0f011dde05e8776909b02f442644fb817a)) (q (ReplayFast.packedGroup 6 0x25c3d887b7277220543f490d285f750f48c142e587f20bea0c3cd8514fd059e25781671f0a10bc26482e516521a0459294c509c22bdc4349483219e061c59342e582ce3e1421782e523de2c8c27294c510d22bdc3d982b708322b92217c4af085d113634a835f0e8110be7c2842f0d0211d40b3882c885f3e140b382e508ea113426494c50cb611d47c284d702ce10bc5de843b177510be7c2816708ea1a2ca41842e8cb71324270886922821f7405580a9219e1e543d981670cb624ac4b286b69257433c99587950f66059c7c282b712821ada32dc79502ce271c35b444d899231243408c4509c253144348bb7219e520c2268c4688eb12bc17281671f0a196c495893f25320ffc23a493f9256527c623492b8672210c2638c4526a6246e5db87e7856e33f45bc465b9f0a0b940b3865b06721f9a32dc3390cb6210e2fb8f9a8f7347bc5c2465b988a4d4c6568bb710d2433c226c2b726562de2172c1671f0a4f3c1728b290cb61134a4f892a8cb7131c32d8b2485cb3e149e7816705ca1ee241fc82d095a527c626482d857e25e23dcc4af099225e4345c2b719fa2dfa23ad49f23de304a172c2e51f0a059c2578339098e53143ee8f9b014e17c4774842f063e1d8c345872a885f2eec15b847485cb3e140b382e50ed212b419c87dd1f36029c2f882f507e20afc21742e5895a29cc86787b30672131c38584370f7234a47cd8cad26561f746478eef0be2085442180a70d2e03b46d583b7103210343f0831905c91ee6256841916f60adca628bb88cb734a457b82b719fa2b9223accfd16f9113615f94c515ed0e2e6c28ae4830f4cac15b8ae482cf059c255903714e5059e0b383fd0716061c2268a25167911360c3816707163e1422693cf144a2d12226c18702ce0e2c1fc84ab067628944ef8b1c830f059c1fe83f907163e140c3865b0d0211346168c7308ea24dc05384c9066e04a461087be8cb7061c0b383fd07f20e2c255844d144a31cc615833712c653144178bd2889b061c0b383fd07f20e2c2558339144a277c615418782ce0e2c7c2844d0cb61a041fc8187141e2ad20c3c7690d020fe425582bf030e53145d8465b9f0a0e2c0b383f9089a12ac32d87b9141e2aca3dcc769057e061c5d780f114e647b43d985f10832249433c8b708cb728940b3444d87f212ac512844d279e132428c8cfd0c7b0adc5cc46178eae20ba226c339089a4d4c26384e110d21ecc19c89df175e106415b8b70889b277c6174445898e12ac50884e0830b2d044308a74830310645754167830212ac26484e310d2433c0b3838b030a092a1ecc3830f19092e255863d121a26f20c2c18102ce0e2c2268f84830306140c0416783020e2c7c283d9030a13240b381a90eae20bc22241a98956138c43490cf168a2d0c63b882d1911059e0c284ab0f7212ac26484e310ce432c79080a70676061443482b70f660f4418c8c7d03524894125808b02ce03121ecc4750ed2424a0c2c4ab0992138c43390cb066e2cbc093418189563e141c58181030a0f6441f863d095613242718869219e2434642444d856e12ac26484e310d2433c642890d07a10f663b4846f21250616255833707b2029c0c0883f140506067c48f8503020e2c41f8185088b113427288690f6612ac31e865b190613647e68951088a057c912444d8c2e13647e68951089a06a230bc4ab0c2e31da0c2c83f1f123e140c0838b0309229e2ea8e3a889b1754167858b0ca906162558423089a0cdc1ec80a713ea0b0c0c2444da79e139443490cf089920fe27288691f123e141c582b7107e0f440d4886da28e489241fc82f081e0a34255833707b2029c41f89d513e920fe2728a0910cd1ee631e865b89ca219c86594371e42011c255833b1f36323c29f8869219e1ecca6280ed123e283231ed4c51601185e2728867219650dc790804709560cec7cd8c8f0a7e21a486787b30cb603b450683d08a3353145ec444da98a26a45ec882d16a9108e255833707b23e6c2f889fa87a3380457741a989ca21a43d983d08303108c7c283411f1213643a086951f9a17c40d4818119020e2c255844d066e27cc1ec444d89ca21ac3c2886d0f0e12ac41f89bd0c7a1b8431c85b916811116a6287b8884706040d48f89071612ac211833707b2029c0c289f48847139443490cf0f66219c45c90cb095631dca628f2119ea4c6ca1b8aff123e2c04023853f0d2e03b42df41819f0a12ac7c4882f09ca21a486787b303520e2c15b846d066e45041ec80eb014e02ac05484d7030224fc6b28e0117322e544ae86d08303368c0c041a99f0a185c26c8f891f9a0d043a084e510d2433c000838b058611b48498e07088a113481b9073035227d41f28423094d06a60c781a9036206bc027909b1d7a14641cb87ca8c2f3e2445384e510d2433c7c2838b09560b0c1ad846d066e0f64053905113ea08440d490a5131e185a453c2bd1f0920fe43390cb130918f62b6856b1635185e255833705b21394436878710d21ecca6287a70c7a20fc45386171525229e7008a7c907f16e42de8a948f733594535446d9c022bbc4868aea87a338046b28a6887173e14a4f8f8507a211b44bb84ab07160fe43dc84ab107e53142648bb119fa0adc5b9483f8ec612ac19c8f9b0be2194432985c50d62154417a80a705b11ee658f8b1b098e4d4c57a82b719fa) (q (ReplayFast.packedGroup 6 0x432c8c187dd178a11144fd442389ba0afc09741a98352014c25584c908461dcc67e892b26a64fd45cf93f116991dce264887312362f0c5fa91830f7e1ecc9f888f48847132425584e110d21ecc6b284230ee624ec41f8b10927712aca58884c8ee72fe4a588aca884713242118cfd27ea1dcc54093f115391dce26e94b1025d108e264877310e506a602981a909561324211892b98ee20fc444d4c5178d108e255888926a6138443493f515f22f1461084229113222448dcccd10ce432c91b4889978631743bad1832196080a2dfc77518b906a602984c90b7e12ac0d484e110d23084630883f168921ce5a18c5f107f0cdc8bd41a980a613242df84ab09c6219c86581a917f21c5c58841a98956132427188690f6636140d4833722f61ee615b8b888b7f12ac19d917b0f7220fc7cd8cfd09c2323c777853f10d21a5c07680ef0f66433c61085bf056e2fda41fc4ab0ee70cec8bd877323291ee6255833b22f6138c645888910ce21a429f90cb0f66433ca1b8d8501da03bc3b986970b7e0adc4c38a0d17ed1dce3d988f5056e2fd22dfcb87128a16fa345c32d1c7115de4b594c51739139618584af0992137e196857682cf2ef4065c4af2989014e7c280cb00a6059c340883e82cf059c02980b7095e0afc8d685f105924c7a029c0cb09be12bc0b38053016e1324a6284e50ee60ffc34589790e522e9a345c5b30d151dce25794c50992246a272c0cb095e13242708869219e5314029816709ca1ee44bc81090e9a1dcc5dd885915151ee615b87b889cb12bca6284e5176d1f9e656911f0f291ee68678e0116fe520c5be885929f629fa272c2b710e5137e0b380cb09be014c06584e50f7234a45db83ff23de2e9a3dcc05301961ee41ff82b7098e032c67e91ef16cd1ee626387e689cb032c3dc44df840e0cec49d893f1a5213944b28869095e1ecc6588eef05b2137ca2f80ed125524fe5dc84af23f924ee10384e510ce21a4865877b0f6650dc79082b701da38044a08a7f095e517c495c093017921ce7008b7888131da415f887280a7014c1af840902cd137e55e84df151524462de8c028a47091429148f9868646da463c76327e21ac40bec18302fa0b3a439c611250a036e05b931e806f00dc06d40cb81963e12418c4c910ce21a443990cb0f16460c8c981c5174a2e8ca5982e722151e9e3d98c0b1b0a442c1908b648e53187c2ec461b816e4d222ecc0b724a50b966c28d65150d032e06582e502ce1764340861b0992527c2558c731a2a21a416287b31b0a2e6230dd49f09920cfc39490cb2966460c0e282bf0c351ca626484ab0f62219c6c28d15058a2e4a2ecc053019516de05b8611263d102605b8611081208b40d8865283cb090c0f2449390ce21a486587b323063272204c0b70c22269a17dc31f067e0714394893b0bb216dca2181b70ca90bae2f892168197132420482e502ce0cfc25580cb05d6124c41882fb19fa5314270886910d61ecc3c28d65193a1e9c53d84d90e9a0b0c3a08a170d2a4b5a17dc4c9118e0bea418c4c90956531430dca95069e2f4a249c4c90956124ca4184e110d21ecc4264493899212ac47684e110d21ecc6b282b7150d0bae2648167067e12ac18e81c505d623e4386849309c221ac3c2861b0cba439c9ea85b50bbe00fc7198f19026202cc418461b867e13643a6925b0e82186c34a86bd0a59124e25589111b0a53145eb8b510e9a124a488c4c90f621ecc8658869230634545e848f982ce0bac25592e90a3123b62648cfc85d70adc17580b70da50bae26485b319fa2e62065c4c9067e12ac443886710d2432ca5987b323060bac0e28d851aca23b415b8a9101962a52476ca85150e032e1fe80ca910f132444345b78bb24f52204c1670b6e12ac264868d0812221c433886921961ecc8c1884d1939221e25584e0909b0adc416440982ce0b9434684c9095621348658409230629cc3d98d851aca29ec9f88a94909b132425585ab90ce1382204c167057a0cfc86588b929663c8444080a704420d7c4d342e58b560b940b3831919e61a0419f84c90812213456c820305220afc5484203863212ac101484d86321324204868109560c7488594650f7e21a48c184e3081e11bc5ea8887190d20b66c28d651511205e078833314c51976433886921961ecc8c18d8516a916ae172805380a6059a172c16705ca16ac32e92e90d6f516c18c8cf309561324a628409150a0adc548465da5d2132432e45ab85ca059c10384370b561adc43494fb03851ade51284e48b5716ac4fe84c70cbb33cc18c840915a916ae38a80b70b56022c48785b928ca31c2172c16705ca16de26c884c85cb059c103843705ca1a340e1d45b19e632b40e1886710d22a2447690cb11721ecc8679437263633d407780ed0a7e28320e1d45b063233cc38484ab099232b4a62886710d21ecc8678c7d023a3d44715808f0792036433585b71efe205c20682b703861f8454b833b10290b960b3833f0d1a27f405b8611267e494c0df8709095633cc18c891115620cec53982e5191e3e6c3fd87b3219e03bc076853f0cba16fa346c33f038a4cfa33ac1c511f20bf449980370ce900ce198816d0065196e2e08c72892713641a087410d861af434984931f9a1a3447081c913250bee5eb82fb15b511d61438650885f359404b93ee87f30c5c2e087091aca) (ReplayFast.packedGroup 6 0x20c605092c6905b0c0c11082b4890f2084243885c8fbb4a2c15a47b9828a28c23d3c0b500351df625988a08cc70c2c197870b255e208c67284cf061612cc19792af235e25343318821012a032486580bd02511dd60e492768ee749ac12f474380720582396c1c725e11c9e54781e115f515de2b585768e47078459a41398826006a09bc1370272205231cc3fb0ad218e236fc5f723bd1b760828f8c8d6f04147d2468d91960fca332c4b708691976332872086c70c841b14571863215c20b8c34519d21d0c0b886bf0d8a18044cf8654891311ac244463f82ee33a231ec8db0f6118ee04b93d91ac91746a5c94ae8b7f05dc3a2459384ba0a2a2c8c4b325e515de31d83cb0c7d14b638688e722b9138e259866289bf0b4c47c82d08957164417b899a88db19bc36f44458ea24d0221dc6b310e90ff607582a0871703cc125c24b1b09061e24190e082d33e140b3c1670716032a0b3c169030e12bc0b3805307fa51e443390cb098a10ec2bb830d09bd059e257805302d2059c0c38445020a531407984af28f221a486787b3177638ac41f8c7d0b6a2bdc045911b15161f9c0ee8bb70eae3e92222d4c51765032e0c3805302d211142628cfd01962d2a1a7c51f0e59061e0c384dd069e04bc1c5d3cd02cd0d3e0b48053095e0e2c1fe947910ce21a486587b31b0a0d3a1c5c4af030e059c0b480530e9a1114a3c88690f6620fc084838a888b13242224447a79e059a222ccfd16e9061e0c38f848877505c5f7434fa82e2d620c3c2b7095e014c0b48167069e51e443490cf0f66219c865917b107e362416a838b014e106421d8d85023e2df404587950e3624a40c3443b895e36145bc44198eae183c44c434f899233f41a743fd89ca2fa21e8c4c70f621ecc3dd88b910d222dc98d945d09c5059e27283d102d212bc20c83fd0672059a1fec169095e0adc1fe441986722fc21fed47910d21ecc43390cb246e36145bf43d180a613240b48c3b095e2fa4029816907a230dc1fe949f18710ff61fe82c516e90ff619d80e129860afc47243d1a6a633f45d9834f856e2dd2172c109161d092e07094008407359455241e3838208d40f1416989ca05a20d4c74f0c1e164c8f48fd6834319fc284418586be3ee20bac74910bd05a67c281a902d205d410193cd03520f4416284ab098a1384433884f219603cc6c480a7034212ac41f84c509c221a486787b3030a1adc6b28a76840705a40ba81a9279a06a402993cf0406136ca40844509920d3c56486b7158d0686223861f07e21a541bb8440830302dc0bc934282d31374097817503520ff4255805303524f3c0c084c509c221a486787b305ca36140b48e2a83030ff425584450992345443487b3219e24341724175830205d47c281a925d206a49e683d1049606821e8d3cf035106860d48053279e4f3410141758302014c0d084ab02ea131427088690f66531420c8b4682eb12ac5cf85bf0f62432c0ba41a183420604255805303520f4426284e110d61eb421d424b895613142708869219e20fc125443b907e5314a4b80e115bd0f461e883fd89b610ea1e8d3cf0407132410141819f0a0adc0c081a1a5d206a20c0c1a900a612ac29681a1057e06020d0c4c509c221ac3d6883f292e0384570418189561314270886b0f5a21a43d9883f292e17440d083fd279e06020d0c4ab098a1384435883f0f0a21a4867834507a2068423645d181c22bb21e8c2bd296212ac26284e110d20f4496992248a5b221c255886910d61ecc3c285bf057e13241a288f50ba206863a684db03421d0428084fd0d2a14b22e8c4ab279e1c9c4ec8d85170d16fe6c28b5a835313940d4451989c2219c865941689ff1df44254493860e09040a2943905c609ca211c3cb1ca906a60d484dd084604bc02984ab0992124c2708869219e219c86584ff0b7e243428c940b0cb916fe6e58bd489ff12ac264849309c221a43d98d85219e13fc2df890d0c7a213425584e110ce432c64f86d28b7f0adc5ca44ff8956132424984e110d21ecc6c28c89095620fa249c4c90956316c68a886710d2432c3d991831b0a1ee45e344238352014c26e812f09560ce426384ff0926131c25584e110ce21a43bd87b3057e108a249c4c70956124c1fe8d15253221a43d98d850e45124e25584c709c221a43d982b70e4d080e255849301e2460c68b90cb07fa080c62c44ff8956138443388b90676531416c931b1782029c2f883fd25320d3c57c91d11519124e5e289d91781111662c8cf3158909a633486dc838702d403980c48353014c0d481c3081209a42228ccd10ce21a486587b3246e281a222d35109562a749a78d6484d312ac1348445199a219c43488310ef61e9a222d35117f22fdc10190cb0ef64dd45cf42fb9e3205020e1c1a909ba04bc26481c3199a0bec43487b309561a3441682b709250bee25583388387014c26484ab038633f43dc88888387014c26484ab03861d8c17d934f084712ac6c28d65158e2a049a982b71519070e264820709561a342df84e110d21ecc6b281c315910ce619d917a835306a402984ff06710036a48800d0ba2171409f4339899212ac19c8423088a20fc63b444589922f1c3ba8c60884712ac2118ccd10d21ecc6c2883f16220b145784423857e2fe219cc91b084612ac27088672196460c57c84ab06723e6c2f884e110ce)))) (q (q (ReplayFast.packedGroup 6 0x1a04322463b8a52527c30bc1d50a522bb4326861715ce4fd431d461783aa14a4065864d29422bbc6568867219612b4a628adf0c2e2bc419d879d1f3519360ea8aed01962bac3268ae70d262bbc2568cad0fce45ec4348a6905aa433c496871a8d2707549fa8af101961074294464d83aa2bac065864d15de32b43f3886914d2028c17e89b3244919360ea80cb0a521304349864595e218e619d84af0c7114a60ea84e515c107560ea82c51f0907567c281d50a52059ca5093cf095e1324a6284e110ce21a486588b90f66433c15b8b031602247c7909437263633d463e93c51ea238ac03f80ef01da168c34b8699004a19b446941d583aa3e1231cd1ad247a0b62294c4af298a0adc57f41d582ce19140ea82b7099218e425794c509c22c04294886883ab059c26081d5056e18e626484af298a138431c891f160621a418a833b0f66047408f8eef05b2036406f80bc8c8b059c9e6864d195a21a43228529a19e14a2322c4ad298a0adc322464da79a12bca6282b71601192e2b490888c8b2c0453587e715f90c8e19192688c774f3c578463994f229d49a98a6a87bf12f43d990cf278a31f47a88e2b01ae022c33485b50e8e0f7a105c86f06ce0002104c85306de0a1a091c0f10412048c106820b25fd07e696981f8887b04f421e42e3861e12cc31d82e321e1173e32088530b9d18b61dd91d522b1182619691571042208c86581290db6049a2bbc32d0e3114a693a8640887b45641b7843c891f0ba48b1446980720dd2217c063020501de03b807300350fde04f8e26830f061c9c3885e830f061c09794b1110d0cf611e857683ab028c2f192c6830f061c0ea93f1025d0b3e45e87bf13690a462eb8749091e20a432282e70c0e1cfc2a6864a84f302bc9aa40ab815602a446941e389ae24240504187825e527c0ea812f03c6061c5478a83159e09e44b88ad283c704bca4f81e284db4934a1b41e384da075409794a1063e1d8c0c384bf0e5619a413c81e316ee50fc5c841e383c6249c9de880083c7078c88c892684f31d8c25f93270b8a0c7c39580650c0e0b3c2c0865284db07540978187169e52845da831f0ec603846b287b5100a12fc993872b0b8a19a403293131462160432641e39aca310a0c3c1d5025e061c3b1831f057e12fc993872b0a52171433d88c70282485a0c3c1d5025e528415e8187150629c450f8ab9096603846c291650f621ed456187ad29062b4c267846922422ab20c3c763057a52840c38a2d15d22ddc0e08235062a09b421741878ec60c7ca50830f030e051425f93270e5616d433480e104f2201c40487e906ae35940f18b20830f1d8c15e94a1057e28a4450833701c21ec49c790cb14a2520c5308f21014e269c30186090d61043e070810f030e092a0eac1d50c5a319c8c58bfb05222f24a4f8d2918c50a4614881d523160adc5fd429183aa462c5fd82911132318a148c29103aa2f245c5862d12e2319a148d18b03aa2fec19e863929da296c5c58acd061e18b4633831f0e1a038419d84cf271e313c25f86a716660d7c1fb872b264e19a4294867b262620048658127025203ac05389bb11de0a4417f46a7846a070431d8923187918e60ea8b8b0c5a319c31c8971179118e68c581d5057a2fea316c1d523162fec3a6885f03aa462c8848bfa8bb328b412a8a30873f1414792426f867603ec35391cf2831087659c8bcf02da29820c3c1870f5107568c5885d03aa2a7ca4f821d23162a7c15b941a843b2b4c8c58a9f1506087415f82c9151e038c50f421d843a2b4c3868acf27ea506c561826f09322ae2148c6c9144d09be567918b153e0af450f856b27ea2b0c54184b31b0a1ec43db90cb117220ec7909437263633d405380eb0be21a542ec92bb155a0ddc03683fb073d08768c58a9f11322b4c53885f7099e0cec8c58a9f063e1c3456793f528364c748f68ac3117e230446180eb0f0a1e1c3e28f21014e25bc55685690dc619a425f884f0e5e2ae42da863883d30d7c89941d5825e502c472812f10ba087444c872303d252d4a6b830f04de2f2c9ba80dd01c21efc3d9886b03a909be38693f51a5212645df41e98e460cfca5a830f03d225c41488725187d07a6187870b29ae2ed45e585bd1aca025c46d87b10f6e1ed445c94b30fd21e1498d81bf03d218b413788148e471c345e78b910e461c9ca4f8c6a8e4f3c2424c8c548e47310c5c88bcf01e209de259824a843b2394097870d04ee1c8c44c84cf0e4e08e40e085f7043a47b40538677222d1c8e13b88e50e4604ba393cafb15d225c459a4723800e1d7c3918d290e4e2ed213bc85d04ed239609782b7110d236e18a85bd1aca10bc3d881bf296522866b28a4c91331d7c0034887825e0d7c00342778e1a2ce45c880e1066e078462183bb09824e3c62a84d7121209dc43ac0b1016a0dc2439c0f323d921ae0ec811890bb21749e6812e8e471c8c61f485da21204ba418c329061220c2427ccbf02522b0c053867683ab2f2c5c680e104aa0752418c0e129be09540ea8822890b0eec24247c7899e524a242c90904ef135c7fb91e508960e3441841d590061ecc08e811904e609dc24281df03aa26fa128c4d909821c341dd927b23ca2424128838d01420f7c880816f0bce10546db898885f3275c26d84c124f6094430c87c702de019417c8852909b136c425c0b72855) (q (ReplayFast.packedGroup 6 0xce625d875d09e10c7e3888713004d0b661a3906284cf0b9c80841eb87c6110a0f1c267003507569cc943682d3134c25340cb8d360cec98440a980a602a205dc5bb0b722a6a054c7b9151d014e05d82d9019605a40298f85294207544768365170d014e05484af02d223b419c805303c60c045c141e3898e0c6425780cb040e0dc41e880df01b231f42ab85aa80a7014c25780a9067205a447680cb170e2e0c0fc86df150102a61e7816911da02a45ca81eb063e21a466681e2863f23b406580a90f66433c63e87951c56022c4948a8883d7014c05488ed019605a45cc81f915120c5418f84af09ba2e2466680f3298a1c9c43481eb16aa035c3d980a7057e047c4eb808b09821c341dd861d258e0d9c28785cb08fe019491d43cf91da0f3c257816911da139419c830116b50f3e05484e516c9069e0328f1e82830d7c7f54037838a0d0c42b8141038a0d0c42b910f030600dc0b281fc8197069c47680ca834f069c16cc4ad099205a4258919483c70c045c441a785b20f3c1ef84e503aa05a40d388ed0c722e1a0d3c1d5099205a405494a12946265c0f181a715390f7e1ef84af05b21074a0a8d85170e2e4c8f7929907fe2dc220ec4af066e0b640b4825111da210c5c143cf895e0b64054841d0bc6075426482d902d2078c1e7441d895e0b6405483df083a178e5cc83110bc5107626482d902d209441e7c0a919fa2e22128c20b04a2045443a42f989b612f417c88750fe649ea17cc4bd10ea0be2054cf85015221340b44167838a0c7488d82fd126102a6054841d02d102a616c88ed019612bc9e781670d020f3c41f80a917050f3e41f8b8682cf059c9e7864d079e1c0432280a9928a02a2380c3cf0c8a2e0a326c4af107e19145c345e381c21c9a28cc3e5094d138678e86510a42194a262c0c1018d078e260870d290e0eec22381e286cb02dc43d427d827a19420fcc0a30bc60c9488241d584fa07e425681d502d20d94326883f01950d96262836503f30754380827d01e602ec25784e5298a20fc0f58b6316a6032c053841883ab09f426281d5095a138443490cf0f66219c86580bb02d210dc3d3851910122d943b48c7d1c5636240fc808b014e2a2406281df0e91202625683388a33131425685188f4f13140ea8365895a0d9427041d584fa02ec3d381d512362e623d3c27d0176139448d8b648e9334e40634701852205a22edd3f5180d07e62ed93db03f112fe3808fea894712fc2518434866315ec3d340678166019a10cc3310431141e0fc8d388277141c09d44bd897a1d22356c32d0d591ac604f86b0888f02d422347c789921f1a396c0cb15d10b6613582d88af7026c396434f881e15ea026c04d0e7900a6014834e8da3136c1dd84bd0e9221d436847e390121f8c0ee8eea9013402468e90548e4f132439384e0900f1704488474f8b763132356c33b066e2c42326c74f0c1e0b74356864c834f12bc270886710d222e43d984b128be022ca438bf7034e2006a468c06834f302c0d38bf88dbf132425784e113a61b7a225cf1508963d3a36fc867219650dc43487b3095e0c5436f945f012603242ab450f892a12842874557a1961c2c19d81370aad1fce17688530fcf0dbc0b7479d9dbe09c477c41a78962069a1fcc1c107f11d2608a84130d4d1d1e6059397174503ee5fb80fb17451cfe2da803f05391cbe56288d115911a4e4f48ac08aaf50dc05e8f208933106c14e43bfa51a155c9d441cb940e2fc206dd10b0f7d02ee26e826b05b202ec0b4812f0642071419f80a305fa263205dc1691f0a0adc0e58301020a035413582d9067e184405d80da839713740e5812e86e312b418c869283970b140e54279a19a475a0e5c16904d60b647c484dd025e0b0c1b3859f056e081c0e5810508fe3efc82c90ab04f23b1406080c31a7e031c78090930c6e0da213cd0590346220c1cc9092839709ac16c8367000212620cac0b30fa102760e580af077e027404440bb84f202ec1b840a1814201020bdc195202a25540ca406780e205ec0334727a89a21a2392c39520e90a269df89c11ef6417a016c02d05111c8e13080268dbf0c54257811c8b1f16142c780268d630714190939a85b3032c1ef82d88d4f1c3c26d92b887bf12bc41f436590d205a421b8364879f10dc256947910d20d9626e83de85b3014c7c282d903aa05a416284c9095e0d94a6282b717890d9626e83df23290b660658f8500a60d941e782d918b212b435842d982d20b6425786a685b312bc05182fd066e0d0416c80a7056e0b0c1af938d0626136c30c85ce879f265c0b4436581963e140298169079e0d9456288ff01522b221b2c4af0992138443487b3219e1b7ca2f836518b11b7e257833713a61b7c4f280a918c11b7e25784c909c20b6443480a70f66517c04583bb09b61b4631683f2879f12bc1e786b1a98a0adc5e043cf898212bc1e786a7856e274c444469387a20472326c6510ca615f409e40538602014a322c70f124518ee30686528c2f208c167915689631ecc86784b08433070411a82188a531fcc01944858b760c5c36f40a9895e0cdc2648eef05b2138402380a910d2433c242430184160c04491448590b21b42128c4d70e1a13041288484888f135c99441d5a942111a065c6170a5207540658ae70c762bbc2568339298a2bc48978ade8197185c0ea80cb0a52) (ReplayFast.packedGroup 6 0x242c27b8ad90e661cd47a88e2b0d421a8c2d2851b07920ee2449c7590a1a0b141b846bb88f21d62286c47901c209ac4948ac50a1a2b6419d84cf0d76530c4978ad68d7703ac07882a10d762a42286c40f09a212dc3a886b3087608c4449818d0aaa0bcc29c935d0a1924a625b81a511d22b620d2c0f3034a48da3a7cab5246e2aaa343c47105c9121e0788355090e1a1a2bac7610ae9079e3a481450fe5048618a812103cd1a4e42c890f114622ac04980d90aad196e349865b0b7a1d3a32dc65b189109ce12a80e104e5249e292852b0ca9248e2dc88a2923f109c062412986322434451890f115600948658137024e27fc094491b928e18943178637215d24662d5823d0bc520062cc919927851766174932c86e320042ec8370900317645af830b100246a45c1480198fe20022ecc12d1001014e02985d8843b014c10e418780a6061a142c053050911ee029847a9223014c88b400780a6001a482c05329ad23e602990e891eb014c89448f180a62efa477c053120923b60298a7091cf014c59b440180a61002472c05318c9237602989ee91b7014c63448d180a63102463c053187d101e02984069183014c57d48a580a62d3a450c053176922660298baa9113014c5e5488780a62f32441c053179d21ee0298ac290d7014c60b486980a63142433c053189d21760298c5290b7014c62a485380a62f7a427c05317f5210e0298bfc907f014c4a5483b80a62a0a414c05316ed20760298b809013014c5ae480180a62e2a3f9c05317191f9e0298b8e8f73014c5c847af80a62a3a3d3c05315a11e7e0298ab88f2b014c54f475980a62b323a4c053159d1d1e02988dc8e4f014c528471380a628b2388c05314511c060298a1e8df7014c51846df80a6297a364c05314c11b0e0298a4c8c9b014c52d464b80a6290231cc05314b9101602984048c3b014c590460d80a62caa2f1c0531669176e0298c3c8bab014c5e445ab80a6318a2b9c053184913960298c6689bb014c62144c980a631b2263c05318d513060298b38897b014c56944af80a6309a256c0531355110e0298c0e887f014c611441d80a62daa1ffc053162d0ff60298aac87bf0cec2678691117a1efc67a8127079f1a541fe437180a62d7c5c5830b23524df45c1882110461344235840f1a421a445ca874b17250b96267875884071a3c251411d8ec231fa08dc4cf065a03c4a18918305ae507a01bc5b50baa00fc01b40fb80a62ffc08d80fb08d62fda07dc3710e8e014c101837117460ccc21b80fb023a300c266811b17fe13543aa8cbf0f82447417283770c1a4ab2101c05306e22e8c199843701f62ffc08e8c03099a046c5f7820318161d544478b0f0966459465f8b630f7e1f043d9880f223a18343cc8fed1aca0b941788695154a0ddc12f83f1147602fc87b437180a604746018bff0406206c6054203a46e014c08e8c0317fe1f1446182db10010476029811b17fe047460593f506e10476029811b099a03cc5ff84ef04061f0488e82e50f5a1efc3d98623086e04745f283cf087e120c6c2847916c6301c2b483df0572109451d43df823604745f2810502220e547db8fb10a9a216a1e7c05302362ffc34a8ce917461a7c1b8c479180d0b960298bff08821a5423c8c070d361a7c6058ce91745080e91b871705c9046e0298bff06e2134c08d811d096e0f3c1ef8c03020a0ffc605943723da1efc2f885f70f662c3c05b834324f644c41018bee87ff014c08d8bff07be002c25b811d07fe476408180d3097a457a1ffc053023a2f946018bff07be02d40308063200a0fc45f7861f07f6280458743df80a6047408d8bff06e212dc26983cf180600045f28faf1a820fec5f783bb10a6452c209887507e617c48f687e718150f3e0298bf717fe1e7c46285db18150dc608d80f317ed046e08e8371011600d4180805317fe31fc20784b709a22f945f783750966149429790d101ae046c3d88d2118161d544748c03180e0fec3254371879e047418091471e4e0dc21e8c00f078602e21e7c053023a2ffc000840f096e1344868852f079e03845b1867f0602451c1ba8009005e0dc40628041084e4574938818d0df61b248fb43cf80a62ffc868852f023a31fc7b38ee106022f945f7837507f60f2c0178c031ee639a432483991ee10dc63f181ff15490d3e361928e823b014c5ff811d08e20dc425b8c7f081e0e0c8f5869511e2302c134c9190e521b1c1e0834f12b504760298bff08ee014c5ff8bf7079e12dc40e8c07023a035c1e8805317ee2ffc25b8ba3210221543e0840b0f0a09a421a43d180a62ffc08e80e116c62fdc1e784b7103a301c07984d506e2300c1a283d1057228ec2b58fbb275a0dac44e43d180a62ffc08e80e116c6035c5fb83cf096e207460380f306e2300c1e8806900f201cc0888a3b02061ebc2b580d3114a496421a43d1868a12dc40e84d506d60f441da93ad057222721e8c3450e1e018c081811501a6129c21a83e10e8a1b141e0808285ab104c217411d97ee0f3c08e84b317de0b5419b884d161d0b569c78bf6823b1334079857305aa500408e43cf80a6302c1e788c317fe134c19d837118064fd4603931b0be217dc58780b724f62fbc2598747297a0aec5b143cf8f8a48da1b8c05317fe27740298bff09de1d9c3aa8c0718164fd4267833b0eb22fda172c2e51815))) (q (ReplayFast.packedGroup 6 0x6540eb812f030e221c0e687e7279e13244b888db0592038c36f41cd830e221c0e68227030e0ccc26793750f8a230c114869d058a236a114c7370be2194a0e6c187058a0b0c36f8359039a089e9e784c8839b061c46d888701e20ccc26793750d3a1f043e287ad101e230c212825f05361cdc2b988e702d617c42c4910f045619440e6850684471ee469487f283d30c2ca1841d7825e06543ab87630ed2066e26488871a52236a0cac223032a1754078833303ae0d2c0cd81e909ca133c6948a630b4907a611181d703d2066a111c1d7033609ac00341e981c206542ea82550ea61d342d5911111c9075e42786a3032a1754194857903370dc40cd812e80670d0426c93150e8217c434a87730065066e0eb82c50335075e0ca80f10ba9066e0f488670b5606542ea8d2909ca13641a081d7089a066a0ebc3190d45066e35184b5032a175469484e5063646443fb866901ae066c3d990cf18fa1c6c04582c303ae0a2c69f834106360bf4921815f06be19f20ebc5b5011606542ea83330d461c241298dfd0ff6075c3ac419b832a17543d5880d113e044414d86e103360b0c32641e98b561a8c0ca85d5086e1a7c0828333197e133414c938f10aa44fc3df87c105ae120c86787ad223a1e1438d81110882223437041e5878603f435a4195825e0afc2d58187056e0dc4a2d88e4830706ec2cf417da01a1c944498eaa820f04b401b40ff99ea31c201bc17d081200dc08380ff0d2a0adc0ca87f30f7233d445e90cf03ca51940c141e5856e03fc34a80370f7233d445f8785057a1c4c1b3841d0ade1b820cac037020e259c07f869519ea22f43d99455020d060e41d8861105105f615f8037056e061c4bb4037867e0d7c07f86c50d7e1c3c15180370c1e0d6c24d84e0806f061c1af80ff055a00dc36282bd056e0ab40c3895507ba402c230817a82cf1d242dd85aa820f061c08382bd0dbd041e0c382b70fce03fc0c7817d055a00dc3d38163020e0dbc47281e511a100de07f833f063a071469e910f017e02bc2a9911b1266059c01b87d282fb03fc156818702fa1e9c18e81c5122505f615b81870fce041c0f488e4820f0adc0c387e7028a038418880ff020e08b420c85f10aa613249ee833b023235949c7808b11a22174360843c820f061c1ad835f01fe0a8c15b87e701c20cfc06081952496041c18182230ca2194c290854d0c0a0bfc26486c106764e3c42e4107939a270c0cb89c881ff04b415b80ff06be001a07fc12d057e061c13e82bd056e1f9c19f835f06b60b74070831109920cec9c7885d01fe060c3d38229055605f414f8227045e17c411093dd0232359404588d10082041c42b813c820f0104083882c845f08bc0e68651030e194c290859d0a0f0d9c2f64227867e0654113821f2496194432988570a42009a114c1870dbe0b742648229014e030479087bf0f6635944688507032108a63ee87830459060e1ad833f038a060c114867481ff03fc4b7460ba0b6189c82e43498976061a0c1c1830686071418e86d510ae26b4152427d86921c5415e82bf056e081c4bc835f130a16d413e87b928ca25441b386510caa182c493859c84fb0afc1a4897906be0384a2d94552432131c3d8866928ca432c45c8f1f0e924c6c4408cf30be2060c13e88c6930b12d418c871b121e228c45580e101be03642ab87b888c30af415f925e87bb0a2444d819188c24edc0c883dc92f30adc15f871512ef1dbc003434986be1c5415e82bf056e487c16e834912aa25dc3f985ab29ca1d224bbc97728b60dc24bbc71528b620ec12185bb262e17bc8324349838a0c741a189630daa215c387921f13760d2405f893292df0afc15b930b01661f724b5c4c912cf516c2634965a3da12f20b4c4b9077605a22e0c5c112ca288c52749658b7616e450e45c18bb628842e08a6492c70d0c94e495da8b61d224aac6df0e021c4ca72864c92a31f9c41d8cf310511f761a187dc929725141ba49478a864a824a2c03921a1250625b919a927724ec5f1493f8b02267a49dd2fd17cd24c621f84af0d3a226219ac4af07fa0cd440a831d244d11862309024878b0c841e281fe89570c841fb815d078b12ac0fd412986320f14094492d8e2e2b82331c7ff0cc524ae3a88aba92530b4434785928db717dc98e91ed283a1b6c45e4129899e1c2c094490b9002167a47acfc11d9a042c7bb484797ba133407994c28f371e6c423489387263afa392c3990e491dae0799001197d17862c982d282ef0d140bb85e105a5164e19085928ebf0a2c12e82d08b7f0d142df47358016482235dc0d302050f1626792d4834f14bc464409b834e009a044c1c7013602241e289668bb7176c35d812d17d51aee2ed86bb061611ac39a46bb86161aec624893d0e6b46a461a46bb8bb61aec25b84d509e20a0447a46bb8dee30d2351c18711c91a6e34d8487865e4952091c123090d1a86410840f08d634822b1c4bb0ac51a2634490d08b4b169442788e50ebe16aa2d2c5a518021d7460145a58ed61d94637456ba0ca53e482f450d847a08e4380440b8ad215ac51f41298b7204a2119c6950be208ca1dcc1870f4d020635d8ac50eb213344498aa106160cb407994170a1a1efc3e283710f66433c46192f515ae1c2425a94c318fa12dc34480d7086a102c40c80810d162a42040c0810eb24bd456b832d099a) (q (ReplayFast.packedGroup 6 0x7a2160d18b058207a43788c190607134435092ae85830b04615823323150b0618682c123523062160c3df231506d60da9024840707a4160812d04060c0c182d3f517b90c0e16081e9025a080c18187610de20c12101c3c709a2103c2358d2110420c249578a9916ae0c94101430988d6103c2688d210f62543a181c85f06061344207846b1a421ec441092af096627b2181c85f06064a549fa8bdd060b198c60c4303953229f47918aaa85830b040c38cf30ae50b0681b87bf117a07a42598097286e03ac267833b291a1ccc34a82a1025a48045ee4241830e15ca0f4c30517c607a455882c1182209043fa8c28848310fc1208c2f0ec231fc21f8241185e1d841828be31836217c85c8b6e83d30c0c61884cf060a2f8c21f830b03d22c6c1098c29252a30bc30b83031862133c1828be3061607a458d82131852516418441e9860630c41828be3064602dc61786d303d20232191c30318620c145f18851038a442c17394b312bd0c2621f929510da30ba182c12d087d0c0e21f83030e960c12181c43f025a2f8c1818305848230ba181c32d0582304421f84bb06062ac489381f518520d1c2598b1b047e0e6c42f8b6e86070cb41608c11087e0c0c614888f0f7a2c6a181c2c118220784181424184822ac41608cf31821090621f812d17c60c6418292250482451a182ca2f17c50c0e0848b1a858310fc120812d17c509061208c310c8a0c2c1914241865a10fc18582c1185e265c18083a71562306c410939706a61de48eb808d04822c6c614861b14890b06248843e852f30643488c2a84670d2c09fd2f50eba003423c92db027e0dc453e8b570fea35545b3413f925e12ec3ae92f5052e1a0c23c8d4505360c0c1198bdd270a0ceca5e897d096602345ed948b0b96157c09f809b091e1544382423388f23514497829b001a08cc60c82ff12fa290c160808c846711e43ae8d45125e0a6c1979385060a4b6c1a8882121961d3c23c875d1a8a24bc14d9385060a0cbc1a8882310061f9414b85b5048a124c418823301190c0e06b89b085ff0c2417f8303052a0c34191d1a918350c261918309030e1d7497a830b232646a44118b690fca200c14b92db01c216d42498aaa8647133c186868b235202342ff82bb16d10c2637b8c1c86070bfc14a8c2e85ff061c17f830b232646a44108c190cc60e9c60642ff8696063c19d8761252a0b8c1858d132352303419182d284670cec2678309280a084c41090cb11723c84a1b923719ea4c6c05380eb147e08cc58a42e395564fd455842d7896e11e41478cde8537307c14d86f717cd0a6e09684ae852b1bc460e89a5004b0c341978351104222e498d84cf219637644a68823219e1ecc9e28e2b1ea231f428d866b004a160c07780ed00fe1a642d188d2851f1234a69400d8e2a188c006828f039900360068186851f1d6c25d891c844f29f43de8b66801b11e4006422589761c34235840f0d1e50d44378f4a84431d84147421f89961a6a0eac32d061a087c0ea8352843f15dc41187b3219e31f48d08e2b01160fd455441d58aee091c50d823f14de0c3470b808d03aa21fc2d98ab483ab0754102c8230e410756196830d219e46848d481b988063032046c1d5173602345d7830d113208140dc8ba8840b07545cd808d215a2eba046c08d113235140ea8b9b11320c2c8d4846b175102360ea8b9b11320c2c5d884cf011907560968898811b46a4243894d079e2ea2002c205245a358ca568004802b18dc85a4005844a0aac0309139040a48b46b1808d02fa4b1422a81d523ee44d40808e1d002a001410f83750a5e4dec05b883526b20294110812f06b6271210fc3db106900160028e0c83ab08146b1808d02fa48b422a82ab00c247dc89a8e1d02d600040b4416baa0a0dd208dc3e112810236075816b055648b40468061044a498c0ea821f08ba4b148fb91351c3a046c5d88227058e0b245b9897317cd089e14d84b713960984868852f004d046e10f8227052a046c14dc2cd06be31fa08dc2c3286e1f04407829b023624ea14ac33b099e50dc8658821052a0b0c9578b9a852b0b345a48a63096e2ebc3b284f0844f0cec49782c70592089c5cd8baf099e2562113d50905ae09541138b56843f12bc44c8295120a50dc49887c1058e203c98c841c83ab0aac030822524c60234916816b01d6087c34a82e303aa2ec2171c29b1026203c3e28825066650dc093848111ae2dcc161919317cd0a562578899099e3f148c14225a45a15742ad83be843f03ac08080d308be130c26884af113224148c187c1101e0a6c14a893104aa1074162811b10a508161558061035e5034102922d257e3cb2046d22d0556018426c821f069e36f4046421f89b201844e780d30201023604682ab00c248b41a380d10e1e47dc89a8101002a04540698225043e202c14190d1025d0896387834721ce045400a812f0e1e03140b480a481a3136415583410586222c1a78224811b48b417184d905560d04445870f00c20d7c1ad932f0e82088430a80d10bce0c0c8fb808c85c748b415582cd09b2018408080d3139e111409742dd926a0652151c95d10750a7e32c85a30d4a21e214cc623057e0732145c753000d09f625a84850db508be3b08d2684571a3c4f84229899e332a113c4cf1299075e47387a711a21b7c11a814505c502a605488a4839b) (ReplayFast.packedGroup 6 0x20f4582879104be01ba0b8c037001a2f6c006803710a604fc5f284590f7e00dc006885301a22f9c26a871710962c1209fc00d006e04fc5ed84b310a603445f3874b10be2d5c0b8846b07162f720b8c00d006e214c0688d4517cd04fe006803701a20be45f340d1801a00dc429813f17ca03441ef8bdc81a303449fa81e8827f03440f48037001a0c140688037001a214c180820317b5034601b800d01a22f940068037027e214a068c037001a0cec429817117c21d9c0688c7f17b905c601b800d0676214c094849117b5034621b84b5001a00dc4298767108e52f406b82d716ad00de096803701a21efc0ba82b7011a4dd40b84175883a0904a2d81e902ea0afc0464175806e1074120870928aa1ec4a2d81e901c2228c2da87b5100a05d425a91510592192a0bac31107fa0afc18e808d04aa09cc0a1833503fa06a40df914307fd034601b87b301a210740709455274e15cc259817481a3034416281e881a300dc15b808d1a5205c201bc35f006e023419980f1030e15cc06884af1a52133c0f48a630371034601b808d0666061c2b984b506820344118886b297a06e6162841c81a300dc04680f1030e15cc0f4945b083a07548fb81b905860344904864b0b3e0a220eac2c3050a167c7e041b9820a11fc7df4037830e15cc25a8195095a00dc1ff833704fa12bc0ea882f10d652f40dc41d5832a12b40c38573006e0ffc13e84af0ea607a4a2d81b9856e10720bad4a1088505c69e784ae823b00345ed85b917c90036006830b231604740b8874b02ea46a463f8c0c82eb047417c8170801b0c2c8c5811d02e21d2c00681d502ea1fd4537832d047e0d4c41187b31056038442f8a7c82eb05c419283c7231604740fa82f1138905c6006817502e2468445b878b0e4105c60ba84b502e200340ea918b16260cb44d1823f22ae4b743048823099a1a446064175801a075458e8171182608fc196862306160784259877d06a62acc04588230f6620ac06b839b16e2451c1e24171801a462c1858171065608fc1a9882308b220848658301197e30720b8c1d523160ea458e411d801a075408e829b163e0cb411f8171186621c41808c1482e3462c08e81d5163e0cb414d8171182a1f3455a88f312d22dcc04582fd044905c6006811d03aa0a6c3118250821b00fc105400d823a462c08681e9231605c40ba874b065a003463f830b069a208486581b9197e30620dcd18b0e96217c0ea9295052245b404682c11062089c5714175a31612ec08e829b044230b20b8c00d046605c4879800d03aa0cb40ba81b916322abc1ae85db1c6e191460c41b9a3161d5463f81d5231642b458a8aab0f9a06e20bad18b001a30ac3aa823682e300340ba81f923160c2c119875502e208de63f8e37183908ce185811d0466462a0fcd18b061604740fc8233853630cc19686911af107e68c5834b10360b420bad18b061600340ea8b1918560cac1a98823215a0a5a006c1d5001a05d40f48233163230ac195823704760c3455781f9148508ce11981d505c62c7425a829514de0cb43654295a316075458e84b503d21d540b8832d08da03e48d78ae30b6a022c3288655114e181c44e417183aa462c14a817121bd0b8e8c582330eaa0cac11b823b052a2acc523863b23161d5417f8171011a0b8c7f642ff8b92180432842e38d2a162c2c080270bce14dc32f8c1d1b9653cc3e08b710f5a0c840aa938b22cd05c63aa84d502e10a568c5875501f216d47ee423383d2075408e8b1f18660cac11b823b061a2ad4524846d04662dca0bac11d231604360868767052a462c086876718f5043608e918b126a30b2006c1d5231604340068b19046e4b6c557410d83aa04748c581e9021a4a540ba808d22da2ad411b8b1e82eb462c3b081d5023a0b0411b8b1f02ea31fc5718f0916290b068c58761252a047455a817518fe29f47848aaa821b075408e918b163230b411b874b155e043443b808d0bb603c4259824b10be2db20fcc1f904670ae40aa8a590119075611982c103aa0b8c2bb8109231608cc26a874b1096304a171d18b058208cc44784d51096176a160c36103a90a063d987de84670cb40ea811d050230541198523185908ce08e82331866462c3b0829598fe0a6a140c11d06020a6a119c11d0536084e140918a83f330ac2368b6c83ab04741a581d5156a07141968001042630cc19281f9182a08cc14a8b7312d2022c17e90f709bd0a56196811d042630cc0fc88f3182908ce08e918b25ea23cc5b94213865a0474109857916e5084e190865c83ab462c1e681d525d22aca0ead18b111e07549748aae83ab4ba40ea918a840b1d7455d411d823a081411982130cc62aa2109c30b042650c4046421384260c2c197877b0f11084e08e830b099e084c1198663162508ce4c8918a840b081414a811d065e501441088b9046607a494990cb0fea462c60684d3099e37645cb931a852b04741979405104222e411981e925261fd48c5820508d63032119c205023a1fd41978719231608cc6094205823a0cbca028821074e462a08ec30b023a133c1608205001a07a48c58761252a0cbc9fa82e3284634042f88c0d0bae194208ec2c1040a04748c54205840a0c0c8c54205a3160b0414a8767040a307407982ff23da291c2f89284840b0b0425a918b0ece12dc55d8479092a15c41024295852a))))) (q (q (q (ReplayFast.packedGroup 6 0x3fa415586d91d4a11ea00bc2c11fc2005c73f8221009d005e1608fe11386356402782251fb610a40178a0b0bfa01647f3807b1f923fa436c8659031e005c1c780c709fa0f9c41c8374802f0b047f0853d086e113c7be801705261aa2160c2c91cfe0b0423584c485830b041648e7f076611fc4e18d5911590b26164804e85af151411842c985923f6c1d6822685931e8c7be82c9138635641d542c99cfe042c2158f4c85831bf47f542b58f3e0c2c8c9882110460ad456091a909122ada15ac79f23522adc348846b1a8a2afa14dcec92132089c83e421782da01b47384211842e0a6c108820d1f290a6e785820f1e1d085e7c68fa1042e3c3203ac075167507ee5508ad9158a1bc456a401984ba0c8417e81c50d6247141a1801903f50a5e72a842b1c9d075e0eb87e6852b359425e42598c721b2469486fa84af19e423a4219862a4c8a055c21904ae09640554291860221ea145c42901a10a1625e8cf309b909de42d8717098109ce07f820321110956292913a810719942a9808284a30944205820514a5094662b800d14a9093e017816a849312dc8af42418642080211fc40f247634ea037c39100dd08de1c8840684670e441bf4231872246f2006c56d001901ae035800c84570e5c0064227872a0032112c3930019088e1bc800c84430e64006421b8aca0032102c56f0019080e2b4800c83fb4f3c14541f9863e093a024c049128d07de1b9818683eb158c0c341f186924d820f5d2f5030d00e601c8375084227e20f4c3431059078e25a857083ab0c7c71f41d38aae22aa0dcc2e725b102f63ff80bd28d106ce05182fd0b9d06a662b8bf5158e317c3308ac70fea30da0d3c52508d105fe0bf86ed05e610ec23986b30e1e125c4a0418381820b820bfc681025d05f618c870903a621620bac0e101e2092c240944080c31c0c03041738d5e23f20abc15702c3131ca2d87b882af133c0ab888928b622920abc8170445054e78d82cc8277246c312813b0c15053622a845b053904ee312862b0c624182073c1eb071d01460288380813f016c8e14075965a2cfc3788b0a8007000c04f813b02ae07fc0c384d306920db403a871f085213c203ac0030276055c192809f03f6039c0c3812d11b201d40ff85df252a0b3417885d9132e0d24395894509de002c251841111c205fc9ab85170569039e073822a8277000c0c384d3025a04ec0ae820505a504ee0018187025a04ec16980e7125104ee0c384d3040903fe1fd800c819f176c13b837080cf03cc5f940618766060a02bc32f05c9000e0be85b5007e1c340c389970bbe0d2494a832502ea11dc6a289dd0e3e033c05f80ff084207c40fb808b034e23642e6839103a21c540338539019a09ac098803d00c2018c06883f11002163c4ce818f0cae04ec78c8207189606cc19384370006015c2338833106e1fe44248797029a10044b482491d1e10b47e4414d9d2606a402740579f963a444b690288007129400187a10f4a45148e387d902e613cc0a64003894a015c0b984f302a6000c3c89145238e05360a686731fe5054e7568e811cb649740a94057894a1f543ec91c72416000c7568e810a3e19ca001c4a500de015c00180ad1e2d03fe21a937b0a1e112a033c325030e265c0ba817d0bbe033c05f81a708ee2364096857b252a019c40080d1070e171c1694067864a061c4cb817502fa240406781f103ee02fc0d389dd0e3e11dc6a288d90b6a00fc2e6870d00ce03440de838510ca0a9446688e080cf15ec1d1858f07e2267462580670d9e078a067c1a702fa0c940c3899702ea277438f84771a8a134c46c85b5007e1734096857b252a0d2438680c50662104c2538435084e0f940728161019e034448080ff036e4b4a07fc0d10ac20e440e882d30b1e3fe434a86cf051a06e42ed8371096636143d887b511721e1437080fe8373063c06881b10372410c83c862f20d506e68a981b903523b8c0278caf1fa906e67478e9b0c5e3a4a0d4c7cb0046499a0d3c17d064a061c4cb817513ba1c7c23b88d9025a15ec1a4807900ee104c21a80e505a505f61928187132e05d4464868f02fa01e406192d303fd05f60c384d3064a265c0ba88c9034e11dc34780d102fa02d43e880bf0a5a07fc2c292d2834f19ec2978385004e14b41c388ba82fb03441f88f130a9614b20bad123034e0dd2084c33714c500ce3118007031e0d04311831b058a0adc444833301e200cc97489190bc64e340b68d811f1a041498a84d90be21d0434a825f101a20443d987f118fa086c04581bf131900ce16282b70e92090c084888901e2063c1a085e3271a05b401986dc82e30adc003413f833a1c02091d45b11cd047625484b5096643f4468406d80da0032068c3b502fa0032065c29d2245023612a832d060e048a01bc4cd01950036006803710a602345ee8c7f001a00dc0688be7011a2f74322800d006e04fc5f2885301a22f9c0468bdd08d624e40f4945b16ae1d545f08bdb023a451c679890f11462a6404580d707890236006803701a22f9c429808d068a05c409f8be50f322f844868cf311562a6486592e90e2e2c12046c037001a214c0688be709aa023449581e8811b023434f800d006e04fc5f284b501ea1fdc06c80df02e20c640688be712f613346e587bf0f821ecc3d6880f223a359408f811108822a64047804525d2) (ReplayFast.packedGroup 6 0x29c07186c902561f044078685058a1c4a071c16d0e063e4206ec02d0ed2194c906816102b21c9c30681311222041485088f1042e03041084053805a05840ac86230be2037409881cd12220b14029839b066e055c0a2881d01c623c20a2c4cb028a298c452414582da05120abc7b90f8e298a0a2d1cd2831014e37d86c900a609bc3934131857e00b206ec02d057e00b4162813102b217c40a2930301b9051601681310a06190c3b494e30c46073418c84b5026216d40ab41318be200b43b481590caa161c2be8131028a0c744a982f705e216bc20b85dd004e1be4333414582b2226c06e4131805a1da432a858704ad037631181cd02c205640b280dd097a1ebc071883a81bb037439688a50a5204c206ec2f9028a03720b2c6fb0d920e8c38940479f0e0aac023416182b2031c2db41599f0600b20abc6690e3a22ac45a90cb06ae5154098c7b926ea2292090d01b044e3a3a023ce89032e3f4a016c047024200b444184c702621efc6e5885b101a1eac0978623039a05642608157011631f43dd88b721fe1ee416186c901e20ccc12f80a70d2a33041ad41578242188c01681cd025e220c26381310f7e372c42d815902ae13020acc33f06ca184405b91310509055e090802d1106131c09887bf101a04bc31181cd02ae372c42d82c30d9203c4199825f014e0c0434a828504c2229c5024131825e188c0e687b3219e31f487f8e2b01161ee42da8131254a471410e84b109ba30849b2835f206504c625e84b50f66433c63e8e2b234a077c00b82c31a7d0486016812f0c4607340ab826b0636048446e888926ea03c43df87c523da433c4618f511c560a7c67a41238bf617e4338412184d6133c19d8623039a34a49fa88f10602228467987af024222f43df931b19ea3c84a1b85f10d2a029c075934704c203541548131114d048625a83190e121ecc86793c518fa3d4471580d901160f2433585b51032080420681bf0fc21fea016c12f056e00b208cc30104ed00b60c381210fce04bc01681190b6a00fc0838123066e4f04105885c824300b408c85b5007e38ac45590cb0242056491b820b1039056608c85b5192904860238160805b04642da812f008e00b40908187020e048c19b816512a104861dc81870fce0c3c08381230382234426480970966038408f863d024104660c3812f020e048c19b802d02b204640b282bd03ad05960c383a928b60fe43a4411982b2061c023896b02b20c440978107030e0c040709189011604643d887bb219622dc91b830921fe21a20acc187008e00b43dc87f312a24fd4180881c823b061c3f386df05f20ee2016c02d008f4f3c097402d825e0adc1918187020e048c19b802d008e05842644047830e041c09184cf28b2047417a87e70fe620fc41492191ea24eec9fa80df01b222ac458808f103a432c45c878507b23c84093931b19ea011c29f85f90d2e1b8c3c0821b09f500b60c383230cd20b84a2c8187020e048c08e82f50fce1fcc9fa881d120e05942f88287283a4c6c05388bd244a00b40ac835f075505961af86510ca616d40b28e2b0a9e1e3445542f59b0a1ec486588b91e424c6c05385f107e20af41af8da305e90c8e8c58187064603ea1e7c92721c904061dd8dc9077e3e9426b8447121204021dfc9110d6d0ed645480091ea50ece76890a3044e420a1b1c1c506c6258c36a43ad9b464dc41f843aba52251b432a43a991a2516c463413d827a059429589eb063e16a422943a78a4a16821b9c373192d04a619d81288747133c40b4279865a09e40934333866626ba1d0c8c10bc634a4260439b8e22230439680e30981037626080dd11810e6675287031d45046e08d917e872f193c09d8194872b008c0ce806e827f076409f416782ce236a1c9c44924d90e4685c8c58870f41942779054870b0ad454d438181e22e7a1aac9b9004a30ea0dcc74b09aa080c1aa88250f0a1b8437186950cd206e43a041f58d1e07d21bfc2211ee2042c7dd43798ebe0b4a1b9cded0442382a1b6c133011e03643bb435d9cd60894732427381fe080c13984ef21350d6e0368110869f0d3c76043539f523ebc1138e78869f089c83b42d98e960b621a6ca571872344c564434b8bd6170485a40bb81f602ec55085bb100e176a1a3c3a1085605ac1c74335a11641b479d8fb286633bf485483cb21110cbe75984231d810cae1a293b0865347ac15786e8864b3b9c8c943239012516c421430991ce1c5c42e410da446431a030c187060a24440788061120a220c0948301114101860788187060a244403088c125d21ebc67985bb021a2282030c0f112220c2407088a5021604bc030823d05861bea030c17f1112188c1af82c320b23aa437d806127a50c260788187060a244445185b50b7216ec45087af0146274417e886e860b03c44434303822a532a00ac635002907f616281fc85f308d417c42ff89a6028c17e883885cf0b9c94142f9828a005a14ac29509b905062a0862f02810bce49393ae85c74ed477242e1898e1ee433784c88247178c091872c859335746aa86ff04a90b060018948828305041184017802e3f7a028c54900a108de268914c8283469c11b40c7820e04ba00bc4bf002e0ebc73f83a11fb6013c160842b08523d347f3802102163df41648141018d0b2673f8fe10a76063c6df40c7802e0b047f0927d05a2)) (q (ReplayFast.packedGroup 6 0x5f6462800682f713dc0034173831a001a0b8c55f000d05b6955800682cf35140034165a1a2001a0b1cd5d000d058666d800682b33554003415789a2001a0a4c477000d051e2388006828b134c003413f896e001a09ec47d000d04c63b08006825f1d54003412d89aa001a095c74b000d04663b3800682131db400341078ea2001a080c4f1000d038e276800681bb13ac00340c78972001a059c2c10a0900562b58015136e426a057c4e9000d02ae0008498815304b4003409d800e134c02c84f910710266112822b1d75022616382c30ee10186235800680a75384003402d88f2001a015c00709de0342003c12f01c604bc15b809900a604f4003808900a600b40ca87bf0f8a433c461890d0c3a4c7426e400780a6026409e802d032a01840158089000e061c04e803f121e228c04580d7078a0d641af827b1f8d0276003802d032a16d42dc81568057026402982c301d604c409f8089005600b40ca8187058a0adc859835f0742042411e83ed0ad502661af8099056e041426c83410112001c015802d030e1d04228845d01a2030c9d980cd0c2614cc1e24099805600b40ca82b706be01847d28fc10c6e0612044ccfb025e0b14016818701121dbc15b805326ca001c0158195027a01841d0813f047a0a240bd8101227e0efc060815d12c24822044c00709b6022430c81b281130d041af922880a7001c190802d030e014c04e80af0111014e09782c3000e4ba40168187025e0b143b78195020e018419f81c50056014c05993d7282639f47d28fc103460962029c007025e0cfc08386b1038a0c8436a9249281e264c0f788ea800f00ac0168195000e16d40c388f9027617c402980c7109a01844b285bb0151001e015802d032a061c04c80ab0ede001c2f59065216a18dc8514007813200b40c380ab0ede014c05b80dd025e031c00382c30c5a4c7a06ec08b018e243c09540ab828a04ba054d1ed09910266029802b005a061c30f884d0bd60e5a029c02d032a061c04c805311ce04642dd890f19e6130404586d10c39014e09780a9013200ac0168195030e014c055815911b502ae04c802d032a216445587ed00a6367c0a38149026616ec18a812f00560cdc0be92fb0be617d405580dd02b30d7c98b40dd825e02a40f382b71111014e09780a901ba014c31c80e105861fca06ec02d032a026411c80dd06ce00b40ca80a90056080c829830108fd0376016818711f2065404c82390bd64e1c83240a9825e02640168195030e02a447385bb01b9046618b802d032a16ec34940dd830e239c1628c950e5902a60fe8099005a06540548859096a22ac45a848521960d5c08c829481530afc09e409991da0cdc47781870f4e00ac0168195063212d436d84bd015223e42f5879f121e1c6c45588b321961e1c65f887b02fe04ec3a4918b0f2a23b401681950be20cf404c40a9877602a43df8cbf052102a60c386f50f4d014e016818711b6059c451402b805606c4029812f058a014c097802d0dfe001a029c02d005615442928598806714942cb402b825e051401580dd0186260c0608033005a242a015c0dd037600b401580dd0762167a015c02b006706ec06e402b8dfe03742898033002e1bbc09786f90e060afc16283bf015208fc01581b4806704bc36b80dd0a2600b40ca81870a1a1bfc0ac85b50c52014c12187a711da00cc083806112c9056609786ff0dde061c0ac82bf02fe221448881050bde3f1a0acc02d032a14340b08243097a23b4083806102b105860c386df0e221b2417590fa81bb0374097415985d647b2098c02d032a061c09840dd81ba05161af814482af50dc32084dc827f00b40ca8747027e1c420a2c02d058a001a09fc27d0d9104f60168195030e0c14098c4c90fb6239a095c1870335047627385090eea0ac42da803f24850376016835f06b203740c781910a4e46649d1811d02e2042208ec02d031e149c8cc910f1a7d04261d0818f005a065411e902520ce17dc10e40dd86b20d7c01680dd01c60b0c15b8259274614842938053121e3b4480c90650116260c09f40e386be00b400340dd830e1b7c0c382bd0586221c0ba87e68133061c38087a705860a8a029c1870dbe00b40ca85b90b761b0ca688700805b04bc9e7802d058a00b43b48053241a038c32880dd00da04ac0b0815902120a6415f89250a060e6c016903d0f7222940b6809904a651aa084c12b02c2061c08488e709821cb419d84cf14c50426016876900a6194c2c3815902c6194406e80e3241a01b42da803f056605840c3886f233a042411a83ad055203041cc4109805a1da402986530b0e05640b1811d025612f441d84cf021104ae01680eb01e20b1401680dd057e220c3b480530ca615f432888a50c4607342da803f005a061ca2a87b1081e11bc8658f2109ae4fdc053817324263ba409e40e3805a056407180f1057e1bea071c02d058a0564364833b099e038c0c381650dbd038e0ac8187028a1b7a06ec05302b2061c06e80e302620cdc09586df0df603cc3e38145856e298c389412b80a6037407980e302620cdc0c3812b0992220c15b8156825700b43b48053241a04aa098c02d0ed2014c90680dd02c2056438884c101e604aa071c02d0ed2014c906816102b203c40718711098204ae036870681c700b43b480530ca605840ac828d2142041407880dd0422) (q (ReplayFast.packedGroup 6 0x30c48a81ff0fc60fc42f8825f010200e439788a3159100e68a38011018624540ff803900d621cc32d406ba0aa09ec8454053815203ec05d88a2807300ac0088d3b07d60a22015c01100560c0469d402b802200ac180824e8057055c008802f081e25d403d837d27ee00440178157081e061c4ba807b000200ac8a3837d08c6245406181ff09f210c405480d702360f0c09d864f0036176c07282cd03ca1f8c55084e315b100ae0ab897509f200bc1b7811700a603f489a40118056031401a818b028a000401c80110cee103c1c6914702d60dd405c83d107c20294663913100d6237c4f3406b8056031401a8039002204fc0a28101000219dc0b5838d06ea0f4400d80cd228e03947a9840f015206f423182d2807303440ca8f52802300ac062813f028a04040c58035015222bc01c91471ea60dd40de84fd0a5e4fa41c7945700224dec7f283f305a60b2c0be81b30dd61f7486a40118056031401c803506ea13f41c7945700223d4c1b988af228e06f40a28001031610c407483e11b6604ec32787fd1f9e28aa01cc8af0056031409f8145020200040b18039085e01ac37f8d8c80d700ac06283d7078e0514000818b06e610c497387c304f60dfc2028e5d1d2a3afc42290d71a85017e3b8943505a500e608a841307b500ae01580d1007204fc0b686ff029d00e601580bf01a214940cd918902b2095432182a8805700ac7518c99192e3acc05f83e900be3b0c3178039115e232c74a80b1041e09cc8a3914f00bb104c0b440398056326464b808c8057017402f802b044200e403588cb0206383409f841303e501ae05f805f00820f8c03585250ba60802035c3e3017e017c0208e0d040100e601580bf00ba017c0208039027e103c40f403980be232c1c7837f09fa051401c402b80da01ac05f805d00be01041f48df120923bdc846814b205a14d4015928725cd00ae8458df1017e017c0208161030e05340154161827e017c35d81f2829737c4457808d87c6080202ec0d10a4a067c113904900ba02340a582b12059052e05f819f044e05842e1804f01a2412402e808d1dee007c02285250a92145c84881db00b608dc7b3814b02ae117c10d86ff03f1052e082828d252e1f548a280e1029508de0b991d883b70d4c97388e30866147c8474161817e451c8c4819f044e451c6f68df107aa08dc0b0829d0862104c147416181ba424a02ecded033a065c027902d00ba2782046c19f044e02fc77b80d104b202a404681b1044e41248458045205a14d484680f18c8e0a62046c22721163bdc8248045011a451c809924726e2058481686470a6a4232046c22720923bdc84581dd0c46007c6f780450a4a07fc0278a190a3a076c1039371205a152429a8043211a03c404686470a963ebc50a81871ada167212cc6492125067e068906b033e0d3c12c864920f50966835819f069e02fc779904301a2149403682591fde076415082a920f20a8c81382b18aa206c42cd42a98a96169c14f8027025a041c0b381611d9d0a8e317904c85430a4401990790aa218bc826902684b301b4835819f069e034405f8f81204e09640db859e84b300ec821906b01a2096414f90790c5e41340e881b726210a7e41a899c833f02fc779906b079616d40549189228e067a14cc145027e0402106c1450dfe04020cccd43041a06643eb87f911ed0a462a5803284e7395474283691d7d08460348999044223d203ac187115e02bc054838f22fe22a40b18559016604ec116873d062601d20f9c05f0fa2109a0d3c1f304e50426107853081cf017c073402b821200ac290864901ba4b042f480030bc9042648a8109034e038c9ca800106e6062c20f891e821314ac0844153a11241247998d432059046607d8aa319e62fb2084c1a70522042408c81310422054a14ac29505a1054e0a990f9071e0164a2b8d1082a722bc48a91471e4e06f42f08152852b33dc1664291a246084400480b3071d0a3e6b892e6834f153c32486f30a42448c1088009115100ae48a802a833f1f8c147414fa72a02a40cf80d1228e3d4c0d38291003a00d43f181ff070a0cbc035806d052a3bdc0278f672116053c1b687c8852b0d3c11383cb1de5067e05493950186067c14a9147005e448c3f181ff070a0cc41128ef3079641da14ac0c104aa0fc20cfc0c101864e5477b8d3b033d0a4632480b30065067e79990492112451c017804f06ea448c9d2819f0a5e422c3e4908f0c66435c2988d43040e31e47fd902c851f07fc1c2428981820652142c95727ed09ee31b86352151045e0638117220507e60fc8033093a253a0fcc15700660e9c4f1405380a6068c2ac81f88373090c04b8a32800f06e4003427785b2001a139c347000d09be139800684c30e1c003411b8236001a12fca13000d020e0418006849f093c00342599272001a12bc2c9000d0926124800684a70bfc0034237846e001a11fc2e3000d08f62ba8006835306a400342398d12001a11ac665000d08be31f8006843b3b94003421b851e001a0b5c16b000d085e11780068423252c003420ba362001a100c941000d05a60b4800683fb2aec00341e78d0e001a0efc92f000d075e19c8006839b0f7c00341c1879a001a0dac691000d06ce474800683470a84003419b8f26001a0cad005000d06466538006831b0b6c003418798fe001a0c2c9dd000d) (ReplayFast.packedGroup 6 0x44057837723ca059a0b5d3950021059e9ca83ce82c3070c8e1415ba18a09b46044127a72a1942089c0f30701043e1d8800d0021028608a80a0817b001c0308011065a00dc13588cf11aa022c2408325014e031403c82d2806f001c01681df02fe00dc196893d0af2313201bcbf1039a2fba003c007005a02f401b8be917e2038426680f30676530c12f8bee817b04b408381fc806f42e40168c3b0bfe097c61c400782b602f4196800702c252bc26788250f5a038419288cf0226029ca3e400782b600dc05e832d217211b40ba8c391766000c8b683850bb6091400340bd97d20e2c9e084cd01e612d49fa8337021e2fbc5f88b070d2a09da01bc15b006e2fa49fa945b17e22fbc049c14902cd00de01b85db02b60c1c19691a9290a26e4410846d11aa233c8658c390902049c001814901da0e140b38245012602f40b0403782b6045c0b58131006e30e41aa8be882d7045c0ad816b17e206945f4416b822e0c1c1968161099e174410f9423090e2ecc2f8869528b619443298c3902c714ac2e2857f013505869e08c3a82b72fb485c8c36806f42e45f78bf10cde00da0accf6d02163ed20a7d01f000a1f0a078c54f00650106078800d0376152c292831f015e052409f86471ea60bcc20d80090082146406240b582ce1c341c181590c4224dc2d680b5029d05660a280b705ce3c4c2969432829f1f44100414d881e3fc20a5c0bb01f60c6425a8e2b23be22d41ab81ca827b432c45c8cbf26362fe209dc0b5041504960a4818a82370294a2b9154822f04bc096819080cb142c0328ff905d21442088c29b022208ac1128eb882233ab4110906e81ff421c85382271db102ce34780d702c902c601681d6811b104432f82348107020c0468e748107020c7d582211f4d02ae05985988147055c0a38100811b39ec1128e76810b02c40428f63044e3da2042c0b1011a08847b04083844e08ac7d8406d810a020c03682271d99021684d907304563af2036c225010500360168149015e00340549395014610a4215806d0b3e06242a5865129fe02aa036c00d02920004129814900c200b40069395014603fc054811b00da021400082d106de10ac20d8429015e04fc69f837905da12642538117077a08bc00a8f0320be07740fd4085844208940428251022213343d490cb024a029c06287351f5901b608d939500da426a08dc00d085610a40519395015202bc0168655295202ae6b08d3f09320bbc1bc406da72a00b400680ff014602bc0308149010a01b42da803f015501b6851905100da3bec65b907281ff028c9ca800d015e00b40a4813f08364984074800103e604ec06240a381520034057802d0292028c214842b1a7e0de400082ed01ed017643a811500b902160798250801b05249ca800d079e00349ca80a9015e00b40a4813f0852106c215914705e6249c16982d106f2031442f859305da0bbc25383e527f6194202cc059010901b67dc87351d7900369ca80a9005a01840a480ff023601b409e800d040628e209ec149005a03fc9ca859f213501b62cf8067180228dc03682051d6a1cd47d8411b8b3e426c37b825081ff00b40a4859f272a018409e811b01fe052c006824720bd052e030813d0236176c0a0c4b30616464c8d4827510463164867937281ff050407f8a53215a29920a0c30b2352292a08dc02d0292167c054811b147228cc1378a36823702a401681490b3e4e54030806d023603fc0068be901e63b3439a8fc082370524036802d015204f40308bf300ce30040888707040a1ea4602811b21964ba438b8b0a827b00b49ca80a90915046e01681490b3e4e54030834b00da046a09dc05900e9046e2cf80a905a6217c2f5834b022e02ec196876b0e5e0d342dd8d130bb5045e2cf90b481d3195432985b5007e0822042c3eb22fe194a03ed3950ca9012602380e91d82011e08b8045004201240ad810b023604f403e806f031e02a49ca813b1f6635247cf814105a20b4c1ca81971f8609740238f9304fe06b495a82a503d203140f680848277358c8328197207d01f608d810b272a3f1c024878f231e011493f82d700f9046e0858045004201247de90551ac640d42a4819700de1e3c86b918f1ffe4af41194117a0ee4e5484140498276045c113908b0092046a09dc04920da0d3c08dd3950765039601a80f71ea501260ad80e50236012406383bb017242a48cd88cb04ad012607280490237387c29285d280930514072815b009208040ad83b5027e129c20d90a88093451c07283e307c2046c45783b5032642a4214842b201e3cf4857903921623dd402490d90b19046e030801081cb039408bc01101d34e5476840e5844201b40748061115e03948a3842b027e10a420d8f6b021608841bb815b1bf640bc027909f066a109c2c685551e6a1f2484e90d71ad103960ad80e481d3088484540e59bf602e2066c059005e069a05cc41b02d102c61ae8e6681330264757822120e1023611582251ccd020e83f82211d61020691b8c0880f7039404140398616508a015c30b129900460158011018200e40b1839d032900e60088145005e00ac1ba813f09fa0404902807b0072041c0a7407b80560044017837509fa48140a2813f020205f40a7403980560044017837509fa48140a2813f0202053c008802f018200ac1ba84fd240a3d3c12480d7228e)))) (q (q (ReplayFast.packedGroup 6 0x72408640138002034437780a9055e0b442ca810500aa0054166800512b608b417386e51c86472a008c14d289d002e8bc80d10a4a051485e87eb0202026c3b840098016007400880090002034403c80730182030c8448f331dee14ec025807f046220cc41b91fb25a202b40a9820721b631e2005c00b1d660046005939500a23af2005c011272a002c7d7801100d2034437f8009008a00040028013002a013ca31920700de1e443c79145231e00040828437046602a42798f40802b06dc00a4013800a01a414682a700260174a31801f004206dc7768ef71a3e01049694013854e00140c7920725a600ec77680131a7e08d425080d30082250c04f80c48023002c03480090022086c02c828d1f5e001401e9463240e0176014902c80b300440058faf00ab061c0824029808a00a4000404184c63fd2019c00329aa07c2006c1850001002e005800d209100a67828ffe801b4e54828400b80020524005819d009e03ac034800c801703ac034800b28c60044006c0d11dda4b9a005c00100120114037878f231e0034034800b00224244068902d0dde0ab40d8801581520b42008c1490001003621c85450465002e8c790d70a9200ca004d06b272a41ca000c011001a00048a38011001600540de939500da351c004401580224e54028400180820004014800b00224e5400a4041815e0042014c011083600a4063802d272a07cc03a8063001100a60058011272a03a2005c0290a4a00440068581063e018420d80af0082192439f800b1ea5010600893950052004432880410a4a02bc028800d0b020c7c20d805d018a0f6c8f2801106f60022014c01100c200a47a993950017002c0044029802200b492b802880a3014400880c1074a0872019c033252d01461d7800900aa014400a40558012014402a800109f2021469d405180aa00b42278059018201d201ec0d1027e06dc776889125a500ce07a8232801300240008033002202740664033803a00560c38015002100760dd810e80130044004856100da00cc00e9147030e003445781bc803b32ac2b0801d00d900ce2b0807c803b0004016839310710026008806500e23b3400485510a9e153474e8eb101fe10e4149800d031e0142004c07119563b34008802d000200cc3118083003a3ac41c98187001a22a446588af031e003c004803d1cbe3a7404883e11daa150c75490071946333c72c40918a4a04fc3468099094d00760c3801c810701c476680111956000404180858a4a02e2041c01100e23b346558001010501c6008807108562662041c0c7005a153c048839301ce49ea038c083044e004400080650856149404280711bd202e6016819b02d20a4404cc411050d01c6113842b010a042c016839301e210ac0008d2f00e20246016839301e2031c32180e5258d02167a98009030e042c4548f648107004403ec42b042101967dc80651aa2354c05c8fbe80e312643284065853206140328e7d0442089c7e08fad030e0ed2032c185019a3eb41128d3b1f8101365b2812906e100be079815a80530a440cd4015800210ac20d800d015e4e5403680c1005e01c406184f901960054014804d21363ddc79f905f1e06037c1e5807f03ba1e6c202404d81864e54060800d009a3ce48288efb033206bc819404d81864e54006818f044a3cc48238ef50ace066426281ab205500a68519083044a42d200ec01102ce007405780650052272403e822519260134027407d9392326c0268e86805301941bb801d02ce0044215808505160444006818f028604cc28f82710b1a06f43e487cf112e225403e822501220a3415c82bd055a0aac76580830a8a196421c80290ce62d6c01286aa812300440b586530caa405c09280c480fb0ddc00e8167031a00442158085001a063c14581110b1a451443e8143037a01943118eb5049a026475e82ad025e1b3a032c377003a059c008842b010a00340578227045637dc6f9804d037a042c9168082809b00448a3849900f90076008800d0a4a160418f8167031e02bc1bb841b085210ac07b873f2246451c005804d003a005c4d082271ce63a9c73181b101ea163409090d91ffd00760268223002202bc20d800d0a4a160418f80f70e7e059c0929123003a002c8a38643085610a40c7862300ca013c0d8809102b20324741904d1a121f540ec91450f3a13d40a840c99f1e042c7aa40918c463adc75c8e930212394a032c04d031a004400680f7027e02bc20d85250b020c7c2da803f094e16a439f8167024a448c00e86490016451c0548643085610a40d8818f0c46019414682cd052a07dc2f64065844e088c74e8fff0faa1f5c8a28849080a019414b8e510b1a395a032d145026a01947308e8b1cde03246518091107901960ec925119463b4a026c18d0022003407b813f015e106c2928581063e16d401f84a70b5224fc39f81672246192400586430856063c093804d00ca1b3c14682ad00a226641138e9c8243048480e405180a23ffa093c18d0022003407b813f015e106c2928581063e16d401f84a70b5224fc39f81252246192400591470152190c21584290bda176467b8ff9024e4a9c1664127831a00440b3800d031e188c3678f5f1332089c1568ed71d1a396474e81091da903de00880f70082049a07bc011001a14942c0831f015e0ddc8c480f707ae04ec05041678182) (q (ReplayFast.packedGroup 6 0x2a40008385004e2fa400ac36b0029009e00780a91b961c5c1308b9d160e06040dc40238ee2005a010c01f000e003c0548021004634a49fa8b9f17d22a742de81e11aca2c243d887b70686432c45c87e9296622040df81790432090c51a4023800e003c0548bf117f22a9c0e584b301e616f43d887b70496432c3f48b651b96370c5d282df0432090c15c8a3c8043003c0548011154e072c3db884117e200041c18145015212cc2de81e1012e2c4405b83ef076e0f4a008c0110001007e003800f015200045f6801f02322a8c86281e10f622c3486581c1010230241ec81a8803f003c054800717da000400180fb063236ec2dc8923025222ac01f890f01ae038460490cb01162d8497483c5161a057c38b801517e9002e00087290706051c41786c711f6256c94685010305001e0008007028e002c09f8187081e1ae41c18268802b04fc35c89cb0bcd002e005800701520084003832d001e00040a380150152007c05e82e50e1a00040a38157001e2dfc20794350d1e08d42da852b007e00cc218401f80060c2c9be88230f660cb4331852311e620ac0598a888017001c00a832d03be05fc00f824700160b1c01380230cc623cc5cc4027802a001c0ef817f003e091c00582c70002051c196800f0af2331449e8b7e803f001c1859475104606d4003817f03be005400f80238002051c007893d1899007e185947510461ecc196817f03be198c479882b1732035c11c400b801e084c5338663149d001e00a801f001600349ca801f002a0c2c00780a90ee2000c8d4937d10461ecc0118d65048a001c61d8b75045250d4267803917660ae41cf90490c56414a011c00f1596198c15a400b861646a4013800b0045009e185800f235202a43319431000e2ecc15d8b7480470cb40078c3b198a3182005c32d001e000c0f5800b1876148c565400b865a003c0058ac11b0e2a2200fc12d002e4e54071801f002a0cb4185800f000246a49be88230f66008c38c8579198a03e463e81e3156e2dd42da808b0942104c65283f702c1008e185937d104e1e1c41187b3001e46a400f834502f6005400c812d065a317461c852312d223cc4158ac901162e1c06b832105724ba417e825d078a490c52b8b3102be16fc2f8833c803f005400c832d0616003c0008105027e05240d991a926fa2084865801f18722f14291896911e60ccc564808b170e029c06a857b00ee031200fc30b26fa208c00791a9065a02a438c8579198a2adc39c8b748033024c00040178322000200ac015001e176c19688f306e20a0441580d7232620848659417002e08e416e8c5a802f003c19685db11e60dc400a82811aca464c41188212196505c00b8591011620ac06b8003078a055405482d1002a003c19685db11e60dc41408d652326208c41090cb282e005c2c8808b1056035c00183c502be0bf425580010572006400f8a5302822cb40a4823b2091007e00180a9003e00863b88186803f00040a3825d064202a41a28ca52486071c23280fd02ed005e5628ad9036a07d456b4015800200540a38056802b005c39880a90002007c0fd80030029007e00783610bb5005e00b802d1279005e18591a9001e176c196830b11e650c41b882bb178100563b881848027070c255801b0826337a008c33b03cd003e1b38000801713340798278800b0014005805b0329002e00281950042040c06980050142034406380bf0d4e066c14f92c6800b003c0688173000a1bfc37c8d6d02e10016068800b047e0314054800f0026001401a81730236000c0e88105051a149409f80eb001200440969179003a1f4c0c782b9036e005c00a801f0c6a033a00bc001002e3a7ca7b8e8e802f005c0a7801f0046147401480430a8e411200fc0d1008e3dca008c0d1047e02a43b8821c80170344010813f00b6040c069800f002210d401e86f9003e0af4005401f8152034437c800f05a60344000801f02da15fc32380308043003c0b9401d8002045c0d9832a801f003c0718298801f003c00e845702ae016c06885250002248418f87d1094e021c3a185250002248404689cb004d007602d80d10a4a0004490831f0206476409f80d3011a10d401386e7025a0f0401d401581a2000400a801d12420abc377938300aa041448193e704ca055c22b8115027e129c05482d1059a1bbc9c1808d02ca1b342c782830e7616c200ec015004200f415e80150042004400e800a807b04149f380d31fe1002e00080d10b0a165401e800b00620b3201ec14501a214940008585063e165402d800507ca00ec7f8821b082a02fc0b7829f016a1dc201dc103027e0c0a010c015002200740688001004202a42bf82d3028a00c43238190806305140688525217a1c8a010c0a9002a004400e801f800225fc168917901a214940a2819b0fd602ac02f8100803b034437f86f9043608d200ac0d1027e0834007813f003a041400a816c803b1454000401581ba03440078015047e0314054801305720a9c0ca803501a21494075800902e6046c00187710e8a1f4c00e8635009239b200ec371207a0e4407d401581a208fc292890a802700040188237029a0d9c0828d6d28ae0ae41538003001a25fc3b880dd0e89003e062803501520344292800112420abc3778055020a0b4416680150b2a004c432837d001e0d9c052800301121af439d85e703aa) (ReplayFast.packedGroup 5 0x4c3df918300222e92009c001029204fc61081e300120b547d74011864200040038117015232fc6c483270d5a029c0e289630d6244c443182fa801b00340028001000e045c00780a9067634a49fa8b9f17d2004407d800302622a746b287b1117204f467a85f10d2a19440b1865280230014054800f001a4fd45f48d29173e001c679945b153a2d6c008836316110046054800f001a4fd40028be919e62a746948b9f28b62d6c15c8319130e0cec3858001000e045c00887b10f76432c45c813d116e50dc7908cf50bf217ec10a8f5101da1a5c40a866d09fd00462bd8001029231f404581c305fa004445e87bf059e4c6c79085f1014e1fbc6d893c3039d00460008149027e48940f1815d027100360028001000e063408b800f01522fb44ca8c0917ea12cc19d80f3297a48dc01791ed16c21efc3e280030642433c46180fb22163d447158cf5161a146c32c8122800b0004003818d022e02a400280111811001605480070002051c10b80fb022e003ca2d801113ee2d9420781b50f7e00345d28333014e494ca148515070615ec301807b00ee0012006c001028e103c194400b8002051c1c19253122e03040024007800e003c0548001001a176c00a8c0500162a846798d6501f61ec41a4812b0382432c0518b0b0e2e2fca005c0070152003400a8c050026300400785db0002000c97480fb1616002ca2d833700ce2fcc1b88dc3027e052419087bf0e72489461081e3068a057c7d7841102390056007800d0bb612cc00380a9067600445f993f5272e52f46008ba105760dc2006c145000e003c0548015016203ec18c8013001a014c05d814b13ee036406f8e2b121e17dc0e94013815205fc0bd810702260414032400d8af6001c0548145002a02c407d802d001e000400680e3002e16e4491890f01ae038404580130099005e00780a917e2260401b8b59039a09f41908be9160e036c91b4015828a02a400a80030046051400b8015000e02a400180fb25d2002c00c808b05fa00040e1870f001e007ca2d857b028a038c9ca80211c56228c45580d7219600745ad84ab078a006c0af841301aa129c11a81050782068200ec2fd0006003c054892d1b9632fc38b84ab078a49241938af302be05540f7801d00d500869ca80e30152000c07d80190116003ca2d85b50b7207fc5ac8b0717d2057438b801b0f7e104c0f14019863212d400780a9023e243c3d885b921962c1c38b8be8801700040a3838300160a644ad80c1000a0a1448b4015804200640108007001e02a400080fb0bd602ec01f8e2b121e22ac04590cb004e33cc0a48015153a1c5c0358a6d076220d2013c03f001e))) (q (ReplayFast.packedGroup 4 0x4dc34a80eb03460094008800900160014007832d1a0230e2004c005001e0cb400480110026133c00a858300561a5407581a3001a23cc61c40158e160014001832d061a1c8441081370049004e008800500060004003811706164df44118013096a127c0da8b88802700141968001000e045c0078b9911e63132005c00b000a000c0008007022e004456488ff004a2b2a005c005061600040a48007022e055c207937d1042208c69081b515b90026002800f00020524003811706d600240ab840f232620844118d210f6606d4626882b01ae059433f8007050e002a008c6f700090026002830b235209ac006800700020dac002800f029204fc196811718c230ec39080f912d2208c2da83cb0116078c1fb82670482002417e8dfd082610440ea838923850036002830b001e000c196870b099e4abc9fa8d290072160c192802b10421a5c07780ed026e009461c8bc512d21dec04a808f16621dfc10a825a80070014185800d065a0004003818d022e003c8c991a91042208c4ed8c5f186e432c3d990cf099e00e42c18d01286e14fc56380ef01da000c5068c5c801b00040a48005065a001c0c6811702ae085c207830b06a220844118d21036a31d2002c001000e045c00780a9000a00345f88bf9096603cc266824b16ca07dc07d89f706d6) (q (ReplayFast.packedGroup 1 0xcb40008007022e00449be8823000600346808c4c801b433c0008007022e003c43081b51875000e002830b00064df441090cb065a1c2c2678487286e) (ReplayFast.packedGroup 0 0xe00040a4823d0012002c002830b001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37620 : (runProg 6 (evenMask 217) (s37620,get4 s37620 0) p37620).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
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
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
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
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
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
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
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
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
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
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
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
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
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
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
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
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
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
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h15 h28 h44 h64 h72 h76 h79 h80 h88 h92 h98 h103 h104 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s37620 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3563,(R Z7543 u104 104),(R u1 Z3 1)⟩,⟨(R Z1145 u88 88),Z4714,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R Z2052 u8 8) u39 39),Z5747,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2815,(R Z6618 u104 104),Z2815,Z2815⟩⟩,⟨⟨(R u1 Z201 1),Z3799,Z7789,(R u1 Z201 1)⟩,⟨(R u92 Z1345 92),Z5437,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u45 Z2297 45),Z5968,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2983,Z6797,Z2983,Z2983⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4346,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1498 93),Z5530,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2508 113),Z6146,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u92 Z3097 92),(R (R Z7021 u44 44) u64 64),(R u92 Z3097 92),(R u92 Z3097 92)⟩⟩,⟨⟨Z979,Z4517,Z979,Z979⟩,⟨(R Z1791 u39 39),Z5638,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2661,(R Z6402 u88 88),Z2661,Z2661⟩,⟨Z3327,(R Z7312 u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3614,(R Z7572 u88 88),(R u1 Z37 1)⟩,⟨Z1187,Z5323,Z1187,Z1187⟩,⟨(R u106 (R u98 Z2171 98) 106),Z5779,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨Z2835,Z6658,Z2835,Z2835⟩⟩,⟨⟨(R u72 Z286 72),Z3860,(R Z7810 u104 104),(R u72 Z286 72)⟩,⟨(R u92 Z1389 92),Z5460,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u109 Z2324 109),Z6012,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3011,(R (R Z6821 u88 88) u104 104),Z3011,Z3011⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4374,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1531 93),Z5554,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2549 113),Z6210,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3197,Z7091,Z3197,Z3197⟩⟩,⟨⟨Z1005,Z4551,Z1005,Z1005⟩,⟨(R u98 Z1846 98),Z5659,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2680,Z6444,Z2680,Z2680⟩,⟨Z3384,(R Z7339 u88 88),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3675,(R Z7629 u64 64),(R u1 Z90 1)⟩,⟨Z1212,Z5377,Z1212,Z1212⟩,⟨(R Z2214 u44 44),Z5809,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z2866 u64 64),Z6692,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3884,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u92 Z1448 92),Z5480,(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u109 Z2363 109),(R Z6056 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3041,(R Z6864 u44 44),Z3041,Z3041⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4433,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1583 93),Z5584,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2587 49),(R Z6266 u44 44),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3260,Z7165,Z3260,Z3260⟩⟩,⟨⟨(R u29 Z1044 29),Z4603,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5694,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2754,(R Z6484 u88 88),Z2754,Z2754⟩,⟨Z3463,(R Z7387 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3739,(R Z7678 u88 88),(R u65 Z128 65)⟩,⟨(R u93 Z1287 93),Z5411,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2237,Z5862,Z2237,Z2237⟩,⟨(R u113 Z2933 113),Z6750,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4295,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u29 Z1476 29),Z5510,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6096,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),(R Z6910 u44 44),(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z930,Z4467,Z930,Z930⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5605,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2628,(R Z6370 u104 104),Z2628,Z2628⟩,⟨Z3304,(R Z7257 u104 104),Z3304,Z3304⟩⟩,⟨⟨Z1116,Z4686,Z1116,Z1116⟩,⟨(R u103 Z2015 103),Z5713,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2779,Z6590,Z2779,Z2779⟩,⟨Z3521,(R Z7506 u88 88),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3569,(R Z7547 u44 44),(R u65 Z19 65)⟩,⟨Z1149,Z4723,Z1149,Z1149⟩,⟨(R Z2056 u8 8),Z5751,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u103 Z2819 103),(R (R Z6628 u64 64) u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z244,Z3821,(R (R Z7797 u44 44) u104 104),Z244⟩,⟨(R u92 Z1349 92),Z5442,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5980,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u106 Z2988 106),Z6801,(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4351,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1502 29),Z5536,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2514 113),Z6156,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7054,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z985,Z4530,Z985,Z985⟩,⟨Z1801,Z5642,Z1801,Z1801⟩,⟨Z2666,(R Z6418 u104 104),Z2666,Z2666⟩,⟨Z3337,Z7316,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3618,Z7602,(R u1 Z43 1)⟩,⟨(R Z1195 u88 88),Z5335,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u106 (R u98 Z2176 98) 106),Z5783,(R u106 (R u98 Z2176 98) 106),(R u106 (R u98 Z2176 98) 106)⟩,⟨Z2844,Z6668,Z2844,Z2844⟩⟩,⟨⟨(R u15 Z314 15),Z3868,(R Z7818 u44 44),(R u15 Z314 15)⟩,⟨(R u92 Z1393 92),Z5464,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨Z2329,Z6024,Z2329,Z2329⟩,⟨Z3023,(R (R Z6828 u64 64) u88 88),Z3023,Z3023⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z4386,(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u29 Z1554 29),Z5558,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2553 113),Z6218,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3206,(R Z7100 u44 44),Z3206,Z3206⟩⟩,⟨⟨(R u92 Z1017 92),Z4567,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1853,Z5666,Z1853,Z1853⟩,⟨(R u113 Z2713 113),(R Z6460 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3432,(R Z7363 u44 44),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3691,(R (R (R Z7660 u44 44) u88 88) u104 104),(R u1 Z100 1)⟩,⟨(R Z1222 u8 8),Z5381,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2220,Z5813,Z2220,Z2220⟩,⟨Z2877,(R Z6706 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u1 Z408 1),Z4254,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u92 Z1457 92),Z5497,(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R u45 (R u15 Z2386 15) 45),(R Z6072 u104 104),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3045,Z6871,Z3045,Z3045⟩⟩,⟨⟨Z896,Z4447,Z896,Z896⟩,⟨(R Z1604 u79 79),Z5588,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u49 Z2591 49),Z6276,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3292,(R Z7181 u44 44),Z3292,Z3292⟩⟩,⟨⟨(R u93 Z1077 93),Z4610,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1934,Z5698,Z1934,Z1934⟩,⟨Z2764,(R (R Z6492 u64 64) u88 88),Z2764,Z2764⟩,⟨Z3488,(R Z7489 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z141,Z3759,(R (R Z7687 u64 64) u88 88),Z141⟩,⟨Z1304,Z5418,Z1304,Z1304⟩,⟨Z2241,Z5866,Z2241,Z2241⟩,⟨Z2946,(R Z6757 u44 44),Z2946,Z2946⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4310,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1485 93),Z5516,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u80 Z2468 80),Z6114,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3083,(R Z6951 u104 104),Z3083,Z3083⟩⟩,⟨⟨Z934,Z4490,Z934,Z934⟩,⟨(R u98 Z1751 98),Z5611,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2645,Z6378,Z2645,Z2645⟩,⟨Z3308,(R Z7266 u104 104),Z3308,Z3308⟩⟩,⟨⟨Z1120,Z4691,Z1120,Z1120⟩,⟨(R u103 Z2022 103),Z5719,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2783,(R Z6598 u64 64),Z2783,Z2783⟩,⟨Z3531,(R Z7510 u88 88),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3577,Z7553,(R u65 Z25 65)⟩,⟨Z1158,Z4731,Z1158,Z1158⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5758,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u103 Z2823 103),(R Z6636 u44 44),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z257,Z3830,(R (R Z7801 u44 44) u104 104),Z257⟩,⟨Z1376,Z5450,Z1376,Z1376⟩,⟨(R u109 Z2316 109),Z5996,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u106 Z2992 106),Z6809,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4357,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5541,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z6166 u64 64),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7067 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z990,Z4538,Z990,Z990⟩,⟨Z1818,Z5646,Z1818,Z1818⟩,⟨Z2671,Z6426,Z2671,Z2671⟩,⟨Z3352,(R Z7325 u44 44),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3644,(R Z7608 u104 104),(R u65 Z66 65)⟩,⟨(R Z1199 u88 88),Z5358,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u106 (R u98 Z2180 98) 106),Z5787,(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,⟨Z2852,Z6676,Z2852,Z2852⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3876,Z7834,(R u103 (R u72 Z330 72) 103)⟩,⟨Z1402,Z5470,Z1402,Z1402⟩,⟨(R u45 Z2337 45),Z6034,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3029,(R Z6855 u64 64),Z3029,Z3029⟩⟩,⟨⟨Z830,Z4402,Z830,Z830⟩,⟨(R u29 Z1564 29),Z5575,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2557 113),(R Z6232 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3211,(R Z7144 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u92 Z1024 92),Z4578,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u98 Z1860 98),Z5671,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u113 Z2726 113),(R (R Z6468 u44 44) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3451,(R Z7371 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3718,(R (R (R Z7666 u64 64) u88 88) u104 104),(R u1 Z104 1)⟩,⟨(R Z1227 u8 8),Z5403,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2225,Z5854,Z2225,Z2225⟩,⟨(R (R Z2890 u88 88) u104 104),Z6717,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z446 65),Z4270,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u92 (R Z1464 u76 76) 92),Z5501,(R u92 (R Z1464 u76 76) 92),(R u92 (R Z1464 u76 76) 92)⟩,⟨(R u109 Z2409 109),Z6080,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3049,(R Z6877 u64 64),Z3049,Z3049⟩⟩,⟨⟨Z907,Z4454,Z907,Z907⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5595,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2605 113),(R Z6290 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3296,(R Z7207 u104 104),Z3296,Z3296⟩⟩,⟨⟨Z1095,Z4618,Z1095,Z1095⟩,⟨Z1948,Z5702,Z1948,Z1948⟩,⟨Z2771,(R Z6574 u44 44),Z2771,Z2771⟩,⟨Z3495,Z7495,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3763,(R Z7774 u104 104),(R u72 Z173 72)⟩,⟨Z1327,Z5426,Z1327,Z1327⟩,⟨Z2273,Z5870,Z2273,Z2273⟩,⟨(R Z2970 u42 42),Z6766,(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4322,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u93 Z1490 93),Z5520,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2482 u104 104),(R Z6122 u88 88),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨(R u92 Z3088 92),(R Z6977 u88 88),(R u92 Z3088 92),(R u92 Z3088 92)⟩⟩,⟨⟨Z958,Z4502,Z958,Z958⟩,⟨(R u106 (R u98 Z1756 98) 106),Z5615,(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨Z2649,Z6386,Z2649,Z2649⟩,⟨Z3312,(R Z7272 u44 44),Z3312,Z3312⟩⟩,⟨⟨Z1131,Z4698,Z1131,Z1131⟩,⟨(R (R u103 Z2026 103) u104 104),Z5724,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2787,(R (R Z6604 u44 44) u104 104),Z2787,Z2787⟩,⟨Z3540,Z7533,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3593,(R Z7560 u64 64),(R u65 Z31 65)⟩,⟨Z1169,Z5316,Z1169,Z1169⟩,⟨(R u109 Z2128 109),Z5775,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2830 103),(R (R Z6651 u44 44) u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z270 u8 8),Z3854,(R Z7805 u104 104),(R Z270 u8 8)⟩,⟨(R Z1383 u28 28),Z5454,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2320 109),(R Z6004 u44 44),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3004,Z6813,Z3004,Z3004⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4366,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5547,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2526 49),(R Z6186 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3181 u64 64),(R Z7087 u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z996,Z4543,Z996,Z996⟩,⟨Z1837,Z5652,Z1837,Z1837⟩,⟨Z2676,Z6434,Z2676,Z2676⟩,⟨Z3372,(R (R Z7335 u88 88) u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3653,Z7618,(R u98 (R u65 Z70 65) 98)⟩,⟨Z1205,Z5370,Z1205,Z1205⟩,⟨Z2209,Z5805,Z2209,Z2209⟩,⟨(R Z2861 u64 64),Z6684,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u103 Z342 103),Z3880,Z7846,(R u103 Z342 103)⟩,⟨(R u92 Z1441 92),Z5476,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u109 Z2357 109),Z6048,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3034,(R Z6860 u104 104),Z3034,Z3034⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4418,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1568 29),Z5580,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2577 49),(R Z6246 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3242,(R (R Z7151 u64 64) u104 104),Z3242,Z3242⟩⟩,⟨⟨Z1031,Z4597,Z1031,Z1031⟩,⟨(R Z1894 u39 39),Z5677,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2748,(R Z6476 u88 88),Z2748,Z2748⟩,⟨Z3456,(R (R Z7376 u64 64) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3733,(R (R (R Z7672 u44 44) u64 64) u88 88),(R u65 Z118 65)⟩,⟨(R u29 Z1267 29),Z5407,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2232,Z5858,Z2232,Z2232⟩,⟨(R u49 Z2895 49),(R Z6730 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4279,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u29 Z1470 29),Z5505,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2420 109),Z6088,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3054,(R Z6883 u64 64),Z3054,Z3054⟩⟩,⟨⟨Z922,Z4462,Z922,Z922⟩,⟨(R u92 (R u80 Z1638 80) 92),Z5599,(R u92 (R u80 Z1638 80) 92),(R u92 (R u80 Z1638 80) 92)⟩,⟨(R u113 Z2615 113),(R Z6354 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3300,(R (R Z7231 u44 44) u88 88),Z3300,Z3300⟩⟩,⟨⟨Z1107,Z4679,Z1107,Z1107⟩,⟨(R u98 Z1967 98),Z5707,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2775,Z6582,Z2775,Z2775⟩,⟨Z3505,(R Z7500 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3774,(R Z7778 u44 44),(R u72 Z186 72)⟩,⟨(R Z1333 u28 28),Z5430,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u106 Z2280 106),Z5954,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z2976,(R Z6772 u44 44),Z2976,Z2976⟩⟩,⟨⟨Z528,Z4331,Z528,Z528⟩,⟨(R u93 Z1494 93),Z5526,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2497 49),(R Z6138 u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u92 Z3093 92),(R Z7013 u104 104),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨Z967,Z4511,Z967,Z967⟩,⟨Z1774,Z5621,Z1774,Z1774⟩,⟨Z2653,Z6394,Z2653,Z2653⟩,⟨Z3319,Z7285,Z3319,Z3319⟩⟩,⟨⟨Z1141,Z4706,Z1141,Z1141⟩,⟨Z2041,Z5742,Z2041,Z2041⟩,⟨Z2802,(R Z6610 u104 104),Z2802,Z2802⟩,⟨Z3547,(R (R Z7539 u44 44) u104 104),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3564,(R Z7544 u104 104),(R u1 Z4 1)⟩,⟨Z1146,Z4715,Z1146,Z1146⟩,⟨(R (R Z2053 u8 8) u39 39),Z5748,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u103 Z2816 103),(R Z6620 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u65 Z221 65),Z3800,(R Z7790 u64 64),(R u65 Z221 65)⟩,⟨(R u92 Z1346 92),Z5438,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u45 Z2298 45),Z5974,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u106 Z2984 106),(R Z6798 u104 104),(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4347,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1499 93),Z5531,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2510 113),Z6148,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u92 Z3098 92),(R Z7026 u64 64),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨Z980,Z4518,Z980,Z980⟩,⟨(R u103 Z1796 103),Z5639,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2662,(R Z6404 u88 88),Z2662,Z2662⟩,⟨Z3331,(R Z7313 u44 44),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3615,(R Z7573 u88 88),(R u1 Z38 1)⟩,⟨Z1190,Z5325,Z1190,Z1190⟩,⟨(R u106 (R u98 Z2173 98) 106),Z5780,(R u106 (R u98 Z2173 98) 106),(R u106 (R u98 Z2173 98) 106)⟩,⟨Z2840,Z6660,Z2840,Z2840⟩⟩,⟨⟨(R u72 Z289 72),Z3861,(R (R Z7811 u64 64) u104 104),(R u72 Z289 72)⟩,⟨(R u92 Z1390 92),Z5461,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u109 Z2325 109),Z6014,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3016,(R (R Z6822 u44 44) u88 88),Z3016,Z3016⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4378,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u93 Z1533 93),Z5555,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2550 113),Z6212,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3199,Z7092,Z3199,Z3199⟩⟩,⟨⟨Z1008,Z4553,Z1008,Z1008⟩,⟨(R u98 Z1847 98),Z5661,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u49 Z2682 49),(R Z6446 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3385,(R Z7341 u88 88),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3677,(R (R Z7653 u44 44) u88 88),(R u1 Z91 1)⟩,⟨Z1214,Z5378,Z1214,Z1214⟩,⟨Z2217,Z5810,Z2217,Z2217⟩,⟨Z2867,Z6694,Z2867,Z2867⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3885,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u92 Z1450 92),Z5494,(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨Z2382,Z6066,Z2382,Z2382⟩,⟨Z3042,(R Z6865 u44 44),Z3042,Z3042⟩⟩,⟨⟨Z883,Z4434,Z883,Z883⟩,⟨(R u93 Z1590 93),Z5585,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2588 49),Z6270,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3261,(R Z7169 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z1065,Z4606,Z1065,Z1065⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5695,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2757,(R Z6486 u88 88),Z2757,Z2757⟩,⟨Z3464,Z7388,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3741,(R Z7680 u88 88),(R u65 Z129 65)⟩,⟨(R u93 Z1292 93),Z5412,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2238,Z5863,Z2238,Z2238⟩,⟨(R u113 Z2934 113),(R Z6752 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u14 Z476 14),Z4298,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 Z1477 29),Z5511,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6100 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),Z6946,(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z931,Z4470,Z931,Z931⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5606,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2640,(R Z6372 u104 104),Z2640,Z2640⟩,⟨Z3305,Z7259,Z3305,Z3305⟩⟩,⟨⟨Z1117,Z4687,Z1117,Z1117⟩,⟨(R u103 Z2016 103),Z5714,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2780,Z6592,Z2780,Z2780⟩,⟨Z3527,(R Z7507 u88 88),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,(R Z7548 u44 44),(R u65 Z21 65)⟩,⟨Z1151,Z4726,Z1151,Z1151⟩,⟨Z2083,Z5752,Z2083,Z2083⟩,⟨Z2820,(R Z6630 u44 44),Z2820,Z2820⟩⟩,⟨⟨Z247,Z3823,(R (R Z7798 u44 44) u104 104),Z247⟩,⟨Z1358,Z5445,Z1358,Z1358⟩,⟨(R u109 Z2313 109),(R Z5982 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u106 Z2989 106),Z6802,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u12 Z567 12),Z4353,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5538,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2515 113),Z6160,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7055,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z986,Z4531,Z986,Z986⟩,⟨(R u103 Z1808 103),Z5643,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2667,(R Z6420 u104 104),Z2667,Z2667⟩,⟨Z3339,Z7318,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3619,(R Z7604 u64 64),(R u65 Z63 65)⟩,⟨(R Z1196 u88 88),Z5336,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u106 (R u98 Z2177 98) 106),Z5784,(R u106 (R u98 Z2177 98) 106),(R u106 (R u98 Z2177 98) 106)⟩,⟨Z2846,(R Z6670 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u15 Z317 15),Z3873,(R (R Z7822 u44 44) u64 64),(R u15 Z317 15)⟩,⟨(R u92 Z1394 92),Z5467,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u45 Z2331 45),(R Z6026 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3025,(R Z6849 u44 44),Z3025,Z3025⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4387,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u29 Z1555 29),Z5572,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6220,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,⟨Z3207,(R Z7106 u64 64),Z3207,Z3207⟩⟩,⟨⟨Z1018,Z4569,Z1018,Z1018⟩,⟨Z1854,Z5667,Z1854,Z1854⟩,⟨(R u113 Z2714 113),(R (R Z6462 u88 88) u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3433,Z7364,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3701,(R (R Z7661 u88 88) u104 104),(R u1 Z101 1)⟩,⟨Z1223,Z5384,Z1223,Z1223⟩,⟨Z2222,Z5815,Z2222,Z2222⟩,⟨(R Z2887 u104 104),(R Z6708 u64 64),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u1 Z421 1),Z4258,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u92 (R Z1460 u76 76) 92),Z5498,(R u92 (R Z1460 u76 76) 92),(R u92 (R Z1460 u76 76) 92)⟩,⟨(R u45 Z2394 45),(R Z6074 u44 44),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3046,Z6872,Z3046,Z3046⟩⟩,⟨⟨Z904,Z4449,Z904,Z904⟩,⟨Z1606,Z5589,Z1606,Z1606⟩,⟨(R u113 Z2602 113),Z6278,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3293,Z7202,Z3293,Z3293⟩⟩,⟨⟨(R u93 Z1082 93),Z4611,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1940,Z5699,Z1940,Z1940⟩,⟨Z2768,(R Z6570 u104 104),Z2768,Z2768⟩,⟨Z3489,Z7492,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3760,(R (R Z7769 u44 44) u104 104),(R u12 Z150 12)⟩,⟨Z1307,Z5419,Z1307,Z1307⟩,⟨(R u106 Z2269 106),Z5867,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z2947,Z6758,Z2947,Z2947⟩⟩,⟨⟨Z512,Z4314,Z512,Z512⟩,⟨(R u93 Z1486 93),Z5517,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u80 Z2471 80),Z6116,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R u92 Z3085 92),(R Z6952 u44 44),(R u92 Z3085 92),(R u92 Z3085 92)⟩⟩,⟨⟨Z936,Z4493,Z936,Z936⟩,⟨(R u106 (R u98 Z1752 98) 106),Z5612,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨Z2646,Z6380,Z2646,Z2646⟩,⟨Z3309,(R Z7267 u104 104),Z3309,Z3309⟩⟩,⟨⟨Z1121,Z4694,Z1121,Z1121⟩,⟨(R u103 Z2023 103),Z5721,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2784,(R Z6600 u64 64),Z2784,Z2784⟩,⟨Z3533,(R (R Z7511 u64 64) u88 88),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3578,Z7555,(R u65 Z26 65)⟩,⟨Z1160,Z5313,Z1160,Z1160⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5759,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u103 Z2827 103),(R Z6638 u44 44),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u14 Z264 14),Z3843,(R (R (R Z7802 u44 44) u64 64) u104 104),(R u14 Z264 14)⟩,⟨Z1380,Z5451,Z1380,Z1380⟩,⟨(R u109 Z2317 109),(R Z5998 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2994,(R Z6810 u104 104),Z2994,Z2994⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4358,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1507 29),Z5542,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2522,Z6178,Z2522,Z2522⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7082,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z992,Z4539,Z992,Z992⟩,⟨Z1824,Z5648,Z1824,Z1824⟩,⟨Z2672,Z6428,Z2672,Z2672⟩,⟨Z3353,Z7327,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3645,(R (R Z7611 u64 64) u104 104),(R u65 Z67 65)⟩,⟨Z1200,Z5364,Z1200,Z1200⟩,⟨(R u106 (R u98 Z2182 98) 106),Z5788,(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,⟨Z2853,Z6678,Z2853,Z2853⟩⟩,⟨⟨(R u72 Z332 72),Z3877,Z7835,(R u72 Z332 72)⟩,⟨Z1406,Z5471,Z1406,Z1406⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6036,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3031,(R (R Z6856 u44 44) u104 104),Z3031,Z3031⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4403,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5577,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6238,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,⟨(R Z3234 u64 64),(R (R Z7145 u44 44) u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1025,Z4583,Z1025,Z1025⟩,⟨Z1864,Z5674,Z1864,Z1864⟩,⟨Z2731,(R Z6470 u88 88),Z2731,Z2731⟩,⟨Z3452,(R Z7372 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3719,(R (R Z7667 u44 44) u88 88),(R u65 Z115 65)⟩,⟨Z1254,Z5404,Z1254,Z1254⟩,⟨Z2229,Z5855,Z2229,Z2229⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6723 u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z447 65),Z4271,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u92 (R Z1465 u76 76) 92),Z5502,(R u92 (R Z1465 u76 76) 92),(R u92 (R Z1465 u76 76) 92)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6082,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3050,Z6878,Z3050,Z3050⟩⟩,⟨⟨Z908,Z4455,Z908,Z908⟩,⟨(R (R Z1630 u16 16) u64 64),Z5596,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2612 113),(R Z6292 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3297,Z7209,Z3297,Z3297⟩⟩,⟨⟨Z1096,Z4619,Z1096,Z1096⟩,⟨(R Z1949 u34 34),Z5703,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2772,(R Z6576 u44 44),Z2772,Z2772⟩,⟨Z3498,Z7496,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3764,(R (R Z7775 u64 64) u104 104),(R u72 Z174 72)⟩,⟨(R Z1328 u28 28),Z5427,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2274,Z5871,Z2274,Z2274⟩,⟨(R Z2971 u42 42),(R Z6767 u88 88),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4326,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u93 Z1491 93),Z5521,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2490 49),(R Z6124 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3089,(R Z7002 u44 44),Z3089,Z3089⟩⟩,⟨⟨Z959,Z4506,Z959,Z959⟩,⟨(R u106 (R u98 Z1758 98) 106),Z5616,(R u106 (R u98 Z1758 98) 106),(R u106 (R u98 Z1758 98) 106)⟩,⟨Z2650,Z6388,Z2650,Z2650⟩,⟨Z3313,(R Z7273 u44 44),Z3313,Z3313⟩⟩,⟨⟨Z1138,Z4699,Z1138,Z1138⟩,⟨(R (R u103 Z2027 103) u104 104),Z5739,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2791,(R Z6606 u104 104),Z2791,Z2791⟩,⟨Z3542,Z7536,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3594,(R Z7569 u88 88),(R (R u65 Z34 65) u97 97)⟩,⟨Z1170,Z5317,Z1170,Z1170⟩,⟨(R u106 (R u98 Z2164 98) 106),Z5776,(R u106 (R u98 Z2164 98) 106),(R u106 (R u98 Z2164 98) 106)⟩,⟨Z2831,(R (R Z6652 u44 44) u64 64),Z2831,Z2831⟩⟩,⟨⟨(R u72 Z276 72),Z3857,(R (R Z7807 u64 64) u104 104),(R u72 Z276 72)⟩,⟨(R Z1384 u28 28),Z5455,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2321 109),Z6006,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3005,Z6814,Z3005,Z3005⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4369,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1527 93),Z5548,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2527 49),Z6198,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3182 u64 64),(R Z7088 u44 44),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z999,Z4546,Z999,Z999⟩,⟨(R (R Z1839 u34 34) u44 44),Z5653,(R (R Z1839 u34 34) u44 44),(R (R Z1839 u34 34) u44 44)⟩,⟨Z2677,Z6436,Z2677,Z2677⟩,⟨Z3373,(R (R Z7336 u44 44) u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3656,(R Z7622 u64 64),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1206,Z5371,Z1206,Z1206⟩,⟨(R Z2210 u44 44),Z5806,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z2862 u64 64),(R Z6686 u64 64),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u103 Z345 103),Z3881,(R Z7848 u64 64),(R u103 Z345 103)⟩,⟨(R u92 Z1443 92),Z5477,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u109 Z2358 109),Z6050,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3035,(R Z6861 u104 104),Z3035,Z3035⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4422,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5581,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2578 49),Z6258,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3244,(R Z7154 u44 44),Z3244,Z3244⟩⟩,⟨⟨(R u92 Z1035 92),Z4598,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5678,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2749,(R Z6478 u88 88),Z2749,Z2749⟩,⟨Z3458,(R Z7377 u44 44),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3735,(R Z7673 u88 88),(R u65 Z125 65)⟩,⟨Z1278,Z5408,Z1278,Z1278⟩,⟨Z2233,Z5859,Z2233,Z2233⟩,⟨(R u49 Z2907 49),Z6739,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u12 Z462 12),Z4290,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u29 Z1472 29),Z5507,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6090,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R (R Z3074 u28 28) u64 64),Z6887,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z925,Z4463,Z925,Z925⟩,⟨(R u92 (R u80 Z1644 80) 92),Z5602,(R u92 (R u80 Z1644 80) 92),(R u92 (R u80 Z1644 80) 92)⟩,⟨(R u113 Z2616 113),(R Z6356 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3301,(R Z7233 u88 88),Z3301,Z3301⟩⟩,⟨⟨Z1108,Z4681,Z1108,Z1108⟩,⟨(R u98 Z1968 98),Z5708,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2776,Z6584,Z2776,Z2776⟩,⟨Z3506,(R Z7503 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3793,(R (R Z7781 u44 44) u64 64),(R Z191 u76 76)⟩,⟨(R u92 Z1335 92),Z5431,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u106 Z2282 106),Z5956,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u106 Z2978 106),Z6773,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u15 Z531 15),Z4334,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u93 Z1495 93),Z5527,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2505 49),(R Z6140 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u92 Z3094 92),(R (R Z7015 u64 64) u104 104),(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨Z968,Z4513,Z968,Z968⟩,⟨(R Z1787 u39 39),Z5622,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2654,Z6396,Z2654,Z2654⟩,⟨Z3320,Z7307,Z3320,Z3320⟩⟩,⟨⟨(R Z1142 u88 88),Z4707,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2042,Z5743,Z2042,Z2042⟩,⟨Z2805,(R Z6612 u104 104),Z2805,Z2805⟩,⟨Z3559,(R Z7540 u104 104),Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3566,(R (R Z7545 u64 64) u104 104),(R u1 Z8 1)⟩,⟨(R Z1147 u88 88),Z4719,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z2054 u8 8) u39 39),Z5749,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2817,(R Z6624 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R u65 Z226 65),Z3813,(R Z7793 u64 64),(R u65 Z226 65)⟩,⟨(R u92 Z1347 92),Z5439,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u45 Z2300 45),Z5976,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2985,(R Z6799 u44 44),Z2985,Z2985⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4349,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨Z1500,Z5532,Z1500,Z1500⟩,⟨(R u113 Z2511 113),Z6150,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3099,Z7029,Z3099,Z3099⟩⟩,⟨⟨Z983,Z4519,Z983,Z983⟩,⟨(R u103 Z1797 103),Z5640,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2664,Z6414,Z2664,Z2664⟩,⟨Z3333,Z7314,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3616,(R (R Z7577 u64 64) u88 88),(R u1 Z40 1)⟩,⟨Z1192,Z5328,Z1192,Z1192⟩,⟨(R u106 Z2174 106),Z5781,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2841,Z6662,Z2841,Z2841⟩⟩,⟨⟨(R Z298 u78 78),Z3864,(R (R Z7814 u64 64) u104 104),(R Z298 u78 78)⟩,⟨(R u92 Z1391 92),Z5462,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u109 Z2326 109),Z6016,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3017,(R Z6823 u88 88),Z3017,Z3017⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z4379,(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R u93 Z1535 93),Z5556,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6214,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,⟨Z3202,Z7093,Z3202,Z3202⟩⟩,⟨⟨(R Z1013 u28 28),Z4565,(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨(R u98 Z1848 98),Z5662,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u49 Z2693 49),(R Z6448 u64 64),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3388,(R (R Z7342 u64 64) u88 88),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3689,(R Z7658 u88 88),(R u1 Z92 1)⟩,⟨Z1216,Z5379,Z1216,Z1216⟩,⟨Z2218,Z5811,Z2218,Z2218⟩,⟨Z2868,Z6696,Z2868,Z2868⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z3886,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u92 Z1452 92),Z5495,(R u92 Z1452 92),(R u92 Z1452 92)⟩,⟨(R u45 Z2383 45),Z6068,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3043,(R (R Z6868 u44 44) u64 64),Z3043,Z3043⟩⟩,⟨⟨Z894,Z4445,Z894,Z894⟩,⟨(R u93 Z1592 93),Z5586,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2589 49),Z6272,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3263,Z7174,Z3263,Z3263⟩⟩,⟨⟨(R u93 Z1070 93),Z4607,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1917 109),Z5696,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2762,(R Z6488 u88 88),Z2762,Z2762⟩,⟨Z3465,Z7390,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,(R (R Z7681 u64 64) u88 88),(R u65 Z130 65)⟩,⟨(R u93 Z1293 93),Z5413,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2239,Z5864,Z2239,Z2239⟩,⟨(R u113 Z2939 113),Z6755,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u106 Z495 106),Z4302,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5512,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6106,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3079,(R Z6947 u88 88),Z3079,Z3079⟩⟩,⟨⟨Z932,Z4477,Z932,Z932⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5607,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2642,(R Z6374 u44 44),Z2642,Z2642⟩,⟨Z3306,(R Z7264 u64 64),Z3306,Z3306⟩⟩,⟨⟨Z1118,Z4689,Z1118,Z1118⟩,⟨(R u103 Z2019 103),Z5715,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2781,Z6594,Z2781,Z2781⟩,⟨Z3528,(R Z7508 u88 88),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3574,(R Z7550 u44 44),(R u65 Z22 65)⟩,⟨Z1154,Z4727,Z1154,Z1154⟩,⟨(R Z2107 u42 42),Z5755,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u103 Z2821 103),(R Z6632 u44 44),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u14 Z255 14),Z3825,(R (R Z7799 u44 44) u104 104),(R u14 Z255 14)⟩,⟨Z1360,Z5448,Z1360,Z1360⟩,⟨(R u109 Z2314 109),(R Z5984 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2990,(R Z6805 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4354,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1504 29),Z5539,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2517 113),Z6162,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7056 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z988,Z4534,Z988,Z988⟩,⟨(R u103 Z1809 103),Z5644,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2669,(R Z6422 u44 44),Z2669,Z2669⟩,⟨Z3341,(R Z7320 u88 88),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3620,(R (R Z7605 u44 44) u104 104),(R u65 Z64 65)⟩,⟨(R Z1197 u88 88),Z5347,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u106 Z2178 106),Z5785,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2847,(R Z6672 u64 64),Z2847,Z2847⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3874,(R Z7825 u44 44),(R (R Z323 u8 8) u39 39)⟩,⟨(R u92 Z1395 92),Z5468,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u45 Z2332 45),(R Z6028 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3026,Z6853,Z3026,Z3026⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4398,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5573,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2555 113),Z6228,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3208,(R (R Z7111 u44 44) u88 88),Z3208,Z3208⟩⟩,⟨⟨Z1019,Z4571,Z1019,Z1019⟩,⟨(R u98 Z1858 98),Z5668,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u113 Z2719 113),(R (R Z6464 u88 88) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3434,(R Z7369 u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3706,(R (R Z7662 u88 88) u104 104),(R u1 Z102 1)⟩,⟨(R Z1224 u8 8),Z5385,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2223,Z5816,Z2223,Z2223⟩,⟨(R Z2888 u88 88),(R Z6712 u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u65 Z434 65),Z4262,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 (R Z1462 u76 76) 92),Z5499,(R u92 (R Z1462 u76 76) 92),(R u92 (R Z1462 u76 76) 92)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R Z6076 u44 44),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3047,(R Z6873 u64 64),Z3047,Z3047⟩⟩,⟨⟨Z905,Z4450,Z905,Z905⟩,⟨(R (R Z1627 u16 16) u28 28),Z5592,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2603 113),Z6280,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3294,(R Z7203 u88 88),Z3294,Z3294⟩⟩,⟨⟨(R u93 Z1083 93),Z4614,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1945 u34 34),Z5700,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2769,(R Z6571 u104 104),Z2769,Z2769⟩,⟨Z3491,(R Z7493 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3761,(R Z7771 u104 104),(R u12 Z161 12)⟩,⟨Z1315,Z5420,Z1315,Z1315⟩,⟨(R u106 Z2270 106),Z5868,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z2957,Z6759,Z2957,Z2957⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4317,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u93 Z1487 93),Z5518,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u80 Z2477 80),Z6118,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3086,Z6953,Z3086,Z3086⟩⟩,⟨⟨Z941,Z4494,Z941,Z941⟩,⟨(R u106 (R u98 Z1753 98) 106),Z5613,(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨Z2647,Z6382,Z2647,Z2647⟩,⟨Z3310,(R Z7268 u104 104),Z3310,Z3310⟩⟩,⟨⟨Z1127,Z4695,Z1127,Z1127⟩,⟨(R (R u103 Z2024 103) u104 104),Z5722,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2785,(R (R Z6602 u44 44) u104 104),Z2785,Z2785⟩,⟨Z3536,(R Z7531 u104 104),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3589,(R Z7556 u64 64),(R u65 Z28 65)⟩,⟨Z1164,Z5314,Z1164,Z1164⟩,⟨(R u109 Z2121 109),Z5760,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2828,(R Z6640 u44 44),Z2828,Z2828⟩⟩,⟨⟨(R u14 Z265 14),Z3847,(R Z7803 u104 104),(R u14 Z265 14)⟩,⟨(R Z1381 u28 28),Z5452,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2318 109),(R Z6000 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2999,(R Z6811 u44 44),Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4359,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5545,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2523 49),Z6182,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3158,(R Z7083 u88 88),Z3158,Z3158⟩⟩,⟨⟨Z993,Z4541,Z993,Z993⟩,⟨Z1825,Z5649,Z1825,Z1825⟩,⟨Z2673,Z6430,Z2673,Z2673⟩,⟨Z3357,Z7328,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3649,(R Z7613 u44 44),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1202,Z5367,Z1202,Z1202⟩,⟨(R u106 Z2185 106),Z5803,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2856,Z6680,Z2856,Z2856⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3878,(R Z7836 u64 64),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1412,Z5472,Z1412,Z1412⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6038,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3032,(R Z6857 u104 104),Z3032,Z3032⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4410,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1566 29),Z5578,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2575,Z6240,Z2575,Z2575⟩,⟨(R Z3235 u64 64),(R Z7147 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u92 Z1029 92),Z4586,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R Z1869 u104 104),Z5675,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2734,(R Z6472 u88 88),Z2734,Z2734⟩,⟨Z3454,(R Z7373 u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3722,(R (R Z7668 u44 44) u88 88),(R u65 Z116 65)⟩,⟨(R u29 Z1255 29),Z5405,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2230,Z5856,Z2230,Z2230⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z6724 u44 44),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z455,Z4274,Z455,Z455⟩,⟨(R u29 Z1468 29),Z5503,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2411 109),Z6084,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3051,(R Z6880 u64 64),Z3051,Z3051⟩⟩,⟨⟨Z920,Z4458,Z920,Z920⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5597,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2613 113),Z6350,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3298,(R Z7219 u104 104),Z3298,Z3298⟩⟩,⟨⟨Z1101,Z4675,Z1101,Z1101⟩,⟨(R u98 Z1956 98),Z5704,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2773,Z6578,Z2773,Z2773⟩,⟨Z3500,Z7497,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3771,(R Z7776 u44 44),(R u72 Z179 72)⟩,⟨(R Z1329 u28 28),Z5428,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2276,Z5872,Z2276,Z2276⟩,⟨Z2973,Z6770,Z2973,Z2973⟩⟩,⟨⟨(R u12 Z522 12),Z4327,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1492 93),Z5522,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2491 49),Z6134,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u92 Z3091 92),(R Z7008 u64 64),(R u92 Z3091 92),(R u92 Z3091 92)⟩⟩,⟨⟨Z960,Z4507,Z960,Z960⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5619,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨Z2651,Z6390,Z2651,Z2651⟩,⟨Z3316,Z7278,Z3316,Z3316⟩⟩,⟨⟨Z1139,Z4702,Z1139,Z1139⟩,⟨(R (R u103 Z2028 103) u104 104),Z5740,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2794,(R Z6607 u104 104),Z2794,Z2794⟩,⟨Z3545,Z7537,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3595,(R (R Z7570 u88 88) u104 104),Z35⟩,⟨Z1172,Z5318,Z1172,Z1172⟩,⟨(R u106 Z2165 106),Z5777,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u103 Z2832 103),Z6654,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u72 Z277 72),Z3858,(R Z7808 u104 104),(R u72 Z277 72)⟩,⟨(R Z1385 u28 28),Z5458,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2322 109),Z6008,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3006,(R Z6817 u64 64),Z3006,Z3006⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4370,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1528 93),Z5549,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2529 49),Z6200,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3183,Z7089,Z3183,Z3183⟩⟩,⟨⟨Z1001,Z4547,Z1001,Z1001⟩,⟨(R (R Z1840 u34 34) u44 44),Z5654,(R (R Z1840 u34 34) u44 44),(R (R Z1840 u34 34) u44 44)⟩,⟨Z2678,Z6440,Z2678,Z2678⟩,⟨Z3375,(R Z7337 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z88,Z3668,Z7625,Z88⟩,⟨Z1208,Z5372,Z1208,Z1208⟩,⟨(R Z2211 u44 44),Z5807,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z2864 u64 64),(R Z6688 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u72 Z380 72),Z3882,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u92 Z1444 92),Z5478,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6052,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3037,(R (R Z6862 u64 64) u104 104),Z3037,Z3037⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4426,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1580 93),Z5582,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2579 49),Z6260,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3258,Z7158,Z3258,Z3258⟩⟩,⟨⟨(R Z1038 u88 88),Z4599,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 Z1905 109),Z5679,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2750,(R Z6480 u88 88),Z2750,Z2750⟩,⟨Z3460,(R Z7378 u44 44),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3737,(R Z7674 u88 88),(R u65 Z126 65)⟩,⟨(R u93 Z1281 93),Z5409,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2235,Z5860,Z2235,Z2235⟩,⟨(R u49 Z2908 49),(R Z6741 u44 44),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u14 Z465 14),Z4293,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u29 Z1473 29),Z5508,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2435,Z6092,Z2435,Z2435⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),(R Z6905 u88 88),(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z926,Z4465,Z926,Z926⟩,⟨(R u92 Z1645 92),Z5603,(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u113 Z2617 113),Z6366,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3302,(R Z7235 u88 88),Z3302,Z3302⟩⟩,⟨⟨Z1111,Z4682,Z1111,Z1111⟩,⟨(R u98 Z1969 98),Z5711,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2777,Z6586,Z2777,Z2777⟩,⟨Z3508,(R (R Z7504 u88 88) u104 104),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z194,Z3794,Z7784,Z194⟩,⟨(R u92 Z1336 92),Z5433,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2285,Z5958,Z2285,Z2285⟩,⟨Z2979,(R Z6778 u64 64),Z2979,Z2979⟩⟩,⟨⟨Z554,Z4335,Z554,Z554⟩,⟨(R u93 Z1496 93),Z5528,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2506 113),(R Z6142 u44 44),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3095,(R Z7016 u44 44),Z3095,Z3095⟩⟩,⟨⟨Z969,Z4514,Z969,Z969⟩,⟨(R Z1788 u39 39),Z5623,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2659,(R Z6398 u64 64),Z2659,Z2659⟩,⟨Z3321,(R Z7308 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R Z1143 u88 88),Z4710,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2044,Z5744,Z2044,Z2044⟩,⟨Z2809,(R Z6614 u104 104),Z2809,Z2809⟩,⟨Z3560,(R Z7541 u104 104),Z3560,Z3560⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3568,(R Z7546 u44 44),(R u1 Z18 1)⟩,⟨Z1148,Z4722,Z1148,Z1148⟩,⟨(R (R Z2055 u8 8) u39 39),Z5750,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2818,(R (R Z6626 u64 64) u104 104),Z2818,Z2818⟩⟩,⟨⟨(R u65 Z233 65),Z3818,(R Z7796 u64 64),(R u65 Z233 65)⟩,⟨(R u92 Z1348 92),Z5441,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u45 Z2304 45),Z5978,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u106 Z2986 106),Z6800,(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R Z562 u76 76),Z4350,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1501 29),Z5533,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2512 113),Z6154,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3105,Z7039,Z3105,Z3105⟩⟩,⟨⟨Z984,Z4529,Z984,Z984⟩,⟨(R u103 Z1798 103),Z5641,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2665,Z6416,Z2665,Z2665⟩,⟨Z3335,Z7315,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3617,(R Z7598 u44 44),(R u1 Z41 1)⟩,⟨Z1193,Z5330,Z1193,Z1193⟩,⟨(R u106 Z2175 106),Z5782,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2843,Z6666,Z2843,Z2843⟩⟩,⟨⟨Z300,Z3866,(R (R Z7817 u64 64) u104 104),Z300⟩,⟨(R u92 Z1392 92),Z5463,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u109 Z2328 109),Z6020,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3018,(R Z6826 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z4383,(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨Z1553,Z5557,Z1553,Z1553⟩,⟨(R u113 Z2552 113),Z6216,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3205,(R Z7094 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R Z1015 u28 28),Z4566,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1852,Z5663,Z1852,Z1852⟩,⟨(R u113 Z2708 113),(R Z6458 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3390,(R Z7362 u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3690,(R (R Z7659 u64 64) u88 88),(R u1 Z99 1)⟩,⟨Z1219,Z5380,Z1219,Z1219⟩,⟨Z2219,Z5812,Z2219,Z2219⟩,⟨Z2871,(R Z6700 u64 64),Z2871,Z2871⟩⟩,⟨⟨Z406,Z3963,Z406,Z406⟩,⟨(R u92 Z1454 92),Z5496,(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨(R u45 Z2385 45),(R Z6070 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3044,Z6869,Z3044,Z3044⟩⟩,⟨⟨Z895,Z4446,Z895,Z895⟩,⟨(R u93 Z1594 93),Z5587,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2590 49),Z6274,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3291,(R Z7176 u88 88),Z3291,Z3291⟩⟩,⟨⟨(R u93 Z1076 93),Z4609,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1924,Z5697,Z1924,Z1924⟩,⟨Z2763,(R (R Z6490 u64 64) u88 88),Z2763,Z2763⟩,⟨Z3467,(R Z7391 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z139,Z3758,(R (R Z7684 u64 64) u88 88),Z139⟩,⟨(R u93 Z1299 93),Z5417,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2240,Z5865,Z2240,Z2240⟩,⟨Z2942,(R Z6756 u104 104),Z2942,Z2942⟩⟩,⟨⟨(R u106 Z505 106),Z4306,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1484 93),Z5515,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6108,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3080,Z6950,Z3080,Z3080⟩⟩,⟨⟨Z933,Z4479,Z933,Z933⟩,⟨(R u106 (R u98 Z1749 98) 106),Z5608,(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨Z2644,(R Z6376 u44 44),Z2644,Z2644⟩,⟨Z3307,(R (R Z7265 u44 44) u104 104),Z3307,Z3307⟩⟩,⟨⟨Z1119,Z4690,Z1119,Z1119⟩,⟨(R u103 Z2021 103),Z5716,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2782,Z6596,Z2782,Z2782⟩,⟨Z3530,(R Z7509 u88 88),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3575,Z7552,(R u65 Z24 65)⟩,⟨Z1155,Z4730,Z1155,Z1155⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5756,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2822,(R Z6634 u44 44),Z2822,Z2822⟩⟩,⟨⟨(R u14 Z256 14),Z3829,(R (R Z7800 u44 44) u104 104),(R u14 Z256 14)⟩,⟨Z1374,Z5449,Z1374,Z1374⟩,⟨(R u109 Z2315 109),Z5994,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u106 Z2991 106),(R Z6806 u88 88),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z4355,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1505 29),Z5540,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2519 113),Z6164,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7064,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z989,Z4535,Z989,Z989⟩,⟨(R Z1815 u97 97),Z5645,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2670,(R Z6424 u44 44),Z2670,Z2670⟩,⟨Z3351,(R Z7324 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3642,(R Z7607 u104 104),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1198 u88 88),Z5357,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u106 (R u98 Z2179 98) 106),Z5786,(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,⟨Z2850,Z6674,Z2850,Z2850⟩⟩,⟨⟨(R u72 Z329 72),Z3875,Z7833,(R u72 Z329 72)⟩,⟨(R u92 Z1396 92),Z5469,(R u92 Z1396 92),(R u92 Z1396 92)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6030,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3028,Z6854,Z3028,Z3028⟩⟩,⟨⟨(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80),Z4399,(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80),(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80)⟩,⟨(R u29 Z1557 29),Z5574,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R Z6230 u64 64),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,⟨Z3209,(R (R Z7117 u64 64) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u92 Z1023 92),Z4574,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R u98 Z1859 98),Z5670,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 Z2720 113),(R (R Z6466 u44 44) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3439,(R (R Z7370 u44 44) u104 104),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3716,(R (R Z7663 u88 88) u104 104),(R u1 Z103 1)⟩,⟨(R Z1226 u8 8),Z5388,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2224,Z5853,Z2224,Z2224⟩,⟨(R (R Z2889 u88 88) u104 104),Z6714,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z440 65),Z4266,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 (R Z1463 u76 76) 92),Z5500,(R u92 (R Z1463 u76 76) 92),(R u92 (R Z1463 u76 76) 92)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6078,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3048,Z6876,Z3048,Z3048⟩⟩,⟨⟨Z906,Z4451,Z906,Z906⟩,⟨(R (R Z1628 u28 28) u64 64),Z5593,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2604 113),Z6288,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3295,Z7206,Z3295,Z3295⟩⟩,⟨⟨Z1091,Z4615,Z1091,Z1091⟩,⟨(R Z1946 u34 34),Z5701,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2770,(R Z6572 u104 104),Z2770,Z2770⟩,⟨Z3493,(R Z7494 u44 44),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3762,(R Z7773 u104 104),(R Z164 u8 8)⟩,⟨Z1316,Z5421,Z1316,Z1316⟩,⟨(R u106 Z2271 106),Z5869,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z2959,Z6765,Z2959,Z2959⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4318,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u93 Z1488 93),Z5519,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u80 Z2480 80),Z6120,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨(R u92 Z3087 92),(R (R Z6975 u44 44) u88 88),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨Z957,Z4495,Z957,Z957⟩,⟨(R u106 (R u98 Z1755 98) 106),Z5614,(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,⟨Z2648,Z6384,Z2648,Z2648⟩,⟨Z3311,(R (R Z7271 u64 64) u104 104),Z3311,Z3311⟩⟩,⟨⟨Z1128,Z4697,Z1128,Z1128⟩,⟨(R (R u103 Z2025 103) u104 104),Z5723,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2786,(R (R Z6603 u44 44) u104 104),Z2786,Z2786⟩,⟨Z3538,(R Z7532 u44 44),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3591,Z7559,(R u65 Z29 65)⟩,⟨Z1167,Z5315,Z1167,Z1167⟩,⟨(R u109 Z2122 109),Z5774,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2829 103),(R Z6644 u44 44),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u14 Z267 14),Z3850,(R Z7804 u104 104),(R u14 Z267 14)⟩,⟨(R Z1382 u28 28),Z5453,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2319 109),(R Z6002 u44 44),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3000,Z6812,Z3000,Z3000⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4362,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1509 29),Z5546,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2524 49),Z6184,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3180 u64 64),Z7086,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z995,Z4542,Z995,Z995⟩,⟨Z1828,Z5651,Z1828,Z1828⟩,⟨Z2675,Z6432,Z2675,Z2675⟩,⟨Z3359,(R Z7331 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3651,(R Z7614 u44 44),(R u65 Z69 65)⟩,⟨Z1203,Z5369,Z1203,Z1203⟩,⟨Z2189,Z5804,Z2189,Z2189⟩,⟨Z2859,Z6682,Z2859,Z2859⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z3879,Z7844,(R u103 (R u72 Z336 72) 103)⟩,⟨(R u92 Z1440 92),Z5475,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6046,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3033,(R Z6859 u104 104),Z3033,Z3033⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4414,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5579,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2576 49),Z6242,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3237,(R Z7148 u104 104),Z3237,Z3237⟩⟩,⟨⟨(R u92 Z1030 92),Z4587,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1871,Z5676,Z1871,Z1871⟩,⟨Z2742,(R Z6474 u88 88),Z2742,Z2742⟩,⟨Z3455,(R Z7375 u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3724,(R (R Z7669 u44 44) u88 88),(R u65 Z117 65)⟩,⟨(R u29 Z1266 29),Z5406,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2231,Z5857,Z2231,Z2231⟩,⟨Z2893,Z6728,Z2893,Z2893⟩⟩,⟨⟨Z459,Z4278,Z459,Z459⟩,⟨(R u29 Z1469 29),Z5504,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6086,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3052,(R Z6882 u64 64),Z3052,Z3052⟩⟩,⟨⟨Z921,Z4459,Z921,Z921⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5598,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2614 113),Z6352,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3299,(R (R Z7230 u88 88) u104 104),Z3299,Z3299⟩⟩,⟨⟨Z1105,Z4678,Z1105,Z1105⟩,⟨(R u98 Z1957 98),Z5706,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2774,Z6580,Z2774,Z2774⟩,⟨Z3501,Z7499,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3773,(R Z7777 u44 44),(R u72 Z180 72)⟩,⟨(R Z1330 u28 28),Z5429,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u106 Z2279 106),Z5935,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u106 Z2975 106),(R Z6771 u104 104),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R u15 Z524 15),Z4330,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u93 Z1493 93),Z5523,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2495 49),Z6136,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3092,(R (R Z7009 u44 44) u104 104),Z3092,Z3092⟩⟩,⟨⟨Z962,Z4510,Z962,Z962⟩,⟨Z1765,Z5620,Z1765,Z1765⟩,⟨Z2652,Z6392,Z2652,Z2652⟩,⟨Z3317,(R Z7282 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z1140,Z4703,Z1140,Z1140⟩,⟨(R u103 Z2029 103),Z5741,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2796,(R Z6608 u104 104),Z2796,Z2796⟩,⟨Z3546,(R Z7538 u64 64),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3613,(R (R Z7571 u44 44) u88 88),(R u1 Z36 1)⟩,⟨Z1186,Z5322,Z1186,Z1186⟩,⟨(R u106 (R u98 Z2170 98) 106),Z5778,(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,⟨(R u103 Z2833 103),Z6656,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u72 Z285 72),Z3859,(R Z7809 u104 104),(R u72 Z285 72)⟩,⟨(R u92 Z1388 92),Z5459,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u109 Z2323 109),Z6010,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3009,(R Z6820 u88 88),Z3009,Z3009⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4373,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1530 93),Z5550,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2531 49),(R Z6202 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3195,Z7090,Z3195,Z3195⟩⟩,⟨⟨Z1002,Z4550,Z1002,Z1002⟩,⟨(R Z1843 u44 44),Z5657,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2679,Z6442,Z2679,Z2679⟩,⟨Z3382,(R Z7338 u88 88),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3672,(R Z7626 u64 64),(R u1 Z89 1)⟩,⟨Z1210,Z5376,Z1210,Z1210⟩,⟨(R Z2212 u44 44),Z5808,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z2865 u64 64),Z6690,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3883,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u92 Z1446 92),Z5479,(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z6054 u88 88),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3038,(R Z6863 u44 44),Z3038,Z3038⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4427,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1581 93),Z5583,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2586 49),(R Z6262 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3259,(R Z7162 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z1042,Z4602,Z1042,Z1042⟩,⟨(R u109 Z1906 109),Z5693,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2751,(R Z6482 u88 88),Z2751,Z2751⟩,⟨Z3462,(R (R Z7382 u44 44) u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3738,(R (R Z7677 u64 64) u88 88),(R u65 Z127 65)⟩,⟨(R u93 Z1286 93),Z5410,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2236,Z5861,Z2236,Z2236⟩,⟨(R u113 Z2921 113),(R Z6747 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4294,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u29 Z1474 29),Z5509,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6094,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R (R Z3076 u28 28) u44 44),(R Z6909 u104 104),(R (R Z3076 u28 28) u44 44),(R (R Z3076 u28 28) u44 44)⟩⟩,⟨⟨Z927,Z4466,Z927,Z927⟩,⟨(R u92 (R u80 Z1651 80) 92),Z5604,(R u92 (R u80 Z1651 80) 92),(R u92 (R u80 Z1651 80) 92)⟩,⟨Z2626,Z6368,Z2626,Z2626⟩,⟨Z3303,(R (R Z7237 u64 64) u88 88),Z3303,Z3303⟩⟩,⟨⟨Z1114,Z4683,Z1114,Z1114⟩,⟨(R Z1974 u104 104),Z5712,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2778,Z6588,Z2778,Z2778⟩,⟨Z3512,(R (R Z7505 u44 44) u88 88),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3795,(R Z7786 u64 64),(R u1 Z195 1)⟩,⟨(R u92 Z1344 92),Z5434,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R Z2293 u76 76),Z5960,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u106 Z2982 106),(R Z6794 u88 88),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z558,Z4345,Z558,Z558⟩,⟨(R u93 Z1497 93),Z5529,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2507 113),(R Z6144 u44 44),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u92 Z3096 92),(R Z7017 u44 44),(R u92 Z3096 92),(R u92 Z3096 92)⟩⟩,⟨⟨Z971,Z4515,Z971,Z971⟩,⟨Z1789,Z5624,Z1789,Z1789⟩,⟨Z2660,(R Z6400 u64 64),Z2660,Z2660⟩,⟨Z3325,Z7311,Z3325,Z3325⟩⟩,⟨⟨(R Z1144 u88 88),Z4711,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2047,Z5745,Z2047,Z2047⟩,⟨(R Z2810 u39 39),(R Z6616 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3561,(R Z7542 u104 104),Z3561,Z3561⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37620 ok37620)
