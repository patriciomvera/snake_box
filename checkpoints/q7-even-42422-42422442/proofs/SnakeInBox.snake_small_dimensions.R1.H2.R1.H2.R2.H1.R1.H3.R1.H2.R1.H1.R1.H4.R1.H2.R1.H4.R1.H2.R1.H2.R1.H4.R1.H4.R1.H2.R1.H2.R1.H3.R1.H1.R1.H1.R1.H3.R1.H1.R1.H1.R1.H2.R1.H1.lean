import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s17300 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 12348686392) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 499755) (lf 8523603999) (lf 112159850332176)) (node (node (lf 112711552835717) (lf 1098997064119550032) (lf 112711552835717) (lf 112711552835717)) (lf 125908377247941) (lf 15906726091) (lf 131956428636256)) (node (lf 1302559) (lf 100344827939109294114947084) (lf 8523800663) (lf 138001057972280)) (node (lf 131404458745999) (lf 65426780905495) (lf 3457327) (lf 8560262104693537964044))) (node (node (node (lf 10000343173) (lf 130855172161606) (lf 10000343173) (lf 10000343173)) (lf 2056363) (lf 1892581) (lf 1671244)) (node (lf 96217938911371) (lf 126458200121478) (lf 1080994218402152652) (lf 8855355999663247949896)) (node (lf 99517413499013) (lf 7449747471) (lf 7986913385) (lf 1130533264412213352)) (node (lf 1482805) (lf 6510288983) (lf 3260741) (lf 828740402130911246))) (node (node (node (lf 9597689991) (lf 130857722298476) (lf 9597689991) (lf 9597689991)) (lf 4228309023) (lf 16443613413) (lf 98967589650476)) (node (lf 9731940489) (lf 48933166948361) (lf 1080995317913796782) (lf 1130531058946473992)) (node (lf 2617548809) (lf 53331750363153) (lf 208914994659388) (lf 9127460872)) (node (lf 9002857885867424759956) (lf 1827037) (lf 3408225) (lf 118757322850326))) (node (node (node (lf 109960357789828) (lf 9076843020541638803512) (lf 109960357789828) (lf 109960357789828)) (lf 1441187619047702584) (lf 16040911015) (lf 112162400469046)) (node (lf 100615985488019) (lf 1044953874296258756) (lf 132507124990184) (lf 13154607172)) (node (lf 11068532865973856059404) (lf 134704470319301) (lf 16107962560) (lf 78074720927756)) (node (lf 9076626847213796245654) (lf 6510321741) (lf 3416479) (lf 134151425392676)))) (node (node (node (node (lf 1138823) (lf 130854232637496) (lf 1138823) (lf 1138823)) (lf 1548467) (lf 17114587351) (lf 94567664025616)) (node (node (lf 918828891447050372) (lf 9003056061838852423768) (lf 918828891447050372) (lf 918828891447050372)) (lf 1026932878649892996) (lf 9224444023324234301610) (lf 112161729380396)) (node (lf 14966579351) (lf 130306960629957) (lf 140204310421687) (lf 138001997496390)) (node (lf 1071961176664260750) (lf 135804116164807) (lf 3424567) (lf 9003056020057410568204))) (node (node (node (lf 11074117765) (lf 15838576720) (lf 11074117765) (lf 11074117765)) (lf 4362575917) (lf 1990887) (lf 1966192)) (node (lf 783713206245908618) (lf 57729259987013) (lf 1080994217999302828) (lf 738675560167014408)) (node (lf 125356406571173) (lf 12322920488879407054862) (lf 7986815033) (lf 78074452492296)) (node (lf 99517816152213) (lf 6510288969) (lf 3260743) (lf 9002839848374808018958))) (node (node (node (lf 10134610055) (lf 7969885253729721565240) (lf 10134610055) (lf 10134610055)) (lf 8523341855) (lf 16443547813) (lf 116559775957036)) (node (lf 14161191059) (lf 57729796874249) (lf 1974385) (lf 10403037198)) (node (lf 7046750217) (lf 14430150867) (lf 1720444884563509310) (lf 130851011411976)) (node (lf 65424633258007) (lf 1810587) (lf 3285391) (lf 9076626829067826954262))) (node (node (node (lf 13624270987) (lf 1098986069003206724) (lf 13624270987) (lf 13624270987)) (lf 175926223011896) (lf 9076870068535266164902) (lf 123158187999296)) (node (lf 118208171532423) (lf 1044953874296258696) (lf 16309182643) (lf 1269840)) (node (lf 130303739076749) (lf 134704738771093) (lf 3514795) (lf 101164465455116)) (node (lf 35737953558581) (lf 15101305045) (lf 3539325) (lf 9076870031144286797860)))) (node (node (node (node (lf 1089541) (lf 118760409858116) (lf 1089541) (lf 1089541)) (lf 1564851) (lf 12986944728738600517712) (lf 8855337954478412857360)) (node (lf 2080514063) (lf 12027736550504451858438) (lf 7315497005) (lf 139649520484396)) (node (lf 15100797073) (lf 1062970472097464516) (lf 140204310192311) (lf 138003205521488)) (node (lf 3691421747) (lf 9076798002144061571270) (lf 3408193) (lf 91268994875406))) (node (node (node (lf 13221798021) (lf 127557845188696) (lf 13221798021) (lf 13221798021)) (lf 12953559221) (lf 7047258181) (lf 98966650126366)) (node (lf 9346855575561) (lf 44535120453641) (lf 7584210991) (lf 828747552714588168)) (node (lf 100617059360903) (lf 7583965257) (lf 7852466233) (lf 6789140484234552836104)) (node (lf 101716973625493) (lf 123709622509769) (lf 3359055) (lf 9002983963562884136974))) (node (node (node (lf 13355901063) (lf 1044936275599687736) (lf 13355901063) (lf 13355901063)) (lf 17114341567) (lf 7986798663) (lf 112161863598126)) (node (lf 1220629) (lf 110514274869385) (lf 62129722695761) (lf 11007123492)) (node (lf 7046897673) (lf 14430134419) (lf 9408965512754617893054) (lf 7969876220142187741192)) (node (lf 135802102669479) (lf 1826971) (lf 3506545) (lf 101166076067876))) (node (node (node (lf 42334217707533) (lf 9003056050843736145988) (lf 42334217707533) (lf 42334217707533)) (lf 1581241) (lf 132506789404873) (lf 117661166649416)) (node (lf 963857191810515078) (lf 15772262603) (lf 958517) (lf 15570526312)) (node (lf 1062952877763674252) (lf 9003002018649834406084) (lf 3227913) (lf 130851279847436)) (node (lf 4362543157) (lf 794719) (lf 3473791) (lf 11140726822)))) (node (node (node (node (lf 4630618117) (lf 13288210502) (lf 4630618117) (lf 4630618117)) (lf 1466539) (lf 1585320401323098192) (lf 1474612)) (node (lf 3154370575) (lf 126458200129735) (lf 132507057823949) (lf 8855355985369596788782)) (node (lf 15033680016) (lf 8707854107422429315212) (lf 1144050111280234678) (lf 1044953871208480856)) (node (lf 12282388627) (lf 9076798002144061472918) (lf 3522881) (lf 127552879132686))) (node (node (node (lf 2617319431) (lf 129757942218856) (lf 2617319431) (lf 2617319431)) (lf 4362592311) (lf 15906709733) (lf 117658348077086)) (node (lf 1225023080250834952) (lf 48933703852101) (lf 140203907735727) (lf 137997836746760)) (node (lf 126455515504774) (lf 62128917192781) (lf 2056435) (lf 8560036922513145774088)) (node (lf 134702859460757) (lf 123159866671304) (lf 3178841) (lf 90170020102166))) (node (node (node (lf 110510650499207) (lf 8560262128882793775160) (lf 110510650499207) (lf 110510650499207)) (lf 12819226783) (lf 15638257863) (lf 105565196386356)) (node (lf 116558232961156) (lf 128107668906181) (lf 132507192107241) (lf 16845684774)) (node (lf 15772000427) (lf 64327403610181) (lf 16175079617) (lf 8560181037701221892104)) (node (lf 135801968320663) (lf 2056395) (lf 3187075) (lf 118758262374436))) (node (node (node (lf 112711552835723) (lf 8781623065464292442182) (lf 112711552835723) (lf 112711552835723)) (lf 11953940565910847266820) (lf 128108541542600) (lf 139651667968076)) (node (lf 253979) (lf 59928820162629) (lf 134706416615604) (lf 16846274670)) (node (lf 96218744414351) (lf 1761367) (lf 3359007) (lf 9076626823570268815372)) (node (lf 106115288719541) (lf 8523604055) (lf 86871082516496) (lf 134151559610406))))) (node (node (node (node (node (lf 1106053) (lf 118759604551736) (lf 1106053) (lf 1106053)) (lf 516139) (lf 15101321431) (lf 116557896908816)) (node (node (lf 774698310208405636) (lf 1108004263508508752) (lf 774698310208405636) (lf 774698310208405636)) (lf 117111747289221) (lf 15906726059) (lf 94568603549726)) (node (lf 10551960982613777399830) (lf 130305886871749) (lf 8523800631) (lf 1130538758749208632)) (node (lf 855780147877691534) (lf 103367511432038939215151126) (lf 3506479) (lf 8707836057283482812428))) (node (node (node (lf 11074084997) (lf 135253218738246) (lf 11074084997) (lf 11074084997)) (lf 2056347) (lf 1925349) (lf 1736788)) (node (lf 96217938911367) (lf 1646665) (lf 1080994218402152620) (lf 8855392030659290234956)) (node (lf 125906229502117) (lf 7449665551) (lf 7986913369) (lf 1130537662727225452)) (node (lf 93091568025198314593337380) (lf 5973401673) (lf 3342661) (lf 7969822180245194080270))) (node (node (node (lf 10134560903) (lf 134156391448686) (lf 10134560903) (lf 10134560903)) (lf 8523341879) (lf 15906676933) (lf 100067101294636)) (node (lf 79724123619464) (lf 57729259970569) (lf 1144046262788374702) (lf 1098963530357309448)) (node (lf 7046750245) (lf 62128917192721) (lf 208914457788476) (lf 118756383326216)) (node (lf 9002839869819446395028) (lf 1810643) (lf 3473761) (lf 135249997512726))) (node (node (node (lf 109960827576454) (lf 9076897063737167347768) (lf 109960827576454) (lf 109960827576454)) (lf 1441187619047702584) (lf 16577781959) (lf 131953610063926)) (node (lf 118208171532435) (lf 972888033719779464) (lf 16577896691) (lf 16845930564)) (node (lf 95119232770189) (lf 134705007239381) (lf 3260675) (lf 82472767504396)) (node (lf 9076653869361651826838) (lf 794717) (lf 3441021) (lf 135250937036836)))) (node (node (node (node (lf 1204359) (lf 135252279214136) (lf 1204359) (lf 1204359)) (lf 1548459) (lf 14967038111) (lf 109960827043856)) (node (node (lf 918828891648401540) (lf 9076843038133824847960) (lf 918828891648401540) (lf 918828891648401540)) (lf 1026937276696404100) (lf 1941613) (lf 116559775957036)) (node (lf 14966579343) (lf 121509793800333) (lf 135805995245751) (lf 1130531063107223622)) (node (lf 1071961176664227982) (lf 118211661586583) (lf 3359035) (lf 9076842996352382992396))) (node (node (node (lf 13221601413) (lf 15972810832) (lf 13221601413) (lf 13221601413)) (lf 532541) (lf 1990891) (lf 2080894)) (node (lf 783713206245908614) (lf 40136939708425) (lf 1957999) (lf 747682759421771784)) (node (lf 125355869642884) (lf 6510223437) (lf 7986683961) (lf 82472499068936)) (node (lf 134702322573461) (lf 12691792317210438565960) (lf 3342663) (lf 7969885230639977381902))) (node (node (node (lf 11208351879) (lf 8781541992974418231352) (lf 11208351879) (lf 11208351879)) (lf 12953575607) (lf 15369543845) (lf 117659287601196)) (node (lf 12013723795) (lf 57730333745161) (lf 62129856946281) (lf 16845488142)) (node (lf 3825508361) (lf 16309199059) (lf 1720444884026638398) (lf 134149546344456)) (node (lf 93694038668630720082395158) (lf 1827027) (lf 3408241) (lf 91270471270436))) (node (node (node (lf 13624500363) (lf 8560262135479863541828) (lf 13624500363) (lf 13624500363)) (lf 12953575609) (lf 1908841) (lf 139650862661696)) (node (lf 118209782210711) (lf 1044953874296242312) (lf 9224480056519836713138) (lf 2056272)) (node (lf 846771849111306380) (lf 134705007206597) (lf 3547567) (lf 108861046964236)) (node (lf 3825655861) (lf 15101305037) (lf 3359103) (lf 101166210285606)))) (node (node (node (node (lf 872488965) (lf 127556503011396) (lf 872488965) (lf 872488965)) (lf 1564843) (lf 1585320401457348696) (lf 1294366)) (node (lf 3154255887) (lf 127008023060679) (lf 132507057873101) (lf 123159530176596)) (node (lf 15101075615) (lf 990904631520952460) (lf 135805189939383) (lf 127553751547984)) (node (lf 12282405043) (lf 8191327264458147414166) (lf 3440961) (lf 101164599672846))) (node (node (node (lf 7231862348606289805445) (lf 129756868477016) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12953559213) (lf 7315693637) (lf 105563719991326)) (node (lf 44531361898509) (lf 57730333745223) (lf 8523735087) (lf 1130511267736879112)) (node (lf 127005875364007) (lf 7584096337) (lf 7047159865) (lf 8560027915313891016712)) (node (lf 134702591025317) (lf 123709622493385) (lf 3457359) (lf 9003056021156922195982))) (node (node (node (lf 13356032135) (lf 1071957873766563896) (lf 13356032135) (lf 13356032135)) (lf 12819292335) (lf 6912794663) (lf 116559910174766)) (node (lf 117110136283283) (lf 128107668906183) (lf 1657386792662171728) (lf 16845668388)) (node (lf 3154485291) (lf 16309182611) (lf 17114734817) (lf 8560172030501967134728)) (node (lf 135802102669463) (lf 1728715) (lf 3252619) (lf 107763145932836))) (node (node (node (lf 42334217674757) (lf 972886377069412422) (lf 42334217674757) (lf 42334217674757)) (lf 1613893) (lf 132506789388489) (lf 116561923440716)) (node (lf 963870386419851410) (lf 13758980235) (lf 134706483601589) (lf 16846225512)) (node (lf 1062952877763625100) (lf 8117540287063797563540) (lf 3326217) (lf 7969822179145682452492)) (node (lf 4362543157) (lf 8523620447) (lf 3506559) (lf 118758396592166)))) (node (node (node (node (lf 4630683653) (lf 118760544075846) (lf 4630683653) (lf 4630683653)) (lf 1466523) (lf 1843423) (lf 1490998)) (node (lf 96216999387275) (lf 117661167575174) (lf 132507057823917) (lf 8265105215404137693238)) (node (lf 15033958558) (lf 1062970472097415308) (lf 1112522164304265398) (lf 1130533263338471512)) (node (lf 16308953267) (lf 9076798001593970114710) (lf 3178821) (lf 130851414065166))) (node (node (node (lf 4764803079) (lf 130857453863016) (lf 4764803079) (lf 4764803079)) (lf 4362592303) (lf 16443580645) (lf 131951999451166)) (node (lf 79724190736521) (lf 57729796874309) (lf 140203773485231) (lf 972862740790706184)) (node (lf 126456052375686) (lf 53331750395921) (lf 2056427) (lf 101164197019656)) (node (lf 134702322458773) (lf 778333) (lf 3211609) (lf 101165136543766))) (node (node (node (lf 110510650499205) (lf 9002983986652628320312) (lf 110510650499205) (lf 110510650499205)) (lf 17114325167) (lf 15638257831) (lf 131953475846196)) (node (lf 1237015) (lf 119310502109321) (lf 16175194349) (lf 1044926383417786406)) (node (lf 11745452171) (lf 48933972254741) (lf 17047617760) (lf 972852292208951304)) (node (lf 7010591510958326464662) (lf 1663131) (lf 3219847) (lf 127554355527716))) (node (node (node (lf 95117487743109) (lf 9076770970644182138950) (lf 95117487743109) (lf 95117487743109)) (lf 117111747322053) (lf 131957033582792) (lf 117661971955796)) (node (lf 1302683) (lf 44535388872717) (lf 134706416484532) (lf 16846323828)) (node (lf 131403384971431) (lf 65426915254343) (lf 3473695) (lf 7969876222341210996748)) (node (lf 12886417590) (lf 6376054815) (lf 94567664025616) (lf 8560118003799113007142))))) (node (node (node (node (node (lf 1138821) (lf 127555697705016) (lf 1138821) (lf 1138821)) (lf 11584834534455200006170) (lf 17114603743) (lf 123154966773776)) (node (node (lf 918813498284261508) (lf 1099005860212703312) (lf 918813498284261508) (lf 918813498284261508)) (lf 1026937276964864197) (lf 16040943819) (lf 131951999451166)) (node (lf 10551960982613777399822) (lf 112713566560397) (lf 7986667575) (lf 1130512371275055172)) (node (lf 1071961176664260774) (lf 135804250415303) (lf 3391797) (lf 9002983962463372509196))) (node (node (node (lf 13221568645) (lf 14496235600) (lf 13221568645) (lf 13221568645)) (lf 9224227824150015983770) (lf 1990885) (lf 1753174)) (node (lf 711647915559436422) (lf 44535120453701) (lf 1080994218401956012) (lf 9372026965513663807564)) (node (lf 125906229436549) (lf 12322920488879407054918) (lf 7986913337) (lf 1130538762775740532)) (node (lf 93091568025198314593337364) (lf 6510288981) (lf 3162439) (lf 8560117990604973473806))) (node (node (node (lf 11208302727) (lf 135255903092846) (lf 11208302727) (lf 11208302727)) (lf 4228243487) (lf 15906676901) (lf 105564659515436)) (node (lf 3422740499) (lf 57730333810761) (lf 1144046262788341934) (lf 10403020812)) (node (lf 3825524745) (lf 101553901350691461164236816) (lf 1711431637323710524) (lf 127552476479496)) (node (lf 9002857884217955877012) (lf 1810635) (lf 3490145) (lf 7305739397988488773654))) (node (node (node (lf 109960827576452) (lf 972885277557784644) (lf 109960827576452) (lf 109960827576452)) (lf 175926223028284) (lf 16577781927) (lf 112163071557696)) (node (lf 118209782145171) (lf 1044945627757707400) (lf 16443662547) (lf 13288824902)) (node (lf 130303739125925) (lf 134704738771141) (lf 3449251) (lf 7969669056758351577100)) (node (lf 9076653868811560468630) (lf 761941) (lf 3473789) (lf 8560118002699601379364)))) (node (node (node (node (lf 1204363) (lf 108864805060676) (lf 1204363) (lf 1204363)) (lf 1548443) (lf 17114587295) (lf 116557896908816)) (node (node (lf 1171471) (lf 9076897081329353392216) (lf 1171471) (lf 1171471)) (lf 1630279) (lf 7584194637) (lf 123156845821996)) (node (lf 8191210140077751713934) (lf 130305886822541) (lf 140204310323415) (lf 1071965573368102982)) (node (lf 8781505959233624260750) (lf 135804653068487) (lf 3350935) (lf 9076897039547911536652))) (node (node (node (lf 11074183301) (lf 16375513168) (lf 11074183301) (lf 11074183301)) (lf 499765) (lf 133056612319460) (lf 94568603549726)) (node (lf 783713206178758790) (lf 48933703852103) (lf 8523751535) (lf 10402988040)) (node (lf 125356406513796) (lf 5436448785) (lf 7852597337) (lf 6125057697579801018376)) (node (lf 103916265447589) (lf 123709622509781) (lf 3457357) (lf 8560262105793049591822))) (node (node (node (lf 13355835527) (lf 9076689898154307928120) (lf 13355835527) (lf 13355835527)) (lf 12953575599) (lf 7047274567) (lf 139649520484396)) (node (lf 14161207443) (lf 119310502125765) (lf 62129856946257) (lf 10403102742)) (node (lf 7046897701) (lf 14295916691) (lf 14093884494345342271550) (lf 8560117987306438590472)) (node (lf 105015777091735) (lf 1827019) (lf 3457393) (lf 6789149506826970382372))) (node (node (node (lf 7453250302387237781643) (lf 8707836088069808390212) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1581247) (lf 7584161865) (lf 112163608428616)) (node (lf 118209782145159) (lf 1663051) (lf 2007157) (lf 14496784472)) (node (lf 1062952877763674276) (lf 134705007206549) (lf 3178761) (lf 9395896332)) (node (lf 4362543159) (lf 14832804045) (lf 3383707) (lf 107763280150566)))) (node (node (node (node (lf 1409359877) (lf 130855037943876) (lf 1409359877) (lf 1409359877)) (lf 1564827) (lf 1585320401457348688) (lf 1409068)) (node (lf 25840603750411) (lf 118210990497927) (lf 132507057873069) (lf 9371864810638310735902)) (node (lf 15101075601) (lf 1062962225558880396) (lf 1144050111280365782) (lf 138004279394384)) (node (lf 12148170899) (lf 9076798002144061571222) (lf 3473729) (lf 9530114062))) (node (node (node (lf 1006706695) (lf 130856380121176) (lf 1006706695) (lf 1006706695)) (lf 12685058221) (lf 7852564549) (lf 112160789856286)) (node (lf 44531361898505) (lf 48933166964745) (lf 132507192090799) (lf 1130512367248523272)) (node (lf 100067236438150) (lf 6510223377) (lf 1693418338862825528) (lf 91268592222216)) (node (lf 134702591025301) (lf 123159866687700) (lf 3244369) (lf 90169885884436))) (node (node (node (lf 1122313) (lf 1098979471933440056) (lf 1122313) (lf 1122313)) (lf 12819292319) (lf 16040927463) (lf 117659421818926)) (node (lf 117110136283269) (lf 119310502125705) (lf 1657386792662138960) (lf 1044925283906158628)) (node (lf 11745468587) (lf 1089988771796639890) (lf 17114734785) (lf 891787498379329544)) (node (lf 135801968418983) (lf 2056403) (lf 3424633) (lf 108862657576996))) (node (node (node (lf 95117487743115) (lf 1044943972181082182) (lf 95117487743115) (lf 95117487743115)) (lf 11953868503918762827780) (lf 1080992019110461640) (lf 117661435084876)) (node (lf 963870385950048390) (lf 128656552321162) (lf 134705544077493) (lf 15838961772)) (node (lf 61026049777679) (lf 9003002018649834406036) (lf 3490065) (lf 8560117989505461846028)) (node (lf 466997) (lf 6510338079) (lf 3539327) (lf 127554489745446)))) (node (node (node (node (lf 4630814725) (lf 127556637229126) (lf 4630814725) (lf 4630814725)) (lf 2056371) (lf 1843421) (lf 1572928)) (node (lf 96216999387271) (lf 126457260597382) (lf 132507057627309) (lf 9371954895824997842998)) (node (lf 15033958544) (lf 7449747527) (lf 1144050110474928310) (lf 1130537661385048152)) (node (lf 16308920467) (lf 1777753) (lf 3195205) (lf 134149948997646))) (node (node (node (lf 4764917767) (lf 134155988795496) (lf 4764917767) (lf 4764917767)) (lf 4362592287) (lf 15638241477) (lf 139648580960286)) (node (lf 9731956877) (lf 44535120437257) (lf 140203773452463) (lf 1130522262853320712)) (node (lf 1035927981531652230) (lf 62127843418129) (lf 208914994790492) (lf 107761266884616)) (node (lf 6936804533563976614036) (lf 761931) (lf 3277145) (lf 108861718052886))) (node (node (node (lf 79174032212100) (lf 9076770962947600744504) (lf 79174032212100) (lf 79174032212100)) (lf 17114325151) (lf 16577847527) (lf 139650057355316)) (node (lf 47832447049751) (lf 128106595131529) (lf 16175194345) (lf 12349300792)) (node (lf 15772016811) (lf 64327403610133) (lf 17047617728) (lf 1044909887320621064)) (node (lf 9076653869361651925158) (lf 9224371956932425629850) (lf 3375485) (lf 129753378816036))) (node (node (node (lf 112709673787525) (lf 1044953867785797712) (lf 112709673787525) (lf 112709673787525)) (lf 125907840344261) (lf 131957033566408) (lf 123159664394326)) (node (lf 1269907) (lf 59928820162573) (lf 134705476960436) (lf 16510050422)) (node (lf 131404458746023) (lf 48934106488855) (lf 3490079) (lf 972854491232206860)) (node (lf 12886417588) (lf 1040479) (lf 95667175669776) (lf 107764488110136))))) (node (node (node (node (node (lf 1204357) (lf 129754720993336) (lf 1204357) (lf 1204357)) (lf 1564861) (lf 15101321375) (lf 131951059927056)) (node (node (lf 918828891648401546) (lf 1108013059601662032) (lf 918828891648401546) (lf 918828891648401546)) (lf 954875284611965060) (lf 15772246187) (lf 100067101294636)) (node (lf 10671546511) (lf 130305886871693) (lf 140204310421719) (lf 138001863278660)) (node (lf 1071952929991475342) (lf 135804250415255) (lf 3424565) (lf 9076770938758344933388))) (node (node (node (lf 10000375941) (lf 15570108496) (lf 10000375941) (lf 10000375941)) (lf 4362575925) (lf 1925351) (lf 1835104)) (node (lf 783705509597364358) (lf 48933166964805) (lf 1067481769849749676) (lf 9371954913417183887446)) (node (lf 98967590576260) (lf 12322848423588385046542) (lf 7986815065) (lf 76974940848136)) (node (lf 101716973740197) (lf 5973385289) (lf 3211591) (lf 8781478919489890746382))) (node (node (node (lf 13355786375) (lf 891813886658396216) (lf 13355786375) (lf 13355786375)) (lf 8523341871) (lf 16443547845) (lf 112161729380396)) (node (lf 10134659219) (lf 48933703852041) (lf 1144045712696983726) (lf 16845471756)) (node (lf 7046897703) (lf 5839167571) (lf 2089087) (lf 129751499767816)) (node (lf 9002857885867424645268) (lf 2056413) (lf 3514795) (lf 7969822184643240591382))) (node (node (node (lf 9597722763) (lf 1044942872669454404) (lf 9597722763) (lf 9597722763)) (lf 175926223028280) (lf 15503777959) (lf 116561118134336)) (node (lf 100615985488007) (lf 8560262138234951729288) (lf 16577880275) (lf 16845946950)) (node (lf 130304812884133) (lf 119311307415701) (lf 3482023) (lf 90169349013516)) (node (lf 1515577) (lf 761933) (lf 3506557) (lf 8781695104366632828964)))) (node (node (node (node (lf 80273610948740) (lf 13153992772) (lf 80273610948740) (lf 80273610948740)) (lf 2056381) (lf 1843297) (lf 7822230214356251344912)) (node (node (lf 25840603766799) (lf 9076897090125446414440) (lf 25840603766799) (lf 25840603766799)) (lf 5839069255) (lf 7584194605) (lf 131952938975276)) (node (lf 12953313425) (lf 130306960629901) (lf 140204310323383) (lf 118757658394704)) (node (lf 1466419) (lf 135804116066455) (lf 3375425) (lf 90169483231246))) (node (node (node (lf 13221666949) (lf 16509747280) (lf 13221666949) (lf 13221666949)) (lf 499757) (lf 1876069) (lf 95668115193886)) (node (lf 1187857) (lf 57729796874311) (lf 69826572574767) (lf 16845438984)) (node (lf 1368103) (lf 6510223433) (lf 7852597305) (lf 90169080578056)) (node (lf 134702859493557) (lf 119311441764553) (lf 3490125) (lf 8781623034677966864398))) (node (node (node (lf 11208417415) (lf 972878680488017976) (lf 11208417415) (lf 11208417415)) (lf 12953575583) (lf 7449927751) (lf 105564793733166)) (node (lf 7748434236364146507923) (lf 128106595147973) (lf 62129856913489) (lf 747687708499165220)) (node (lf 7046733833) (lf 16309215443) (lf 17114783983) (lf 882780299124572168)) (node (lf 101717107859607) (lf 2056415) (lf 3482023) (lf 8560036937906308562980))) (node (node (node (lf 1155085) (lf 9002983993249698086980) (lf 1155085) (lf 1155085)) (lf 12953559225) (lf 925801) (lf 116561655005256)) (node (lf 819742003734659206) (lf 630859) (lf 958549) (lf 16846094424)) (node (lf 1062944631225090188) (lf 134704470204565) (lf 3211529) (lf 118756651761676)) (node (lf 466999) (lf 6510338135) (lf 3408255) (lf 108862791794726)))) (node (node (node (node (lf 4630585349) (lf 134153572876356) (lf 4630585349) (lf 4630585349)) (lf 2056383) (lf 1585320401457315920) (lf 1425454)) (node (lf 25840603750407) (lf 127007083520135) (lf 130307900154029) (lf 7822230229749414133804)) (node (lf 12886196368) (lf 1062970472097464460) (lf 1144050111280365750) (lf 138005219033168)) (node (lf 16308936883) (lf 9076770979996205891734) (lf 3506497) (lf 118756785979406))) (node (node (node (lf 1543577607) (lf 135254426697816) (lf 1543577607) (lf 1543577607)) (lf 105565801316524) (lf 6778560549) (lf 116558836432926)) (node (lf 44531361882121) (lf 57729259986953) (lf 132507192058031) (lf 85221278613512)) (node (lf 126456052433063) (lf 7583965201) (lf 2089211) (lf 6789149491433807593480)) (node (lf 103915996881045) (lf 123159866687688) (lf 3359063) (lf 130851816718356))) (node (node (node (lf 9740205138888510980100) (lf 1107986671322398776) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 17114325175) (lf 16577798375) (lf 100067638165556)) (node (lf 98966046916740) (lf 128106595147913) (lf 1657386792527921232) (lf 11141341222)) (node (lf 11611234443) (lf 1744981) (lf 17114603713) (lf 7969885227341442498568)) (node (lf 135802505322663) (lf 1728667) (lf 3449251) (lf 11006509092))) (node (node (node (lf 112709673787531) (lf 8560262136579375169606) (lf 112709673787531) (lf 112709673787531)) (lf 11953940561512800755716) (lf 131957033582820) (lf 131955086458956)) (node (lf 963870386419851398) (lf 1679437) (lf 134706416615636) (lf 16846258284)) (node (lf 11142328850567594852366) (lf 9003002017000365523092) (lf 3277079) (lf 9002839847275296391180)) (node (lf 532537) (lf 778327) (lf 1179664) (lf 130853024677926)))) (node (node (node (node (lf 9463472261) (lf 129755660517446) (lf 9463472261) (lf 9463472261)) (lf 1400987) (lf 1843417) (lf 1638472)) (node (lf 96217938927759) (lf 1035945575462789254) (lf 130307497500845) (lf 7822338331533634011208)) (node (lf 1351717) (lf 5436399631) (lf 9372058511608756486326) (lf 1130538760896692312)) (node (lf 1089971177462849682) (lf 5973401685) (lf 3227973) (lf 7305739393590442262542))) (node (node (node (lf 4765048839) (lf 135255500439656) (lf 4765048839) (lf 4765048839)) (lf 8523358271) (lf 15638241445) (lf 95669054717996)) (node (lf 9731956873) (lf 57730333745221) (lf 1144046262788374758) (lf 1044920334828765192)) (node (lf 3825524773) (lf 62128917192777) (lf 208914994790460) (lf 108860778528776)) (node (lf 9002857885867424759972) (lf 778315) (lf 3375457) (lf 10066984982))) (node (node (node (lf 900799099506311300) (lf 9003056044246666379320) (lf 900799099506311300) (lf 900799099506311300)) (lf 1581121) (lf 16040911047) (lf 105565330604086)) (node (lf 10256777044238822162438) (lf 128107668906121) (lf 16175177961) (lf 16845832248)) (node (lf 59926403915789) (lf 134704738771155) (lf 17047486656) (lf 8560262102494514708488)) (node (lf 9076653869361651925142) (lf 6510321749) (lf 3391869) (lf 130852890460196))) (node (node (node (lf 112711552868493) (lf 1062968266563715152) (lf 112711552868493) (lf 112711552868493)) (lf 112713432342661) (lf 16040960235) (lf 131955757547606)) (node (lf 1269899) (lf 59928551661581) (lf 2023543) (lf 16846340214)) (node (lf 131403384938639) (lf 65426915254295) (lf 3457325) (lf 1062926485121794060)) (node (lf 516157) (lf 778271) (lf 105562780467216) (lf 108863999754296))))))
set_option maxRecDepth 524288 in
private def p17300 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25aa4a6c2b5129924b629c892c921f0ffc48740cf81fa033a275c53909d5122629d8488821b03ec08648e1809e23824c1c463130525460278950919f014c46749a78432084c0ee49a586920e421b6c36d0115268e05f88ee82e7074c476416f82de082c0b949a185a20a724cfc4630539267601282d100c110c6023829c8037006c218499b88be0a724ccc05d004a0b824b0c44312c122ae12988aa932b031c4ca4997808a255a4cac1d901e9264e1798316931f017400280a6927b11744c748e183b2238247dc043017e23ea218c4311279264623281d111d9263e2a78514827b013c0ec813c931b1104465498b83a203da4c4c1b504e207f24c3c1cf01ed261602682a092af11944ab495d88fe153c25f48d180a623421c6c38d12b9260e028838f053d26061f68374920f0fcc483497f89ba11d24bec02500c1253e01080608b1710f42c545ed817e017a2c5c367129d08162f6858b040925ee271851492f3008402f497788b20b5c14e4975804201724b9c423098125c622b847692df0f4c1e6839092db08640c1496b803e030402e49698416060a4b0c02b12c1259e0da81fc92cb074c0fd4963820e20fa4b0c30d0511257e185830507b925761c483dc929b00ec4a649538872254a4adc459059e256621e84788b3b167402b495783a204ea4aac4d908aa13024a9c4df08ed17660ae82248b3b17642ce4279802e09e24a7c02f129d254622d836a929f0b64145494d88a20dec148494b8006002c4a4c36701b1251e20f83b6885710ac2634945894610ac27b4279886a0d6413c43cb8a9e14621ccc2d112390e5e1cb83cb0731250e02988e292830d241ca493f89c6111c216493d86b609e249dc44706ca247a49cc027125d24de22888c587020a420f1c04300c107860f0821103c5229621d847890ab001c00180ee8b93000c07845778b9215da0e3c04d0539070e0e38209038503de02988c481e703dc00580f283e307c427e48518052049a27ec1f70cb113ee06380d6895313f421284fa894b12a421184a4909f0fac18d47b387ce01c4486849102c217942bfc5cf0afd1ec603380828f5b138c27c47a984a6076a3d1c7ad0f451e9642787b110aa21f23c0c0c701e11dce3c087730eea14b43bb47a38f461e9429687a88f63213c42847ad8f5a14cc29787b08f5b1eb429887b290ab14c44424785914a05da3c0c8550f0a14bc3c048558a6614c43c4484f90aa2204297884e90ab14cc2968854926b138c498451d8a6e157a28cc51908521472499c8291056132c413413d88ca04f22ebc24d11b516262eb8588926311742a78516925f019c042492d869613aa41fc0670149202e405883e911b055c007486390c614bc296885c90c7218c299888c925700fc14849298326089242cc5250a462162493c02f01b1183e230842c8bb713c4277860e8bb3176c2b745a58b4a17642b649258df61bfe29086fe92470b2415786b4924305540c1491f85b62476012828a89cf10b429c84e707b9246e22a84768bab170420945658aca175229fc22b0a7d24662ec85a4922f0f241ed8312922b08b429f44e58a721392489c431057609da272c4e507b9022e06380d8810f021c002808a92132424209491187da09ec189490f81f2091404c8104910708ec441490d845e12442a1490b882a242613285978b8a171c2cb4065804611240d9812c80c701940018062920701444814907882a152c482c5eb0b7d240e1c788d691fb0e3c47e483f90622014295883e9017202c4018529106d202e29985271015240612d855091ff10f4142436b839e04ea1b0c36106d60f7247ec1d911d923ee08380f1001a029247cc19b0449221e0c981dc910708ac13248579106213c428852710ad220e441887d0a56221a441c5330a52220a47bc229112d154629b855091eb00c400748f386920f72478c44b00620a22477c107015123b6271851a91d7116414e45f1820e17c2036c0ff00d916f62e485bc91d301a405248dd88be119c0c2457991ba15e2473c4ab031117c6052800d01dd16ce2f885b291cb11fc25f48e388ce0a72470c4650275237e06380ee91bb17b42df48db82aa062246cc3ed06e5235e23182a091ab044c30948d391861052468c4670541233e233813c919b0d241bb45b18bda16c2465c4e309ed23261f58312918f176c2ce48c588ce04ea461c5df0b8116de2db85ed0bb9230611988b08b7716742ed85ba917f03ec07f80a4917b13c411685408bc711fc25145878b0e175c2f148bb88ba12fa45cc155030911f621d84f9085211d223dc47b084211f245bc429085612fa45ac421084612fa2e6c45d0a2d159e2b385cc916717ac2ee48b182aa05c244bc4ad112d22be17983dc915b11bc26a45e1809202922bac8a704c115a62b485748b0b17842c248ab832622a60aa82350449229e2ef8590898b111c14544c38986109c26240ab81222272054c0a9001202aa2ccc5f504c215ae2b58598914b22942a545f18b9e17c2452c5f10b03173c2c045cb86920dd2269c4d30a86172c2efc5e10bbd228e02080a49143163c44fc5ed0af122761ff80f9095a09242a58105113717cc2bec5c70af917ae2f685ea913308d40b64897847e0ff42a5889584ca224e2f585ed0b1d09a6199826787e210520ffc26903fe099a20cc2f10621105e20c83bb082d2246244821f07b9) (ReplayFast.packedGroup 6 0x12c53b46cf8de2053c36845a58b4a1ab21e8c6f102a21b7210ac21508ae254a10ac953042a116c1e884550aa2169435686cf09be1b56138855c8d9f1b5c0a286dc8d9300a436446ab805e1bf2354c6ab0d521afa355c6ab0db6050436a46ab8292053c36746a98d56050c35446c9888a05a409545a58b4a000c00f80ee8b4b25742d2805d018203ba2d2c041008a011c2d289d70dd21c3436445a58de2169436b495d888a04ac0b480ef0082011c53b4955843e083407f8085010e00a40b6494981fa03fc029800e926f0f6c1e480ff010e020c015831080af0a8c02b48f588020412471c59f04ed1c36190831f0e1923160298a008dfb03f44a446ed8dae052437846c581de1b1437686c901661ba2376c04115021ab2372c47f12a91b8607e80ff004a003a366c0fb0231167626d845d12b90c6623f860e81df0c64378859d01de14cc36e45a582861b42077c59d06321bc407e80fb0b4a03bc0e985270df91696537859d06321bc42d286d70286052436880230d5916962d286e508ce0e741e883d712ae0e5415045a58d9a0e741e883d7051a0df41c986248b3b0c6437886c501f629bc2ce86e5089a1694356802500461b8436882a9029a050c36e86d70dd2265c4898a750dfa166c3668919007a23122d2c151056e052436e86d712ae1bf401d801101f62a0453a86cd0b4a24da2ceca6f00220c6437886c50dda167435646ed94de1bb418c86f100460b54368814311c61b5a2cec0fd01fe053c0a886d10dba23d453f86e105861ba448980b70b392a0e090816a950302dc3744a7f807600e401b86e50dae261c3664a7d815e045a53dc43909be128a18cc31912a6116453d8a7794ee1b9253dc21f042a03fc07d845508b606140564a778dd20c7c3644319843e08340b88a6f0dea1b1418c86e10062009436886ad14ee053c0a086f10dae10f416c8a7988b611e253bc0250d5a1bb401886d102be0f441eb814f0296050437886dd0dae255c4a886fd072a29dc36643198d8a1bd41ed83c904e60bfc18c862094ef0dfc3254a75839e2152539c45b027129c611e826294df03f407f800e94db119c02989ec8b13124c24c842c839708e40e582630b12164a535c0e301d2003a534c39707360d241dc4a6786920ebc1b94a6582b60622531c3f3121a2414209478582a6024c3c24a6185d60b8c52fc45905411e1612384b30f092436121890c842711c414982e083170f4c1e68394830f062c1098186934f269c0c2426184c22976449854894b70f8c45e4a5982a617c252bc04b026928a612484010a95239e1f385428b0f023447345838b0605da094c4450251160e2be85828347161c0d1490d87e628a21c1c3e712190c061778300868f0d1c1cf838294ab04c43d44495893612542164a4587f2291203ac07b00e912b60aa825b03110ffe1ff82490959294e257854a80eb01d40074a51879a0c5a527c44305152936453854294970f4c18b4a49888e0a2209bc461026d291e0a087f4895b12b42a54a458a021522521c16b088a04b2520c349072528fe025800e947b127403f81709477014446f4a399136041251bc4b30a9528d62ef88bc9467152c2d98328946308640b64a2f87ca13bc2a04a2d849a06221afc35f07b928ae1218a298a061522513c463086116362c685e68b5b17942d68300944b036c27f81de9447014414d4a218bfa02642fc4a1f887e2876011812a8f670b5c3d94a1b887609be22a826e943301344cd49e18096278250bc0290255285621f891a941b112c50649ed889600c44f64a13827222ac09d436b809e0daa508c02d089206ec096468186561a02507c02b050d2836018828a92c702f44b14a0b806227ba4dac02f1369282605e87b0836306c40964a0780a223aa21bc43704ed281617884889407064c0ef4a0188ce04e22d2c5a500ad27fe060806293fb02fc03149fb804601824fcc235116127de022806093eb10fc09549f3803e017a4f8c37d055a0a424bfc45512fd27be22d843f13db04ec09c812d115604aa4f5c44b025927a6109817093cf112c0954977808e25da093c023024d279602388ea8637008c02e4315862a0f1418d49958a9e26524f1c49d09c127860bf885893bf011402e49dd88ca04e24d6c15d085909be26e8476835f06bc13781fc8fcf1e3c3f3831f0fad1f9e4d687d70faa0b5416b87e70fb1276e08089d9881e046a4ebc4550872136423b47e9887211da3f3c04706421f9c150852708c6117c3f449d5887625c24e9c25704492746021805c939f117c15049cd87d20dca4e5c27102392726271893c938f0fac18847e786420a8422f87e6938b034c06749138032244a4d6c78f0fae26cc4d649c38fb20dfc3f149c1840e07924dfc025137b10f414449bb88ae11e24bdc45712f5224644887d093730fb44dbc37307a60c4a2cfc5630b3d26d61b784c49367011c14d47b3808e1eca4d8c40d021926be179806c935b0c7c3ea4671874219c2489c2fb1225265645b893c91231f6c0a387ca90b3118409c429f88ce0a7a3d9c459053d17c611787b28ba701242f845cf8a7622422e3c04f132907c612f81f08b8b148442c45b591aa1872082c0f90209040e07c810280370afc00d45af8b8e17122c6c5c70b5d15ce2c685728b5b173c2d645638ba616d2000c5630001251622089449357117c14c49a98086)) (q (ReplayFast.packedGroup 6 0x1d343988143029e1cb23a6c73302a2051c39647318e6205243e647338e661d3409f814b0e591d363fd81410e991cce3f287cf028a1cca5a0c44709ed2cfe10c820b03891fd659f87eb0fea054439a4b3f967e1d140a3873a967f05240a28804967b103c08e4ad98092012c56c4b3b8b5e1052560c1751069294e214842109ed20ce1158a53158115d6386822b0ae915e6419876f02be1f62082c4150af20412557c1c109c628fe51f8aae951f16bc20b485180122a3a120c5eb113e055412982408253279c09488510629034627680d0967310e42f140a5800a000c052432987fa024c1944b3788162502512c25314492cd6115854296670d3c1ee454588c6139a194c4b3065110ae1168544834b10a421540d181a20692598c4450941146e1a5851a89d313a41a8819e8a97066c0ee4353847e152a0f4c35309d5072e0c881e903952cbe44f85eb04810cb611688e686530bbc196832896472c8c2c74b2d83e6098a55fc257157d2cae22c842c95cf09545734afd84322bf2096c44502592ca60988182964f0554458816d164b00a44314b23913e23d2590c14f100904b6011812c944b227c2f58a250432090258fc45b1525161e11c8262848309242c340dd8482037227cc42109f11a9e01889ea8d3b10ec27c469b800e002c02e45058052009c0de45038a061a6c34e45038a0614143534a77897629da58ec00301b1022e0458afe9637070401681be9633133440441038802092408148f5849223d258bc28301aa236258ac02506292c4e57f802303790076151801c962310a423b418d88ba06340074b0f85260ba2586c4ab011a061a585c3af0692295613d88d88b33039c52a44a38882128a092c1250385152e2cc854a95fb153c57e4b09826229540248186960f10242a84b05900e1f440af8768947328a4124840114712c0e0c48185009620fa580c14f0e752bfe0de8a3f025522d645a812a8bb314ec2ec4afd82f607723c5c1790f511de61a483af07da09ec1b8477581ce0384007452f95f2013c0c141c98486100421b81c90205149629287790a5e1e2a292c5250a421dd2548c53915212bee013802903852be60c4818311e7118409d476187da23ca393c795003e002404140b18e4e1d8405880b50ed92bde546805e95eb0d441ee4af38452099250bca3f142e06f2512c4010492227c2f58a24947f06f422481c08be7064c51f458382a6160a2a6c5f30a992bc611f826495df010402e4aed80561ec2575c40b02192ba61f6831095cf102c075810c95cb118c28b45838962160a39cc4650a2d1cde0a687f48e531ca43c9814b0f1d1cb639b872d029a1ce256fc3d5078e0dca568c45515a1291e56f87db148e1d1256fcadf0292053c3e5488d81ce03844464ae388e21382519c3fd14652b860208045030519a60fb866895af08d40d38ad695bf1cbc0a18734958f08d40908ac695bb25d4010800b01b12b6e22d847694a309242008a5114511a6e280869a8d5b0f443564ac384922b0a56cc19303b52a360218a8c95af05941124795803e01723b0c7290ec202dc3ca4ad58d5e1b7c0a886f28e4f1ca439380b30e812b4e48d847715a3115c2a8413988ca012c09c4acf88ae145a566c35507b9023e122808e959706a4112498f8082263a564c04301e92b1e00f816a958705540c188b9011a12ac56188f4958b010c4e8800701e912be022813a811f12bc0478ac3913628a255ec25b1579294e52985e893e3126c4f84ac18456150255fc5110aa1147e22e851e957b12f425d8a9e957712740b74ab984b612f40c28ab788ca29fa55ac4ab09fe29fa51bc3fd146d294644d8102944b10dc51281028b0f28a42c388f487830f04528408f8802023a552c0fd032a22a22c6c0a315490c061c1858d06012ace090892e9563013c09c4aaf89ee0702542c3ed15092ab613d831486030f9c2488300955708d410c81a902d525ce2108972955309f45454aa78432082c0df4aa58142003a551c1bf038200b40954aa1832a003a54fc8a9032e10b254ec3ed04f628041b84583921e09142c14a758a1e29d254dc185152606220c6c15b03192a6601582ea952f26b411249f5805227d254ac0290f612a4e025813a9523065c112408f811e0412547c00d01e92a3602086f495170bac170804705412a260228134950f0a341704a8584f60c42540c1a7044929fe206825d0aa129de25e842c94eb1424216430180e20cb4180415982b228122f8c2390ae9080e11583830be217a41018a538ad6099251fc2550449037606e83fb87f6040a500c3d30621239e24688e68173015405c49f1846a048c0aa816c896b12d425b842c8f0b091c529467187fa1e1201ec03d13e115261d48670886f10042a4401d803a10da13cc2c104f1218e21f812c90b7218c29085290a4e216a4f3c03113cd26fe16e89be853f014c14f49b18492227c2f589b087ff0ffc4828268936310042a4810309fe036c1ca495d8bd215ac44145498492152249cc413120a1522469c1850312019c51f470d845628ba37ec49d02e11bd612e89b086130c0c18483dc8de302f449c46ed85ba2792374c78f0f22050439446cf81fa03fc3674385870a146236ec45f097d1b6e001829c8daf128404084a28d9f00a400745a591a6150a10ac6f5042a169437686cf0d9203bc02982150b4a1bb436786c901de) (ReplayFast.packedGroup 6 0x150e00f8a98873320dc1c087c086cf11fc241818885870b0c5b342b7845e123c1f18542854b0dcc52483748367209c0a68800836300c402a894914d9015602a86ea829314ac299871708ae1c5202ac1490d4e083c10e8055054a06c449d83670b1607020d8c1b30292172c0d8839908ca0ada34cc29307210e660d981b10e061bba0d8c2a500aa052422583c707aa01940d842a58292112c152853b0a72183c37c8149089601541cc8448854b05242258055123e1bbc02a81b3054a019415b42a58a5a1bea0d9c055029206cc16e86f283670524478805513ce08841078063147a11ec379405580aa06cc02a86e702921a9c357844b054906ce5ca86e680ab0a340a485cb0d4e112c1e383d500aa116c34c82e9141a2b540d981b08d3305242e5805508b62b542c5c41f17191516207855a80ab05242e580550de6115436040558d5e052402a86a68a43117c2704449863a1b9a152cb6d00ab11ac02a4223805a26020d8c02d06e9015602a82210446085c3988ad482931acc59586f30d6606c45b6844901ee2cac0a480550df62b540e886fe836305243598b2b16b61bca0a4c14903622cac37341b18d660a9437981b10d5d0d9622f842c83631a641b285390362148429685270e461c9435e858b08c61252290c53b07b2088c1e783c70e361c7422285210a8a1c7a34cc04700461a62152c2a50d5e1bcc011853b0a721be422f842d0892011c37d852d0dde1a6616a8060854b1abc3758365054a1a6422484cd0956122c1e383d50dc6138437d82f90d420b5435186ee8d33008c37584cd0956122c1b282170a6e2db409586e309c222e417c86a509661a62351c37106b21a8a359c1490dcd162e29d8b4c82931bac29d85370d821acc0a440bb81761e520a4c6c10dc6162c17c82fb0292136c371858b05f21bda0a4c3650d7a1c840a486b48b171bcc1b2858b0d7a1b0414682a50442083c29b86b5029201bc0b886fd004622d237ec6f705ca134435046b58a76088410b8537097e130c23081828b171bcc360858b02920c7c365414993c21b1c36c81490d6a1aba2c5c6c10dc61bf42c5459b88c2131a2c5c31f054a14e437b86f30d9610cc2c589e10b361b6448c8149028e24ac35786df06f2019449e89248dfb136c36046b580821ad2360c31d0df11af629d8b308d73091c1f189388d6b02ec18d46b388aa137425f458b80322e2a15bc6d9028e1b7a0d8c449056d00b601681b0856f14e45088adf09ed0a9615189fb056e23c42c582a505620aac38342a58d720a94359458b93f60a8c15b88f1171e1ad438282bd0e110ade15182b7141a0d961ec83c706c90ade1ec83c7056e0d9618986c906210ade1b282b713f62e3c2c586bc86cb0adc151820f078e14dc10e83d508f61b0459286fd06ca0dd40e0841f16890d964fd8b8f06ca1af6373870b0d720ab435e470b85620ad438846fd856e0a8c23d86c10d920f641e383108d830f641e386c113ce0c4a360c221041e1bf215bc2b713f62e3c360870b05621c5215bcb8f13f6248c35c82b70e1127ee5c786e713f61bac15286e293f727ec5c782a313ce23c40318221008201141078a3d0dce085c11081830a6e130c36583230df127ee15189fa971f0a8c5c78b930d5d2e3e5c78b9596561bca5c9c04713f52cae21f8b2a96db14ec29c8b6c972314e429b84650a292b9629c853715c92e3e16486ea971b09c428e4b2b8a7614e45954b8b85fe09da5c4c537083e156a567c5390a6e2b3a471c36909ed1c0e29385330e0517b602085ec8b9714ec29c844b085915f617c843311c60d122a6c4470b950ce619c848d0b4908062008247121e12cc2be854c82ef08ec132820102ed160e04c8582970f08bc24785a4957b14dc55e4af187ea0f8c082458783da161a52ec2f1062d24ae229892a87f308fc1fc8a5d15e10f161e983c506e12e162018a409707052c3ee4b8181820c525bfc3ed06e12c760058b1c8b970fa41d685ca96472c8c0ff45c38ace170a5bec25f16792da622c8298965b089c5964a7387de0e842094a37809629ca161cb6905860adc40641e9848e28da0cec19d03d12b0610f8215091608340b845a587c616923a8c75105761d7a4dac1bf136a06f23cbc79715821fca5bdc22f0a812de600680d896ef081c0ef4b758e8205043f84b51887a2d425b9c36715d12dc60cb84f309d52dbe004800301052db6233842c96d723841c84b6990260aac40e480390621d0c0a8880296cf1d1439e82a90e7d2d961e983c506e92d8e1088207037d2d861f9823f12152d7e06480d8956708d40b68ab302e11cc6523873116bb1bcc3578b5b82921b625acc23f120d295e0258a5696af08640c98a9a96ab001c0ca80d315fd28c60428121146214124e2c34d13891fee0cb87fa96a70b0c43245f381f617ca5a8c02b05152d3e401874302961f62578c22b15e12d3622284a69697119c2c44a5794ae2774501466d8e8205143f8434186760d043364b49887610fc0df4b47887a0a2a5a2c2710abd24e61f9893896871f643f981410e8502262828088950301f400749c5832a27124e9c445143924b647081868ff713cc496436381aa01721afc36306bd1f961a7850707291f3e439887d056e1d6a3e6c2570aa11d36108820703891cce1d286228cf70e841d2867a8e6306b4540472d8a6e064c4e9414f8e66))) (q (q (ReplayFast.packedGroup 6 0x24bc0428af8844305243138089115609340aa82311522012c55288990052234c498841f10150526025824d02aa08c4548808903522a940b481c308820884040849711a62a7c18c8148844306a40258169038611040df824d011222a4250842708fe2d5a0dfc5590c4d048619985a480970934118815502d6012c090808911522a844558af9013627e41378221154a16340df426f8242111412689ef0f8211fc22a8a9e84430934118815502d6048404488a900962a844558af901360c6c044824d02aa22ac0258af90fea2a4c232880a809708c40aa816b049a02244fc844515222b84025847f0ef62a7c22a87f4837f107c08c404b8bae012c3e041bb95b6246c3e041a982aa0224118824d03522aac5608224835302241268aa502aa009c46981bf1132048c1378155037e2264118824d011206a411286cf079208841ed8311129606ec126815515c2200c1e886c30a621ac2110c24d02aa06fc44c8231011206a411286cf15c206ec1e483d701fe21b40918027154a234c51886f1022a060c06c846105fa0dc411083af08f21ab2110c0f7076e088417242fd81ee1aac47882e90443137456d41bf82aa09340df849f0de2060c21c84210112122c10a88ab02d212bc0eec73703ba053458041dd8e5e05443e841bf849a0224245821502aa08c45488027154a234c0b4847f153e183c0a4c4550e490226118821d0a7201540df80890e36110427b8231043a01540de824d044202240b58505037e1c6c22081db0a7614e41b4836f01a6234c216836508aa0b82044c3df0462087402a81bd037e14ec11083d90a7209341e7841f0ab2128c04484f701aa0dbc0698ae90d1a077434786090d1210b419e82fd02921c02044c53b043a08c402a81bf079e156425181bd07b20f1c22384f5062202240ee8614879f14dc2ad8231043a01540de81bf0a720f3c01080d509ee2d2456a43cf849a08c41ef821d00aa06f40df8539079e129c06980c7023213dc0868b4908821c940bf84e0894f09341ef8221094e0464375864d8b1a0622253c231043a01540de81bf09ea03621efc231043a01540de81bf049a076c29d85390a6e045408783df0c9a03541b780d30ab61a2c25386eb09c211c421646eb8a7212d2346c29f11a6183c0c144a78a7608841ec83c7094e136c46983128d170154110871b02d6136c469464d8462045408783df043a01540df853909ed0f7e10e8055037a06fc1ec83c70a6e111c5a484f50882156c38d831109c2022425581dd0c9a1a2c341868d0d120f7c124832b120d0226044850516f10216004800301091b9e1f4827b11920ecc1e983728dc70a3c1d1887a8dbf228448746d98876232a369c35101c60e52365c50d0a0e10b2363c22b149a0992360c89f121d1ad60e78a8882cf05940b382248d5f1014261469f93ce274c18a469d809a0a6a1b2c47f06c9166e1ef84128b17100c4d24515853a109c17a437786ee1ebc18f887886ef0c7419087aa85f3011c4d0429f804e282210bc53b0a6e166a107c025050d076e0ed829f0dbe01540a686d283b70a7c0ed80550dbe1b4c0a586ae83bb015436986c702be1bda0edc6f30442085c0ed81dd08b62ac403180bf0312137435a41dd83ba077e26e847a83bb076c14f81df041e087410b81dd13061b04373420f80860f3c1ea8acf041e1474503839101e603d4087800700bd083e0f188550222018a0efc9ff00aa0f6410783c7043a0f5420f8b890d3a0ee426f81bf062e26fc1bb802109f5076e14f89ff07b20f3c10b83c7043a0f540ef8947083e2e2434e83b909be0c5c4df837705f2076c56789e507350be6022894e83bf0a7c1e78217043a0f540ef8acf0a2a076c4a1839283bf0a7c10b821d03be0be4224c45b095d0be64fe83d5079e0e5414f80550fce1b7c09f86d8853f0be414f844885f30be4379444980aa1b4c0a186d8853f112434f86eb0d960a7c18f86e688931bac37c8449053f014c14f83cf07aa261c4ab858a8d3f14ec29b846102fe131a2c5c58b07290be6390845907b20f1c1ea858b12b6254c452837106221bbc37586f70dc61bec17c82b906b21a7a448c0550db21b4c0a086ae8e431b9c23d84dd0d831b0437545158a7214dc22b85148d3b015429c820f043a10ec390869c84cf0cd4133487f86920eb41b8486d84a605540c988ab154a03fc5608505001e2b64594486584a22c1a3c1c219041606f2018c03113ce27e44f5477d80ee2a023bdc4450631172636780ee8a97001c2e442ff89c6152a17ec78305fa1df417c877a85fb0bf417f88648f0721fc3c182fb10d9221e0f4889b121d20de0f38a24905307dc0ff481f813e096446d478784961e1a403c1f9110d1f0612688b88e0f1c1c486478783f2280a3a3c80717061d1a39bc2710fb61d140a588048e4b2244392813f0e6d1dfe0af88288ecb091c259809314651c6e110871a8e632dd43eb47258fd6050c4024723813e2b9a390c8e30379090e12189068e3f02f4077471d881e158238dc05502d91c4602a8221041e05b22cbc25b0e21098e2cb82628e2f0cac20a4715946a1702388c4b903111c2e4538a708e13064c0fc824b03b51c1e48284108e0b0cf43bf470388060e4237fc8b30e190e661cc881a8dfb100c1c946bd903e1f540af876a8d67093449046a58f0e0e043b246a3951e179a350c40907b9) (ReplayFast.packedGroup 6 0x8cc112855b0a721c4424d873916da0e6a362cb3d046604d40aa8577081e1b142ad84db00511b1659e840b0fe204d22bbcb3d026a103c20486c5081e046459e8233081e1b3409a8155049a09c402583d508122ae43f88107153610242a7817f07360e542bb82d505a61fd23f8c24d02aa04340748af88d8b2afc288827102322b9c07586a182fe0782259c49d0ab5093e10a86c50916255209cc5370d4104d609a8b3d0152263c127813904e223bc25983350cd912ce13888c5146e295c469426d8fea23141744135866a103c59e826d04e204642058ae7021a12cc07481350cd9051e0a387f08967102c573810d1512274401187d70966200247cc9750636070a478c409157d238e17482e3087a246a469c27105ca1a9c0ee4341869e0c2209cc335167a0d040548063081e102c477813908f309c43364139918a04e4534434180c602c459e8271081e13a41a088010cda230c413845b08f210fc3eb814b0e81230e0a88740916b144c0f04517869e145a02fc34906e622cc02f415782ae01b21b9c02500420dca459c043008e2902456c50b0859066e1a7819a827b04f41c94091812218ba454c2211049229657381188337142c0cd4029918200a40b647f38fb21fcc0a188308cdb19b440048a1940e0e423a7c1550466290c46044e9810201e408c826d0e4110ae0b8844502d50f7e3fc849687ab0f5427482248347068c215410585960afc3a7409981320412134c3df04d1226e170802505d122661e18a00912b118c22b82e89127034c52a460b8a9e182a2e1c4f50b8521fe1a4839100a2250243dc8931105182e0ac86ca85df0fc4177832b064d0cbe197860a8cb308ac1e74029805224ba307c0810c1d195e07e8af487a314dc0aa83d0820b0fd408240ed81da196432f40ed8cb2195a072c0ed01ca003a32bc1f30cad21e64f0886c833f067c214813a8c030cac300486d8326079224bc49f092e10b242ac0551595074612c81d08a2b14541ee45c385022dfa2bbc943143222e229ac40f0abd10461f183f1096210442e188ac879304cc1e440df84f60ecc17140cb8196060a000c0df0aee000226ac4d5156a14d2133c71504cd20ce1f1841511860e0a403c3b315390f961f28b348ff314e447c464d84b203ec24e823502aa27c44fc8a910e22020425a8aa50c991f2621c84748b6729d453f4329865216cc0f444d3845e134a19cc22d0671091e19a82468f0b08fc44a87848197032c3e447eb83fa0782114c23f045222540f4433d945e230c19e47c9809e03d23e3c333170d1f16122833301322bc20e4c24901f2227c2f581c90409161e1158a2b1126161a3d7c15504a622ac5618a910e2204cc24a47ad84fe29823d5c3ed0efa0a0c4db476d88c61db23bfc6cb0e351dee28887868edb0a844818765809a1bd239bc1f900951c862058a6b02191bc613d83c5878a0c4a053c6f50de20134034858d014d1c6e204834904ba29ac53f810d166e0e6c1d78a188e17048c2b0436987c60da445e470194520c8447a447595a211d2340c4030d01131601584c485370a6414d842100060a2237dc025008e017a37cc1ed0ae91bde20c842c8de708ac53846f188162902377c23112510be623182f88dd713cc21641d18b1a04320e7c1cf03a2062a123c247077a1d9232cc1ed03d61962259c13f0fe1091e12383350966241a36fc27100951b5e1148b608da70dfc1bd87c48d9f027c0c346c38f8a1f241bd87c688831104240842c82cf059c09546b1950a0f4c52a46ab904e1f5c0a187f08d1f100c150468d8dbe220a269c48f09a516be2d7826889a70ccc1f184d28d1712441f386c68d1313c4419468186920eb41ca467781ee2daa225c44b005918462a984768447001c00180f480cb0194111407581fa01d4560460f82de17c63538314836706cc3eb45cb8efe1db22d2c25715f9059e02a81668b37015450544d989b22ce22c5c3ad0b15150620586d28247096c09144fb8496201a275c3e910fd009e01384fa894f10ec3d64159892e05620c6c4650319089e1088b568397089c0e544a180aa2b5a23fc5cb13d9066e0cd84ea87ff0d341b9426384c6104a1efc6c10b7d0f5e03f8aba87a3096c112433f867e29c21e7c3f112150f2612981e4867f163c44f85eb067d0e1e11585f10a810dbe1f1822b03e61c2c45e4369918629ca19fc8f5161a28a219ec3a50b350bf62ef8a5a84df0e1c1db424389ba061a10dc3f5045e0ce20d4c22f091e0cfc2d241698fc21fe40a0874a82931f4439d81410fd5048e25c8550811311644c24085865e0ccc308404b811209341188155154a06a4025821b158214140de81c111a61b3c50d8ae10d59012e044824d154a05541188a911156012c0a481691132048c01488d3157a12d4042807f044212ac1f1861b048618aa110c333066a181a0dfc40f06661a0433b408582aa0224455804b049a05a444c8029010a08c40918a91154a234c25a8abd02920f8c314862b07fe184a042c24d021e02120b4c149081e012c126808902aa08c454881a9154a05a40e18441037606fc4698ac70442137c0ee4221849a08c40d4804b02d2070c0aa8a91088202244548149081e06ec0df8aa511a60204250842716ad06fe05e816903861104552847f09b61b5c2c681188377062418c8182829306fc0aa81491132048c0dd8220810b)) (q (ReplayFast.packedGroup 6 0x227c2c0858f02ed15fe03989d889f30fb413d83490ef2084c2e184f30b121bda039c0730c2d0fde21484f8824f1c9409387f483db1db44e78a7e80e707b41fb8072882311cc55443438c2a0d0c314407380e62cf42aa857f0442104424d457f8aaa0f82208c3a1082218a22bbc4f515f6020a251c7f50e4a2a3418d43e787420f9a039c1ed00e60fde087861c80e718ac03980070c2a19c42fb407380e6097c35c43a5945e19220f6c1ed0c31098e14182810efd07b630b81ed16f9097e1d0862483db08ec12f81ed07e218941f1822b074224220f6c23b01320e941f883f90c3607b413143a5873a0e941fb862287c318541f08628892303844e243f984ba2b9c478851101d621e21fbc40d0a6e03ec3b082f305e20d242e186cb0e3621fc2a080d50f55097e12f853487cf140449c4375876a19ec4124353803e1ec21a3c07f093a17c41eb433b84f624441788315094615da180c10506010cb610489c0820b0cb40828708865b0ae416282c70ea50ca63ae87cf05661d52180c7510eb500be017828881e3014407842fd800a0cb2122c05b00b2003a120c0c7124d035e00180d6845f17a414e42058cae1df2101c1f903262d2423b8adb08ae13ea0f2c15d117506ee179800e832f25b40f240938432065c0dd4091812602420f8c22f0c2907261168618812b08fc37f8a44811f0fdc38685b7068d000600086270ab2023a039c5010c490006313808f0002025430e80730c4101d61f4837480e701cc0e4825300ea01cc1f3823f045605541fe81f706a61b1c34484ab0916186455981888393186c1fe858680eb044430985530c5610040b0825304822b0c2c781310de601d40f882350f5d05862c3861a812b189c04780950ca21994441858f0bd607a42a98678812b189c047809502c217fc3278553065219aa0b0c6f10aa6054e38b866a812b189c047809500e6185c19485f6812b025431340f9910e185a04ac74f0d1a185a000c627011e000431080f90c8a025418040f98c2a025410185f6812b025432385530cf2044431a84010cca0bf42c3866107f219d420180f90ce60d241d689b1067503e63868575106e177204ac61d012a1852062c7050531025e0fb8574812b01cc11f868a80e7154c31540018c4e023c00080950c8e1994328855300e5025630b861514b217da000c627011e154c00086650c8e1944039c2290cf1000604786270222154c30b8615045e12440a987810c6619ac07c8245070617742f2889f0bd60724102857f020623d45228161018a025c04a807300011e0611d868a8aa329d42a8474f8222184a38bc8870c9d1c26433887d05821d72382c69d0bd3117c4a1818689fb0bac22c82e283eb07d427e432d800602b2047c6270c4217a4314808f094a0454246808700e21c142fb40718bee01c430a408f8c4218a446a832d022a1c1c30b808f0bed0cb646a8155049a1c1c59785dd065a1b7c30c47078aae18aa2f4c5e90c391b0636085dc8bd31884314822b11ce17a42b588288df71bbc30e46f1822218ca1fcc50107f11bbe11588968d9b056c00741d9881a048c25c809f0d9e076437a45f3846a17ca362c4b9103d1a5604c86248a971e1c27d854b009e1e0457f43d582661f0219dc58f15e50bf611f823d0d2906fe17e85c08133188404c833b037d0c0618085fe837f026400383d481330cac0df809904b2027c57580e915ce1b141eac3d50c291b160aa8af88d4303ec57380eb0a2f12cc0bc8708837f184c28b871d037e0fd435080990dbe0fd431486a38672186228bc5170aaa2762350c8330c29145e4ec80990c560fd428b832b1065145e30a824d07ea055459785bf0a2d19be12989288cb325d458945d78136027400744d38d96048a1f0c4b109a50f3e32b800e86870d0c35182b6877f03ac3c340998132188219ec22f06790cee19d860081330cac1e7809900e20f841df4099813217da1e7c3cf0132001c31f43cf813217dc52c80070c29026604c83cf021e184a04cc0990c2d121e1c1862c8773121c17a412589ea035409243918772209209ec13d0721121e24382248b5b0ea41d2866e8aef0fb43784167888a059a28bc3e10e2d077613881dc810b0cd404241b7836e2152274c3f10f8d12ce12586ee8937001c31240bb85a21bea020c04101750126024896284c70f8c1158262879f188419583ce81330f841228098877f20cc1c18491077e16b21e7c3cf0ca2187411d83e30cb10f3e30e8617047608ac1f083ce892b0fcc38343d587e220ca127c409157e14443504007800e17da0cfc85b1111050e459837300b904d613f82e4814b145c1cb40298f1e1e640a18790800f001c59e8135081e15dc25988c101020554119816d04e213a4025855b005205fc43189e28053001c59e813502aa103c2bb84b3046605b4460827109d20464051855b0f82137418d87f4800f2cf409a824f02aa08cc12680070ff215dc2078271009600a445280a5033e05fc581874e833f103c59e8135000e093c0aa8233049a1fe4452819f0aee00a413887c109b61374460883f15c21fd2014c27115ce03ac014839b092a156a1cdc1331169067e2bb8544800f103c08c8b3d046604d41278155049a09c402583d50aee103c20586c50bae1f0405181070736067c003892e833f028c3a78007800e067a014c155046600a21cdc24d02aa) (ReplayFast.packedGroup 6 0x8c411082e3169210e414a8195036d098e1388ad3044212bc131426f81ee12bc232839684c71fd4392805b0255089e4a28447062908761f181c10b82177c15b41c187e2104a0dec1930462152a0dbc77d0629021612d854f0a0e02120d5c4bd0a1a21920c6c419097d047653b88648233103c019811882171ffc39f81511039035613d82e081970ac443b40a18786292a043c041162902164d68a9a80e3030434f404b830e060c22a89ac806706841348033021e103c065808506f2171a019c04b032602141bc80fb034209a4207811d04e200cc08385170f522e443c340338096064c0d08269081e0474138859901f6096411885d901961cdc019808506f219640d5866d0266063424881f9001e2bfc0ad8a65036e13740ee404b84de032c019808506f20684134840f04c6023404f80a10216041c08e81ab138a08c42aa8271074a163428c804b0b7e035409287fb0b6212d41d08087019602141bc81a104d2103c310807105de1a9407d83b7037a0874113842708e20bd41af85250f1a1e242948776837b096407d85d9038206f417a805506bd098e065808506f20684134840f053e09bc0658033010a0de40d08269021e155413885190ff60bb40d583a50b820e840d0826904e2012c28c808707c61884038852504c50a363668af884df09bc0428379081e032c0d0829f04d109be0198085021e0de40c681ab866a1802019c0cb010a0de40d08269081e0a7c0d5828d0922064c06581a104d21934042837904b203ec2078231021e09c42ec85990cb20c9c1db826f04f6041c2c6851701aa141402a8032864f08c40c981a104d20c9c0ed84b302b6003c06a82830a0a26e2137c193076e09bc57f800f05e6299426d8b7284df064c0928b1b09e610b4099826e864f09ec530872706c626e2146c0cb010a0de40d08269081e0a3414fc5c702390a360d583ed01960684134864d010a0de412c8231021e1554138851916aa1fec14680a30b1a03541418125053e26e446c801f07a62984188854909be200a14fc379081e0edc19384df053d0c9e1bc840f076e0e740d08269096a09c41f784e109160cbc46882e5064e23e2197c39d04e208c41f7818504322a8c193c3e309da104c2e085df0a790a3628c87fb04e20684134840f051a0edc03182ed0a92200a176c23109ba28b40c3821902ba116c5a4842c851b0fb413d826f11a20a3417284df08e60a7e23886f6851b011418d8af912ea1e0a137c1870306136c25a815b0aee2ab20d5c08506f2103c06581a104d206ac2cb810f0abd06ae06581a104d2193404283ef03560cd419e41f99636049437540f594ee0d2c07a41ab86f2063620783748197103c2b08271034209a4065818d01f6103c084851703f227142c6809f04b2042c2a281ab024a2b4c25141f9810a0de433d840f076a068413480cb013e22a20c6c1070197043c06541098a6e156a07ac99516e229da065c271081e06340d08269046203ec20780cb0ab61cb42d2892d14fd032e0428379034209a4025823101962d5407a804f04b2103c0c181090432156c2518b4915a5032e138840f0196063637a855a819702140d0826900960de433d840f076a08c412c80cb0326080c2cc86591005032e111808b0432032a042c625013203ec0fc840b034209a40c680a101460ebc0ed876105da17c4350808d07da0214087855500c6041c4e2858d01aa179414188cd073a13cc1378335065d09be20784170b7e16c41f88327051a29a439c8478831b02640fc83ed0be202140d08269021e001c118840b0aaa096407d8ae704e206340ed876105e61c8406a85e5050623341ce84ed09ea13cc25a8a2d0432018c50b826f01620cba137c4170b820f8c131c5df16f61a1c531869083f317c4087800703f20cd41f8833c844309c43fa81dd01ee279c17241f9834209a42f880850132043c00382210e66103c1c881f9021e2094051826309be11c416c82df062a04ec54a873084c7028c13881b30636279c324847883f308c40c981f9077e03ac350839b0a162abc1e383d90b120a7c18b4221834209a42f8810f000e08c4042825915d62b9c13880e915f208640458b1b0cb2294c09d818709ba1fd2042c5f1021e1a54312849b0be20684134840f04de02840518221075e021405080a3075e156c1fc8063035611e209cc34901f60fb409c82f104c509be2f88231034209a42078343031a156c1f6834904b22bac07d813905e61c8406a85e50506233413784f509e629dc53f434389360886399822106850ebe1d78b0b0bca19420d5c17f156e2a4a0c6c34904b22bac07180e9081603ec1d781ab0ef217942e185d909e610b40c686988687105c2e085df0686180c0f88a2e8ca3034c007464981ee0b92052c0a5072517c634a81a104d22cf438e840f0be2171e2af8597813e10340ec85970972048c37a82190416061c2e38465009e23b44ab81c08be3027c12c8aeb15ce03a4071877d0be2030c3908023004207ec3c18af88c8f055411a8a828c1b2a9c0c1460980a207b22f8c15b135d17961a48b168b6f18ec274862c81230244510457f921e184a1d2c3ef07c6105219ec60d067a1822134c6170afe16041348555110e18aa134c2690c2d0ade0f883a5056e18a2134c3e304d218a20d5cb0b03561de22bdc57b0d09160603986128af70adc34141778af6)))) (q (q (q (ReplayFast.packedGroup 6 0x8bc04c8113065e03b406885f6865f141419782c30667137c18a432f93ce26d2195c8010e760ac43ff40d1816200ac06842e985d2032e065861e85cb044404c42c385ca0b0c30f41bb81f6101429b83ad0ec2038c07485e503750a0e1418a6a83d321ec0f4432985121534143425780ba018c02382e0846708cc59389d70872095a193c04d139d022e045800080d701ac112424f81d6093c573430184321e2a131c7ff06fa1eea12fc5e90861095e56d87c08197095c12f80cb04c61d5a0f2c18303ca061a177c83d099e210a176c839099a20ea0fcc0c103f20c5413d8060856f1ffc18f8792855f045404c419784a6065a14fc2fb1226167c0ec401b86b6006a134c47709fa11ea130c49f04c1099e242831684c7097c157875e84c309f4427425f84ae032c16282ad0eb1032e16482c70195095e19487cf05960ad443a425190da1faa0e2c1c5032607ea126c6d31099091e12b85508463256c0288a60844f08fc130422189e213bc34b420d83220f720c6c8e5031905b607785c9043e083410a848b02da24da10ec07f093a0c5210dc2dd1239001e15e800680370afc00d85bb03d5001e003857c8413001c33441eb800e0eaa0ecc0070689072e003867c8393001c34941bf800e18120d5ca8b052a0b820d1c393133e0e5206ec51101b901b60368244834312d40cfc9ad0311064629c853b085900060038000831f10fc23b4171840e27a2097c12f033e216c42f852b111d04be27685c510b6222c2988860820b0c04082812f0e120af4435412f85922d4a090c73b100202dc3b440d18e761ff415e88008133001c31340338a06001e0198619025e072c04c825f02420fcc11683e3000e034445e87230bba179c0b8861281a3097c09087330c36064448681eb075217bc068861e825f0f8c09083f30e2a104a068c585161603443bc4007800e185a087c8eb09c1001e0908247000e04bc08785f6800f001c29a412f8c2604bc30b417183562cea097c8870243001c31540dd81ca0e52003c033000e186204fc2f10d9501ce4878652800f001c20783e3013e18741b480730c4a13c40f980dd0a220e1c30d409f800e187410d861680e7027c30e40078aaa001c0d08099021e04bc119807f02aa022c0b8848b00e618c432d83f503920482039c00703420264097807f00e62b0411982510a6e0554112818f02d6047c0b8848b07c6186c0f5822d09e2068a039c25100e612f41ea412f825e1554019864109d2196a097c555025e0ccc314412f8342043c2aa85b707c60fd409741a1839600cc30c412f837e1052039c1550466230456083de800f0684087812f000e18940d0836900e5068630b81d903420f8c10487c50c61082652d85af0bcd07660d085550cb618ec3608a5a825f155409741cb87c6099c2fb41c18b120c5a0a9c0bf0fcd04be1f08616823708245bb410382a618ca04fc36f0c25026604c86250c42040c019809f07ea0da4351865a8207040c2aa811a82071a5401981c1013e0da4081865c8237276c04fc11b021e027a08dc0330c6202641b48638813f103c08d8033013e186404c86210c4a18a41f78338813f00cc1108619013e087425c81d90dea1b3c30e80db025e072c30d421d844e18741f186150c56087436b4227903e1b14255861d07c618ac10e8b588443160404c83690c4908761958620843708ec59688a714b504a624e83d7025201fc4fc420384a6269a0fcc01f162904161ce810482530d1c094407b80f6191a0e0c3e3000106860d08268837b172c3eb41b7831204cc4d641ab913e17ac38041a985e60c4a092c463130904763df882506fa206208cc421082104264d68488820709241f340858812048c25c84e108e6021207ac0f70276116c17440dd881a1c2a049c8c3104d00ce20780dd0066068436f8268811714dc12d8aa5046a01fc0458ac107a1022e11a815500fe026c32381710856024c0074033811600cc1d08694811700cc1d08625011600cc1d480f5073a13e430f40f58e6600ce20780330236022c2aa862b07c600cc30983f5082616fc2f5889f020623d421b8a2901b613fc3c38321092a186a06ec0330235022e019840f0236022c1f1803301ea29cc2e085df021216fc3148621091a227c06e8119094a08c4101846f1071046633083830c850426243863481eb026431c86750cfe086c325409d869a224a045c1190116103c0848033034209a408d809d01ea15141388193049a08c404d8b55037a153c284850f16121df4077800f024a2a5a07ac19304e208c404d855b11e21dec0d584bb03f2039204ec40f00660464045811b04e20684134824d0462026c0d4839d013a1524079855b04f62714122833b05c60bac05e88d10306061c10c8b4901e902761a4855b0b86047204dc15b01360bcc03b806c8127027404941a9806606a41f881b707c6104c2df889f0382198c27486868383037431241b787c606dc2ea41a9834209a420780330116046c2ad811d09ea1de40d483e3038106a601985c1036e18541fa861f035218a20dbc5df0af504760d580850ff60472045c119043a06dc0c985ad0cf6103c08481a104d2151447885110ac213ec3c3823104e2080c0bd808b0cde016c35641b7843a04640d082690b5a19ec1ce840f0ab6096c204856104e206ac13181b7017e0304113869f095e18320dbc27d04e2) (ReplayFast.packedGroup 6 0xf429685a90fc216f422381eb0a4e0d5c46587e28033059c3ec817300320b5c3ed852d0fc214cc3e881250fa6006c4c487b480331f540b3817305c200640b387d908a2113c22987e30fbe1f2c4cb87d10a62286c3f0401982ce05cc17087d50fa61f5c3ec81c90ece006417d80210f7200f42d388c704ee10cc3ee89d702a900863e987d70ece0bec00c817302ce1f64021803f0b4e231c13b8275086a0d6c3f087b500020084063836d0352003a01fc1250fae05cc148831f063a00fc3c787df0f9605fc4d141c98faa07242d485bd0fa604940b981670fb208b43da896b041201043f38099080622ca116c35b03d508260608adc83931f5c0b387d9007a1ee418f80490f1d064e023896a82e7059c3ec81730faa0ab43eb417588061d820b9c7d702ce1f6409a82c50fa61bb43ed412586f2059c3ec81730fb60934293852d0fc61f844e487d70fce04940aa87d482e7059c3ec830702ea05cc16b822d0fa905d60b387d906f20d1c0b387d9060e00043eb82f7073e0de40ba87b906fa1f5416b82cf0e5e1f4c01b801704ea168c2b9835300ad05d60b387d9060e00041cf837903921f8429887d103a62544079851907961f2c2a987df020e1e3c0c3819302ea2a7432941c988ae0de4271897b087610b42a982f10db2064c5424173849a059c3ec8307073e0de40e4800104f60fb41a6845706be1ee40b987d1041214c43f0897b0aaa27521afc24d02ce1f6400082f7060e0e7c0e4827b0fa61cbc00b82750b4615cc1bc837d006e1f5402b87d706a702d4044878e82e705cc0e9851b06e10d360b387d906f20d1e3f189c306f61ee43ea805114bd09360b387d906f21f6c293852d0a661f8c3f087d11322291a11ac98b148d08b60b387d906fa1ee41bc88fb0fcd064e22b87e882d7059c3ec844711960d5c0f585b912320a44226844f0fb6286c3ef4015815e015c2548015036a1ed20b3c41f0131058626e8155863a1f7a07cc6c301f221241c0885c81f30df4126407b80f608b408a861d0002221c30b8129112e18a203dc3470c32000403f816101f2064c11a8ac102aa01ec4fc825302ce05aa1a3c1150c390586200816084af095c082434586a203721a1c23b012d0d0621e897e865703441954075939a01d422e893e86530094194433d87d2299a152c3e905490ce6438813511110cc60de8579055a1af20afc84102be1dc2197c76f0ec60df43b5432b86ee21ca159c813103a0a9c41842a390220acc40641eb854607aa0ecc2a303b109d6151827484ef0a8c13b429185460a42160c2c10c3d0afe15f861e864f0cc430f430f874e187a15ec2bd0c3d0aee15d861e858f0b1c30f43078746187a15ac2b50c3d0ace159861e85630ac430f42ad855a187a155c2ab0c3d0aa6154861e854f0a9c30f42cb8596187a164c2c90c3d0b16162861e85fb11b430f40e391ba038a06ec40901b90a7e15d829e800f005c003418f88b6063a10dc43d04350ae64d98b690209035e00580d6826b0ae430f4127824e0b5c0a440d985fa04d406c42ed92820d2445042eb87320df41bd87c2851f1ef41cc837f10450a361dc83dc84d313840c186068427066c28584e503160bcc07241839266060c176420d81420f0418b839505e222b20c1c933099e1344420415788ce014c347413b84d2041209ac00d001602b2082c10505d6187a087c8051002133c40440f587a60d440ab800e81c723444c2818281a30a3c30f40859336043a019c0ed0066101c206855e8067038c042830d093a00cc30f82e504b203d45b780d114c20d4c08640f581c603b4042830d060e0c3c24e80330c3e03d4172825916de03440868353152a04ec091c1fb03de052207ac41f08e212dc07d855f0a3a048c07a83dd08ca0b0c0c3801f0b1a0d341da40e381da02141868307061e126424980330c3e03ec20584d301c6084c1d8855e81c712641958588810b00cc30f82e501c60214468820d026a01343598b6e841b038c04288d10066187c1728259041a101c146810d01460c9c45c87b1083e0d4c3d6428d85ca096406880510ba6273c46d420d81c6021407a855e810b00cc30f80e3052a0b943ca8085051a0264149840b01f60fac1d885410a860bac0e8827d060a0e2c106428d810a00cc30f80e301ee102c16982cf11320e5417285d30485021617280330c3e038c14a879501ee0214205825901f62b941c48385071e257c57582eb0132044c0fd81ef09ba22e454a8148810b0a4c0424135939e2b8c15040f5881a1db409140e381c603d4019861f05ca096404c8407022607ec0f78b6f0e4e034408687b1152a04d4238813b029103d604c8155051a00cc30f8259080e04340518041083e0ba407a84dd11710a3617282590ba614ba071c0330c3e0cbc071827f066a0b8a071c2e504b20ce42e980e901c60a3219cc61f081607441a88393066b0ec404c432f88160b9412c801f13a20104086432b83222cca068c8510446020a062c3410b1100ce04c8033022607ea019c0330132044c0f7403385ca00cc1518062806700cc151832b014623ac4a187f480670344151832f0226155431280c50066146415183b70dc50cbe0f780d10546031417282a300c607ec195422f806205ba0f7c1f703de197a068c0d103f603b6089809881a30964575852f02aa082c10c82a305ca018c07180e9051a)) (q (ReplayFast.packedGroup 6 0x15c4bb82cf018607b403e89f504b6153c4eb8899007e0a541ca80dd147619dc0f781fb15f22cfc093403f8002275c54e8977139e234458e803f01a204fa02bc035002e059c00084c9123609f421c8066806b0264000801302ce005c01a805700d20454264855c80d3026420d818708b60fac480825b095a062410f815d14f6019c13e82dd09ce0c14061406797020b8a02bc035002e059c00982e50002132404680bf05c609f401d8971120218ac44e86128077106c04c40358132045400b801300020fac2648459059e00d42018295007602f438f88c9062a0f6421c80690ab900ee0098459006a061c01d862b11e203da01dc099022a1bea01ac98511a2061a009c0990992004c22a82af00020fac08886e50982121418b807f0c2e00d4115823b04ca163c44f857e806b18cc2c186448027004c00bc4c908f5004e04c841f002608144154013840a20d400082f7099202bc009807f018202f43a4879b006a0c7c41082cf102a005c02b856f118e09e413b8275108610cc1ab89451081004e04c841b106a00040f58111022a02bc3b880671042082416e827b01861d2406c808d0076004c3db80570ada24644a688450db2210c1ae86530c6e199c0bb807284130264464831505e210e412381ef03f62022033c09912ee0b3c0618067009a02b2102c4b10c2d07ce30e83430c4507b604c83eb08aa06320f5c0990c56045408881eb02060ff4115878483d7026408881150c5e193c47b807b0c7d0526381809881bf037c04c4125817e1fd2089c11303d60494406413f802a04fc0a441eb82260494160873e827f04fc0a5873483af1c9409687f483ab04144f38a4683a700843a182b11035072e3a08825059600845b4882683930c7418f880913c21e4a0e2c003137905063f681410e7902d63ce80b51059027e02688e880d3240404f838c80cf01a403388c8837f0d4437e40b1816209a20ddc2cb058a1d020dcc745104e0b1c41841b5910a21a415f8880835313840cb84c6817302e40d4871305961ada0d4c2c7058a1afa05cc0b90d7505fe11c86f8812b188c05580950c3901ae035828c82c30bac14741398616081209acaa70965044e09a881a813b030400d400988420274004829c814f0414053831481a307140fe40b98e1e0b2438c40a79192120453d406b80d60f7204ec42305020bd200dc01b1022209415e874280df18243b281ec80bf0264000806f05ca044c02f827b076618742fb8619066e13c40f981ff0b1e16442ca85930b62177c2b38565117a245426a83bd0776132c2358a870649017e04c82e500de132400083eb081a14dc07d809d0c4a0eb41a4876100be0bcc09c84eb11b211f41fb80d7053a0ba204ec32706f203440b0881880df026408880010132029c1f5840d04ba14dc07d809d07ba0d2c0b3817f04f62a1448885f7066e01bc08282e1151a07b2037c06f091611ac56884d7092e17445b78569017229820bfc167013a000404c80a70992103412e816102fe0ba43e484750502271a0bfca8d13e62bdc01289791371027604c80010992107c1e98b1707a6170c17980a7081a09740d486090eea05fc04e8af708ea0ba20bfc609081a0974564817e83530f4c2e182f3081a097437a89c5001e2a34026817f85d2037c23a40a7881a14dc07d83ad0ec206ec08885e5138a029a0b9c2fd104d05863b689ab14fd055608b80ab815604ee2ac80988157026408a813b0bee026408986290156184a09dc707013104d63a182ab1021049615a82a70e79038e15982a305520afc40d40498c6618b447b863c807f081c4b4403d863a0c7c3d34039845e0c5201bc30d09be0412010c021058e0ad440c40218e7e0ab43a0401b80360b1c160880e80371cf409a87408033153c36e401582ce1f6400c872f0042001e00380190e5e059c3ec8037007200ec3dc87cb0faa00543e889510fb6149c00d401580321cbc01c87cb00761f5423380370f72059c3ec85310a561f8447e87e2800f049400c872f02ce1f6401e87db007e1f8c29585230fa21f84003800101c61f4c167827b0fae1f544a681cb0b560e5c2b9831f002a1e3c0df80b700921d9a071c00105ee00f43ed81670fb200fc3f185230fc210ec00c872f04e6005c3eb80e3015e015c2b8856303b2132409d40e3800e059c3ec803f0fc614ac4e587d0800f038c3ea8001007a1f6c1678459007e0fac3eb87d302ce1f643f185230fc210ec09280190e5e04ec4a984c90fba0c4418a8007016a18943c780490315038e0b387d9007e1f8c29187e1007a1f6c3eb8a1b02a900fe01e87db08ae006439781670fb21b4401f87d10a6205143f087cb0876138c2168161059e03dc462809903ae07544d685d909ee038c25381b9067900fe01f81618faa00f43ed8173087a25c40b087d682e700640b382e2807f00f43ed812500321cbc0b387d9059e1f4c01f87e104f20d640b5c5a10b7a07aa01fc03d0fb60b3c04c86d90876115c30883e912f6299c0da84a6807b00640b387d908d614cc29387d10fc608d40b387d90a4e1f8c29687e108d6049400c87d502d60b9a010c2c70fad006e48187e2803305cc00c82dd0fb6059c3ec801b0a661f4200dc01b0f7205cc00c82d10faa0b743ed87d702ce1f640aa852d0fc2149c3f181d31269006e0b9801905a21f5416e87db089a04943eb81670fb2) (ReplayFast.packedGroup 6 0x4a038c9e700e20412092c16d003601fc01c815d092e0d942338125030d05b60dd816702d906ee023831a82db04140d887f482b310b40ac812a8037059c002806302da04140b6897702ce006a0b6c95b02d906e60b3800482db03f40b3816c836b03f4523418389c2060c31441a388860d920b6c1a3037103f6023899c81df03f4077877d02d906be0c8827d03b506a64b58104829b06a400a814b029a1d120d4c01516421cea089c2e30225068e0dd8743059220920cbc01703220a84216800b05e22b320c0c35501fd05f62128b1082ef043c31441758c1615720b8c7e9062904261a781088007041400182e880db030405f806c82df0c843cf4139863a0c8c3d040e38116068a05ac0b50e95034e02b810c817b0d544af406580e6034c1ff40518be6045a010c27d062900260b786bd0bf50016000803b000a002401285ed055e0b9400b8021136601440ed8065002601a4270848b0606293c10a83dd0696162431583fd017a079c4fb862b030e11a408184ff0456089a05ec009000a00942f6801305ca01940ed805109c2122c10a83030042293c1b089e3055e26cc4fb8187017a0ddc3d24065801200144be8005055e00844d98043008a004c034806503f614640f780b981f21892032c0050182005c26d831705e202840348009004a17b415782e50042014405c81a9032e07842108085051605c403280bd0fe502e626d8069000a030401089b3001224f40d2812900620cc430a409d84a60792042c1fd10da07ea028c1df00120014172802513ee00840098069017e061c315805100eb1954443863880a30c1c00280bf00421ecc1954021800a00240458021137e086c17288b306921b840ed8175013a0bb45b282f101c500860048005004a01440c080c100ea0a2c52784210142078c01040758116002400280510302076c00b88b306921b841ee830905e2004c270808500ea0522028c08b0012001401280511166018204ec08b1166009407f813901ca237a028c00500120094015828b04821084010402b86922d7a010c43102f500160048005018602744b0802b02ee0c1401084c505162d1c210842305d202e414e8943053201440ed838d00260abc03481a903f604ba0bbc003137a0ba2063c1d3039500860108009000a030c4b0817705d226ac06341778012001421e834102ee29e40c34177801200141a08021087a29e40bb87970c2d05de00280c3001200ac4de807f05ca0abc00980bd80d218ac08183070caa08a4325402180120014061808b0692008421e89bb05d900860ed82e90172257c0014005801202f40108a19009a03bc00188eb0d3a022c0ed80050ec20c0c063c4e10025001600280c681c7115c49f40218042031e3a18825018e0b2402688eb0371031e40d82b1104902760398017141d0026009809d001200be19980008013038c0828047017e030400080d9128610c415c8a271336097c1e983cd05e60e540048a53000a05f43cb84ef0ca5002600b88d906e6031c0074005861e188a001c003038a23aa001c1770536076c1a4808b00e602e41ee8009051200bc001800482ef23fc142820f050e108436d82e8821310b425a81088033022c1e9818b090a00641c9401d83b2167c00e400580e605dc05c80050a2903fe00b80ff115d05f60da8339058a0aec437413982fa0be409c419d81161f920a3c147104d06662318a53025d02660df8098831b201c04c40a7814e026203ac07501310606194809882fb2e1404c417b8dfa02620bbc2a5013105d60ba809882af055c04c4173938e02620aec261013104e63408098824f1b9c04c41158b160262088c6af013103664648098813716d404c408b8806026203dc3b3013101ce1f4809880d3154c04c4067880a026202bc407013101262ab8098807f107404c401787d60262009c629002e0c9c0098172802f02640888017007e18ac04c807b0c2500fe04c81150222005c30e80130c261a3423781f70c2e201404581fc802f026408a861d013200040098017022a04440b381d501821a7c05f805b09921c940f3833b007e07ec30981ff0b1e227c11e804903e6185a024c0010136061c2a7819701b603941fd8624807f026408a80170002004c088816703aa030434f872503ce08ac31581eb067e012200bc099083e00fc00b8099002604540f781fb021d005e04c803f002e016402b81eb13ba10143e6405781320004009803f0306005c05f81150992094c09983670aba026420288f11552091a01fc099002e016402d801300020fac264846110b223cc04d800f007e06341a28a8a807f005c02c88f300b6000442c809b001e066407e817d02f6118413e8191044a00fc0608034807f132445b8509033a004c0d7880a806b026423083eb0632099c21640178132004c00083eb020a0ba413f827d02ae119c468805312922db400b8035042623ca01ac09907d60d94216848502720c5a00bc09911a2055c009800107d6060c18683030186195c2eb81eb11e2233a009c09900020fac264803508aa00fc03f8013097e239413340138132004c01f8017000201fc13084c9080a096c569403f813200d400b80130002132401f818100ae101426c80bd062a09f45694057813200fc01a845500020fac26484bf11ca121405e8316807f0264264800102ce005c01a841b022a004c04d82e51436))) (q (q (ReplayFast.packedGroup 6 0x263c02b8023021a09545448207042203b434d8063001a00a401081fb05c209ec4938a3f0d4e1c92014c005003a00644c780230dea03b42ae4023803a018c00689d1135209fc18a80d907a6008c19a814905c2115c01587e88047007403180050032274413f89a901b20bc418a80ed001a2b140b382e100561b9421c85b30ab900761728005801a008c00e80690042010c00280950c550016002801d00d20064014404380f60352014c0750c550086029802a803b004c0aa4005801a00a40298167000a00ac00e8439004222644d4817a803b00744b889a912de0362015c47108e60152014c16700320034002889b005209c409d8049055e130c4ef89d1072e13fc01581770c520cdc0a3402b8c5617e410085fc800b00140314029801a0b8444d827d008600a405f8059008a279c13d801900b60f4c1a8802b014201b4241842d00ba0e5c03086b503661e0c0fa82b680c311a426d85e280bb11944c68b3f00c9016e045817b029204f44b28724808b02b407a842702921b2c2ae845d13c500a6021800d05c209f444d89d1072e05ec0508029093a05d2014c00d1136277c00c898f00520b82021c0c1022d00a64f380910051006602d804300320b6c0dc40198032016c021805d0156001413e84b503f602fc03f401980b6010c02e812913ce009400680190e4a011403082db04f609f425a84e109ee1624232812e80ff061c12981b680bb004c021c05b004a003403189df00ba2bbc16d827d030e010c25a8a770102189403f81608103061c13e8a77096a00341cb81e504a6173203fc09d0a3d01c63f7831d0fed01960fe81d680b7003400c802302ce0b8200cc01900a70b74011c1b900c5006600c801f0046061c224845b04a6067a011c04101b20f4c178842d08ae27f416f81490c4a23ec0b0401988720c54020896b008a061c4ff8043087205cc16f8473003226540b08624803f12d453b81ec803b25c41cb401b802a2d3c131814b0e7e0df43954011830e094c0c2821902b617841e4400d8036007c13e8011001a0074011801700a610b41788317034603f40ee81b511a203dc478855c80a7006c233801f01fa0044006801d0046291a00fc01b0022003400e8023003e117c233872501b20f3421082f104e21b54028c24703f5007e00d801101b20c54006801d0046110400f805105aa291a028c0d905e60f4c0828a8b0e4a09c42ae81fb03fa03741fc805b022d007e06c831511a203dc19a81cf003e1674097401f81b20cd40e781050ef20bcc1ec891711e2157409a80ed055e228c0d987730f4602cc30385db05dd007622c82cf02e10036008801b001a0b3c199400d8022006c00e827d001e0a4c233800c801f005c21682f10381003600d801d01fa008c354827b04fa004400683c10a42065a006c01b0276007407e8023029e07f45ae86a904f609f427b827f0b12118c14b800f001a0d54184805701e20214493874c801f053c5ae86a9001e007c01d8308803f07ec06680c9065a034200ec01b02760044011831509320d942c48b4b00e20a4c23180d905e6132417b82d50e4a1aac0fd81fd003a045c12a808511f600a41908771102a20ec059829e803b1fcc26480af048a054c032801d14a6204c29688168023064c0b3801f0022014c00d810504fa0c3427084b5118a075200fc01b0046004400f80510026006c008802300fe007c082830504fa150c0a68017148e055c4688467118a2db41b5865703a2045a00fc2d105aa007c060825680ff064c03f4051866a014203fc01100460772008c0530046006c4bb8459059e004402a843b087211cc0c6817305e60abc07682710106027c57d87470c52123c2fd82210169015600b80548023006c167845900a6008c00b801100ab10b420c849308ed004616982cf12ee11cc0088a6100262dba008c2d3087610e423982cf02e6226403f8977027e0bcc217801100aa07ea008c37905ee004400a8b4302d205041ac816b04ed01fe17988d101ee23140e7805500fa1574127811680ab03742ae40538046006c00b808100f20154058845905a6125c0b9889908320f6c1ec842d08e601fc468805301ee231450980dd0466157203fc2d3113225dc03f80cf04e204fa067c47300f202042ae80dd024501fe239807f015615740378116816301fc05880470f2902c602a807182ce041202ac0170036020403c80fd059a09f41678305005a008c028c8d1148d00b60458b0f052a06441e740238036005c02a802304fe279c016830500f201440458295079d014601189e7005a058c03f830d0036057403886a704fe09f40d88055016205644c2805102761acc02484c28163117c0c1405180a207ea016c02313ce006c13e80ad05260a5c01640ad802e10b424b8a5c805b008c00d815d00e209fc07e89cf14de112c4f386a7035a069c13f8017005a02844c9800f04e2033c0568117020e02c2056c01713260b9406188b1015900b64f386a700aa12840b2849d002600b41258050805b09ac0fd402380360574038812508420a4c14b802d02da122c364821501b20f4c1798167020a008c02e8a1d048a04b41728195019e12840e680f282db0c540b381a8824b006c092815d085a111418a8167035606a2092c0170249057600b8459059e10fc216812585e2106436480d880e3006c0b3816d00e2049413682d1043a) (ReplayFast.packedGroup 6 0x15c07d8007000600740b380090002278c24e80390c9a183c25b8711006601e412b877504fa257c016800a80130024000400b803a096400840098012059c00e825900160034008c0d30146004446888d704a100360b3801d020e039c00888d100190046007800700062664174400d81ce273c0c3400b801e000c08c800703f6002c562822305d204ac07b814e80170074034851903de07ec312825901a603e401a89848013003c0b3800700121c9c00581fb00021a7c006826f0e4900360078167000e000c00e810713a2226c01280f7062a136c0c3400b801e002402b8167004e1c9c01f800700062b9c0758aef113600040078aef004a0c4c0438031031626340cd40098002001c0b3810513ce000c587805701f6007413e81af04fe0314016895f002207ec0f7800f0035001e0078003003a11c42398191000e0b4c16782d70012013404488bf0116137426f802d0026096400580f7153622e410c820b007e01ac01980a68017007400380090112000c239847109be00b404582cf05a603ac1ca850b00560002004c003000e0b4c00e801305ae0964069823115ce03dc1214007801e045c007800d09be001c57780870001001e00184dd09be002c0fe801d01f611cc238819103f622ac0b38015001a005c0038021020e00fc000820d0c4a0cbc05b811c800f003c2fd8009037a0c740af8006802f003c0208aed0225002e0b38001003a003400c8179163e137c26e825900ae03ec001847308e2005c5028107085a1fe408d84e7001600e402083050225002e007800308e611c426f84dd003a003400c8179140a10b458f810701f609643fc811b0a16138c54e8015046e070c56e800a80331374006801d04b2015c001847308e201a445c8185002a26b400c81070602029428c80b8803300740fa81ef05fe0062006c167001a014c00e825901a626a4017400d803a096406980fb0226008c02789510b36238400e825901a6000c2398471034200a43fd81f5001900a600e824109ba00340c4878303e9008e26e81870039000e007801d00c6059c08b82590006008c089843d12b210a422d804b001e00740b38003022e096401180630226041c05180370c4a115c22d802904a207bc07c4037887a137c071839708ae00b2011ca0711d601340694003801e059c03182e90006008c0e3803588520012011c00f022e007412c806302ce0ba401a800303b604140698ae701d20e2c01181fb03320a7201aca230d3a034a018c00f00c602ec02382930f2a162418a402d87a60422014c1fb04aa021200ec0690c560074080861703d2026a013c00f00e60d240a1402380ae03fc141400d89ba256c006401f801e17da00ec01d027601a4315810303ee2c8c0f4862e803b003c048401b960a04842fd4013822e003e000800f055e1872007c00f0916004c034801b05ca18ac3098623047e10042c383e50aea186c2ee895d03ce289430b401b801e004c0dc806909160abc1728613003a13b431584010b0e14fc00d861b0bba2574093861712ce289200ec1b904f601ec00b83c50037059c00780c1006d004600b8993062e039410685130315003e007801300d218ac172861304920abc31180970c39003e0dc8013001e13840b3803b155a0044542818d04f61ac41e9802b09e6138c01380d7072a2982007c0130372003c03d801104f61374082400f895606e400980690c56005c15782e509ba059c3098a3914a20924514808d01b617d42b5801b0186264c18a824505a2026400281a50062003c0a9401b8372004c034862b002e030403b807d05d20414182827d005a0254312401996c62a9c0c24015943e279c089400f8026000408f800f07ae07c2008c1b900b207e2007c2650c39003600688470272214a006c03d02de212a005c01b0c490016006800502ce02ac007801501be044c174843d04fe006405788e308ee2b6c0058895003a22440fd801f13ce008c00880a901221ba2011c1fb00ae0954042877501c203ac0c0401f83f629f412a85f3111a021200cc00f002602ac00780190bfe1bbc30340198c5600140b3800d002a0ba4089843d001e02ac03388e308ee002c2138050802b003c23d800d000a059c065400f82ce0014006811305d2003c00a845709be0064063401d83fa218c09f4019822a05245a880a0802b0ba44ac8112801f00140b3800d05d211c4089843d001e0c1413f80df015613745a0801503fa00d200ac42d0b12005c26e803b091205642e78b5f167d002e0118019000a00340058015003e04cc09880ef008600a43144015800a003400e8461026203bc021801d13c2063c00a87290296200418f87fe80870b0c23f814c8053063c3f48747002a052c58c8800803f094c3fa813f0406061421f84571359002e00280290cda002c011800d003e0514038403583ea007a014c005001a00a456d843d02ce044a00fc7ff003e2002014c00b00460014006810b0c52043c0a88093063a20ea005c005001a037c471801d12e6044419a8859042e246c01a800b05861ab405e4023800a0034010816711c500863a48741063a1cfa00ec7f5142a04fa00cc1ef003200343ff8801003a007e18e8808803b200400687ff000a238c00e82d9003e10fc0e4813e803b20040e487f4803307bc002800d0ffe200418e880912e604dc48d87f4800b059c00c8005003a)) (q (ReplayFast.packedGroup 2 0x188a000c167001600340038001073e003c002862b0a0220ba002c00b00be188a000c00f002218ac055862500262b9c00081fb10ad000600480050001004e0008107033a0012008c0ab0a8e000a007c00f02a9003619b801e8007000c2ae400b800618a2004c00302f9001e0b38824800704ec0078117001e) (q (ReplayFast.packedGroup 1 0xc00780010016017c002851101561874311817f0c350016007800b001a1894037800104ba017c00281070239001600784ff01a6036c055861d011e) (ReplayFast.packedGroup 0 0x1670156))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17300 : (runProg 6 (evenMask 217) (s17300,get4 s17300 0) p17300).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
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
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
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
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h12 h14 h24 h62 h64 h76 h78 h80 h84 h88 h103 h104 h124 h126 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u17 := (R (R (R (R Z4049 u12 12) u14 14) u76 76) u78 78)
  have u81 := (R (R (R (R Z4050 u12 12) u14 14) u76 76) u78 78)
  have u33 := (R (R (R (R Z4051 u12 12) u14 14) u76 76) u78 78)
  have u97 := (R (R (R (R Z4052 u12 12) u14 14) u76 76) u78 78)
  have u20 := (R (R (R (R (R Z4905 u12 12) u14 14) u76 76) u78 78) u84 84)
  have u39 := (R (R (R (R (R Z4913 u12 12) u14 14) u76 76) u78 78) u103 103)
  have u60 := (R (R (R (R (R Z4918 u12 12) u14 14) u76 76) u78 78) u124 124)
  have good : Claims4 f s17300 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R Z7635 u24 24) u88 88) u104 104),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,(R u29 Z1470 29),(R u45 Z2398 45),(R (R Z4742 u12 12) u76 76)⟩,⟨⟨Z292,(R Z7800 u104 104),Z292,Z292⟩,Z1755,(R u113 Z2713 113),(R (R Z5047 u12 12) u76 76)⟩,⟨Z724,Z1948,(R u60 Z3005 60),(R Z6504 u104 104)⟩,⟨Z1194,Z2209,Z3540,Z7016⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z7656 u24 24) u88 88),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u93 Z1497 93),(R u113 Z2506 113),(R (R (R (R Z4912 u12 12) u14 14) u76 76) u78 78)⟩,⟨Z340,(R (R Z1817 u97 97) u103 103),(R Z2781 u126 126),Z5757⟩,⟨Z926,(R u39 Z1987 39),(R u60 Z3054 60),Z6656⟩,⟨Z1307,(R u60 Z2248 60),Z3637,(R Z7120 u104 104)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z7678 u24 24) u88 88),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u29 Z1565 29),(R u113 Z2553 113),(R (R Z4953 u12 12) u76 76)⟩,⟨(R u80 Z390 80),Z1833,(R Z2836 u103 103),Z6008⟩,⟨(R u20 Z992 20),Z2048,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R (R Z6821 u24 24) u88 88) u104 104)⟩,⟨Z1356,(R u109 Z2313 109),Z3759,(R (R Z7336 u24 24) u88 88)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z7721,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,(R (R Z1628 u24 24) u64 64),(R u113 Z2614 113),(R (R Z4993 u12 12) u76 76)⟩,⟨Z550,(R Z1865 u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z6454 u24 24) u88 88)⟩,⟨(R Z1119 u24 24),Z2170,(R u128 (R (R Z3316 u124 124) u126 126) 128),(R (R Z6889 u24 24) u88 88)⟩,⟨Z1410,(R u45 Z2331 45),Z3875,(R (R Z7509 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7639 u24 24) u88 88),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u93 Z1485 93),(R u109 Z2420 109),(R (R Z4753 u14 14) u78 78)⟩,⟨⟨(R Z298 u78 78),Z7820,(R Z298 u78 78),(R Z298 u78 78)⟩,(R Z1761 u97 97),Z2731,(R (R Z5093 u14 14) u78 78)⟩,⟨(R u80 Z757 80),Z1967,Z3038,(R Z6572 u104 104)⟩,⟨(R Z1198 u88 88),Z2229,Z3575,Z7024⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z7662 u24 24) u88 88) u104 104),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u29 Z1502 29),(R u113 Z2512 113),(R (R (R (R Z4917 u12 12) u14 14) u76 76) u78 78)⟩,⟨(R Z350 u103 103),Z1821,(R Z2786 u126 126),Z5974⟩,⟨(R (R Z931 u81 81) u84 84),(R u39 Z2001 39),(R u60 Z3061 60),(R (R Z6736 u24 24) u88 88)⟩,⟨Z1341,(R u60 Z2259 60),Z3647,Z7125⟩⟩,⟨⟨⟨(R u65 Z125 65),Z7698,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u29 Z1569 29),(R u113 Z2557 113),(R (R Z4959 u12 12) u76 76)⟩,⟨(R u65 Z441 65),Z1837,Z2840,(R (R Z6122 u24 24) u88 88)⟩,⟨(R u20 Z999 20),(R u109 Z2110 109),(R (R Z3234 u61 61) u64 64),(R (R Z6825 u24 24) u88 88)⟩,⟨Z1376,(R u109 Z2317 109),Z3823,Z7351⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z7745 u104 104),(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R (R Z1632 u16 16) u24 24) u64 64),Z2626,(R (R Z5007 u12 12) u76 76)⟩,⟨Z556,(R Z1869 u104 104),(R u113 Z2939 113),(R (R (R Z6462 u24 24) u88 88) u104 104)⟩,⟨Z1140,Z2178,Z3337,(R (R Z6971 u24 24) u88 88)⟩,⟨Z1414,(R u109 Z2356 109),Z3879,Z7562⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z7645 u24 24) u88 88),Z35,Z35⟩,(R u93 Z1489 93),(R Z2456 u64 64),Z4864⟩,⟨(R u39 Z309 39),(R Z1789 u33 33),(R u62 Z2754 62),(R (R Z5101 u14 14) u78 78)⟩,⟨(R u80 Z812 80),(R Z1971 u104 104),Z3044,(R Z6604 u104 104)⟩,⟨(R u29 Z1255 29),Z2236,Z3615,(R (R Z7095 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z7667 u24 24) u88 88),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u93 Z1527 93),(R u49 Z2525 49),(R (R Z4924 u12 12) u76 76)⟩,⟨Z354,Z1825,(R u39 Z2797 39),Z5986⟩,⟨Z979,(R u39 Z2036 39),(R u60 Z3068 60),Z6795⟩,⟨Z1347,Z2273,Z3680,Z7155⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z7706 u104 104),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u93 Z1583 93),(R u49 Z2589 49),(R (R Z4970 u12 12) u76 76)⟩,⟨Z459,Z1848,Z2852,(R (R Z6354 u24 24) u88 88)⟩,⟨(R u20 Z1009 20),(R u109 Z2122 109),Z3263,Z6841⟩,⟨Z1395,(R u109 Z2321 109),Z3831,(R (R Z7501 u24 24) u88 88)⟩⟩,⟨⟨⟨Z263,Z7756,Z263,Z263⟩,(R u128 (R u80 Z1651 80) 128),Z2660,(R (R Z5015 u12 12) u76 76)⟩,⟨(R Z560 u76 76),(R u109 Z1905 109),(R u62 (R u60 Z2959 60) 62),(R (R Z6470 u24 24) u88 88)⟩,⟨(R Z1145 u88 88),Z2183,Z3353,(R (R Z6978 u24 24) u88 88)⟩,⟨(R u20 Z1424 20),(R u45 (R u39 Z2384 39) 45),Z3884,(R (R (R Z7570 u24 24) u88 88) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R (R Z7652 u24 24) u88 88) u104 104),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u93 Z1493 93),(R (R Z2461 u16 16) u64 64),(R (R (R (R Z4908 u12 12) u14 14) u76 76) u78 78)⟩,⟨(R u39 Z320 39),(R (R Z1812 u97 97) u103 103),Z2772,Z5555⟩,⟨(R u80 (R (R Z825 u76 76) u78 78) 80),Z1975,(R Z3048 u124 124),Z6630⟩,⟨(R u93 Z1292 93),Z2240,Z3619,(R (R Z7112 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z7673 u24 24) u88 88),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u29 Z1554 29),(R u113 Z2549 113),(R (R Z4931 u12 12) u76 76)⟩,⟨(R (R Z379 u16 16) u24 24),Z1829,Z2822,(R Z6000 u104 104)⟩,⟨(R (R Z985 u81 81) u84 84),Z2044,(R u109 (R u93 Z3150 93) 109),Z6812⟩,⟨Z1352,(R (R Z2294 u76 76) u124 124),Z3725,(R (R Z7308 u24 24) u88 88)⟩⟩,⟨⟨⟨Z174,Z7712,Z174,Z174⟩,(R u93 Z1593 93),(R u113 Z2604 113),(R (R Z4980 u12 12) u76 76)⟩,⟨(R (R Z507 u76 76) u78 78),Z1858,Z2867,(R (R Z6404 u24 24) u88 88)⟩,⟨(R u93 Z1077 93),Z2150,(R u128 Z3310 128),Z6850⟩,⟨Z1406,(R u109 Z2325 109),Z3866,(R (R Z7505 u24 24) u88 88)⟩⟩,⟨⟨⟨Z283,Z7778,Z283,Z283⟩,(R Z1736 u33 33),(R (R Z2678 u84 84) u124 124),(R (R Z5028 u12 12) u76 76)⟩,⟨(R u45 (R u29 Z634 29) 45),Z1936,(R (R Z2994 u124 124) u126 126),(R (R Z6480 u24 24) u88 88)⟩,⟨Z1186,Z2189,Z3460,Z6990⟩,⟨Z1440,(R u45 Z2394 45),(R (R Z4734 u12 12) u76 76),(R (R Z7575 u24 24) u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7636 u24 24) u88 88),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u29 Z1474 29),(R u109 Z2409 109),(R (R Z4744 u12 12) u76 76)⟩,⟨⟨(R Z294 u78 78),(R Z7801 u104 104),(R Z294 u78 78),(R Z294 u78 78)⟩,Z1756,(R u113 Z2714 113),(R (R Z5058 u14 14) u78 78)⟩,⟨(R Z747 u16 16),Z1956,(R u60 Z3006 60),Z6528⟩,⟨(R Z1195 u88 88),Z2212,Z3542,Z7017⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z7658 u24 24) u88 88),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u93 Z1498 93),(R u113 Z2507 113),(R (R (R (R Z4914 u12 12) u14 14) u76 76) u78 78)⟩,⟨Z343,Z1818,(R Z2782 u126 126),Z5798⟩,⟨Z927,(R u39 Z1996 39),(R u60 Z3055 60),Z6680⟩,⟨Z1329,(R u60 Z2250 60),Z3641,Z7121⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z7682 u24 24) u88 88),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u29 Z1566 29),(R u113 Z2554 113),(R (R Z4954 u12 12) u76 76)⟩,⟨(R (R Z402 u88 88) u104 104),Z1834,(R Z2837 u103 103),Z6018⟩,⟨(R u20 Z993 20),Z2050,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z6822 u24 24) u88 88)⟩,⟨Z1357,(R u109 Z2314 109),Z3761,(R (R Z7341 u24 24) u88 88)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z7730,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,(R (R Z1629 u16 16) u64 64),(R u113 Z2615 113),(R (R Z4998 u12 12) u76 76)⟩,⟨Z551,(R Z1866 u104 104),(R u113 Z2921 113),(R (R Z6456 u24 24) u88 88)⟩,⟨Z1127,Z2174,Z3323,(R (R Z6920 u24 24) u88 88)⟩,⟨Z1411,(R u62 (R u45 Z2332 45) 62),Z3876,(R (R Z7510 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7641 u24 24) u88 88),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u93 Z1486 93),(R u109 Z2421 109),(R (R Z4758 u14 14) u78 78)⟩,⟨⟨(R Z299 u78 78),Z7821,(R Z299 u78 78),(R Z299 u78 78)⟩,(R Z1762 u97 97),Z2734,(R (R Z5095 u14 14) u78 78)⟩,⟨(R u80 Z759 80),Z1968,Z3041,Z6580⟩,⟨(R Z1199 u88 88),Z2230,Z3589,Z7025⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z7663 u24 24) u88 88) u104 104),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u62 (R u29 Z1504 29) 62),(R u113 Z2515 113),(R (R (R (R Z4920 u12 12) u14 14) u76 76) u78 78)⟩,⟨(R Z351 u103 103),Z1822,Z2787,Z5978⟩,⟨(R (R Z932 u81 81) u84 84),(R u39 Z2032 39),(R u60 Z3062 60),(R (R Z6767 u24 24) u88 88)⟩,⟨Z1343,(R Z2264 u12 12),Z3651,Z7138⟩⟩,⟨⟨⟨(R u65 Z126 65),Z7701,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u93 Z1580 93),(R u113 Z2558 113),(R (R Z4960 u12 12) u76 76)⟩,⟨(R u65 Z446 65),Z1838,Z2841,(R (R Z6124 u24 24) u88 88)⟩,⟨(R u20 Z1003 20),(R u109 Z2115 109),(R (R Z3235 u61 61) u64 64),(R (R Z6826 u24 24) u88 88)⟩,⟨Z1381,(R u109 Z2318 109),Z3827,(R (R Z7489 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z7748,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u80 Z1638 80),Z2628,(R (R Z5011 u12 12) u76 76)⟩,⟨Z557,(R Z1870 u104 104),Z2942,(R (R (R Z6464 u24 24) u88 88) u104 104)⟩,⟨(R Z1142 u88 88),Z2179,Z3339,(R (R Z6973 u24 24) u88 88)⟩,⟨(R u60 Z1417 60),(R u109 Z2357 109),Z3880,(R (R Z7567 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z7646 u24 24) u88 88),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u93 Z1490 93),(R (R Z2458 u16 16) u64 64),(R (R (R (R Z4904 u12 12) u14 14) u76 76) u78 78)⟩,⟨(R u39 Z310 39),Z1799,Z2763,(R (R Z5173 u14 14) u78 78)⟩,⟨(R u80 Z813 80),(R Z1972 u104 104),Z3045,(R Z6606 u104 104)⟩,⟨(R u93 Z1281 93),Z2237,Z3616,(R (R Z7107 u24 24) u88 88)⟩⟩,⟨⟨⟨Z87,(R (R Z7668 u24 24) u88 88),Z87,Z87⟩,(R u93 Z1528 93),(R u49 Z2528 49),(R (R Z4926 u12 12) u76 76)⟩,⟨Z357,Z1826,(R u39 Z2807 39),Z5992⟩,⟨Z980,(R u39 Z2038 39),(R u60 Z3072 60),Z6800⟩,⟨Z1348,Z2279,Z3684,Z7160⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z7708 u104 104),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u93 Z1590 93),(R u49 Z2591 49),(R (R Z4972 u12 12) u76 76)⟩,⟨Z495,Z1852,(R (R Z2864 u24 24) u64 64),(R (R Z6356 u24 24) u88 88)⟩,⟨(R u29 Z1044 29),(R u109 Z2128 109),(R u128 Z3298 128),Z6842⟩,⟨Z1396,(R u109 Z2322 109),Z3854,(R (R Z7502 u24 24) u88 88)⟩⟩,⟨⟨⟨Z266,(R Z7769 u104 104),Z266,Z266⟩,Z1712,Z2666,(R (R Z5022 u12 12) u76 76)⟩,⟨(R Z561 u76 76),(R u109 Z1906 109),Z2982,(R (R Z6472 u24 24) u88 88)⟩,⟨(R Z1147 u88 88),Z2184,Z3359,Z6985⟩,⟨(R u60 Z1426 60),(R u45 Z2385 45),Z3885,(R (R Z7571 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z7653 u24 24) u88 88),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u93 Z1494 93),(R u128 (R u80 Z2471 80) 128),(R (R (R (R Z4909 u12 12) u14 14) u76 76) u78 78)⟩,⟨Z329,(R (R Z1813 u97 97) u103 103),Z2773,Z5693⟩,⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R Z1976 u104 104),(R Z3049 u124 124),Z6636⟩,⟨(R u93 Z1293 93),Z2241,Z3632,(R (R Z7114 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z7674 u24 24) u88 88),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u29 Z1555 29),(R u113 Z2550 113),(R (R Z4933 u12 12) u76 76)⟩,⟨Z380,Z1830,Z2828,Z6002⟩,⟨(R (R Z986 u81 81) u84 84),Z2045,(R u109 (R u93 Z3151 93) 109),(R (R Z6818 u24 24) u88 88)⟩,⟨Z1353,(R u45 Z2297 45),Z3726,(R (R Z7332 u24 24) u88 88)⟩⟩,⟨⟨⟨Z180,Z7715,Z180,Z180⟩,(R u93 Z1594 93),(R u113 Z2605 113),(R (R Z4987 u12 12) u76 76)⟩,⟨Z512,Z1859,(R u128 Z2868 128),Z6426⟩,⟨(R u93 Z1082 93),Z2151,(R u128 (R (R Z3311 u124 124) u126 126) 128),(R Z6856 u104 104)⟩,⟨Z1407,(R u109 Z2326 109),Z3868,(R (R Z7506 u24 24) u88 88)⟩⟩,⟨⟨⟨Z285,Z7780,Z285,Z285⟩,Z1749,(R (R Z2679 u84 84) u124 124),(R (R Z5036 u12 12) u76 76)⟩,⟨(R u109 (R u93 Z660 93) 109),Z1937,(R (R Z2995 u124 124) u126 126),(R (R Z6484 u24 24) u88 88)⟩,⟨Z1187,Z2197,Z3464,Z6994⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R u45 Z2395 45),(R (R Z4736 u12 12) u76 76),Z7582⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7637 u24 24) u88 88),(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R u29 Z1483 29) u61 61),(R u109 Z2411 109),(R (R Z4746 u12 12) u76 76)⟩,⟨⟨(R Z295 u78 78),(R Z7805 u104 104),(R Z295 u78 78),(R Z295 u78 78)⟩,(R Z1759 u97 97),(R u113 Z2719 113),(R (R Z5069 u14 14) u78 78)⟩,⟨(R Z748 u16 16),Z1957,(R u60 Z3009 60),Z6536⟩,⟨(R Z1196 u88 88),Z2223,Z3564,Z7019⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z7660 u24 24) u88 88) u104 104),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u93 Z1499 93),(R u113 Z2508 113),(R (R (R (R Z4915 u12 12) u14 14) u76 76) u78 78)⟩,⟨(R Z348 u103 103),Z1819,(R Z2784 u126 126),Z5813⟩,⟨Z929,(R u39 Z1998 39),(R u60 Z3056 60),Z6704⟩,⟨Z1330,(R u60 Z2254 60),Z3642,Z7122⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7683 u24 24) u88 88),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u29 Z1567 29),(R u113 Z2555 113),(R (R Z4955 u12 12) u76 76)⟩,⟨(R u1 Z420 1),Z1835,(R Z2838 u103 103),(R (R Z6054 u24 24) u88 88)⟩,⟨(R u20 Z997 20),Z2056,(R u62 (R Z3183 u61 61) 62),(R (R Z6823 u24 24) u88 88)⟩,⟨Z1358,(R u109 Z2315 109),Z3762,Z7344⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z7741 u104 104),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),(R u113 Z2616 113),(R (R Z5003 u12 12) u76 76)⟩,⟨Z554,(R Z1867 u104 104),(R u113 Z2927 113),(R (R Z6458 u24 24) u88 88)⟩,⟨Z1128,Z2176,Z3333,Z6925⟩,⟨Z1412,(R u62 (R u45 Z2335 45) 62),Z3877,Z7516⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7643 u24 24) u88 88),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u93 Z1487 93),(R u109 Z2424 109),(R (R Z4761 u14 14) u78 78)⟩,⟨⟨Z300,Z7830,Z300,Z300⟩,Z1765,(R u62 Z2748 62),(R (R Z5097 u14 14) u78 78)⟩,⟨Z776,Z1969,Z3042,Z6586⟩,⟨Z1200,Z2232,Z3613,Z7034⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z7664 u24 24) u88 88) u104 104),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u62 (R u29 Z1507 29) 62),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z4922 u12 12) u76 76)⟩,⟨(R Z352 u103 103),Z1823,(R u39 Z2795 39),(R (R Z5982 u24 24) u88 88)⟩,⟨(R (R Z933 u81 81) u84 84),(R u39 Z2034 39),(R u60 Z3066 60),Z6793⟩,⟨Z1344,Z2269,Z3675,Z7152⟩⟩,⟨⟨⟨(R u65 Z127 65),Z7703,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u93 Z1581 93),(R u49 Z2578 49),(R (R Z4965 u12 12) u76 76)⟩,⟨(R u65 Z447 65),Z1846,Z2843,(R (R Z6246 u24 24) u88 88)⟩,⟨(R u20 Z1004 20),(R u109 Z2116 109),(R Z3237 u61 61),Z6833⟩,⟨Z1392,(R u109 Z2319 109),Z3829,Z7490⟩⟩,⟨⟨⟨Z244,Z7749,Z244,Z244⟩,(R u128 (R u80 Z1642 80) 128),(R u60 Z2645 60),(R (R Z5012 u12 12) u76 76)⟩,⟨Z558,Z1871,Z2946,(R (R Z6466 u24 24) u88 88)⟩,⟨(R Z1143 u88 88),Z2181,Z3351,(R (R (R Z6974 u24 24) u88 88) u104 104)⟩,⟨(R u60 Z1420 60),(R u109 Z2360 109),Z3881,(R (R Z7568 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z7648 u24 24) u88 88),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u93 Z1491 93),(R (R Z2459 u16 16) u64 64),(R (R (R (R Z4906 u12 12) u14 14) u76 76) u78 78)⟩,⟨Z314,Z1800,Z2764,Z5284⟩,⟨(R u80 Z823 80),(R Z1973 u104 104),(R Z3046 u124 124),(R Z6608 u104 104)⟩,⟨(R u93 Z1286 93),Z2238,Z3617,(R (R (R Z7110 u24 24) u88 88) u104 104)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z7669 u24 24) u88 88),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u93 Z1531 93),(R u49 Z2530 49),(R (R Z4928 u12 12) u76 76)⟩,⟨Z360,Z1827,Z2817,Z5996⟩,⟨(R (R Z983 u81 81) u84 84),(R u39 Z2039 39),(R (R u60 Z3074 60) u64 64),(R (R Z6806 u24 24) u88 88)⟩,⟨Z1349,(R (R Z2291 u76 76) u124 124),Z3691,(R (R Z7203 u24 24) u88 88)⟩⟩,⟨⟨⟨Z141,(R Z7709 u104 104),Z141,Z141⟩,(R u93 Z1591 93),(R u113 Z2602 113),(R (R Z4973 u12 12) u76 76)⟩,⟨Z505,Z1853,(R (R Z2865 u24 24) u64 64),Z6378⟩,⟨(R u93 Z1070 93),(R Z2133 u97 97),(R u128 Z3299 128),(R Z6848 u104 104)⟩,⟨Z1401,(R u109 Z2323 109),Z3860,(R (R Z7503 u24 24) u88 88)⟩⟩,⟨⟨⟨Z276,(R Z7770 u104 104),Z276,Z276⟩,(R Z1734 u33 33),(R Z2675 u124 124),(R (R Z5023 u12 12) u76 76)⟩,⟨(R Z562 u76 76),(R (R Z1920 u97 97) u103 103),Z2992,(R (R Z6474 u24 24) u88 88)⟩,⟨Z1167,Z2185,Z3397,Z6986⟩,⟨(R u60 (R u20 Z1428 20) 60),(R u45 Z2386 45),Z3886,(R (R Z7572 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z7654 u24 24) u88 88),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u93 Z1495 93),(R u128 (R u80 Z2477 80) 128),(R (R (R (R Z4910 u12 12) u14 14) u76 76) u78 78)⟩,⟨Z332,(R (R Z1814 u97 97) u103 103),Z2776,Z5701⟩,⟨(R u80 (R (R Z829 u76 76) u78 78) 80),(R u39 Z1983 39),(R Z3050 u124 124),Z6644⟩,⟨(R u93 Z1299 93),Z2242,Z3633,(R (R Z7115 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z7675 u24 24) u88 88),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u29 Z1556 29),(R u113 Z2551 113),(R (R Z4936 u12 12) u76 76)⟩,⟨(R u80 Z381 80),Z1831,Z2831,Z6004⟩,⟨(R Z988 u81 81),Z2046,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R Z6819 u24 24) u88 88)⟩,⟨Z1354,(R u45 Z2299 45),Z3729,(R (R Z7334 u24 24) u88 88)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z7716,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,(R u93 Z1595 93),(R u113 Z2612 113),(R (R Z4990 u12 12) u76 76)⟩,⟨Z531,Z1860,(R u128 Z2871 128),(R (R Z6450 u24 24) u88 88)⟩,⟨(R u93 Z1083 93),Z2152,(R u128 (R (R Z3312 u124 124) u126 126) 128),(R Z6857 u104 104)⟩,⟨Z1408,(R u109 Z2328 109),Z3873,(R (R Z7507 u24 24) u88 88)⟩⟩,⟨⟨⟨Z286,(R Z7797 u104 104),Z286,Z286⟩,Z1750,(R (R Z2680 u84 84) u124 124),(R (R Z5042 u12 12) u76 76)⟩,⟨(R u109 (R u93 Z663 93) 109),Z1940,(R (R Z2998 u124 124) u126 126),(R (R Z6486 u24 24) u88 88)⟩,⟨Z1192,Z2198,Z3465,(R Z7009 u104 104)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R u45 (R u39 Z2396 39) 45),(R (R Z4737 u12 12) u76 76),(R (R Z7633 u24 24) u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7638 u24 24) u88 88),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u93 Z1484 93),(R u109 Z2412 109),(R (R Z4747 u12 12) u76 76)⟩,⟨⟨(R Z297 u78 78),(R Z7806 u104 104),(R Z297 u78 78),(R Z297 u78 78)⟩,(R Z1760 u97 97),(R u113 Z2726 113),(R (R Z5090 u14 14) u78 78)⟩,⟨(R u80 Z755 80),Z1960,Z3037,(R Z6540 u104 104)⟩,⟨(R Z1197 u88 88),Z2225,Z3566,Z7020⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z7661 u24 24) u88 88) u104 104),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u29 Z1501 29),(R u113 Z2511 113),(R (R (R (R Z4916 u12 12) u14 14) u76 76) u78 78)⟩,⟨(R Z349 u103 103),Z1820,(R Z2785 u126 126),Z5856⟩,⟨(R (R Z930 u81 81) u84 84),(R u39 Z1999 39),(R u60 Z3060 60),(R (R Z6719 u24 24) u88 88)⟩,⟨Z1335,(R u60 Z2256 60),Z3644,Z7124⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z7697 u104 104),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u29 Z1568 29),(R u113 Z2556 113),(R (R Z4957 u12 12) u76 76)⟩,⟨(R u65 Z434 65),Z1836,(R Z2839 u103 103),(R (R Z6056 u24 24) u88 88)⟩,⟨(R u20 Z998 20),(R u45 Z2084 45),Z3211,(R (R Z6824 u24 24) u88 88)⟩,⟨Z1359,(R u109 Z2316 109),Z3763,Z7346⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z7742 u104 104),(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),(R u113 Z2617 113),(R (R Z5005 u12 12) u76 76)⟩,⟨Z555,Z1868,(R u113 Z2933 113),(R (R Z6460 u24 24) u88 88)⟩,⟨Z1139,Z2177,Z3335,(R (R Z6947 u24 24) u88 88)⟩,⟨Z1413,(R u62 (R u45 Z2337 45) 62),Z3878,Z7553⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R Z7644 u24 24) u88 88) u104 104),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,(R u93 Z1488 93),Z2435,Z4831⟩,⟨⟨Z308,Z7840,Z308,Z308⟩,(R u39 Z1770 39),(R u62 Z2749 62),(R (R Z5098 u14 14) u78 78)⟩,⟨(R u80 Z811 80),Z1970,Z3043,(R Z6602 u104 104)⟩,⟨Z1254,Z2235,Z3614,(R (R Z7083 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z7665 u24 24) u88 88) u104 104),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u62 (R u29 Z1509 29) 62),Z2522,(R (R Z4923 u12 12) u76 76)⟩,⟨Z353,Z1824,Z2796,(R (R Z5984 u24 24) u88 88)⟩,⟨Z936,(R u39 Z2035 39),(R u60 Z3067 60),(R (R Z6794 u24 24) u88 88)⟩,⟨Z1346,Z2270,Z3677,Z7154⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z7705 u104 104),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u93 Z1582 93),(R u49 Z2587 49),(R (R Z4968 u12 12) u76 76)⟩,⟨Z455,Z1847,Z2846,Z6350⟩,⟨(R u20 Z1005 20),(R u109 Z2121 109),(R u128 Z3242 128),(R Z6840 u104 104)⟩,⟨Z1394,(R u109 Z2320 109),Z3830,Z7495⟩⟩,⟨⟨⟨Z247,Z7751,Z247,Z247⟩,(R u128 Z1645 128),(R u60 (R u20 Z2646 20) 60),(R (R Z5014 u12 12) u76 76)⟩,⟨(R Z559 u76 76),(R u45 (R u39 Z1873 39) 45),(R u62 (R u60 Z2958 60) 62),(R (R Z6468 u24 24) u88 88)⟩,⟨(R Z1144 u88 88),Z2182,Z3352,(R (R Z6975 u24 24) u88 88)⟩,⟨(R u60 (R u20 Z1422 20) 60),(R u45 Z2383 45),Z3882,(R (R Z7569 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z7649 u24 24) u88 88),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u93 Z1492 93),(R (R Z2460 u16 16) u64 64),(R (R (R (R Z4907 u12 12) u14 14) u76 76) u78 78)⟩,⟨Z317,Z1801,Z2770,Z5436⟩,⟨(R u80 (R (R Z824 u76 76) u78 78) 80),(R Z1974 u104 104),(R Z3047 u124 124),(R Z6624 u104 104)⟩,⟨(R u93 Z1287 93),Z2239,Z3618,(R (R Z7111 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z7671 u24 24) u88 88),(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R Z1552 u78 78) u126 126),(R u49 Z2532 49),(R (R Z4930 u12 12) u76 76)⟩,⟨Z366,Z1828,Z2820,(R Z5998 u104 104)⟩,⟨(R (R Z984 u81 81) u84 84),(R u39 Z2040 39),(R u109 (R u93 Z3147 93) 109),Z6807⟩,⟨Z1350,(R (R Z2293 u76 76) u124 124),Z3716,(R (R Z7234 u24 24) u88 88)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z7710 u104 104),(R Z163 u12 12),(R Z163 u12 12)⟩,(R u93 Z1592 93),(R u113 Z2603 113),(R (R Z4979 u12 12) u76 76)⟩,⟨(R (R Z506 u76 76) u78 78),Z1854,(R (R Z2866 u24 24) u64 64),(R (R Z6402 u24 24) u88 88)⟩,⟨(R u93 Z1076 93),Z2136,(R u128 Z3300 128),Z6849⟩,⟨Z1404,(R u109 Z2324 109),Z3861,(R (R (R Z7504 u24 24) u88 88) u104 104)⟩⟩,⟨⟨⟨Z277,Z7776,Z277,Z277⟩,(R Z1735 u33 33),(R (R Z2676 u84 84) u124 124),(R (R Z5025 u12 12) u76 76)⟩,⟨(R Z563 u76 76),Z1924,(R (R Z2993 u124 124) u126 126),(R (R Z6476 u24 24) u88 88)⟩,⟨(R Z1172 u24 24),Z2187,Z3427,Z6989⟩,⟨(R u60 (R u20 Z1431 20) 60),(R u45 (R u39 Z2393 39) 45),(R (R (R (R Z4733 u12 12) u14 14) u76 76) u78 78),(R (R Z7574 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z7655 u24 24) u88 88),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u93 Z1496 93),(R u128 (R u80 Z2480 80) 128),(R (R (R (R Z4911 u12 12) u14 14) u76 76) u78 78)⟩,⟨Z334,(R Z1815 u97 97),Z2779,Z5754⟩,⟨Z883,(R u39 Z1984 39),Z3051,Z6648⟩,⟨(R Z1304 u81 81),(R u60 Z2245 60),Z3635,Z7119⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z7676 u24 24) u88 88),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u29 Z1557 29),(R u113 Z2552 113),(R (R Z4952 u12 12) u76 76)⟩,⟨(R u80 Z384 80),Z1832,(R Z2834 u103 103),Z6006⟩,⟨(R u20 Z991 20),Z2047,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z6820 u24 24) u88 88)⟩,⟨Z1355,(R u45 Z2303 45),Z3758,(R (R (R Z7335 u24 24) u88 88) u104 104)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z7720,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1606,(R u113 Z2613 113),(R (R Z4991 u12 12) u76 76)⟩,⟨(R Z536 u12 12),Z1864,(R u128 Z2877 128),(R (R Z6452 u24 24) u88 88)⟩,⟨Z1114,Z2165,(R u128 (R (R Z3313 u124 124) u126 126) 128),Z6863⟩,⟨Z1409,(R u45 Z2330 45),Z3874,(R (R Z7508 u24 24) u88 88)⟩⟩,⟨⟨⟨Z289,(R Z7798 u104 104),Z289,Z289⟩,Z1751,(R u113 Z2708 113),(R (R Z5043 u12 12) u76 76)⟩,⟨(R u109 (R u93 Z664 93) 109),Z1943,Z2999,(R (R Z6488 u24 24) u88 88)⟩,⟨Z1193,Z2199,Z3531,(R Z7011 u104 104)⟩,⟨(R u29 Z1468 29),(R u45 (R u39 Z2397 39) 45),(R (R Z4740 u12 12) u76 76),(R (R Z7634 u24 24) u88 88)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17300 ok17300)
