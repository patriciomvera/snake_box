import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s37328 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326259) (lf 91264834371622) (lf 57349)) (node (lf 61026184060967) (lf 1117004865827602499) (lf 61026184060967) (lf 61026184060967)) (node (lf 16309182611) (lf 9150593966940080570422) (lf 16309182611) (lf 16309182611)) (node (lf 17114718383) (lf 127553751547972) (lf 17114718383) (lf 17114718383))) (node (node (lf 1155085) (lf 3162467) (lf 1108004263508508752) (lf 1155085)) (node (lf 9002857884217955877012) (lf 8265060171711282511912) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728667) (lf 9298239989218691383372) (lf 1728667) (lf 1728667)) (node (lf 9298276040563618513076) (lf 747672308155727880) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5972860937) (lf 1008898686447255592) (lf 5972860937) (lf 5972860937)) (node (lf 4362575917) (lf 8855446056262632734764) (lf 4362575917) (lf 4362575917)) (node (lf 1876069) (lf 1130494775330652172) (lf 1876069) (lf 1876069)) (node (lf 9445854497302812360920) (lf 738668407435853838) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 8486322021408760414342) (lf 1135006073083625524) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535120437257) (lf 7896026217641687826484) (lf 44535120437257) (lf 44535120437257)) (node (lf 9150634525732254580904) (lf 140747891458070) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3350935) (lf 140747555078166) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3350935) (lf 1153055656166457382) (lf 872488965)) (node (lf 1071961176664260774) (lf 1080987063388209219) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 103367511432038939215151126) (lf 8265060184905422045248) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13577312605488242360368) (lf 138004279394384) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1215997189164187654) (lf 3244399) (lf 9076861061328427384936) (lf 1215997189164187654)) (node (lf 16577454263) (lf 7527055302971760164908) (lf 16577454263) (lf 16577454263)) (node (lf 16980353229) (lf 9298240000213807661152) (lf 16980353229) (lf 16980353229)) (node (lf 136905775538359) (lf 1062924286098538504) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 157236471513102) (lf 918828887084392492) (lf 157236471513102) (lf 157236471513102)) (node (lf 4362592311) (lf 8855247898978539700270) (lf 4362592311) (lf 4362592311)) (node (lf 16443547813) (lf 1130537656284774412) (lf 16443547813) (lf 16443547813)) (node (lf 139104664527037) (lf 1044913185855504398) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10920940892388331913224) (lf 1135007169977540662) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 127557845983368) (lf 8855337974269622157364) (lf 127557845983368) (lf 127557845983368)) (node (lf 62129722466349) (lf 1071946881670430756) (lf 62129722466349) (lf 62129722466349)) (node (lf 3162383) (lf 1153051257046138902) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074183301) (lf 3539273) (lf 140751984590896) (lf 11074183301)) (node (lf 11216124835161333678120) (lf 1144050653250650179) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 8120901719) (lf 9372062987713613070400) (lf 8120901719) (lf 8120901719)) (node (lf 16577896691) (lf 1130534362850115672) (lf 16577896691) (lf 16577896691))) (node (node (lf 10134659219) (lf 3424633) (lf 10134659219) (lf 10134659219)) (node (lf 16711590057) (lf 7896026213243641315372) (lf 16711590057) (lf 16711590057)) (node (lf 12986944728738600517712) (lf 1130485978969063432) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9372063017957968232630) (lf 6051207673089068548108) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 55528357437477) (lf 819750793317302307) (lf 55528357437477) (lf 55528357437477)) (node (lf 1581121) (lf 8855301942174068244526) (lf 1581121) (lf 1581121)) (node (lf 2023655) (lf 1130531059349127182) (lf 2023655) (lf 2023655)) (node (lf 141304359002361) (lf 1153012774004375572) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 11745468587) (lf 1116998271643877440) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114947084) (lf 9150593965840568942644) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127590605) (lf 1130531060959739942) (lf 139104127590605) (lf 139104127590605)) (node (lf 3408159) (lf 1107975676205858852) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1237127) (lf 3539287) (lf 130849266335812) (lf 1237127)) (node (lf 64325524299813) (lf 8264952085320225423400) (lf 64325524299813) (lf 64325524299813)) (node (lf 778333) (lf 9371954905720602493000) (lf 778333) (lf 778333)) (node (lf 13724936103172250566708) (lf 1130537662861443182) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 188423) (lf 3473791) (lf 188423) (lf 188423)) (node (lf 1548467) (lf 8265042159511796252716) (lf 1548467) (lf 1548467)) (node (lf 843843) (lf 1130533257969762312) (lf 843843) (lf 843843)) (node (lf 136905775554793) (lf 972854491232206860) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 30239724216359) (lf 864790095440904244) (lf 30239724216359) (lf 30239724216359)) (node (lf 11953940561512800755778) (lf 8265105211006091182126) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 136905372803303) (lf 1062934734143586324) (lf 136905372803303) (lf 136905372803303)) (node (lf 141303956250849) (lf 738672805482364950) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 90673421238059478307651596) (lf 1117002669690388552) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62127843418185) (lf 8855337975369133785142) (lf 62127843418185) (lf 62127843418185)) (node (lf 13503521126143666995246) (lf 127553751547952) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3375401) (lf 8707836070477622345764) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 548875) (lf 3473717) (lf 972868784883367974) (lf 548875)) (node (lf 61026049810447) (lf 1144026463994478659) (lf 61026049810447) (lf 61026049810447)) (node (lf 14832836757) (lf 9298239977124063477814) (lf 14832836757) (lf 14832836757)) (node (lf 62129856946257) (lf 130852286480452) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5167751181) (lf 3342691) (lf 1108013059601662032) (lf 5167751181)) (node (lf 65424633258007) (lf 8265105207707556298792) (lf 65424633258007) (lf 65424633258007)) (node (lf 1810525) (lf 9372081008709192351820) (lf 1810525) (lf 1810525)) (node (lf 69827109511271) (lf 1153012773199069192) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 153937533648904) (lf 1116985077504344104) (lf 153937533648904) (lf 153937533648904)) (node (lf 499765) (lf 9150666019036560490540) (lf 499765) (lf 499765)) (node (lf 7047258149) (lf 137998105083916) (lf 7047258149) (lf 7047258149)) (node (lf 2072827) (lf 8560027918612425900046) (lf 2072827) (lf 2072827))) (node (node (lf 22542605918217) (lf 1144013269854871604) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333810761) (lf 9371765743541136310324) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449976939) (lf 90170355744804) (lf 7449976939) (lf 7449976939)) (node (lf 3514795) (lf 1071939182068793366) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409392645) (lf 3473729) (lf 129749620391984) (lf 1409392645)) (node (lf 26941189365801) (lf 1135030262339436640) (lf 26941189365801) (lf 26941189365801)) (node (lf 16577667287) (lf 9371864829330008408128) (lf 16577667287) (lf 16577667287)) (node (lf 141303419363561) (lf 138004682096720) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1171591) (lf 3457393) (lf 1153056760375722092) (lf 1171591)) (node (lf 100617327796375) (lf 9297942734051098345516) (lf 100617327796375) (lf 100617327796375)) (node (lf 794719) (lf 9372081019704308629600) (lf 794719) (lf 794719)) (node (lf 136905775440087) (lf 8560262102494514708488) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1335331) (lf 1008900880973791267) (lf 1335331) (lf 1335331)) (node (lf 4228309039) (lf 7084369475098456277038) (lf 4228309039) (lf 4228309039)) (node (lf 7986815079) (lf 698140415144149006) (lf 7986815079) (lf 7986815079)) (node (lf 9445872513899808129212) (lf 8560262105793049591822) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 11342766217) (lf 900825483422752832) (lf 11342766217) (lf 11342766217)) (node (lf 1925323) (lf 7896125296833490157620) (lf 1925323) (lf 1925323)) (node (lf 139104396091627) (lf 1130538757407031332) (lf 139104396091627) (lf 139104396091627)) (node (lf 3326223) (lf 747687703466000420) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1543577607) (lf 3178833) (lf 140753058463792) (lf 1543577607)) (node (lf 3691405331) (lf 6715389554328785485864) (lf 3691405331) (lf 3691405331)) (node (lf 8120901705) (lf 8855355999663247949896) (lf 8120901705) (lf 8120901705)) (node (lf 9224480056519836713138) (lf 1062977065811017832) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7748434236364146507923) (lf 3219847) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136352328237224) (lf 9297978762848117375020) (lf 136352328237224) (lf 136352328237224)) (node (lf 1585320401323098192) (lf 1130494775062216712) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 2039929) (lf 738667309266403340) (lf 2039929) (lf 2039929))) (node (node (lf 99517413531813) (lf 900815593925050414) (lf 99517413531813) (lf 99517413531813)) (node (lf 1441187619047702576) (lf 7527172397661583638574) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 66528037642343) (lf 1130534357884059662) (lf 66528037642343) (lf 66528037642343)) (node (lf 141304358969585) (lf 140747420860436) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 15772016811) (lf 1144019869408149568) (lf 15772016811) (lf 15772016811)) (node (lf 120960038027404) (lf 9372026952319524274228) (lf 120960038027404) (lf 120960038027404)) (node (lf 9298240007368016167116) (lf 1130534359494672422) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3522847) (lf 1044925280483311652) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4899282953) (lf 3440987) (lf 1062968266563715140) (lf 4899282953)) (node (lf 11363716799950764785684) (lf 8855301938875533361192) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 12765696389844770111562) (lf 9298276015816687157320) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 16980549875) (lf 140754334695542) (lf 16980549875) (lf 16980549875))) (node (node (lf 3691175955) (lf 774711505823563816) (lf 3691175955) (lf 3691175955)) (node (lf 1564843) (lf 9371846803936382615596) (lf 1564843) (lf 1564843)) (node (lf 106994141370981130044981282) (lf 1130537656016338952) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 136905775456473) (lf 140746884251660) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 88859811084653856798556166) (lf 918833290969448500) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11953940561512599404548) (lf 9371909855430677545006) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 136905372803301) (lf 747682760361295894) (lf 136905372803301) (lf 136905372803301)) (node (lf 9482770506747171700960) (lf 8560027923010472411158) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 103915460010125) (lf 1144024267454660680) (lf 103915460010125) (lf 103915460010125)) (node (lf 1513262256791060552) (lf 7896125297933001785398) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 140203907735783) (lf 130852286480432) (lf 140203907735783) (lf 140203907735783)) (node (lf 3391789) (lf 1153049058962374692) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 140748629082150) (lf 1335429)) (node (lf 91277957943850287122169894) (lf 1117010363385823267) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1098999269854691476) (lf 7527172407557188288576) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 62129856716849) (lf 135250333057092) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11610988677) (lf 3309929) (lf 140753326932048) (lf 11610988677)) (node (lf 11437512784544503578662) (lf 8855446054063609479208) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8389369933) (lf 9371954913417183887446) (lf 8389369933) (lf 8389369933)) (node (lf 69826975260759) (lf 1044909887320358920) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 156134677839884) (lf 810742494416699427) (lf 156134677839884) (lf 156134677839884)) (node (lf 1024061) (lf 9372062976718496792620) (lf 1024061) (lf 1024061)) (node (lf 7852564549) (lf 1130522263121756172) (lf 7852564549) (lf 7852564549)) (node (lf 2072701) (lf 1153012773601722382) (lf 2072701) (lf 2072701))) (node (node (lf 57727112241161) (lf 918834384642424867) (lf 57727112241161) (lf 57727112241161)) (node (lf 12101532535098593321028) (lf 8265006135112823734324) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 16040943819) (lf 90170356006948) (lf 16040943819) (lf 16040943819)) (node (lf 3211529) (lf 1062931982679932950) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630683653) (lf 3178821) (lf 129749620490288) (lf 4630683653)) (node (lf 62125695688745) (lf 1117024659922944112) (lf 62125695688745) (lf 62125695688745)) (node (lf 16577716439) (lf 9371909865326282195008) (lf 16577716439) (lf 16577716439)) (node (lf 132507124990184) (lf 138005219033168) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 9597722761) (lf 3309941) (lf 9597722761) (lf 9597722761)) (node (lf 12953510069) (lf 7527082324569524437036) (lf 12953510069) (lf 12953510069)) (node (lf 15101321431) (lf 9372081032898448162936) (lf 15101321431) (lf 15101321431)) (node (lf 140204310421687) (lf 1153049057083326472) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 417827) (lf 1116987273641295907) (lf 417827) (lf 417827)) (node (lf 8523341871) (lf 8264961095818015064110) (lf 8523341871) (lf 8523341871)) (node (lf 7986798631) (lf 85221681004558) (lf 7986798631) (lf 7986798631)) (node (lf 14093884496544365527102) (lf 675621311187435540) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 15637749925) (lf 963875879145439267) (lf 15637749925) (lf 15637749925)) (node (lf 59928551710733) (lf 9298077846437966217268) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127639725) (lf 137999849750566) (lf 139104127639725) (lf 139104127639725)) (node (lf 3522841) (lf 1153012775078117412) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2617434119) (lf 3162451) (lf 1099009158747635760) (lf 2617434119)) (node (lf 12148170899) (lf 8855211866882985787432) (lf 12148170899) (lf 12148170899)) (node (lf 16711885015) (lf 8265105225299742343240) (lf 16711885015) (lf 16711885015)) (node (lf 68727329415221) (lf 140754334580840) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 172037) (lf 3441021) (lf 172037) (lf 172037)) (node (lf 499755) (lf 7896071249239915102252) (lf 499755) (lf 499755)) (node (lf 17248821469) (lf 137997836648456) (lf 17248821469) (lf 17248821469)) (node (lf 66528306077785) (lf 8781388846397831544844) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 99517413499013) (lf 963865988708352046) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581245) (lf 9150485876150976970798) (lf 1581245) (lf 1581245)) (node (lf 62129453998121) (lf 747682760227078164) (lf 62129453998121) (lf 62129453998121)) (node (lf 141304358904001) (lf 1044916484390387732) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 59926403964941) (lf 918844280247222339) (lf 59926403964941) (lf 59926403964941)) (node (lf 1958091) (lf 7527136373262611120182) (lf 1958091) (lf 1958091)) (node (lf 9298226494919463764140) (lf 1130538757541249062) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3309861) (lf 972867685371740196) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11342520453) (lf 3318163) (lf 1108013059601662020) (lf 11342520453)) (node (lf 134702322573477) (lf 7527172394363048755240) (lf 134702322573477) (lf 134702322573477)) (node (lf 2056413) (lf 9150548943038434689100) (lf 2056413) (lf 2056413)) (node (lf 16980582645) (lf 666607517010395144) (lf 16980582645) (lf 16980582645))) (node (node (lf 100065692762246) (lf 864783498371137576) (lf 100065692762246) (lf 100065692762246)) (node (lf 1466523) (lf 9150503889449974857772) (lf 1466523) (lf 1466523)) (node (lf 1876131) (lf 140754333794312) (lf 1876131) (lf 1876131)) (node (lf 17249018101) (lf 9076861010750892507148) (lf 17249018101) (lf 17249018101))) (node (node (lf 96218610196615) (lf 963869282075697204) (lf 96218610196615) (lf 96218610196615)) (node (lf 15503909065) (lf 9371954891426951331886) (lf 15503909065) (lf 15503909065)) (node (lf 128108474212521) (lf 137998776172566) (lf 128108474212521) (lf 128108474212521)) (node (lf 9482761497348356702400) (lf 747680004737122326) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 846771849111306380) (lf 963882476215304259) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12396716473473078755400) (lf 9298077847537477845046) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 140203907735727) (lf 138005219033136) (lf 140203907735727) (lf 140203907735727)) (node (lf 3359023) (lf 9076897052742051069988) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335435) (lf 3391803) (lf 1153049059096592422) (lf 1335435)) (node (lf 131403384971407) (lf 1135024762163740739) (lf 131403384971407) (lf 131403384971407)) (node (lf 1761367) (lf 9150485886046581620800) (lf 1761367) (lf 1761367)) (node (lf 62129454063665) (lf 17181925444) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 918828891447050372) (lf 3309933) (lf 8707908156658962727000) (lf 918828891447050372)) (node (lf 12282388647) (lf 9298239969427482083368) (lf 12282388647) (lf 12282388647)) (node (lf 15101305037) (lf 9298276023513268551766) (lf 15101305037) (lf 15101305037)) (node (lf 69826975031351) (lf 1044909887320522760) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1279072875734794252) (lf 864785690951942188) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 12685058221) (lf 7379508373079091216430) (lf 12685058221) (lf 12685058221)) (node (lf 16443580645) (lf 1130533258238197772) (lf 16443580645) (lf 16443580645)) (node (lf 114852565098911132447113276) (lf 972855590743736334) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 57727649128457) (lf 1008906383028650038) (lf 57727649128457) (lf 57727649128457)) (node (lf 15638143177) (lf 9371810779537410097204) (lf 15638143177) (lf 15638143177)) (node (lf 62129722712141) (lf 1044925283906158628) (lf 62129722712141) (lf 62129722712141)) (node (lf 3178765) (lf 8560262110191096102934) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000343173) (lf 3293509) (lf 17180524592) (lf 10000343173)) (node (lf 62126769446957) (lf 1144046255204073539) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526963769431) (lf 9150666030031676768320) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986913395) (lf 1130531064315183192) (lf 7986913395) (lf 7986913395))) (node (node (lf 9530605704) (lf 3277175) (lf 9530605704) (lf 9530605704)) (node (lf 16711688375) (lf 9150395803058917769260) (lf 16711688375) (lf 16711688375)) (node (lf 17114587351) (lf 698136016694919176) (lf 17114587351) (lf 17114587351)) (node (lf 140204310192311) (lf 6051171644292049518604) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1466531) (lf 1144008874291871788) (lf 1466531) (lf 1466531)) (node (lf 17114341567) (lf 9371765740242601426990) (lf 17114341567) (lf 17114341567)) (node (lf 15638257831) (lf 85221681266702) (lf 15638257831) (lf 15638257831)) (node (lf 9445881521099734106302) (lf 738671707312914452) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1400875) (lf 1008911876090257472) (lf 1400875) (lf 1400875)) (node (lf 59929625468997) (lf 9150548929844295155764) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507057823917) (lf 137999850012710) (lf 132507057823917) (lf 132507057823917)) (node (lf 3473693) (lf 1044925280483147812) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1122439) (lf 3359063) (lf 140753998102576) (lf 1122439)) (node (lf 8929043885775664726162) (lf 7527055300772736909352) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16711950553) (lf 9371909869724328706120) (lf 16711950553) (lf 16711950553)) (node (lf 68727329300533) (lf 1108015261108060268) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12147925125) (lf 3359103) (lf 12147925125) (lf 12147925125)) (node (lf 1007679) (lf 9298023798844391161900) (lf 1007679) (lf 1007679)) (node (lf 876645) (lf 1130522262853320712) (lf 876645) (lf 876645)) (node (lf 13872496543863466164312) (lf 76971183210508) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 8412490009117514285188) (lf 1116988376039227438) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 565315) (lf 8855355985369596788782) (lf 565315) (lf 565315)) (node (lf 108807456308923179341512744) (lf 137998641954836) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 141304224751809) (lf 8707836061681529323540) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 59926403915789) (lf 1008916274136809507) (lf 59926403915789) (lf 59926403915789)) (node (lf 1826959) (lf 9371810780636921724982) (lf 1826959) (lf 1826959)) (node (lf 62129856897071) (lf 10402529328) (lf 62129856897071) (lf 62129856897071)) (node (lf 3227943) (lf 1098968476817162276) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1138699) (lf 3473761) (lf 140753461166148) (lf 1138699)) (node (lf 12148056213) (lf 9150485872852442087464) (lf 12148056213) (lf 12148056213)) (node (lf 2056415) (lf 9150593979034708475980) (lf 2056415) (lf 2056415)) (node (lf 16980549861) (lf 1153003977105915912) (lf 16980549861) (lf 16980549861))) (node (node (lf 117659959222406) (lf 918826693899681832) (lf 117659959222406) (lf 117659959222406)) (node (lf 2056347) (lf 8855401020266358947884) (lf 2056347) (lf 2056347)) (node (lf 1990891) (lf 698140415009931276) (lf 1990891) (lf 1990891)) (node (lf 141303956185305) (lf 675618012652552206) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 127005875364007) (lf 1080962877555081268) (lf 127005875364007) (lf 127005875364007)) (node (lf 126458200129670) (lf 9372062977818008420398) (lf 126458200129670) (lf 126458200129670)) (node (lf 136904835670185) (lf 1044920335768289302) (lf 136904835670185) (lf 136904835670185)) (node (lf 3227907) (lf 82468741185558) (lf 3227907) (lf 3227907))) (node (node (lf 8707709974640019669132) (lf 1080976071694614604) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1990867) (lf 9150548930943806783542) (lf 1990867) (lf 1990867)) (node (lf 16040943791) (lf 8255045700) (lf 16040943791) (lf 16040943791)) (node (lf 3178801) (lf 972868784883105830) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 286725) (lf 3375413) (lf 972868784883269670) (lf 286725)) (node (lf 61026184060943) (lf 1135019267223158860) (lf 61026184060943) (lf 61026184060943)) (node (lf 16443449555) (lf 9298167919530025418806) (lf 16443449555) (lf 16443449555)) (node (lf 9372026984762366017710) (lf 138004279394372) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5167489035) (lf 3195235) (lf 140751984590928) (lf 5167489035)) (node (lf 1499191) (lf 8855355982071061905448) (lf 1499191) (lf 1499191)) (node (lf 2056395) (lf 9372026965513663807564) (lf 2056395) (lf 2056395)) (node (lf 2023543) (lf 747672309497905160) (lf 2023543) (lf 2023543))) (node (node (lf 153933104447496) (lf 1008898681950724136) (lf 153933104447496) (lf 153933104447496)) (node (lf 532541) (lf 9150593961442522431532) (lf 532541) (lf 532541)) (node (lf 7315726437) (lf 85221546786828) (lf 7315726437) (lf 7315726437)) (node (lf 2056315) (lf 738668408778031118) (lf 2056315) (lf 2056315))) (node (node (lf 8486322024707295297670) (lf 1135006070465912884) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745221) (lf 8264961099116549947444) (lf 57730333745221) (lf 57730333745221)) (node (lf 9150666052579047833768) (lf 140754333909014) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3449251) (lf 82468741349398) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409359877) (lf 3375425) (lf 5369266224) (lf 1409359877)) (node (lf 1071952929991475342) (lf 1117015860944044067) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12618104422856315822102) (lf 8855355995265201438784) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 13577312604388730732592) (lf 129752774836304) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 11745222795) (lf 3285391) (lf 1153051262549065832) (lf 11745222795)) (node (lf 12282290327) (lf 8264925065921484406828) (lf 12282290327) (lf 12282290327)) (node (lf 1826911) (lf 9372026976508780085344) (lf 1826911) (lf 1826911)) (node (lf 140204444672231) (lf 1071931485487497224) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1288081174635397134) (lf 963864884028997667) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 4362592303) (lf 9150395804158429397038) (lf 4362592303) (lf 4362592303)) (node (lf 1099008067021611172) (lf 1107970729880502284) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 9445872513900345131228) (lf 1062927584633421838) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 11342766245) (lf 1144014371850010678) (lf 11342766245) (lf 11342766245)) (node (lf 1663051) (lf 9150485879449511854132) (lf 1663051) (lf 1663051)) (node (lf 68726792429645) (lf 1130534359360454692) (lf 68726792429645) (lf 68726792429645)) (node (lf 3211535) (lf 1153052356557783062) (lf 3211535) (lf 3211535)))) (node (node (node (lf 738671712145571973) (lf 3391821) (lf 1062977062656868400) (lf 738671712145571973)) (node (lf 11216124835161333661736) (lf 1144052854756982908) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 66526963769417) (lf 9372081002112122585152) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577880275) (lf 1130537661385048152) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161191059) (lf 3449251) (lf 14161191059) (lf 14161191059)) (node (lf 16711688361) (lf 8264961094718503436332) (lf 16711688361) (lf 16711688361)) (node (lf 1585320401457348696) (lf 738675560167014408) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9150697582724241866934) (lf 1153003977374351372) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 88255274378863047984037892) (lf 819750800632234030) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441187619047702576) (lf 9150449847353957941294) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16577781927) (lf 1062934733740933134) (lf 16577781927) (lf 16577781927)) (node (lf 141304359002353) (lf 81369229557780) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 11611234443) (lf 1116998268757762112) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939107644646129676) (lf 9298167918430513791028) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127590573) (lf 1062940781927301158) (lf 139104127590573) (lf 139104127590573)) (node (lf 3440927) (lf 140748494602276) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1368199) (lf 3211609) (lf 135247849717828) (lf 1368199)) (node (lf 64324987297813) (lf 8264961092519480180776) (lf 64324987297813) (lf 64324987297813)) (node (lf 761939) (lf 9150666034429723279432) (lf 761939) (lf 761939)) (node (lf 139104933028083) (lf 1108016360619688046) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 450583) (lf 3506559) (lf 450583) (lf 450583)) (node (lf 1548459) (lf 8855337969871575646252) (lf 1548459) (lf 1548459)) (node (lf 942187) (lf 1071941932593037320) (lf 942187) (lf 942187)) (node (lf 16712130805) (lf 1044912086343876620) (lf 16712130805) (lf 16712130805))) (node (node (lf 56628003282983) (lf 864790088998453300) (lf 56628003282983) (lf 56628003282983)) (node (lf 11953832472922519257092) (lf 8855401021365870575662) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 132506789404873) (lf 1071941933398343700) (lf 132506789404873) (lf 132506789404873)) (node (lf 141303956250817) (lf 738672806824542230) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 90673421238057828838834188) (lf 1117002666804314179) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62128917192781) (lf 9150485880549023481910) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735787) (lf 138004279394352) (lf 140203907735787) (lf 140203907735787)) (node (lf 3457321) (lf 8707908128071660404772) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506485) (lf 1044926379995037734) (lf 77978150488493595035746308)) (node (lf 34637770711055) (lf 1008923970718318659) (lf 34637770711055) (lf 34637770711055)) (node (lf 16443449493) (lf 9372026953419035902006) (lf 16443449493) (lf 16443449493)) (node (lf 62129856946225) (lf 138004682096708) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9887797121270128132100) (lf 3178857) (lf 140753058463824) (lf 9887797121270128132100)) (node (lf 65425170161703) (lf 8855401018067335692328) (lf 65425170161703) (lf 65425170161703)) (node (lf 6510321741) (lf 8855446079352376918102) (lf 6510321741) (lf 6510321741)) (node (lf 69827109511255) (lf 74771354484744) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 153937533632520) (lf 1134999476013858856) (lf 153937533632520) (lf 153937533632520)) (node (lf 8389107765) (lf 9298239971626505338924) (lf 8389107765) (lf 8389107765)) (node (lf 7852630117) (lf 85221547048972) (lf 7852630117) (lf 7852630117)) (node (lf 2089211) (lf 8781388847497343172622) (lf 2089211) (lf 2089211))) (node (node (lf 57727112241189) (lf 864791194952532022) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933703852041) (lf 7379562419573154644020) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040960235) (lf 137999715532836) (lf 16040960235) (lf 16040960235)) (node (lf 3547567) (lf 140747555242006) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 3506497) (lf 17180426288) (lf 2483134469)) (node (lf 35737416622125) (lf 1135030259721961539) (lf 35737416622125) (lf 35737416622125)) (node (lf 14564384919) (lf 8855401031261475225664) (lf 14564384919) (lf 14564384919)) (node (lf 141303419347177) (lf 134150821412944) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1433743) (lf 3482023) (lf 1433743) (lf 1433743)) (node (lf 135801968418967) (lf 9371729710346070769708) (lf 135801968418967) (lf 135801968418967)) (node (lf 8523604055) (lf 9298276037806919712880) (lf 8523604055) (lf 8523604055)) (node (lf 136905775440055) (lf 8707836055084459556872) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 303139) (lf 1008900885470511148) (lf 303139) (lf 303139)) (node (lf 516151) (lf 7379517380278345973806) (lf 516151) (lf 516151)) (node (lf 7047274535) (lf 738675560569667598) (lf 7047274535) (lf 7047274535)) (node (lf 9335178535360133824700) (lf 9076861011850404134926) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15637749927) (lf 918839882200645667) (lf 15637749927) (lf 15637749927)) (node (lf 1663115) (lf 8265060178308352278580) (lf 1663115) (lf 1663115)) (node (lf 132507057873101) (lf 140748495478820) (lf 132507057873101) (lf 132507057873101)) (node (lf 3375385) (lf 7969741127546529169444) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2617319431) (lf 3211601) (lf 1071986461069115440) (lf 2617319431)) (node (lf 7717969971) (lf 7379472340983537303592) (lf 7717969971) (lf 7717969971)) (node (lf 12691900407449987498056) (lf 9150503904843137646664) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2007157) (lf 1130533264412213352) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 3375485) (lf 1220629) (lf 1220629)) (node (lf 136352328220840) (lf 9371765739143089799212) (lf 136352328220840) (lf 136352328220840)) (node (lf 15101321433) (lf 85221278351368) (lf 15101321433) (lf 15101321433)) (node (lf 66528440393833) (lf 738667310071709708) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 95119098552453) (lf 900815587818102830) (lf 95119098552453) (lf 95119098552453)) (node (lf 175926223028272) (lf 7896107279136445759534) (lf 175926223028272) (lf 175926223028272)) (node (lf 66527500738633) (lf 1107970730014720014) (lf 66527500738633) (lf 66527500738633)) (node (lf 141304358969569) (lf 81369229721620) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 1417261) (lf 1144019866924638272) (lf 1417261) (lf 1417261)) (node (lf 1062970472097464460) (lf 9372062981116543303732) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9298240007368016167084) (lf 1098969578946330662) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3178789) (lf 1071946878650187812) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9740205152082650513412) (lf 3473755) (lf 1071975465952673860) (lf 9740205152082650513412)) (node (lf 11363716799950764670996) (lf 9150449844055423057960) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1827037) (lf 9372062992111659581512) (lf 1827037) (lf 1827037)) (node (lf 139104664576181) (lf 1152998479547695112) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5838921751) (lf 783718705078321192) (lf 5838921751) (lf 5838921751)) (node (lf 1564827) (lf 7896125292435443646508) (lf 1564827) (lf 1564827)) (node (lf 1892581) (lf 1107970729612066824) (lf 1892581) (lf 1892581)) (node (lf 16712130793) (lf 8560262104693537964044) (lf 16712130793) (lf 16712130793))) (node (node (lf 88859811120682653817520134) (lf 918833285130903604) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1761481) (lf 8855446057362144362542) (lf 1761481) (lf 1761481)) (node (lf 132506789388489) (lf 85222217875478) (lf 132506789388489) (lf 132506789388489)) (node (lf 9482770506747171700928) (lf 8781388851895389683734) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 130304812884133) (lf 1144024264971190339) (lf 130304812884133) (lf 130304812884133)) (node (lf 1513271052884082760) (lf 8265060179407863906358) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 16175194343) (lf 138004682096688) (lf 16175194343) (lf 16175194343)) (node (lf 3440941) (lf 9076861023945032040484) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1138823) (lf 3473719) (lf 8560262118987189125158) (lf 1138823)) (node (lf 91277957943850287122169870) (lf 1117010366271782998) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134154915823764) (lf 7896107289032050409536) (lf 134154915823764) (lf 134154915823764)) (node (lf 62129722695761) (lf 138005219033156) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13758472325) (lf 3342697) (lf 1108016358136594512) (lf 13758472325)) (node (lf 11437512784544503578646) (lf 9150593959243499175976) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 761933) (lf 9150666042126304673878) (lf 761933) (lf 761933)) (node (lf 69826975260727) (lf 140746615554056) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 156136825323532) (lf 810742501865848876) (lf 156136825323532) (lf 156136825323532)) (node (lf 12953559221) (lf 9372080991117006307372) (lf 12953559221) (lf 12953559221)) (node (lf 7852564517) (lf 1044920335097200652) (lf 7852564517) (lf 7852564517)) (node (lf 14020088513050675347516) (lf 78070694674446) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 26940786647049) (lf 918834384642531382) (lf 26940786647049) (lf 26940786647049)) (node (lf 12101460473106039078920) (lf 8855301945472603127860) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16040943787) (lf 137999715794980) (lf 16040943787) (lf 16040943787)) (node (lf 3227913) (lf 1071939182068891670) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630814725) (lf 3195205) (lf 130849266335792) (lf 4630814725)) (node (lf 62126769446959) (lf 1117024657037197379) (lf 62126769446959) (lf 62126769446959)) (node (lf 16577650839) (lf 8855446067257749012544) (lf 16577650839) (lf 16577650839)) (node (lf 140753663541484) (lf 17181139024) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1171597) (lf 3162487) (lf 1171597) (lf 1171597)) (node (lf 12282405033) (lf 7896017206044386557996) (lf 12282405033) (lf 12282405033)) (node (lf 1843423) (lf 10402881584) (lf 1843423) (lf 1843423)) (node (lf 135805995245751) (lf 9076861008551869251592) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1351843) (lf 1116987276527599660) (lf 1351843) (lf 1351843)) (node (lf 1040447) (lf 8855256906177794457646) (lf 1040447) (lf 1040447)) (node (lf 16040927463) (lf 137998239137806) (lf 16040927463) (lf 16040927463)) (node (lf 115457101795695841518534718) (lf 7969669061156398088212) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 128104447385737) (lf 963875884313002048) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928820162629) (lf 9371864822732938641460) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307900154029) (lf 91269867536422) (lf 130307900154029) (lf 130307900154029)) (node (lf 3375389) (lf 90164517273636) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9597689991) (lf 3195219) (lf 1108016358136594480) (lf 9597689991)) (node (lf 16308936883) (lf 9297933724652820332584) (lf 16308936883) (lf 16308936883)) (node (lf 123709622509769) (lf 8855401035659521736776) (lf 123709622509769) (lf 123709622509769)) (node (lf 68727597867109) (lf 1071986464089030764) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 434197) (lf 3473789) (lf 434197) (lf 434197)) (node (lf 1007677) (lf 8265006130714777223212) (lf 1007677) (lf 1007677)) (node (lf 17248821465) (lf 85221278613512) (lf 17248821465) (lf 17248821465)) (node (lf 13872496543863466164312) (lf 9076536751577721241612) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 125906229502117) (lf 963865983540813870) (lf 125906229502117) (lf 125906229502117)) (node (lf 17248559293) (lf 9298059828740921819182) (lf 17248559293) (lf 17248559293)) (node (lf 66527500509225) (lf 85222083657748) (lf 66527500509225) (lf 66527500509225)) (node (lf 141304358772929) (lf 1062930883168305172) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 26941055082509) (lf 963880277192015907) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663119) (lf 7896071254737473241142) (lf 1663119) (lf 1663119)) (node (lf 9298240007367613317292) (lf 140754334040102) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3326245) (lf 1044925280483409956) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13490004101) (lf 3375457) (lf 140753058463812) (lf 13490004101)) (node (lf 12685058213) (lf 7896107275837910876200) (lf 12685058213) (lf 12685058213)) (node (lf 1810587) (lf 9298122895628379537484) (lf 1810587) (lf 1810587)) (node (lf 139104933028021) (lf 6124994647185017716744) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 117657878806662) (lf 864783491928686632) (lf 117657878806662) (lf 117657878806662)) (node (lf 2056371) (lf 9298077842039919706156) (lf 2056371) (lf 2056371)) (node (lf 1925351) (lf 698136016963354636) (lf 1925351) (lf 1925351)) (node (lf 136905641238745) (lf 6051198666989325418510) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 127005338443943) (lf 1008905279020367907) (lf 127005338443943) (lf 127005338443943)) (node (lf 15503794311) (lf 9150666020136072118318) (lf 15503794311) (lf 15503794311)) (node (lf 136905372803273) (lf 85222218137622) (lf 136905372803273) (lf 136905372803273)) (node (lf 3162371) (lf 7969741119849947774998) (lf 3162371) (lf 3162371))) (node (node (lf 1062952877763674276) (lf 1008918473160097827) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1728595) (lf 9371864823832450269238) (lf 1728595) (lf 1728595)) (node (lf 16175194287) (lf 17181138992) (lf 16175194287) (lf 16175194287)) (node (lf 3408175) (lf 1153055656032239652) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1335443) (lf 3440955) (lf 9076861025044543668262) (lf 1335443)) (node (lf 131404458746023) (lf 1144031964036055126) (lf 131404458746023) (lf 131404458746023)) (node (lf 65426915254295) (lf 9298059838636526469184) (lf 65426915254295) (lf 65426915254295)) (node (lf 13577312605488510992464) (lf 118757658394704) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1171471) (lf 3342701) (lf 1153049062452035672) (lf 1171471)) (node (lf 16577388723) (lf 6641611587432091074604) (lf 16577388723) (lf 16577388723)) (node (lf 16980386013) (lf 9372062999808240975958) (lf 16980386013) (lf 16980386013)) (node (lf 113038991888536552793096246) (lf 140746615717896) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 157234323701774) (lf 900814494413422636) (lf 157234323701774) (lf 157234323701774)) (node (lf 16980091061) (lf 7527082325669036064814) (lf 16980091061) (lf 16980091061)) (node (lf 15638241445) (lf 1071941932861472780) (lf 15638241445) (lf 15638241445)) (node (lf 141304224719085) (lf 1044913185855406094) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10920688686960707141640) (lf 1008906378532118582) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 14564270217) (lf 7527172400960118521908) (lf 14564270217) (lf 14564270217)) (node (lf 68726792478797) (lf 1130531060825522212) (lf 68726792478797) (lf 68726792478797)) (node (lf 3195149) (lf 1153040261929697302) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074084997) (lf 3342661) (lf 1044953867785797680) (lf 11074084997)) (node (lf 62126769446953) (lf 1135043456478969976) (lf 62126769446953) (lf 62126769446953)) (node (lf 6510288983) (lf 9298239982621621616704) (lf 6510288983) (lf 6510288983)) (node (lf 7852679251) (lf 1062968269717995608) (lf 7852679251) (lf 7852679251))) (node (node (lf 1543675923) (lf 3342711) (lf 1543675923) (lf 1543675923)) (node (lf 16711606441) (lf 9297969755648862617644) (lf 16711606441) (lf 16711606441)) (node (lf 2089183) (lf 1130481580922486792) (lf 2089183) (lf 2089183)) (node (lf 135805189939383) (lf 6051198665889813790732) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1351717) (lf 1144008871808360492) (lf 1351717) (lf 1351717)) (node (lf 12819292335) (lf 7379562416274619760686) (lf 12819292335) (lf 12819292335)) (node (lf 16577847527) (lf 137998239399950) (lf 16577847527) (lf 16577847527)) (node (lf 9445881521099733975230) (lf 738671708118220820) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3154485291) (lf 1080969474624847936) (lf 3154485291) (lf 3154485291)) (node (lf 59928551661581) (lf 9298122882434240004148) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091597) (lf 972868789379727398) (lf 139104396091597) (lf 139104396091597)) (node (lf 3490077) (lf 1062939679261065252) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208351879) (lf 3408215) (lf 118753162035268) (lf 11208351879)) (node (lf 1482805) (lf 7895990182247599030312) (lf 1482805) (lf 1482805)) (node (lf 16711885001) (lf 8855446071655795523656) (lf 16711885001) (lf 16711885001)) (node (lf 13724936103172250681444) (lf 1130538762238869612) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 98966046916740) (lf 3383707) (lf 98966046916740) (lf 98966046916740)) (node (lf 417835) (lf 9371810775139363586092) (lf 417835) (lf 417835)) (node (lf 942181) (lf 1044920334828765192) (lf 942181) (lf 942181)) (node (lf 1693419988264484952) (lf 972854491232108556) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 8412526037914533249156) (lf 1135002774548742190) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 614467) (lf 9150503890549486485550) (lf 614467) (lf 614467)) (node (lf 108807751456828358694338600) (lf 85222083919892) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 141304224686305) (lf 1153049057888632852) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 90671650296583557193433100) (lf 1008916278633300040) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1958031) (lf 7527172402059630149686) (lf 1958031) (lf 1958031)) (node (lf 69826572574767) (lf 16844980272) (lf 69826572574767) (lf 69826572574767)) (node (lf 3260711) (lf 1107975676206120996) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1006739467) (lf 3490145) (lf 1044953867785797712) (lf 1006739467)) (node (lf 16443154597) (lf 9298059825442386935848) (lf 16443154597) (lf 16443154597)) (node (lf 1826971) (lf 9298167931624653324364) (lf 1826971) (lf 1826971)) (node (lf 139104664461493) (lf 738665108900970504) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1543675913) (lf 918826688061136936) (lf 1543675913) (lf 1543675913)) (node (lf 9224227824150015983770) (lf 9150548925446248644652) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925283) (lf 738675560435449868) (lf 1925283) (lf 1925283)) (node (lf 17249018089) (lf 8781325797102559870990) (lf 17249018089) (lf 17249018089))) (node (node (lf 6715398561535624495238) (lf 1080962874132160564) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1646665) (lf 9372080992216517935150) (lf 1646665) (lf 1646665)) (node (lf 9150666052579048063176) (lf 1130531059885998102) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3293443) (lf 1044917583901753366) (lf 3293443) (lf 3293443))) (node (node (lf 1062952877763625100) (lf 1080976068271767619) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1728659) (lf 9298122883533751631926) (lf 1728659) (lf 1728659)) (node (lf 17114718439) (lf 16844980292) (lf 17114718439) (lf 17114718439)) (node (lf 3244337) (lf 1044926379994775590) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 286727) (lf 3391797) (lf 1044926379994939430) (lf 286727)) (node (lf 25841409253391) (lf 1135019264605519939) (lf 25841409253391) (lf 25841409253391)) (node (lf 14564352149) (lf 9371954895824997842998) (lf 14564352149) (lf 14564352149)) (node (lf 1974385) (lf 129752774836292) (lf 1974385) (lf 1974385))) (node (node (lf 3020005381) (lf 3260771) (lf 1062977062656868432) (lf 3020005381)) (node (lf 30239992635415) (lf 9298077839840896450600) (lf 30239992635415) (lf 30239992635415)) (node (lf 1663131) (lf 9298276018015710412876) (lf 1663131) (lf 1663131)) (node (lf 69827109511283) (lf 747672310303211528) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1261056275651919880) (lf 1080956277062172707) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 8389140541) (lf 9298167914032467279916) (lf 8389140541) (lf 8389140541)) (node (lf 7852597349) (lf 137998104920076) (lf 7852597349) (lf 7852597349)) (node (lf 1024123) (lf 738668409583337486) (lf 1024123) (lf 1024123))) (node (node (lf 1384489) (lf 1144013269854748707) (lf 1384489) (lf 1384489)) (node (lf 48933166948361) (lf 9150404814656219037748) (lf 48933166948361) (lf 48933166948361)) (node (lf 9150666052578913616040) (lf 747687708499165220) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3457285) (lf 972859988790247446) (lf 3457285) (lf 3457285)))) (node (node (node (lf 2483101701) (lf 3408193) (lf 118753161936944) (lf 2483101701)) (node (lf 1071961176664260750) (lf 1117015863829921888) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14564384979) (lf 9150503900445091135552) (lf 14564384979) (lf 14564384979)) (node (lf 132507192107241) (lf 138004547862608) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1171595) (lf 3309935) (lf 9076870070726705397868) (lf 1171595)) (node (lf 16577388711) (lf 8855220876281263800364) (lf 16577388711) (lf 16577388711)) (node (lf 6510338135) (lf 9298276029010826690656) (lf 6510338135) (lf 6510338135)) (node (lf 140204444672215) (lf 1098953083654373384) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1843393) (lf 963864889196724268) (lf 1843393) (lf 1843393)) (node (lf 532543) (lf 9297969756748374245422) (lf 532543) (lf 532543)) (node (lf 1892455) (lf 1130538755796418572) (lf 1892455) (lf 1892455)) (node (lf 9445872513900345131196) (lf 1071934784022380558) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 92919941079177) (lf 1144014369366499382) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679563) (lf 9298059832039456702516) (lf 1679563) (lf 1679563)) (node (lf 68726792233005) (lf 1130537657895387172) (lf 68726792233005) (lf 68726792233005)) (node (lf 3244303) (lf 747687701318516772) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1105927) (lf 3457357) (lf 1071984262045827120) (lf 1105927)) (node (lf 1466419) (lf 1144052852273938499) (lf 1466419) (lf 1466419)) (node (lf 6510288969) (lf 7896125307828606435400) (lf 6510288969) (lf 6510288969)) (node (lf 16577880243) (lf 1130538760896692312) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013723795) (lf 3539321) (lf 12013723795) (lf 12013723795)) (node (lf 136352328237236) (lf 8855256905078282829868) (lf 136352328237236) (lf 136352328237236)) (node (lf 1585320401457348688) (lf 1130493675550572552) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9372063017957162926262) (lf 6125057699778824273932) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 88255274414891845003001860) (lf 864786796906020910) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1441187619047702576) (lf 9298023799943902789678) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892519) (lf 1130533258372415502) (lf 1892519) (lf 1892519)) (node (lf 141304359002337) (lf 1062930883168043028) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 15772000427) (lf 1135012670153392192) (lf 15772000427) (lf 15772000427)) (node (lf 130305886871693) (lf 9371954894725486215220) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307497500845) (lf 1130533259983028262) (lf 130307497500845) (lf 130307497500845)) (node (lf 3473695) (lf 90165322743844) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1122313) (lf 3359067) (lf 17180524612) (lf 1122313)) (node (lf 11363464594523139899412) (lf 7527136365566029725736) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1007709) (lf 9298239987019668127816) (lf 1007709) (lf 1007709)) (node (lf 16712114419) (lf 140754334629998) (lf 16712114419) (lf 16712114419))) (node (node (lf 712727) (lf 3539327) (lf 712727) (lf 712727)) (node (lf 1548443) (lf 9150485875051465343020) (lf 1548443) (lf 1548443)) (node (lf 876579) (lf 1130534357481406472) (lf 876579) (lf 876579)) (node (lf 141303956300009) (lf 1062926485121794060) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 88858040197222780681601030) (lf 900818886352986164) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681079912863791333380) (lf 9150548926545760272430) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132506789404841) (lf 738675561106538518) (lf 132506789404841) (lf 132506789404841)) (node (lf 141303956119745) (lf 738672807629848598) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 90673421238059478307602444) (lf 1135017068199903304) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 62128917192777) (lf 9298059833138968330294) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194347) (lf 129752774836272) (lf 16175194347) (lf 16175194347)) (node (lf 3244331) (lf 8781695104366632828964) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1106053) (lf 3359031) (lf 1062940778772955174) (lf 1106053)) (node (lf 61026049777679) (lf 1080981569252753494) (lf 61026049777679) (lf 61026049777679)) (node (lf 134155184308434) (lf 9372062982216054931510) (lf 134155184308434) (lf 134155184308434)) (node (lf 62129856913489) (lf 134150821412932) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11610988683) (lf 3211625) (lf 1071986461069115472) (lf 11610988683)) (node (lf 65424633159703) (lf 9150548923247225389096) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389402717) (lf 9150593984532266614870) (lf 8389402717) (lf 8389402717)) (node (lf 69827109511223) (lf 74772159791112) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1269907) (lf 1144006675268616232) (lf 1269907) (lf 1269907)) (node (lf 499757) (lf 9372026947921477763116) (lf 499757) (lf 499757)) (node (lf 7315693637) (lf 137998105182220) (lf 7315693637) (lf 7315693637)) (node (lf 2056435) (lf 9076536752677232869390) (lf 2056435) (lf 2056435))) (node (node (lf 26940786663433) (lf 900819991971561526) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729796874249) (lf 7527136372163099492404) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726091) (lf 90170355908644) (lf 15906726091) (lf 15906726091)) (node (lf 3383707) (lf 972859988790345750) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630618117) (lf 3522881) (lf 118753162035248) (lf 4630618117)) (node (lf 62125695688749) (lf 1144037461594194016) (lf 62125695688749) (lf 62125695688749)) (node (lf 16577650899) (lf 9150548936441364922432) (lf 16577650899) (lf 16577650899)) (node (lf 1153054011731837160) (lf 138005084799056) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11745222795) (lf 3195253) (lf 11745222795) (lf 11745222795)) (node (lf 135801968320663) (lf 6715425585324827770924) (lf 135801968320663) (lf 135801968320663)) (node (lf 778327) (lf 9372063014101892137072) (lf 778327) (lf 778327)) (node (lf 136905775308983) (lf 8781623031379431981064) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 319523) (lf 1008900880973979692) (lf 319523) (lf 319523)) (node (lf 8523341879) (lf 7527091332868290822190) (lf 8523341879) (lf 8523341879)) (node (lf 7986864231) (lf 747682759824424974) (lf 7986864231) (lf 7986864231)) (node (lf 2089087) (lf 1153052356020912142) (lf 2089087) (lf 2089087))) (node (node (lf 128104447402121) (lf 918839888039215168) (lf 128104447402121) (lf 128104447402121)) (node (lf 15772246155) (lf 8855355988668131672116) (lf 15772246155) (lf 15772246155)) (node (lf 132507057873069) (lf 140754334023716) (lf 132507057873069) (lf 132507057873069)) (node (lf 3408153) (lf 8560036937906308562980) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1543626759) (lf 3244369) (lf 1108015258624950320) (lf 1543626759)) (node (lf 92487031301390908245950482) (lf 7527046293573482151976) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15101272279) (lf 9298077857433082495048) (lf 15101272279) (lf 15101272279)) (node (lf 68727597867123) (lf 1071984265065775208) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 172051) (lf 3391869) (lf 172051) (lf 172051)) (node (lf 516157) (lf 7379562415175108132908) (lf 516157) (lf 516157)) (node (lf 17248821471) (lf 137997836484616) (lf 17248821471) (lf 17248821471)) (node (lf 66528440393817) (lf 7969732107153134878732) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 125905692598437) (lf 918829992434565166) (lf 125905692598437) (lf 125905692598437)) (node (lf 175926223011888) (lf 8265042160611307880494) (lf 175926223011888) (lf 175926223011888)) (node (lf 66528037642313) (lf 738675560972320788) (lf 66528037642313) (lf 66528037642313)) (node (lf 141304358969537) (lf 1044916484390289428) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 26941055131685) (lf 918844280247222307) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062970472097464460) (lf 9372080995515052818484) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8855504637150434525356) (lf 1130537658029604902) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3195173) (lf 1107975676206022692) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11342520455) (lf 3490139) (lf 140751984590916) (lf 11342520455)) (node (lf 12148170917) (lf 9298023796645367906344) (lf 12148170917) (lf 12148170917)) (node (lf 1810643) (lf 9372081006510169096264) (lf 1810643) (lf 1810643)) (node (lf 16443662517) (lf 639585919246123016) (lf 16443662517) (lf 16443662517))) (node (node (lf 118209782145171) (lf 810740302842593320) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056383) (lf 8265060173910305767468) (lf 2056383) (lf 2056383)) (node (lf 1925349) (lf 1130538755527983112) (lf 1925349) (lf 1925349)) (node (lf 16712130777) (lf 8707836057283482812428) (lf 16712130777) (lf 16712130777))) (node (node (lf 88859811120685952352403462) (lf 963869282075574307) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1892553) (lf 9150593962542034059310) (lf 1892553) (lf 1892553)) (node (lf 132506789388457) (lf 137998776008726) (lf 132506789388457) (lf 132506789388457)) (node (lf 9482770506747171569856) (lf 9076536757075279380502) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 130303739076749) (lf 963882476215304227) (lf 130303739076749) (lf 130303739076749)) (node (lf 1513271053890756684) (lf 8855355989767643299894) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 132507192058031) (lf 138005084799024) (lf 132507192058031) (lf 132507192058031)) (node (lf 3457325) (lf 1153051257985663012) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204359) (lf 3506487) (lf 8781623047872106397734) (lf 1204359)) (node (lf 96218744414351) (lf 1117010363385823299) (lf 96218744414351) (lf 96218744414351)) (node (lf 134155184259220) (lf 8265042170506912530496) (lf 134155184259220) (lf 134155184259220)) (node (lf 62129722695729) (lf 17181139012) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13758734477) (lf 3195245) (lf 140753461166160) (lf 13758734477)) (node (lf 11437512780695877238806) (lf 9298167911833444024360) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1024093) (lf 9298239994716249522262) (lf 1024093) (lf 1024093)) (node (lf 69826975162455) (lf 74772159954952) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 156136825651220) (lf 819749701120606252) (lf 156136825651220) (lf 156136825651220)) (node (lf 12953559213) (lf 6715425586424339398702) (lf 12953559213) (lf 12953559213)) (node (lf 6778560549) (lf 1130531059214909452) (lf 6778560549) (lf 6778560549)) (node (lf 14020088513050675216444) (lf 140747018207246) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 57727649128485) (lf 963870386754863158) (lf 57727649128485) (lf 57727649128485)) (node (lf 12101532530700077006856) (lf 9150449850652492824628) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 9224444023324234301610) (lf 972867689868099620) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3293449) (lf 1098960780235767830) (lf 3293449) (lf 3293449)))) (node (node (node (lf 78582687194285503361908741) (lf 3227973) (lf 134148203872304) (lf 78582687194285503361908741)) (node (lf 35737416605737) (lf 1135039058432458864) (lf 35737416605737) (lf 35737416605737)) (node (lf 9076798002144061571222) (lf 9150593972437638709312) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140753663541480) (lf 17181925456) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1171593) (lf 3211639) (lf 1171593) (lf 1171593)) (node (lf 16711606453) (lf 8264952087519248678956) (lf 16711606453) (lf 16711606453)) (node (lf 17114603743) (lf 698134917183275016) (lf 17114603743) (lf 17114603743)) (node (lf 140204310323415) (lf 1153051256106614792) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1368227) (lf 1116987273641484332) (lf 1368227) (lf 1368227)) (node (lf 12953575607) (lf 9150404811357684154414) (lf 12953575607) (lf 12953575607)) (node (lf 16577798375) (lf 85221681168398) (lf 16577798375) (lf 16577798375)) (node (lf 141304358953199) (lf 6125057704176870785044) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 15637749897) (lf 963875879145463872) (lf 15637749897) (lf 15637749897)) (node (lf 44535388872717) (lf 8265105214304626065460) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091621) (lf 137999849914406) (lf 139104396091621) (lf 139104396091621)) (node (lf 3391773) (lf 90165322580004) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10134560903) (lf 3227987) (lf 140753461166128) (lf 10134560903)) (node (lf 12282388627) (lf 6715398561528040243240) (lf 12282388627) (lf 12282388627)) (node (lf 136904298930391) (lf 9150548940839411433544) (lf 136904298930391) (lf 136904298930391)) (node (lf 68727597867061) (lf 1130534364192292972) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3556941829) (lf 3506557) (lf 3556941829) (lf 3556941829)) (node (lf 516147) (lf 8855301941074556616748) (lf 516147) (lf 516147)) (node (lf 1153045214564942040) (lf 137997836746760) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 1693419988264583272) (lf 972854491231944716) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 6641602578041397330052) (lf 1008901984982138926) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17248559293) (lf 9371846805035894243374) (lf 17248559293) (lf 17248559293)) (node (lf 108807751488355205487820872) (lf 137998641790996) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 141304224751857) (lf 140747421122580) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 59926672416805) (lf 963880282359513160) (lf 59926672416805) (lf 59926672416805)) (node (lf 16040681615) (lf 8855301946572114755638) (lf 16040681615) (lf 16040681615)) (node (lf 1957999) (lf 10402431024) (lf 1957999) (lf 1957999)) (node (lf 3162407) (lf 1062939679261327396) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13490266249) (lf 3408225) (lf 1108015258624950340) (lf 13490266249)) (node (lf 12685058197) (lf 8265042157312772997160) (lf 12685058197) (lf 12685058197)) (node (lf 1827027) (lf 9371909871923351961676) (lf 1827027) (lf 1827027)) (node (lf 16712114405) (lf 675614716265152520) (lf 16712114405) (lf 16712114405))) (node (node (lf 117659959222418) (lf 900812295390167080) (lf 117659959222418) (lf 117659959222418)) (node (lf 1400987) (lf 9371864818334892130348) (lf 1400987) (lf 1400987)) (node (lf 1990887) (lf 698139315498287116) (lf 1990887) (lf 1990887)) (node (lf 16712114409) (lf 6051207674188580175886) (lf 16712114409) (lf 16712114409))) (node (node (lf 127005875314855) (lf 1008905283517022260) (lf 127005875314855) (lf 127005875314855)) (node (lf 1892567) (lf 9372026949020989390894) (lf 1892567) (lf 1892567)) (node (lf 136905372803241) (lf 137998776270870) (lf 136905372803241) (lf 136905372803241)) (node (lf 3187075) (lf 8781397859094644441110) (lf 3187075) (lf 3187075))) (node (node (lf 1062944631225090188) (lf 1008918477656555596) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12470512451469747699730) (lf 8265105215404137693238) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 17114718443) (lf 17181925424) (lf 17114718443) (lf 17114718443)) (node (lf 3457327) (lf 1153056755543883812) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 729663413244969092) (lf 3473723) (lf 1153051258119880742) (lf 729663413244969092)) (node (lf 131403384938639) (lf 1144031961552699459) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104422856315822162) (lf 9371846814931498893376) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 13577312605488510992432) (lf 138003205521488) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3154239499) (lf 3162479) (lf 9076861052532334362712) (lf 3154239499)) (node (lf 12819292327) (lf 6715398563727063498796) (lf 12819292327) (lf 12819292327)) (node (lf 1810637) (lf 9372081014206750490710) (lf 1810637) (lf 1810637)) (node (lf 140204444672243) (lf 972852292208951304) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 157236471185422) (lf 900814488306475052) (lf 157236471185422) (lf 157236471185422)) (node (lf 16980091053) (lf 7896017207143898185774) (lf 16980091053) (lf 16980091053)) (node (lf 16443613413) (lf 1130534357749841932) (lf 16443613413) (lf 16443613413)) (node (lf 141304224719037) (lf 140747018371086) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10920940892388331929636) (lf 1116992774085738550) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 15638012041) (lf 7896107282434980642868) (lf 15638012041) (lf 15638012041)) (node (lf 68727060930637) (lf 1062939682415673380) (lf 68727060930637) (lf 68727060930637)) (node (lf 3244301) (lf 1153049058022850582) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000375941) (lf 3408201) (lf 1062968266563715120) (lf 10000375941)) (node (lf 11216124826914795126824) (lf 1135043453861691459) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 66526426882121) (lf 9372026958916594040896) (lf 66526426882121) (lf 66526426882121)) (node (lf 7986896979) (lf 1130533263338471512) (lf 7986896979) (lf 7986896979))) (node (node (lf 5570207763) (lf 3375481) (lf 5570207763) (lf 5570207763)) (node (lf 12953493673) (lf 9371756731943835041836) (lf 12953493673) (lf 12953493673)) (node (lf 1843297) (lf 698139315229851656) (lf 1843297) (lf 1843297)) (node (lf 9372063017957968363734) (lf 666609713886167052) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 29140078370853) (lf 810743593928343587) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325175) (lf 7527136368864564609070) (lf 17114325175) (lf 17114325175)) (node (lf 1958119) (lf 972862741193359374) (lf 1958119) (lf 1958119)) (node (lf 9445881521099197104318) (lf 8560027921910960783380) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 7181033515) (lf 1080969471201927232) (lf 7181033515) (lf 7181033515)) (node (lf 100344827939109294114947140) (lf 9371909858729212428340) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104396091565) (lf 1130522264866586662) (lf 139104396091565) (lf 139104396091565)) (node (lf 3522845) (lf 1071946878650023972) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1171591) (lf 3424599) (lf 127550328799300) (lf 1171591)) (node (lf 29140480991253) (lf 8264925063722461151272) (lf 29140480991253) (lf 29140480991253)) (node (lf 136904298930377) (lf 9150593976835685220424) (lf 136904298930377) (lf 136904298930377)) (node (lf 13724936103172250681396) (lf 140754334613612) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1237015) (lf 3408255) (lf 1237015) (lf 1237015)) (node (lf 11585104751533025017898) (lf 7527172396562072010796) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 827427) (lf 1130531058946473992) (lf 827427) (lf 827427)) (node (lf 1693419988130267224) (lf 1044912086343778316) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 8412526040113556504708) (lf 1144009973803499566) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 680003) (lf 9298077843139431333934) (lf 680003) (lf 680003)) (node (lf 108807751488355205487591464) (lf 137998642053140) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 141304224686273) (lf 9076861015148939018260) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 90673421238059478307651620) (lf 1008916274136809539) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130856783528078) (lf 7896107283534492270646) (lf 130856783528078) (lf 130856783528078)) (node (lf 69826438324271) (lf 118757658394672) (lf 69826438324271) (lf 69826438324271)) (node (lf 3309863) (lf 140748494864420) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11476770955) (lf 3514795) (lf 1062968266563715152) (lf 11476770955)) (node (lf 16443154581) (lf 9371846801737359360040) (lf 16443154581) (lf 16443154581)) (node (lf 1728715) (lf 9371954907919625748556) (lf 1728715) (lf 1728715)) (node (lf 16980549813) (lf 738665111048454152) (lf 16980549813) (lf 16980549813))) (node (node (lf 5972877333) (lf 963862690173468712) (lf 5972877333) (lf 5972877333)) (node (lf 1548349) (lf 9298122878036193493036) (lf 1548349) (lf 1548349)) (node (lf 1990819) (lf 1130493675819008012) (lf 1990819) (lf 1990819)) (node (lf 17249018073) (lf 1153003977508569102) (lf 17249018073) (lf 17249018073))) (node (node (lf 8486322024707362447522) (lf 1116991674574110772) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 48933703852101) (lf 7084369478396991160372) (lf 48933703852101) (lf 48933703852101)) (node (lf 9150666052579048063144) (lf 1062934734277804054) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3318163) (lf 1071939182068629526) (lf 3318163) (lf 3318163))) (node (node (lf 1433647) (lf 1117004865827602467) (lf 1433647) (lf 1433647)) (node (lf 16309215443) (lf 9371909859828724056118) (lf 16309215443) (lf 16309215443)) (node (lf 140203773452463) (lf 118757658394692) (lf 140203773452463) (lf 140203773452463)) (node (lf 3277107) (lf 1062940778772693030) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 286731) (lf 3424565) (lf 140748628983846) (lf 286731)) (node (lf 61026049810471) (lf 1144026466477916236) (lf 61026049810471) (lf 61026049810471)) (node (lf 16443482329) (lf 9150666024534118629430) (lf 16443482329) (lf 16443482329)) (node (lf 62129856946281) (lf 138004547862596) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5167489029) (lf 3309923) (lf 1071984262045827152) (lf 5167489029)) (node (lf 65424633258023) (lf 9371864816135868874792) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956932425629850) (lf 9372062994310682837068) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 66528440377399) (lf 7969741112153366380552) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 153937533648916) (lf 1080956280485314600) (lf 153937533648916) (lf 153937533648916)) (node (lf 4094074925) (lf 9371954890327439704108) (lf 4094074925) (lf 4094074925)) (node (lf 7047258181) (lf 85221546950668) (lf 7047258181) (lf 7047258181)) (node (lf 1040507) (lf 7969732108252646506510) (lf 1040507) (lf 1040507))) (node (node (lf 26940786663461) (lf 1144013272338382900) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259970569) (lf 9297978767246163886132) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 1130494776941264932) (lf 1925227) (lf 1925227)) (node (lf 3482023) (lf 1044917583901917206) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630585349) (lf 3440961) (lf 127550328700976) (lf 4630585349)) (node (lf 1071961176664227982) (lf 1117015860944044099) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14967054551) (lf 9298077853035035983936) (lf 14967054551) (lf 14967054551)) (node (lf 141303419363565) (lf 130852286480464) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 11745222791) (lf 3342703) (lf 9076897092324469669996) (lf 11745222791)) (node (lf 16577388695) (lf 9150368781461153497132) (lf 16577388695) (lf 16577388695)) (node (lf 8523620447) (lf 9372063005305799114848) (lf 8523620447) (lf 8523620447)) (node (lf 140204444672183) (lf 140746615816200) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1835200) (lf 963864884029186092) (lf 1835200) (lf 1835200)) (node (lf 8523358271) (lf 9371756733043346669614) (lf 8523358271) (lf 8523358271)) (node (lf 7449944167) (lf 140754333827084) (lf 7449944167) (lf 7449944167)) (node (lf 9445872513900345000124) (lf 140747018469390) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 128104447402149) (lf 900825489529700416) (lf 128104447402149) (lf 128104447402149)) (node (lf 13758980235) (lf 9371846808334429126708) (lf 13758980235) (lf 13758980235)) (node (lf 110016382146554406048989228) (lf 1107975678689460260) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3293455) (lf 747687702660694052) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1006706695) (lf 3490125) (lf 1099005860212703280) (lf 1006706695)) (node (lf 3691421747) (lf 6420241649148895789096) (lf 3691421747) (lf 3691421747)) (node (lf 8120967257) (lf 8265060189303468556360) (lf 8120967257) (lf 8120967257)) (node (lf 16309182643) (lf 140754334449752) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161207443) (lf 3187075) (lf 14161207443) (lf 14161207443)) (node (lf 136351657132200) (lf 9150404810258172526636) (lf 136351657132200) (lf 136351657132200)) (node (lf 1585320401457315920) (lf 747682759421771784) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9372058511608756486326) (lf 738667307924226060) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 88255274414894044026257412) (lf 864786790463569966) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 175926223028284) (lf 9371810776238875213870) (lf 175926223028284) (lf 175926223028284)) (node (lf 1908841) (lf 1071941932995690510) (lf 1908841) (lf 1908841)) (node (lf 141304359002305) (lf 1098959680723877908) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 11745452171) (lf 1135012667535679552) (lf 11745452171) (lf 11745452171)) (node (lf 129757137707210) (lf 9298239976024551850036) (lf 129757137707210) (lf 129757137707210)) (node (lf 139104127393965) (lf 1071947981182058534) (lf 139104127393965) (lf 139104127393965)) (node (lf 3490079) (lf 972867685371641892) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4899020805) (lf 3391835) (lf 1044953867785797700) (lf 4899020805)) (node (lf 11363716799950764785700) (lf 7896071247040891846696) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1007711) (lf 9372026963314640552008) (lf 1007711) (lf 1007711)) (node (lf 136905641320629) (lf 140753864188020) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5838921751) (lf 136350381572163) (lf 5838921751) (lf 5838921751)) (node (lf 2056381) (lf 9298059827641410191404) (lf 2056381) (lf 2056381)) (node (lf 942115) (lf 1098963530357309448) (lf 942115) (lf 942115)) (node (lf 17249018103) (lf 1107962482066587660) (lf 17249018103) (lf 17249018103))) (node (node (lf 88859811120685952419553314) (lf 918833285130780707) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 11953940559313576148996) (lf 9298122879135705120814) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 128108608430249) (lf 1130493676490096662) (lf 128108608430249) (lf 128108608430249)) (node (lf 141303419248833) (lf 7969732112650693017622) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 130303739125925) (lf 1135017065582231619) (lf 130303739125925) (lf 130303739125925)) (node (lf 12396716473473078755400) (lf 9371846809433940754486) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507192090799) (lf 138004547862576) (lf 132507192090799) (lf 132507192090799)) (node (lf 3375405) (lf 9076843009546522525732) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204357) (lf 3408183) (lf 1071947978161913894) (lf 1204357)) (node (lf 91276186993368266130636814) (lf 1080981565829988419) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 120960776290452) (lf 9372080996614564446262) (lf 120960776290452) (lf 120960776290452)) (node (lf 62129856913457) (lf 138005084799044) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13758472331) (lf 3228009) (lf 1108015258624950352) (lf 13758472331)) (node (lf 11437260579116744491030) (lf 9298122875837170237480) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 794717) (lf 9298167937122211463254) (lf 794717) (lf 794717)) (node (lf 66528440148023) (lf 972852292208689160) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1269899) (lf 783720904101576748) (lf 1269899) (lf 1269899)) (node (lf 8389107757) (lf 9298276000423524368428) (lf 8389107757) (lf 8389107757)) (node (lf 7315693605) (lf 972862741059141644) (lf 7315693605) (lf 7315693605)) (node (lf 2056427) (lf 747675608838094862) (lf 2056427) (lf 2056427))) (node (node (lf 57727649128487) (lf 900819985864613942) (lf 57727649128487) (lf 57727649128487)) (node (lf 57730333745161) (lf 7896071253637961613364) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726059) (lf 137999715696676) (lf 15906726059) (lf 15906726059)) (node (lf 3178761) (lf 1044917583902015510) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 127550328799280) (lf 2483200005)) (node (lf 35737416622121) (lf 1144037459110920259) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430134423) (lf 9298122889031309770816) (lf 14430134423) (lf 14430134423)) (node (lf 1153054011731837160) (lf 135250333057104) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11745222791) (lf 3277173) (lf 11745222791) (lf 11745222791)) (node (lf 9076653868811560468630) (lf 7379508371979579588652) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1040479) (lf 9372081028500401651824) (lf 1040479) (lf 1040479)) (node (lf 140204310421719) (lf 1153040260990173192) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 352291) (lf 1080958479508570156) (lf 352291) (lf 352291)) (node (lf 516143) (lf 7896026214343152943150) (lf 516143) (lf 516143)) (node (lf 7449927719) (lf 1130494775464869902) (lf 7449927719) (lf 7449927719)) (node (lf 14093884496544902398014) (lf 6051207677487115059220) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11342749833) (lf 918839882200670272) (lf 11342749833) (lf 11342749833)) (node (lf 1679437) (lf 9150503893848021368884) (lf 1679437) (lf 1679437)) (node (lf 139104127639757) (lf 91269867372582) (lf 139104127639757) (lf 139104127639757)) (node (lf 3424537) (lf 9076545771971115532324) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617368583) (lf 3293521) (lf 140753326932016) (lf 2617368583)) (node (lf 12282405043) (lf 8264916056523206393896) (lf 12282405043) (lf 12282405043)) (node (lf 14564384969) (lf 9371864833728054919240) (lf 14564384969) (lf 14564384969)) (node (lf 66528306159669) (lf 1130534363923857512) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 3556941843) (lf 3416479) (lf 3556941843) (lf 3556941843)) (node (lf 499763) (lf 7527136367765052981292) (lf 499763) (lf 499763)) (node (lf 15101305049) (lf 85221278515208) (lf 15101305049) (lf 15101305049)) (node (lf 66528440295513) (lf 8560027917512914272268) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 99517145063557) (lf 918829986596020270) (lf 99517145063557) (lf 99517145063557)) (node (lf 1581247) (lf 8855337970971087274030) (lf 1581247) (lf 1581247)) (node (lf 66528037642281) (lf 1130493676355878932) (lf 66528037642281) (lf 66528037642281)) (node (lf 141304358904033) (lf 140747421024276) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 24741897609229) (lf 918844286085726280) (lf 24741897609229) (lf 24741897609229)) (node (lf 129757137707148) (lf 7379562420672666271798) (lf 129757137707148) (lf 129757137707148)) (node (lf 9298240007368015970476) (lf 1107976778201088038) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3227941) (lf 140748494766116) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13490004103) (lf 3539291) (lf 1071984262045827140) (lf 13490004103)) (node (lf 12148170901) (lf 9371810772940340330536) (lf 12148170901) (lf 12148170901)) (node (lf 1810635) (lf 8855401037858544992332) (lf 1810635) (lf 1810635)) (node (lf 139104933028069) (lf 1152999579059339272) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 118209782145159) (lf 819747502097350696) (lf 118209782145159) (lf 118209782145159)) (node (lf 1466539) (lf 8855355984270085161004) (lf 1466539) (lf 1466539)) (node (lf 1990885) (lf 140747891343368) (lf 1990885) (lf 1990885)) (node (lf 141303956283625) (lf 1153040261258608652) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 100617059377319) (lf 963869287243235380) (lf 100617059377319) (lf 100617059377319)) (node (lf 1646727) (lf 9298167915131978907694) (lf 1646727) (lf 1646727)) (node (lf 136904835899561) (lf 85222218039318) (lf 136904835899561) (lf 136904835899561)) (node (lf 9482770506746634698944) (lf 1153011674626949142) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 130304812884109) (lf 963882481382768716) (lf 130304812884109) (lf 130304812884109)) (node (lf 1513271053890756680) (lf 9150503894947532996662) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 17114734831) (lf 135250333057072) (lf 17114734831) (lf 17114734831)) (node (lf 3506477) (lf 9076870031144286797860) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1335431) (lf 3359035) (lf 8707908129171172032550) (lf 1335431)) (node (lf 131403384971431) (lf 1135024764781297750) (lf 131403384971431) (lf 131403384971431)) (node (lf 134155184308372) (lf 8855337980866691924032) (lf 134155184308372) (lf 134155184308372)) (node (lf 62129722499121) (lf 17180876868) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 112711552835717) (lf 3244397) (lf 140753863868496) (lf 112711552835717)) (node (lf 11437512784544503480342) (lf 9371954888128416448552) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1843421) (lf 9372026971011221946454) (lf 1843421) (lf 1843421)) (node (lf 69826975162423) (lf 972852292208853000) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 156136825651212) (lf 864785697394393132) (lf 156136825651212) (lf 156136825651212)) (node (lf 16980123837) (lf 7084360467899201519662) (lf 16980123837) (lf 16980123837)) (node (lf 15906709733) (lf 1062934733606715404) (lf 15906709733) (lf 15906709733)) (node (lf 14020088513050138345532) (lf 78070694838286) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 57727112224777) (lf 1008906378532012067) (lf 57727112224777) (lf 57727112224777)) (node (lf 12101532535098593320968) (lf 9298023803242437673012) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1941613) (lf 1130522264732368932) (lf 1941613) (lf 1941613)) (node (lf 3326217) (lf 140747555340310) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9463472261) (lf 3260741) (lf 135247849717808) (lf 9463472261)) (node (lf 62125695672361) (lf 1135039055815114819) (lf 62125695672361) (lf 62125695672361)) (node (lf 1777753) (lf 9298167925027583557696) (lf 1777753) (lf 1777753)) (node (lf 140753663525096) (lf 1044953871208480856) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1155209) (lf 3252619) (lf 1155209) (lf 1155209)) (node (lf 12953510057) (lf 8855247897879028072492) (lf 12953510057) (lf 12953510057)) (node (lf 1827031) (lf 1130480481410842632) (lf 1827031) (lf 1827031)) (node (lf 140204310323383) (lf 1153052355618258952) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1400995) (lf 1135001675037114412) (lf 1400995) (lf 1400995)) (node (lf 12953575599) (lf 9297978763947629002798) (lf 12953575599) (lf 12953575599)) (node (lf 1908967) (lf 137998239301646) (lf 1908967) (lf 1908967)) (node (lf 9445881521099734106334) (lf 738671705970737172) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1044928033423917192) (lf 1008911880586788928) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 59928820162573) (lf 8855401024664405458996) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057823949) (lf 91269867634726) (lf 132507057823949) (lf 132507057823949)) (node (lf 3440925) (lf 972867685371478052) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208302727) (lf 3342675) (lf 140753863868464) (lf 11208302727)) (node (lf 16308953267) (lf 7379481348182792060968) (lf 16308953267) (lf 16308953267)) (node (lf 15101272265) (lf 9298122893429356281928) (lf 15101272265) (lf 15101272265)) (node (lf 66528306044981) (lf 1130537662727225452) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 12147925139) (lf 3539325) (lf 12147925139) (lf 12147925139)) (node (lf 516139) (lf 9150449846254446313516) (lf 516139) (lf 516139)) (node (lf 843877) (lf 972862740790706184) (lf 843877) (lf 843877)) (node (lf 1693419988264583256) (lf 1062926485121531916) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 8412526040113757855906) (lf 1008901980485607470) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 2105537) (lf 8265060175009817395246) (lf 2105537) (lf 2105537)) (node (lf 108807751488355205487820840) (lf 85222083821588) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 141304224751841) (lf 8560262109091584475156) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 59926672416781) (lf 963880277192015939) (lf 59926672416781) (lf 59926672416781)) (node (lf 1958111) (lf 9298023804341949300790) (lf 1958111) (lf 1958111)) (node (lf 62129856929839) (lf 16844881968) (lf 62129856929839) (lf 62129856929839)) (node (lf 3211559) (lf 1071946878650286116) (lf 3211559) (lf 3211559)))) (node (node (node (lf 900812293645844612) (lf 3440993) (lf 140753326932036) (lf 900812293645844612)) (node (lf 16443220149) (lf 8855337967672552390696) (lf 16443220149) (lf 16443220149)) (node (lf 1827019) (lf 8855446073854818779212) (lf 1827019) (lf 1827019)) (node (lf 16712114357) (lf 7969669054559328321544) (lf 16712114357) (lf 16712114357))) (node (node (lf 963870385950048390) (lf 900812289283219496) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056363) (lf 8265105209906579554348) (lf 2056363) (lf 2056363)) (node (lf 1892515) (lf 1130484879725854732) (lf 1892515) (lf 1892515)) (node (lf 16712114393) (lf 6124994650483552600078) (lf 16712114393) (lf 16712114393))) (node (node (lf 100617059360903) (lf 1008905279020490804) (lf 100617059360903) (lf 100617059360903)) (node (lf 1761415) (lf 9298276001523035996206) (lf 1761415) (lf 1761415)) (node (lf 132506789159081) (lf 972862741730230294) (lf 132506789159081) (lf 132506789159081)) (node (lf 3195139) (lf 1153012774138593302) (lf 3195139) (lf 3195139))) (node (node (lf 1062952877763674252) (lf 1008918473160097859) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1761491) (lf 8855401025763917086774) (lf 1761491) (lf 1761491)) (node (lf 140203773485231) (lf 10402529348) (lf 140203773485231) (lf 140203773485231)) (node (lf 3506479) (lf 91264834207782) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1089541) (lf 3506491) (lf 1153052357631524902) (lf 1089541)) (node (lf 855780147877691534) (lf 1080987066810892384) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12617996333166656897046) (lf 7896125303430559924288) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 13577312605488510795824) (lf 127553751547984) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3154239495) (lf 3211631) (lf 8781713156148537688168) (lf 3154239495)) (node (lf 12819292311) (lf 7379481350381815316524) (lf 12819292311) (lf 12819292311)) (node (lf 2072797) (lf 9150666047623862812768) (lf 2072797) (lf 2072797)) (node (lf 136905775538391) (lf 1044909887320621064) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 157236471513110) (lf 918828892922937388) (lf 157236471513110) (lf 157236471513110)) (node (lf 1564735) (lf 8264952088618760306734) (lf 1564735) (lf 1564735)) (node (lf 15906676901) (lf 1098963530625744908) (lf 15906676901) (lf 15906676901)) (node (lf 141304224653501) (lf 972855590743834638) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10920940888539839889416) (lf 1135007172595253302) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 128107668906121) (lf 8265042163909842763828) (lf 128107668906121) (lf 128107668906121)) (node (lf 68727060930605) (lf 1130533259848810532) (lf 68727060930605) (lf 68727060930605)) (node (lf 3293453) (lf 9076861016248450646038) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074117765) (lf 3457353) (lf 1071975465952673840) (lf 11074117765)) (node (lf 11216124835161333678124) (lf 1144050655733727352) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 5973401673) (lf 9298276011418640646208) (lf 5973401673) (lf 5973401673)) (node (lf 7986896947) (lf 1071975468972752984) (lf 7986896947) (lf 7986896947))) (node (node (lf 5570224147) (lf 3408249) (lf 5570224147) (lf 5570224147)) (node (lf 16711688373) (lf 7527091331768779194412) (lf 16711688373) (lf 16711688373)) (node (lf 12986944728738600517712) (lf 698140414741495816) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9372063017957968363702) (lf 7969660049559096819724) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 24741763391493) (lf 810743601377476654) (lf 24741763391493) (lf 24741763391493)) (node (lf 17114325167) (lf 7896071250339426730030) (lf 17114325167) (lf 17114325167)) (node (lf 16040911015) (lf 1044920335231418382) (lf 16040911015) (lf 16040911015)) (node (lf 9408965512754617893054) (lf 9076536755975767752724) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 90068884478223274941366282) (lf 1116998268757737507) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344237589254090412032012) (lf 8855446060660679245876) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057627309) (lf 1044926383417786406) (lf 132507057627309) (lf 132507057627309)) (node (lf 3359007) (lf 1098968476816900132) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208417415) (lf 3490135) (lf 129749620490308) (lf 11208417415)) (node (lf 64324987412517) (lf 9371729708147047514152) (lf 64324987412517) (lf 64324987412517)) (node (lf 1117015867454570696) (lf 9298167929425630068808) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 13724918087124272316468) (lf 1099009161364930670) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 188435) (lf 3441023) (lf 188435) (lf 188435)) (node (lf 1564861) (lf 7896107278036934131756) (lf 1564861) (lf 1564861)) (node (lf 942183) (lf 1062934733338279944) (lf 942183) (lf 942183)) (node (lf 141303956300021) (lf 140746884153356) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1368103) (lf 819754099167117364) (lf 1368103) (lf 1368103)) (node (lf 42336097181701) (lf 9371864819434403758126) (lf 42336097181701) (lf 42336097181701)) (node (lf 108807751488355205353373736) (lf 1044920335634071572) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 141304224555201) (lf 6125057705276382412822) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 90673421184014633310388236) (lf 1080973869248479299) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 53331750395977) (lf 8265042165009354391606) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826438291503) (lf 138003205521456) (lf 69826438291503) (lf 69826438291503)) (node (lf 3326247) (lf 8560262117887677497380) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7453250302387237781643) (lf 3539297) (lf 1071975465952673872) (lf 7453250302387237781643)) (node (lf 134702322458773) (lf 7896125290236420390952) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056403) (lf 9150666036628746534988) (lf 2056403) (lf 2056403)) (node (lf 16443547829) (lf 1153011673687425032) (lf 16443547829) (lf 16443547829))) (node (node (lf 5972877321) (lf 1008898681950502947) (lf 5972877321) (lf 5972877321)) (node (lf 4362575925) (lf 9371909854331165917228) (lf 4362575925) (lf 4362575925)) (node (lf 1089999768121016482) (lf 747682759690207244) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 16712016089) (lf 6125057700878335901710) (lf 16712016089) (lf 16712016089))) (node (node (lf 8486285992611741450374) (lf 1116991671687995444) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729796874309) (lf 7527091336166825705524) (lf 57729796874309) (lf 57729796874309)) (node (lf 8855486620552901755048) (lf 1071941933532561430) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3326211) (lf 1107967979624464406) (lf 3326211) (lf 3326211))) (node (node (lf 26941189316623) (lf 1117004868713644108) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134419) (lf 8855446061760190873654) (lf 14430134419) (lf 14430134419)) (node (lf 16040911023) (lf 138003205521476) (lf 16040911023) (lf 16040911023)) (node (lf 3309875) (lf 140748628820006) (lf 3309875) (lf 3309875)))))))
set_option maxRecDepth 524288 in
private def p37328 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x486491a8fd1245a1bac7ed9207247948b629b922d1fb648cc91ecfa9025a012c2989227a4261e5443887dd02d2489c7da523b9fae0f6c782522da45a14dc09a81ab24730a940c052358a6e0e6437f8517246948de14180f6a467145c9195235a45e15ea919c1ab246315f4917c62b1fb948667e99219245b3ea402592130f222324419922ca44f489c1008fd6a45b3f14915c3592453009c1b3522787b63c140ff8fb4a4333f5490c92259fa2481e29b9206a4471bec7ee52218f6a1f0290fc1c905f5464e8c98832a43b009c8f952198a6e0e641bc842b08523d947ed804924261e5c3ca882110e2229c3ee92191f52486e0968531051a05aa90cc53707320de42148fdb24321bfc0d58a78a43304d436481ab02fe160c0fe86050be63f5c2c4852d0bc1485e29c914aa42b0d9c7e2521380d648460138fc4a41f18a47ee520d83fe05a2905c1012413448479d5207a296481607f8f64a40703f479d52019fba10a48ffc4d308bd479e8f387dea3f347e422f51fd82023cea8f5c8c923d547ee37e8fdca3f3134c7ee51f789f2180a1b2c02706c947d61008168a3e70d642888366a3e30fdc21a51ef81563c128f6c3591192009c8f5c83306cd47a614691c6a3cf20844498556a3cb0dec2ad91e38a0e3f128f0c8710f29477e02a8076a3bb150402c8378a3b714643798580a3b3146437a8580a3af013403d800aa3ab016429e842706f1471e09691c6a3a700ec02c8076a3a31f648e7c8b70f4947362158378a397003c00680f0a393003407951c78a5601440b546e38c821b8c36151c58d4a1a9c07a51c3a16a047a883c063220d445e25d85ef0e6d03e619f911681eb03e400a80f4a3831a9c8a251bf826600fc0aa45d3864a12a48ae45cf8182036a276c5d309da173a8dec8d30fdb22ac3f651bb8c821a02150c2a105360bea8dcc4fd003946de06080f2a36b13ac2768602a36720844494143825600ac0ec8142a36319048d046c58e161c243b646c18d8213d436251afa06240cc303902ea3030b748c088caa35b04d40c1c543030546ae19b911ca35340d48d3d02f0da240b28d2c2932347237c408c8c31021468629d87350d7d467e1fc8648915b2324456519d826e070c00e48af914622ba8cdc24f05f5466609a853f09fd465e440878ea32b06a429f805702fd1f3603587cd232723243c85191911e1fee45b87faa31f15648c6c16923172204445484f90e2213a8c4c8c70ff1461e0e0821e8c8713fc3868643090d4616299857ca3070b74411918191b6205a8bfc12b21fe051a8bec323068945ee18183469183234436b87838f0623028bcc35906c945de2398485079145d609581428e271c14389517386b2141c1bf8364a2e344443e7516f8a0e0e0c2ad516d8cfa1c9a8aed15d098545ae24e83c8a2d31c2c25c86b90e75459e39c82a5044d459619580e3023d458e2b98636a2770c8c89d51618cf219a427f515f861e169438b515d869221ec43e882aa2b70ce439e44218842456688087c28e531284394515787521c3c25d85f50e7a0ba42ca51558e121c9c39486410a3a13fa8a9c1330076148413d81af02b545462628731229f236443947af91861eba8a6c33f0e7d452e09a82a3035606028a4c60f0a4e15728a3c5090285451619e8738a28710a41bc51418d36136c2ad513f84ae0bea89ec49d079544ee1828348a273030407b473f8e161cfa6a4c49d090d2276463889c8efb1df44584d479a92351c243513790e220e289ac8c90f991f4e12d82c48f031e043e9407f821e01fa899d0f906cd44c638d8770a25f1264896c3a50791447e24a848f16091efe88f87bea2571754112478d8f7e1e34894c8730989449e1ab8f80a24b1c2c0c1853f0a861cfa891c1350305448606080f0a23f236c439511d8382089288dc49d081d446688184c4a22f1c2c25d86010e79445609a85450305444e41a9111916e1e72642c7470e9a3212887d10f0e8a1d3c640510f98ee1d0c63d4897916e225a886c4990791442e3848728a213232441951078a8a060242cc8db10b144163da88748fd3233c3f45103919a21d242fc87d10bd44063c1885ca1ff20e443887d0a1fb0c5487348639066232443150fb900e230c3db47398e161ce287cc8331192223287bc65506161c5287ac54f027a3ee2879c58b0b9543c640388c311a116160e082208b07160c2758584a1df0d3446a50ed8102165c87348a98a761afa3c3c7871151433618690cca1d7236446550e38612438a874c13702720bea873c1c103ed4396384831d0b8e1caa310c54f0c4142fe38290bea1c71c1424a86550e2943868628346a1bf20943dac8cf0f6943768628344a1b7052486cc31903e1435e182830115cd43564128805919e2012869c26d21914346065864b0821433e2cf81e0a19b12542cf8716a197093c864c1c106320bea863c495022943164668824a1871e3442c842096570c8c1908b2aa183091c14950bf892a1c5285ec7cb1103231c3ea482d8f120d2a3c5c78b10591dd63ba888109d11fd645587f48fe3236c3f850bb87ee1042466c8cf119942e641190b791b61efa85ac8e30f8f21f43e348d991b62362859c31903e542c61a4878991b2236c411434d8f121eea1a5c34d059a0d2a857c48f06060452264c4a9064a047a263c4c908c2131a856c321069542ae2ca82f5090d) (ReplayFast.packedGroup 6 0x1f5c3ef88c9104220cc449836514f2102c3658fd886cb00140cc85111f8a0ebc1ac850706c9060e02481831f5200140cc92110f2a01aa41cc8391f891e56002852b03321e5c3ca882110e2224c3ee91b32265480602580491f523d948f7c2a3220d4736295920ca36700141ed8fc51fae452e28385270c1e1562899d20d1e0944c62a192389fa716342434883a3f600142a381b711063d94151842b01e9220e0028547036e39f40cc804901f63cec03185451fa60dec7e285070306114c2148fdb0a5220e48f285590d96181430a8fdd1fb23f541ab91309073009c002819911221376438879500d5060e03185451fa63f14013800506f606640c18fdb000a14a47e2835906f6102c26e8fd910721b2c438889123c9060e09a800503320a9436081830c023f5c293860f11053f4e00281991b2636442048379096e10a42128fdb090e14a41e88fd70c1e220c44fc3871f89220e00292271f8a15643d2c359004e44ca288c0051f8a141c1bd852923ca156436586050c2a183c7ee8fd91faa3f5c28e858b0e361722218c7972366156220bd1b30f2d001e300914c800b3f4c9118fb5082e0dec0028e7d00b23f4c0da92691e763f141ac8537241e498c03b4005800a48b47e98417000e3d9403091cd0f49001e2888005051a3f6c0039218885b10c421640078a220a0c002804b025a3f4c29b841706f6450c214805d0d861b0478284ef0af618142f78fb5000e3f5c0ff852f02d1144620b8fd31f8a0e147e885111eca1f5603091cc8a23105c7e98fb50a223f141c28fd106b2145c7ea85191fb21404002804b025a364c6c887d500ba3c140ff81650fae232444180fb1e76102444f8fdb0a6218e427485891fae0f5c1e88405880a121a44fcfc5082e0e147e8837b24011f5620b8fd30a223f141c28fd106b2145c7ea85191fb21404002804b025a14dc1bd8d931b220de48a184b7084a3f6c298863902d61f5c46480fb11063cec27484090b12121c1e88fd68a23105c28887a59fa20e147e243d987b2121a288c005025a012c3d28fdb0a6205ac3eb88c91106105c1bd8fd30a6e15ec3ea80611eca03ec79d840b1fb23f1431c851106b249da3eac005025a012c3d28fdb0a6205ac3ef8821114e105c1bd8fd30a6e15ec3028d931b220de48e684b7084a3d9407d8f3b0812121c1e983d11e0a3f5c0ff925a8f4b105c1bd8fd30a6e15ec30280091eca4864002804b025a3f4c8a1800700ba49e40b2400980c210cc1bc40078fb222dc3d287d5118e1fe43eb88c9106600140258fd322864844009800d00c201747b28f0503fe028411e800900f6072c07d8ecb1e76489c04c8fc5075e0da2002cfa91fa614dc20b837b0356018c8a58f6523de39f400286ff1fa201dc01c9202800b3f4c29b841706f606ac8ec8fd900c604d40c082a51fb618e40bf81fd0b0616049128fc50c0a17cc28b83591fae3f5429685890bc2227c45388c91042220c3d484e9000a001a8f7cfd32446018c7e9853722963d94024841706f606ac8ec8fd9026a06041528fdb0c7205fc0fe85830b0248947e286050be6145c1ac8fd723de3f5291dc2012475138e2f084e30d3549e60ff8f04a2a3129c8a8525ba4b6178293bc4e924b73f74314862b24b522564648894a4eb0e942435273835a01da938c5110cbd49be05087a1918e1e82450c8b7114149960eb850d0776490a907c41706f63f4c2c186050b02140428b8fd503ae0eec932883910e222642d38589241d49b68c4823ca4d703ec7b2524d825a4932934c03900ed499e2f087df1042229a932cfc50a0200c41b4525f83fe05a43ec88b70f4a028403d925ea4c700dc7655261815605fa40bc8db102e0b721e7c49d079d484e1bd8076882f3f4c20b806100b23d9473e92130dfe4862909c05d1e0a016473e80611eca018c7d4804524323ed41cc812d0a6e06340ff92130f2a21c43ee920d02ca14c429782831fb63f5c21486c10d8617bc277857aa4bf02dc765525d8c721b3434d525b9fae16247ea520d825a063490652598966135292bc6410d79485628b858b0c4a173226ed2272429105e26e8e7d1fa6488c20b5255826a441a3ced1d10141105e29b839d036a160c2c08fc50c0a140428b83591faa01dc00f80371d960eec1b38839106a21c445b88990f3a105c0eb8fb4882f169c045858900f648ea209c41308da105a929c31503e14946177821ea49f02d4782524d82d209048c4d1890fa9492e171821ea41f483c7eb52278816489c7e2524984ea0b2a923c2a7059109be13a826f05f549161d283dca48716242d351cd8a6e0e648e6442d885a121a91ac4b7090d48ce265845ea45f0d641b351438a6a0e648a15207919220cc8f944dd9fa6481c91184dd246a13740c285010a7215f47e2850d245e3f5226ed22309b9489e2888fd889bb137426b9227244b489429b9232a44f3ea40259226a463134c3b852259faa14347e252079fa6481c9119225246214e491a52419192220c27452318a2e0614918523f826a0602912d22324491df63be8838a47b231c4595225a46a489429b8fd5030a0e641bc85810b06476c215842909e23f647b28fdb1f8a18e40248359247a05fc91a523d8c0a07f42f98fd723df162429685e1113e229c464882111061ea42748007800e02848f752359f5248b60c68fb4a43303fc7e852079fa6)) (q (ReplayFast.packedGroup 6 0x1cca397c7070e5d21ae38290cc90cf1c1487b47158e0a1c5238bc7050e2d1cc63838730905f0e0c44947c9905e1f223dec82f0f791ec641787b0903f21f440f484790fa21ea410c87d108d1e1641087848eff20843bf47a990421ea23cbc8210f2d1dee438877a8f4f21c43d3479f90e21e7a01ac8ab006921164558844907f22ac41f47e391561f8a403c8c3100d2076467881c8fcb233c3f24843919e210a428c8db10a1203646d880c8ef3228c3bc4865914622e20dfc8b7037d213645b884c9033232440c479b91921e6a400c8c710011dce463877289d322242744857910e13a242ac88509d111a6437846890a721ac234485190ca11a240fc86d08d12076433846887eb215c1fa481b90aa0fd240cc85307e9200642883f485bb207c16e47ff90360b723fec81d05b91f9640c82dc849b1ffc1264785900209323bcc7fd049906fe3f281be806b1e1401a400b8ef2002a3b9c77300151dee3bd800a8eff1dfc0054d918e1a467a0a1c50f0285241638591168e531c2439448bb8e16456a064c10d0191192638686488e6f1c2c39b473b8e161cea39ec70b0e7905fe09a817e82fb04d40be415d826605720adc13302b5055e099815682b304cc0ac417b826a05ea2cac70f0b291c9e38487268e4b1c2439247238e121c8a12cc13904b1055609981548e571c2439548b3862242fa003c4bb000d00262a080088eef017c90b44e7867a45a20c0c0632229031625090e4800b03140c080050d92139c7e8839b1165001606281810dc600123b6c7a1106100167d4800524020014062876d1f8a0e6c7e8837b1f5214ac0c08e7d1e760304062818100aa0dac079476d9f52001490080050a5604b4062818100aa1ddc7e891e308560de407a853d05063f5c3b68fb48eef47ec002852b018a060402a8f05009e1ddc7e28283070639f490448b3885647e23bbd1e3000a1ddc0b548a7870639f23bbc3831f891db6100860f23ce059a371c1a910b9139e0c080050d9e1b447ed8fd903f710cc2a082a70dc505ae295812d23de05aa0fac1f505c607ea272c46f07b906060628d9100ae04d47b28005240606a47ed852911663f447ee876d0a8a441c1cd817f050649a403b837903fa02ac7da8f3b003e00dc20c8f05030202ec7e28ecb00f60d6405087a30f5223244108777114e22ec8eb84e509ce178434d8fd70aa617cc4824fdd818a36440d48057026a3d940268f050a8a4982459c0c51eca22cc026924e916703146c881a900ae3d9407e8f3b24d20dec4598fb49b233d947d48fb523f636447824d938c0e15526c8c005031e0314028852b025a497a459c0051f8a141c1ac8135018a06a488382830eda3f447b292031fb6106c36785291b26364407e8f3b007202dc76580b5005a3c1403d80df116615543078fdd1fae0d5c10d8275240a036c37881270186134420648b3911a222c46488c70eee22cc00584e70d353f5603d80a0912700c41b3476d9eca03140028d931b22478c8ff8fdb0a52224c36486cb1fba3f647ea8fd70eda3ea47da918f831e463a7eac39b00b214f48ea8379084a0f4420384868edb47fc1cd8059026a06a42a2837902fe109c00384d306ae0b2c33e876c912703148ff8fdb23c6001444992010a5247bc8f44893818a00148ff8fdb0a520e6c02c8fa9026a06a42a2817f00ee07f401b80ab1d963c1403d80a10f5220844498fd4a3ff0e6c21491dca32b162c2e450cb8676432a3ddc7bb05ba21f440f421b8352015c09a91950a7e085c10d91fea40b0d4c9244fd59f5200148f185551f6a06067ee86fd0c0a03140d48057026a00146c98d910c2a183c7ea8fd7232a14fc10b821b03020a6417d83530e3e48c28f1d1e30009480e02b81a922611f7e41087dea403063c7da51ff8302463614c82faa293063c0969149040246328fec3a5079547ee05a80c486cb14ec1b2518f825a0804307918ea3eb462c2ac4e7d806239f48b751efa316156a8f5c2a50dda0b228f2c135054a150c0be5131826a44c28d9c6fd23fd0d9e1ac850706cd450686f8342a273150c15286e2a26704b410681689cfb22341ac850723d5220e013806a90d30d642839228906704b40b540c5818a3ed21b2c7350d79031673e8005033203141c78833083221a41b288831f5203fc7b2806108663f6c36781011e76227c1419120913f14ac096816b0fbe208444988bb2281220e42e920490d339f406280050a8e06dc03180ff1eca0a8c905483989b21562419c0051cfa03140cc883306ca03fc7b2806110ba3ea429588390fbe208444981011e7644e41538fdb0d9e45bc7e2485d826a47ba41cc0050a5604b40cc8169239a48ea419c0051cfa03142a381b700c603fc7b282a3227247f2056c0ad0039060e24b84d4818b3f448fd80c481ef04b48fa40c59cfa001444f8fd11cfa060c79d80c5085649aa062ce7d1fa2220c0c18f3b06ca008c002819901f63d948fc80c51fb603dc03543658096480409a8fa881ef1e441b28796818b01842a09247054e0d4416380f70dc60314140436591922084419889306c91e5620e846910ba230c43441839fa2220c73e80050332060c214842b1fb63d9429480490f2a29e441c91e48f2b00143658fd91fba144613e83570595060e7e888831cfa00140cc81831eca018406080f705060a8c1538fa91fb604b4295804b02d6) (q (ReplayFast.packedGroup 6 0x480c27186c90d9e1b447fa85111fe1138e3d38ec90a0e3f34446888b2212227491e88391d823b4c768841b0a52138a1aac6191f923b3c016835490933f9c8e78ecd1ece01ec41c804d24de20c23b7cecf076a21221aac6050c3239f47d48d9b1b323b3c2c582171fd20bec1da835485530aa47dc471f84ae36421aac3550e3e1dbc25e912f07d217244258501221245e2424cfe51f520fac4258849221222748bc84d909ae17823d1c55d0f46213a764cf631d9201347ea42a9867607f47d98d8b1b123b1c03d8839076a20c441a87a1109a02841f483eb009a12f43068f61024e3f0c7de82a906aa085c17d48a5839213fa3d3c7a10f4e222c4528fcaa3c7089417781c7003a03248eec47508fa0f728ebd0f90ab947564468554a3a3080c2f04fef89e617221a9c27706a60b2a7e5cfcb0a0e3f362aa85270a52480c7f74fcb9f96149c2f084d90aaa1b3c9018fcca39f0e6c1ce8fde9f8b20e41da91149dff20bc87c85548f371e6c77f80051f8a05b28cfc447233d3f16780837b073a3c24781852b031e1864855888d221220e405b8eb89f5b19dc2064fa7816e3b1a762c357231d1e6e0b6837b000a1e6c7d2839d1f5a02dc7d386191f8a3b141f5855f10714736286807b005a075c8d9c08b222645e28cfc43b19251e8e21d8a8a8f3700140b6837b073a02dc027919f0f3614ac0c78619217e45a4440807b111642ac764479b83fe013c7e48ecf00f600b41da80a10f461e84884879b109245e404583eb09ae08dc8b4519f9f663b1c1da8fb9107220d44268fc306ae0fa48c7c4bd024d462e29985170c4a15f28b6c5170af9445e1d99172a22b157c1f54fe787363f1a7edc49d1fb30e941e34fd1867a0bea7d7c49b0e453da628186130aa93aee76080fd1d753cf64178f3c9ecb09f42064f5f90a21eca453c8a71ed13ce67b180fd1e713cf641c8eba9e1b125c2074f0ba17e18647b24f05874a45aa0b6cfd902d91db6050876d06c53bd68ec8412914f03f479e489f81ae032241cc02d1e0905b6872816d114e20e477a8eff1e123c040c788cf1072229c77f816d1e123c0444f8004918f43e41b0489f8c323bd4036818f0a5601448ee8fdd1e1a3c2c8f4820111561f6426c88c6907305b4453800500b247747ee83790a4a227c03b801f006e00e441c88cf1ebe46cc31a8faf1f523f6a7d7c04d1f723e947d98ec71e6e04b41ac807b1e0a02ec7e84f5f800a3d7c7d78fa918a618d41ab8c13046a08bc56f8b4b0382088a7d7cfb701fa3cda7afcf5f1fce063c7d74fe79fbe106c7f34f5f9f6e106c7e048399ed23d7c41c818f1ec1233e0728a72913f01641bc85251fba05b44538005030a20e444f80b7119e3ea48d986351fb70394629489f800a229c0b680591fba0de429281851072477405b88cf1f52227c7d68ec51f4e3f14855802d21f245ca44fc04d22d201ec07180e51d9a3b3c76986cf113d3ebe7d5841b1f5d3dae0ff816890733da47af8f6b009e083430681690fb22204450888b107217820b6c16d000a43947ed416d82da3f6602b88c29faf445c0504f3f80f645a20b6c8a7000a01648ee88b91fba0de42929115009a3f5c03b80371fb23cfc03d916d041a05b47f3837f1f9945b67f2837f1f953f5e00288a700b222e41bc8525222a01340c280b71fae3cfc03d8fd922d307fc46451678586049a0b6c28d02d9457e01891f2a2b718a42bd46e18a6a1b8492b5149826a14fc91f801d228f0954064512589ae45e288bd1cf001544567b4837f1ec5441e207847d0791157e42688348abb157c26b855ca1ef1a647b650e580b222e2867c3b522f1433641a884d07d618647804fd18ee620c2453c055114e003c0794fc59d8a0ed47d34fb5a1f242aa7b2d18b21553cfe767837f1d913cd6855850700623c1e4468ef3a21248ba453c05500ee06d402a806500ee02dc79f818501ba00141bc800911863f7429288cf1f5246dc45384371fa2134c092863518a6305c08484ad064a1eac85b811e914f061479a8f651e0e3c247798f0d0d9e229c7814f359f563eb479a8faf0d9e229c7d34f65830a233c02781ff02d21f6407a91cf053e0aec050822700f62d2c5a884411d99233e7808fa51f7a3b1c02788ce9e7f01548db800500aa02dc03b818511860de42928f651fba00247da8fa91fa2134c26586350e6e03d414f82bb0566089c7ec8f3f03fe3f6a79fcb6316ea2c845b980d30d163cfa7dacfd700093d967b28fc51f6a013c0ff81690fb2473c050807b1d9e0e2476650bf809e07fc2958168909f0fbc4278890a157141c2ac4fdd8a7a0de27edcf0906fe3c0a7eccfad06fe3e9a7ebcfb906fe3eca7e8c45f057603d27e2cf0707123c227dacfab07123eb27d4c6190c223f927b2cfb707123ee279dc4d30df2117a782c3b522e53b2e01483b506c539f630c86171fc5236e2b786e90de6192427f48cf80f60834464c0a123a205a23cec53f02fd05b63ce816c918f22842f048c38a8a0de245cc53706f122de19e9166915714ac8c748a38a564522449c1352249222638790aa910f0c3c8674885808e473243ec60b24c921ee025920c90e304ac8a3486f8e0a457a436c70922d91c663828718828f04ac0a34145825605121b0c35906c10d8e1ac836286d30d641b4416d825a05b20b2c12d02c905a6096816882cf04b40b347338e0e) (ReplayFast.packedGroup 6 0x3faa795cfa903d23acc795804720ea009c035878f11021ddc80d8f9f1ed641327cfcfa903d23acc795804720ea009c03587912212135c917420b8a12009429580470f221e3c89a888110e20514442884f1066091c18382050416205c3f381e09ebb22743bb901b03d23acc0c481911fd647448504ec180460e149174d678a36461244ecf5d1e563f9485081e91d66008c02387772036064444e806b0f224424760477783d23acc8fd90a10eee3e7c6b391fb214241340f48eb3214e3fac0c9908f20e9429e02091d0a11f028484791fb21424834853851323c607a47598f2b008e3ea48fc52118a2a3ae2907c03f0171483628c81ab0dea4612905c17f219648fa154c05f05514806020852104fe056a8fdc89d03d23acc7958047209a06648fd9074a153141c8f7508f83d23acc7958047211e480485452098a12138a900c18503d23acc83a838723f7009c28391f980d647be7798790a153028485086292151479e2f9817ea11f02842f9908ea22720941a350a58ff608f2847c0a10a7e018c0bf44318a1210c27fac5090a4e183c7e584e29de30084023806a9d830d9c83a43eb83462172050cff507d63bc485280a12142149c760908f0c1a1e6c83a4431886201aa7fac0a1214222760f4889d1d653cf62138425090d0fae05090a103d23acc1f5889d871a423a26cc3af22f10fae1f58ec103d23acc0598f2b008e01ac0598f2b214a028485085271d821e3c8f0889d1122413430784d90ab10fae0f483eb1d6521ee28a922e814307a475980a10092012c79e8f9e8f43074c11e40a1a11e07a4759911301420fae013907481434134852908f0c223b040f48eb300d61e4c42683eb01423bc21f5c3eb076a41d21ecc3d307b103de29780f6814302cc8268ec1214a07a47598f2b008e080c8f191e711021e8443d901b0a7206ac050807900f63bc4031925502fe0a7411281c11fea00f404c83af211e1844889806b07d621343c94ff59e5607a475990a5209a479c440887b20361ddc7fa51e7a3c607a475980471d821e3c0358fa9a0ea07a47d48eb2a3c707a4759801f004a008c7f58f5d23a306c428d827902b521ee297887aa39f1464377857aa3670ebc8c8c51522f1456e28a90cea22707a4759838120e94276297804b041a01ac7b1d19702d13b067608f63214207a4759904d031a064c80d8feb0eee01047facd671f3d3f9e29b86ff073216027f2c1e91d6603ec0808f9f0faa42727d4c381211d3d8e0f48eb30332413279fc54502fd3b060f48eb31d823fac0c9904c9d8307a47598ec1203606348264ec1830a07a4759904d0332428428d877702b63e7c13c8d6781f63d720f4c0b703d206140d4901b209a359c7cf8051036a428429581af1fd63bc401581d310e21f2c4408f6b1e563b040b441e9a11e3bc46b38f9f20ea0d6401683b503d202d4795807b009a01646b38f9f1de2413493480771eba00ec05d8feb0256074c3ccc7730f32022a0f4c39b03d1359e77881e9209a41d46b3837b073e423c85083b51072186488a4f03909a0faa6b3cef11ace41d482691df00763fac0fa8f6303a6423c72dc3b5079e29326b3d04d030a06bc0da81a91fd6428480d850903a6138c3e587cf11021fec85f8f2b211e1864760823c914f013c79f44e38056074c8ba421b8a42056a0f4d09d1f523fac0f48d67203609e43718f0283d3359c80d8ff52142423c83a8fe500b23ea47f5803b1cb639640aa81cb09c618c43ce8f2b043607a44538ef09d7708f48c8855c9acf444c7fa90a11fce3aec6b347a388d610d2271d11320ea42747d48feb1fca00ec0ad8521214e3fd485086d109d60554826908f0c323f9c02c8e5b1cb20dac3d1818f20361b8c92a817f10923e7c14c829d03fa0704795804d05f607a42718ef0a22701647f28fa91fd6444601d8076a19b0c648734ff59fca01647d48feb00760e7403b4ff1812a0f3a7f3cfe500b23ea47f5803b24253f967d481af1fd53f3602b80769f9744d444685589f6b0fdc91a4fa9a0ea00cc28a909d209a02d405b8f2b211e3bc41be81d3076a01ec8d94f6790761e040a24f63832a061c8508f3d8eee406a79cc04f03fe14ac9264ebb86f641341ce90752142423c0c78eba9e1714cc8ad4ec184023b02784c51522ea43fc9174f039f3e03f47ae4ed385d207da005d11100153b4601d81549d9f12dc9224ec9a26a0512760c3db21493aee29580b11de21e6c30c904c9acf423c83a8d671e5639f48264eb9806648ba73ec52b1e15359e0c7904c914f00b403d83b51072444c045484f8a5606440b448498a8a02ac0bf47a7843a14fc891479d843a1e723cdcfb510711016204840485530a8c91f416d855205b41bd8005073a3c2478180b71d720ed4866883885530aa41ce816c8edf111c1f7476d8986207443a44e380f600b41da876c89b313648e843558c3218347de42a982da0e6c0b68073000a1e6c0d48057016e151442e817f03fa21243cd80570a8a480c0d4817f000e495414c829d050621740b68005016e04d41bd82a906aa138c1e883d70be6085c03f801d021a213c3b780c30f4d1dbe002876f114d213e002847119fa36a46b38d8f225a0ed420d8c6e8f4f0bec2438351092e049a3b7cf391e7a20d442683eb076a3aea271c1fd000a015c05b813523c6138c7e48ecf005a1dba271c1a9016e)))) (q (q (ReplayFast.packedGroup 6 0x330c0c2930d033205fc29c8d98a633226c9339319030a4c340c9819502fe14e466d531995420b9417a81f70796499c98485892602182c9914aa191360b9417a81f70796499c984860b2602007c67d8cb50a1e064c8ba87cb11022a8498c8cff009603da98cc60b19f6143c00f819322ea44d444693190356344a98cc5270ab20e1c6834aa185ca0bd40fb931914a24c7467f489b85ca0bd40fb83cb24ce4c24980889b19f62a840c28195030e344c97f8cfe9543143c3058589003e4c6c8ba489b88e612141e583cd05ca0bd40fb92672612182c2c4930111362a84991c50f02864c6e3e78897260a169a550cd8d077601c4526489b8c16061444d8d8d07762a845778201263a361244dc185032a061c44d83bb1c024bfc6d9489b830e143c0c280390c16162400f85a715de226c3c0931d028e034c6a85309a60212142398d1b1b424c6c1e68e09077629340ca818726114c6e2878d1b030a050c3e8913726354c8621580f2a637346c00f8e0907760da2933c3cb05ca0bd40fb848508e600ec02083cd24ce382468d8ce31ac60eec0eb931b029e4c7e0698ab0a63729340c681992613371c72692ff8a7205fa933c473090a0f341e5803b003e0b9417a81f70b12182c984931b196a499c67f817f0a4a14e4689819925fd499e0c69266a637182c0eb931b0776143443e8aa115de2264100913722f24c7466383811b6d4c760bf85390c614c6e0eb8ccf26323cfc6d953198402063452353098c1600ec00f81852612075c98c8ccf034636cc8c4c2010a5e012c11e918902d14c661dd850d10fa2264987d13706d14c260c2860b0b1200ec65a926719fe069c689852725fd499e100852f0096499c0b443cba62a0b9417a81f707964c24980930f260f4c1468b93071c094c0698c93011a2d4c660e981d71b39351e6a3820303fe371a6a3c48508f611cc2408d2d0402351a1e5c2e505ea07dc24284731bca340c1e58d8903b24c3c1db8dd8a62f36cc0ff8d34a62b04340879312a32f465c035531382660072988c325068d4c3e086810f123e0072986d30d030e064c663530d9b0a0634661530ba61606540c78d84a61736640c38dbea613121423983caa40f481c3c85307876a388a7e5c1951f9621c2982d3051a0e0ecc685530587760edc6fb5303821a043c487801ca603075467d52ff9a0e00ec0208cb519ea0e1c79a52fd81ca0472436c49f063621b297dc27b02ad4be604481168b5716ac2db84fea5ef147420652f58e1e16462c88486a5e704dc09a821ea5e3123c91352ef894e1c1c247881ca5db0fdc227840ea5d705d40db52e9838e0892973c4a7241a453c26152e5894a129c618520d865a4832971d10509854b8623e847708690b4609081e58f7e130a0efc1e505a2077a96fc38106fe3ac296ed0651d360e3483952db82de088a941c70525054b3e180822b259d4b663008222844f1a9425c873a8447089c1748222a5af02ac2f98224a5ab1d243528904a5a71a9400352d180ba0de2967c1bb03c14b363a792a38be24a8a941d2830e2d4b2e3c58468a5470cfc39e47138caa0c3c2cf871311a2234c40387ed25454b263c4872e82fb150c0be52c7891a219a962c31722154b0e04481e0a58306ec0b08210a57f176c95ec333095e1cc295dc54f046e412295cc4b911754ade183813d04d54ad624a859f253e1c5a8fbc4f523ed4ace2488716a56309f434050f5846e43d2957c17102ee0b1a956c2a300be4482460c8c111654aae36b92250e5d44ae04d912aa5533f0c82792a78a3e055a952c6a70e751fde3e387f6841f058410752a3846e04f40ee82db04cd4a861238266a53f06ec46588d30fe21fb43c3821103ba062c30e529d8fde0d3408c47eb8fd609aa906c4a724194a6e0dd822d03c121be248886e8fd7201c3f552998be602ac1ee52978eae4a563398726a527175439840a58756029403f52918d621adc947c5b90b5a13fa927c4ab249d4a36193872ea4c7126c18e84b50e8a0cf4885873b0e7a16c4931525b863a496a943c091250d4a2e0e080ab0c020cfc11252898bb61cc2943c08d003949ee338927aa50b11dc1e55283903e235286ed0dd0e29484e2579212a5030d1493fd0c50e2d49f6208847d079549ee18e875724f3126c393482190420ef293bc54f0db543c618590f10e2949be149926b90221f0a92dc49b24b5499629f817ca4c714ec8aa526191b21cc27fdc1891ff5497e0bb80a7043d23163c588c4a4b71d6c91a524f8d161cba924c51f02b5491e18884950b2e1c5a91dc37509fd0a460b08290a4731fd440952358b7a442a888c1af222148c62cf886b237a07723fec24702c21ff43fa8210a45b42d4090522991b21cba913c0d3022943c68788268a44b1e0c46f5223903e238a90cc403090d485e34c872ea4270cb4906c68d0e5d47ee1238816a3c7097c0f151d18a7205f2847d08f0205217e42f88e29043208446a50e58a42055a850c7830db9423e3da87aca0eb07c40e285c8a09b01040aa501b82de087a7f5c2b70572160a7f2c51b02ad138e28a84e29f53146c7cfc03b02b107a61ce90e4814302841ed81e89ebb135c0b447a780b61e9a795c0250f9a4822759c52b0096213c41982470652084c3fa87fc913b14ac28486190ab11e7625a873a8eef016c3ce41e983d23acc3bb901b113a3cac0c48f5d0082) (ReplayFast.packedGroup 6 0x3654099801d0082103a69ec1991e563fd40238e3f07b634f2715c14302d615248548d0f0a8e38ac95686349c5f04340878133003a01046ad8d571adf4c8407d8d6e9ae713e42e84d5b833238bc44691091ab620e407d93211ae538be8a58fc51c4d38ae3028d7f004206642c586270a7a44e43c891e1221222446d581330a3e13fc70a8839215647cc2948e2b0c8238ba6adc10d021e04cc00e80411ab620e46ab513980423bc40358049264244e26bfc1991e563fd40238049264235fc89cc3db1a51343e0cc8cf99a1e44e467d802519f21e448848d0719f60094284922e99f301ac0248cf8a27304340878133003a010467a80fb19f34c8467c50a9a646338c0b5860f199e32d47e28cd29aa7065490448698c4e33ba3b7c429227115262a48ccf02d606643b78d0710d2157430c8df690d300840cc888d112244d48f0920900d6363407f804b1ade0fac6d9476f886e050c36486d10d9e11cc2408e0d1c2a1dbc7084549886e05ac0a18d530d921b44367886903321522434c4730902339c6778ceb0edf1474320871b2562103a2a4c16b215221a4884888d2296152499690aa8a9305ac6a990a910d24424446914b106a21342a4876f265142a601390a89aa74c7c0cc93330f22478488488911aa61572999d31f033221a4884888d0aba452c996c6192653342c7138ef107b634e298fc507196a00b49948185032a063c6618cc7263e20bc8f98cbd2402339a98fd13119d614a4884888d263e1552994d3290a4a14a42958ceb198e0a948989123034607f466181d324123aec3e891371aa54ca601685071e0e156a98fc61919a5354e28386192456334a1e5c58b233105ae98f83cb1bc204346a980f105060a8c1538daf1bde4cb499a9333264e1b3c0b5933100962234665910926514cb66f786cf021a043c99a801d02663624284818b02d6012c0278ccb016a34c26a9d31f1ad64cb421b8d531ecb043423984811eca036a996d32d263d4cd61c18dd4a667062c0c88d890076332a996cd6b265a00e46a9c0fd1aa54cb69968d6aa66314a4367855aa65b03fc6655329807237544178d52a643043499053278a0e3752992c15103e14c7e98f8ddca373043408791b8a63f37cc956c4d311370d5c09343cb821a043c1e5889b003945fe379917e91370b9417a813303e213ec0a18517090a11cc1e4889b0b99499e8bb85cc9cb719c43934d038af619c437d87268797340c1e58185028614dc28b84730902226c2be8df30dde1032681c39902860f2c0c285170a6e396a1e5c3cb1bba37546819267199637649828385003e01046c4915b10761e5c03580ff009635ac9568daea60b04046a95267a4ce0f2e29b8dd5003e340c1e580390082332c6c493051bb14c763c084e8a60b0e048ad883b0faa1e5c6b5804900d5394e28b848508e618942c583c90b990f2e6a98e5300760f2c6654e538286145c021839f1ca6226c0a14e539ca615ea980c0110a2e0bc424088db8c4a162c2bd88db0afd45fe37c87269cb715fc44dc62b1be5050e44d81431ba9394e37c8df287971f5407d8d6a8287226c6818de50796050c0ec8d89007601046658d531ca604046ee4e538082354c01d8ccb021a03ec9908d6a828711cc24283cd1136340c6f283bb07960b9417a81f70286010498e8d5304f64c7a0a1c473090a0f3444d8d031bca0eec28683cb003e0b9417a81f71b12394c6658043077614341b4883b0f02050c034818915ba36bc9568d6b01ca03fc575844f1bb9394e6c4801f0072354c0698147828e4c3c3e84d6186f6034c8bf91789137226c17282f503ee0f2c7028e5319be00ec6ce8515007235849808473090a0f3468b8e5b00e6388c1da8add265e0df471d4e5b91360f2c7298cdf007636749808e05003e4c147848e5b1c920dfc7114e5b91360f2c7298cdf0076367417282f503ee381468b93052602388c0da8e5aa60b0bd41758185030e06546e18e490a724c240bf4e5391360f2c7028d17003e4c146ce8041264a39240cc8387264e0f6c729860f0a4e1e6c711532791360f2c702801f1a2e4c146ce8041264a39241c381991a863bc43c891091072388a992cd61020203ec71d87d51af94c160c984e30fa244dc982915b1c454c161c08e2291370f2c44d932724cf120423991e78072103a44dc2e505ea07dc1e5889b264a4c8c994848508e60f348f3926703ae4c140388a4d032a01cc9968e00a3cf11cc24283cd007200ec0eb850d07764cbc6a68d5b0c2e2bbc0388a4d030e354429f91e6a65f01c4039932d15ba00ec01c931d003e29340698ab106d219dc41d8af10f02154c0a38d98a65b00e498e853326594ca600f8cb5007600e4683930119f64ca46898533263a4cac1cf932d836a476a995c4730902103a379c5190de615ea994c19510e21f4489b91171a154c9e991889aa64b226c032932387b602e298ec4730902105298dd19300d547361dd91cca633226489b917891370bd4175889b261302ac1125267999e00ec6c64d659ade2a8615191ca91370f2c17282f503ee499c98093090c16226c98c8cc326362a848c48d849543499c44d931926362a8417282f503ee0f2c984860b26024c742a2912303563592168c4a905a1359600f8cc31b320a8c6b28049264601ac1c38d8ca647140c30585890f2222542d383b700094c7698e8a50a637)) (q (ReplayFast.packedGroup 6 0x14bc46447739b8613860c68de481d304b4440816902ca13840748772886306241c6852b0861358625781208abf157c8bc4d5f8a0606442ac4d3d9bb2389c07b8db69a47125418887169a3f42e41a34d1b80c63cfa689c8250685342e0208d0b00b202e2685c0a90081341e6838daf033236fa683c18d03223782681c48508f60f7267dc4af242642d48b24cf5815202e2523c041148e02a465c4cb5840249b407b48db8a2e005c17884810a66236a523c09b01712126019851519f6138a2bbc52b114d05ae0279168808301040a18a47109233d40b58e1f035a346a0b5c041028611cc2408e2b02d6147c01d815b22a609e420a416b99ea05ac4248e2b0082050c2c5848508e60f2417a82e5090207c46858005032a32d401c85770b9a147420a4cf58082291c09a810d021e35e467a4cfba1fe45e267ac16b19f618640a18a47008204d4424853f1a3605fc67a82f5021a0b94087801d007607c46838fc50076340c69e80731495341e30c837f0be6340c69e8a5099f7050c523848508e6010409a83c91092346c0b58cf505ea0434172810f1c020ed4016801d007600e40f88d991abe074c28a8d61265e2b741be8e3699eb291c42481431c5633d468d8d1299eb05ac5238e2b008204d4086810f1a3e04d4683837f0c320434087801d19f60654683803919ea44c469185291e6938ae0208e2b148d21260208a47109238ae09a810d021e35e6038801c9ab7354c6a3d0a50f9d212652382f505d6212269ece01032a3632695c5271e69342e68581d30009340e6bc8d0699e718ac2be4a479ab60b9417a8d3d03e2340c0b5814319e6291c6a38e5319fe34ac6a987d1226e20e498b4d2b9a7e07fc6df4cff9b0a07fc6954a4799e60bac17a821f05ca34f40f88a47121e02248bb894c948f340c0b58cf305d60bd410f82e51a7a07c40208143090a0434239810f079233fc00e8e2b2616291c0e98d8d06fe3662523c071148d38ae242847b1c5533fe0b582eb05ea087c1728d3d03e201040a18485021a11ec239810f0792007467f930b1c5748541ee4cff80e601c452b4cf385ea0b9469e81f11a0605ac0a1848508f611cc67f8cf319f6061c1ee83c91a0e38ac90a8e7d1a2538be3a087269c57121423983c91a0e48541bf8d129b7717cc1104d7983a6363269ec041021a043c69e4d5b816a0102681c041021a043c6818d3d8266347e01d801c9a0736dc685804102d60bd417282eb03e200140e98187016a087c69c81ff148e01c49814cb5821a043c474801c8aef189c719454985ca11cc68141a78a2e162c31285330b96356c2bd404182d615240d38e1f19b6344c087810d0aee04d400e801f1c0232d46cc80411abe347c07d8d789a3f043c0868135003a007c6898e1f196a0fac6cc4cb587023cac69e41a78aee050c17a82e50a2e32d42c586251a36069c0f892669a37145c2c591990c4a121423982f1090249548c586a10792192433185c8996b15dc17a82eb0356212679f8849044922864508dfd0702386a450c385071637da3d0c1a70af91b960f884ec8b0f02ac891457782d60bd41758e2f0b0e331c2bb93230442338c1008cc719a632d424282eb08e60bc41e48ccf06fa0ed466b91430faa33ac1578cbf051a2cb22bbd3230dca161c6638cd31c5e05ac17a82eb0442338c100861119a632d424284730792333c1da8a59169215dc5ac46e59c5e050c28b816b08e612040c2930d214e3f9c2074587828638bc28b816b0b0e06140c6930d214e3f9c6a885e1820236ea2c3c16b1c5e14dc0a18517090a0bd408682e508e6043c2c38cff009617841e48e2b1a0e01ac3c8878f2212220407b8d1b0b1618942e685c903e204cc8f9801d09fe347c0a58663231517862c38d0b0702341a2c3ce2f0a6e1b941bd816b0286121423983c91c9a3b2c854804b040203dc3eb87d9226a1fec2c385e1070234f400245e19bee363430887a08b0f012c07b87d911421fec297820106f6145c08682e508f611cc0878133003a44e4302862b249a178411e83410b0e072c09385d109aa1c9c0d891daa2730dec28b857f0af6052c2e684ed0b0e356c2f086111c360e146fb50a99b6e0e046d94ecb9c4e0e047044e4d8286145c17a810d05ca043c2c586250b9a15fc0f8814b26251b960b58e2f0a6e050c28b848505ea0434172847305e2120408783c91c9a162c31285cd0b9207c4099801d09fe052c8c586630c921b943934e4d804204340878e4d0266007402090a9009601ac3c8878f2212220407b8e271c123b2c6b150a99c9a043c0868133003a01047facd5101f604046b487d51b7539360108e4d1b6e36cc6c284e31e5743fc8ad4e4d8042012c03587910f1e44d444080f71b42138c7044e2f8a9205ac6898cdb1c3e36fc71793231c9938be025818d004203dc3ee91e100d60e047004aa1954235e2715c021004e341a6bfd1710115356e172847322fd34f60c984e28a931524687cd0f19a60dfc6674d0f870e0e346fb4cf99c7e452c6fe454982d642a40cc854919f24c8c24284731a7a0f240b590a91a1e15242a38d5b0c3235fc6fe83a1076a31226bfc16b0a9242a469e8d5b0c3238ba6adce1b1c4e37dc3078d5a9a7b05ac85485491c5635fc69e4e2b82d642a40cc80050c324c8c6d085270f363632687d0a902d61524687810d08e612040878e2b1a7a) (q (ReplayFast.packedGroup 6 0x1ac0e58791013244248d947d9821e184444281cb01320ebc4c680f71e061f624c6cd851b66009498d9190910b32d46c287cd1b6521ee23d82eb05e2120434e873b239e19223e9d17921fe45d226ec4dd10f6375226ec7d300ba05743b98daf0096008c2708021110a37741cc88db1bd239243ee8e5309b922163e9806113191f4e0ae877300460434087801d1baa21ec3e98884931b03fc6b5489d875e3962442cddd1eca4c123e9cdaf05d60bc48a187d5073237bc1578d6b051a26320aec15d1baa1f4c43dc3811bb11f4e0ae802300421f4c0ae800d0082007c01184e1004236bc04b8de9213a02cc69840978a6e003402082f505d6025c417c3db043d1f4e29c81ab19e637ca2f0c0b30081135e055821e86cf14cc980415d801a01040118021090a11ec29b836702ba0e6498082ac82bb012c29b803f007a007c006802109c222840ae84d71a9a01ac3e687910f1e072c8848881232203dc1d792151ac5135e450804b007e007c270802100d61e443c79109110203dc26b8ec122f2365471f83af0f9a072c90a44d7807e138401084d70a2a05a46d081fd012f004428b82e508e6162c31284ff0c0639342e480970b950d9e010802306ce17843cbc48108e60034020876f807a103a2f0c51703d91366069811086cf008c0068041007a3fd2156c0b307b907b60d58fe682bb355c0808d6f1bf9008e03280231a1e008c70083811c3d008e01182ad1b7e012c6858de11c02009c2708021021e0d9c006805d02ba34fc0358d990f221e3c0f69109110202647b583af22490d9e0118d0b021a043c1b38d99086304cc01f801c86cf0ab40118dbf09c2012c700802700d61e44884887a855b008c3b982ad00922a82156c0231a1638043b9803f1b32145401384e123f105767008515004e1384087806b0f9a1e440e5910909b20262011c02302ba009c6fb415d804605746fb420b809622aa0aec4e10a0e008c8f785071e0e01ac0ae83db1c4e452c6ec415d808e34e2011cd0b09c2008c0ae800d007a00fc10584310c320ab41ed83670a0e3c1c8a590ab0aba36846b185290d92398c15291ad03fa178441a883b0ff61e04120814506821f4a2f0d14b23e620bc72f876f19f10d9e6ab80fb1ac90ab630c803f007a138401082ad1b1a355c69a8509008e01ac3c891e1226a22440a2855904c614a42938e0d1c22178470442ad8c3213841b3883b22121e5c446806b2156011c02485291a52352c15691ca8bc3162c320851d233110c6685802309c2375499380b31a62011c8fc420b9a16057401e800d00461384105806b009601246a88d6926421782105cd0b02ba00fc0088023010213848f08891110a10c4025820a886347844488791221213840108daf1b66371c30c858b0a7a47cc8558dcb0a5214746e7864109fd082e28484e10f2244d40a28871060e4784448878f11022274218884f196618340dd820b1d6522166c68d891b0a141c30c852b0ab1057601184e1021a043c3b9815d075e3bc4795806b0f221e3c88488811d9645cc6c68db30266221400e805d1a693cae086810f008a012c00e81331b093bc6685802302ba1dcc2708ef1075e13843c891e1221222447659173113a36ca0aec7730046342c270810f0132072c0ae88710fa24784778c06b0096011c0598d2c82bb0084087809903da072c3b984e11b12361430c804b0a5632d40358da10f1e47844408891110a42ac77840239a16008400f8027004a008c0ae4ef187b634d20aecd8d1aae147c0f6827902b93b2e1d78dd922e6375272cc1cb0131394e0138dd49c9b394c72691549ca711ec17582f10902192438d873a9c9b162c39a86270c05392629780f702d208346984dc79b7e371c8a58db29a17019467a80409a0f446438b44e1804206146858e491a0e393471184e09c9b39346f081971b1139360cc81931b3139266858db7030a291c6658cdb1c4606546614d0b830a39246858e23807e388a724cdb7030a38ec29c8e4919e633ba724cdb71c76061472485391b5633ce28b8cf29c9314e428b8185032637cc679c6fb19e538ee9868daf1b1206246654e3788161c9a3bec77d24e138ae7158dbf03123662715c191032e3612711c51f03da0562702c37d0706387a6f2c179055d370e086810f09f600726dbc0591b3b02dc0204d4386f648ba68bc37b23dd337e85e9174804300847114773821a043c09a80630039050e01e809880431dcc6ce8e050a2a00cc2398485078e050c6a180211a2e370c66f8381008e36dc8fc4dc385ea0b94087803703e602626dbc7731b3a064c6f247cd8a2a00cc3e691748ee7008468b810d021e04cc01f801d008a1dcc7158dc30042345c01f848508e6043c02c805d19be350c70283c7004e02640e58de503fe063473e806b1c921e3c3c9851b0a6e22043fd8169047a14c43028e590dd606c42be47738ee601646db4e2b80c636de0108d171afb00fc98a4143804202cc68b40218042350c040805d02851dce3b98cde9af3062403540218102008466f805902850086040802109c3018c020417b80be0a8c0bd40219b861384010877387023812010c07b008e370c3b98d7d00423bc43c780e903fe37923b9cdc30042011c3b98db71de21e443c791091c56220441982831af138ae26b90cf1c0936de1c6838b1c921f5471d4d79821a018407848c9841a) (ReplayFast.packedGroup 6 0x450e25d9244a27316ec394512b9baa2392317c5750c5d449619291409e0704e47814ecb83820cfc2f882d51d96150c2c25123a57a44ac6b051198e1e071417d50ff8baa434e04d8ecea19f1a9c7ae50c989761cf285fc749238142f60dc81f2a153125438b40ad815e02b2853c10d04a24322852c4950622045480dd0ef11653fd69678fe78fda1ee233fc56b02a619fa7e2c64b0dad39361928e4d19793ea61928d1f19793dae85c81209ecf162c0f94f6581ce041a7aec4bb0e753cfe17782e305ea229279cc0e517e93cae12986488efb1df48af4f098b3e2bb2783c3a90b293c0e128801c9b6f12746db840c9de71ebc0844de98d6e37a2778c49d078d3b2e1108ecb0449229687488a505f53b2e02d923e9d83437c1a54e7d84a60bea33fc67f0a45398e17d90e9038a13fa70fc3191c3d224e02f88929cbf054c0fa4e539a3e4592726d0b90685228645090c89c93070418c801f21a607c271fc2db0421389e0a881f49c3f07cc708c26d05f5383632f88af10a938262fe84fe9bdf09b40fc4de98d6213fa6f0c3f90819377619090e09bab1e2c1a34dcf864a04826e5c5f10c5d371e0758dc3895a047a6dfc319029222841404db788fa0f1a6d9c59d25651aae0ac803b07411a8635086ab09fd369e2f285eb09fd368625b83dc9b3307040f945e78bce17b427f4d95862248c26c9c70722a1232602788c89abf14ac6af4d8d831e3ce23cdc37f0f35361619892888f2f149c3cb44858a0a121204bc513012d35be25692fc9ad70c2491343538de20d4a6b4c0331e1135960278f6a90370d7440d480186ba200240cc35d10310fd61ae83f4849b04c4126478582621e123bcc1310ef106fe09781be9ac70c346874cf9895e33e2675c32d19d5355e25992449aa312cc66348db8636236a44ec31111391a8e25d86a29a9b12648fe4d4b8066464269fc52125f534f61c2921c9a7301548db4d35831e42fa698c1b31f51230e03188c29a5b0ccc85b88d9095e33e408f868301ba10d2695c33f0bfa05cc2c24d2989160f8c2624d0f89264be2685c49322824be2681c493068e437c97c4cff891e0c2422384c3220a4bc267cc3330e5d33ae255921699cf0f1c1e7847d01021054065811099c712ac193868b25920d2a66dc4b5067a1cea66bc4a70985334e33b8410999f4b4c3b880f89997129424784c2998f126426a44218842047a661c2e905be07ca65fc3dd08de135265ec4ad01ca047a65cc23322f932ce2548707098a454443985d5216e46ac04d81209543130c523d14f0e5d263619d901a91b719cc39248a185de0b840a481f2913b125408b46a38bf61a8c39b488581c6046a43dc1170f7a235c38b4869889a1352427c5c70e511e363c6812085ab0cfc2f88738852f14741e54295852e0b5414a47d98096213a3e9d10924211e5e2818d928ee712743b7c3a51f691ba629a86e90b01152622484470882314226ec4290d81121629486cb0ab5025e1318144804700cc7794021a3ea05a200fc01f0046008426e8549012e3d949954097890a11ec04b83dc8a93007c3cb87728047007c0118db719ae334c66d83891996137465c84e10a921dcc6638e7d199d1526523847309021dba26ec0231b6e13721b3c5150fa5007e6db801e834f02542e4401f804613840d3837b199e0e6466d83670ee6291c01e8cbd1996334c30c801f1a56338a00fc023148e13840d383670ee6024c0868063026a4a1c010837b199e0e6466d8507003e00f465e803f19861524673851d0b1621a42e64367999e0e6466d85071996334c30c837b198e14ac73e90ab1972222c44083db00ba331c295837b1996043467188ab040201440b3836b246e32fa0d3c023148e00841b38cdb034e221466141a78046291c059802300420d9c66d8ccb148e121423d8cb90fb2069c1ee47d98faa32fc0268021199e00cc28a84e1039602448ba87730f96331c4408f6b01ee14c46718ceb11b6450a1b3cd0f0046291c01087d919b602cc242847b10f60d9c1ee487b9972332c24282f5021a11ec175810f0ee6331c10f81ff1292007446d83dc8fb3008c5238cd3199e332c27086190fb21dcc66380b31cfa32e23ecc507001a1f64446914b0ab2338c2948fdd085233aa3ecd1090a0e007c91747d380661f4a2a4d1f304c63d9a26ec0b3148d0d96019851522e90576086810f11d60072011c15d0046008424282f508f60bac3b983650082017410f887b07b90d96059836506f600840ae8773004614dc28b82f508f60bac10f8d030b16189443d86030af6228437c91430e750d9668580b302ba1dcc1b2804b008e34b21b2c2eb02ba1dcc17a821f09ba043c0868aa1003a04cc6e191b91a16008c01084e10fb218942a48d351b6636340ff8025129223ac035836b0af21e3c70a888106ca3dac2988e108a9304cc0ae877309ba1384013806b0f221e3c8848881113a15241d7919122f233fc7ae454989c205743b98023004204cc44e802700d61e3c44082eb05ea087c29b84dd0a2e043c04c85c9039615243e6836b19fe23ac0b481650af214c414186c31b4d22760878d85131a22743e64aa19a16008c010815d0ee6137427082f505d6011402e821f10f61f64442c1b11c4521ee00b85370a2e162c312860309fe0dbc43d857a8fb322143ec8df71a7a009c8cb4885821e368470480250f9a))))) (q (q (q (ReplayFast.packedGroup 6 0x43cc2c593ea9e133c2463d8b050b423282784d3710b3a3c229b8d3711601213e18e884ea81b43a418e8a28a8170c7417d54098a3e1722a03c33d09764ff42fa873ea78b327c64580d327894ed635293b4a80b203c3da8d6aa807165c0fa51fb865247eaa00c54700ca06da7b2c4411ec91ffe069830924d6099423287fea7ff43ec6b547bb848e1eea935c30901a649ac6b553fd897613fc6f485fb0e7d191e876882484b3191c1ff8258a7670cdc18a93b2a7f71a3432e537586664dd29fcc16f067642d2272c46b09c94d8e1939362a7ef2f0467d8b82a7eb42dc46c912285e30bc46c853e9862a16f43ae849f22154f9618493e91941136618484d88af34f94600445b8af2116c1d053f385fe4f8a9acc4ab26b14fc62e784348edf1dbc5fa53c9a18e22cc06593c884cf091c13353ef861636ca9f6ce911ad5396e24f8e5aa7d713ac30153b588a247c29c3cca9270e4ed29f4c0d3218d4f0e06993c2a7cf4e845b753e5a746300a9e1c30919524f0c87d90c6a76f4edc41153e3864e0d1a9f0c5bb0e454f7e41188d9249d4f760728106a7b71ed408853d9895a32429ebc5970c394f562cb92c4a32f203440b828f0372057c10f4657867a465a327c64f0cae13a29e9c53709fd4f4625085bb23f93f9e33887229a1f4a6c7f38d0ea79f127c8aa47ff900e1ffa993d32716620cb45b853cd8b2e16843948baa84bb165c24f92c483b70c343da87e90fca044412e81daa7970cf4353874d0e754f26325932ca19f0cf486753c78656203485b828f0236057c04d821e9ebb0cf4353874d1eb94b6e2f992daa68b4d143db533381024cca9e2c441020d4e8e9d1939ca787301465382470caa4f060698268a77f095417d53bd83e600fc9ddc51b02b54ee63328d90a76f42dc6b053b5978a438c65353b3838243b446e87c122454ec624a939f193d423e069908ea75f146420953ad8a3215f427a8680a757146c0fa53a98ee62ed29d3c6090e2d4e9688d847d22d54e8e3de88d721c54e8624a8b6d273f4e14871539d892a35aa9cdc82523814e661fb9398a1db0c4424a87b5119a43b2891c33322454e663418434a72f1ecc6b553958072036a6e3c32b1b8d4e4e2758680a1db22748768716a7231ed408a526b8f6e201c13250d581d612b4149926b023d099e1a190d504cd4e3e40387c2a71b1464340538b81020f3a9c4d0fb04d14e1e24a938591aa0d346b550f1892a43c29c1c67509fd4ac624a8311256222729c0c1f703e600fc10d537fa3ea4ce69108d628cc347d4651465da672208a26dc66109b61972704c30103b917de2fb8e08a6fb12bc199811ea6f70c6c33e9379893e1caa6b0c3331ac14dde06c911a879b12741e6847d08294dd61a390b923e94dce2f99244a6e3169463b536f874a18041ee536d8baa026c111536ba4aa088a9b4c7af0f854d9e22783f722354d9628e85caa6c744ac3985323826e04d411040ad815a4c8a9b0c3a91f694d7e935828ea6bb4af419984af24594d6e5618b0719f62c0a9acc6990e65487e387921ea6af17e42ff84fea6ab0fdc227849d08194d4e3b984eca5fb145c2be84f30b950a2646c92fd0e0e0cac85b88d91ac20a2404d88170372089202fce2f00be087a991c22325d205dc00e4289865a12bc67c8289023d48fe99192bc9cfb1c3473e4e2f844a087c29f923e8ce70c6c3398e2ea6a342ac3e9c7d311194d3e1ab886ca69b217c20e534b87fe121a9a4c30106914d1e3e193458f5e041a91dc3dd075248ea4fac9f500394d0e4658716a54b0cf4952531f874a4c7a9a0c88d0aad4cfe3e187af02054cf61958b30a677493c47187c719794ce646c8cf8a66f1d7443653359fce078289ec0810b2e44f2999c597079d4cbe1938348a65b114485d532ba18a22ca311c54d0c454ca62a086bea64f0ca41988c04a6470d3447153219fce076a958c7bd25614c5e19c9316a63f0f742f585ab078d4c6e23f8471081d4c5e3a89150a4e31ee43f681de9ff714cc9384e91a1be0d1a210c4ad08413a067408fb91ff63a42740ce810322065c7d25315912e223a029c05300ae087a138c2ef04e207ca989c7090632387c0f9847304f61caa986c54f20914c2e05b92899d263ffc0c48fc284db0c6413692889d0339ec0c58e80a60b1d1c43653038a7e180a980c4bb0e7a1cec2fa8de88cf70c6433d85c30e494bf62ea92bc9de73bcc3e152fb8622431a795cb71166233ec5b64efd81c63bf2333c3fd0d3e199c7954f07a51e3c1c27f51c3866612bc8e192bca5f33ac40ca8e7ea16b0ccc85a52c99d123a4c0c78eb0a463020491852b3a16e47d243dc311092a21ea80dd01b11394ac646b8718a513079c17d527da30a15f4938c5350e7d46e617781f0a347468c8dc526d82c22ffa933c57d230a14d439c524d895a0ccc67580eb2385423e188908f218d48de40687b2a4630d3444e522791c61f1c8fa50b58382087c2c2809b0baa42d46b0521da4ca05f439c521780ae48fa90ac0cb050142d685a92bca4232ffc5ef854d180148260718292a32312dc19e86b9232147e619e9150a3eb12bc8b251ef89220edc38b51c186420d1a8dcc0e70d320a528bfc0cb22fd46ce24e927ca35b0c1438a51978d721cfa8c8c5ef0e7d236e2de875511b545fe0408110a2e305240fa51698bfa45328adc3a90bea16528a8c5ef2191) (ReplayFast.packedGroup 6 0x298426c93b305722c7c5e085db046236142a7905511ba41246b390a889b32f0c5df8ab5046e167c4358df51be6413c46584ed216e32f49d441db8bb60c3495a419f833e076c4278335062e1c244cc820509b2138487487eb0bf231f45b88493065e35ac9d087b3216e32f4648935f21d24d4a2fcc335033e1c2418b81db040a266415c884f09b213843f585f90a9e23843f047eb8156511a270c47327aa13823f0c84f066a0c5c384895516ae0ccc257933b09262d846b593a10f6642dc46c811f0e5e0374341935305de346c15745f9840a0cd44cc819f05720c5c0ed884f09b21c245128c790666124c6b593a10f6642dc65e938f1919136654b8a81066612bc2498d6b0f6642dc46c8d611b0a1cc404d8a5d0baa44720edc205033e0c5ca1683350572266418481db0fc21364583813d21ea034c79587eb0a2e2dc42be80ab0bfd13662a788e1223e24ac55180ab0bfe136449582250bf2482288fc13d046e3f0a470c5db046241548c590488fc30c2419a831705721c245128b032892034c11b87eb1b122db4055933c83b750b43848a971202293c5498333095e4cec54481db14ba02ac2ff88e1223e36ac3f0511f92021c240ea801f0fc123863848df30fc3511426cc1c92411076e3838d85045a06ec46e8df303b602243b98a80833f2664102819f062a0ae488f419f93320cd410282b9267e4e7c9c388e102764ec49f380ab2766070485a8ca527ea057c2a787b30fc2067c26c93c380ca020405c53b1895e0ccc18482311b0a37d46f988dd11c61ed43e38cbd01a635ac8638493191e1dcc63d48e1895e23849f381c103e24fd404087b309b123862ed82311b0a237447087b521521e1c26c8ca50102153c9eb81f4a73f072c54b890311fe2a5400593b314b94cfe15c8999040a447e50f933f273e08dc88f539f9f864aa495391bf079e3c2288fcb05223e4e7c581533f827a50bca244a1f8612293c54a80d32899266619a820519460ccc4cc933f109e31dc2498d6b0f6642dc65e8c8b143e4e8618b8709027650f401f8f2b24d600340f3824500820bea50fc335062e1c241028a91143e4e3e9a9935f838a0dd4904535383e207cc2cb84e105f609541bb9286a67f0cd418b870901a60c241028a91143e50cc58087eb16d602ac795859709c24cf6a2281c90bfe482624f91610e4d17fe0bc85ff04453cae18b80d306121c94962864b09124ffc13547eb862e08a40dd849f258a1c9c2cb864b0fd607724cccca105724ec22bcc24701a603540678189267d0356123830901a647d49c78264819f0ccc071935e8017176c18492bd11ba238c3da88cd0f8e22748638db31ac201ec06a80cf0116027c0054205840a12ec19c873b117617ec2fa857912ea0adc1618bc11e562e0c07180f9163e0cbc4ba8bbf0d0617ec2fa870b1786266490486af09fe053485487c1101e046c14a81ff267942a618887b5119a2274854808128054cf62198f80a4130c445c180e3176a03d42208dc71f021f043e188cd0f0642a430a86da93332f0c5c180e3177e2ad4116859f1f0237cc827935301e915e610284bb06721cec45d85fb0bea03e415b82c30af20c5c4cc832f267926663418999048e48244069450933326649e745798d0615e46018b6f065248249e1881508c21f1c8b24579a7420cbc34184950af24f0ea029208a72f323c913c0d3242711040729211a68e32f2878c4951ad61ecc3de90b711ae32f48718c8c9e570c5c9e74205856e0b0c10294108cc336148758db288cf19548784205856e0b0c3308c05048e504c071830927860c5ca2890b7101a459408d828f08ce205c0dc820516e20cdc9e34661856e0b0c33082c3056e48447958317048e514a795c4af244e36149098f2b0616125419b8289272d484616182b718020c24a09857926760c5c5fa84b728b202aca2d83372421516e055899928ae0e9425087290b823684393866926ad4846600933b17ea1c1c3d987b711b24fd43c192bd0372175440b8223034606ac1b58bdf242211247f4825f0db951662578b311b0a237447187b50f8e515c6b083a50e52026c1ee85af0a7a180aa28c7b310065142a2bcbeb28ab124c6b55453a3ea1f043da880528a30c240698d6b04d212243258726a6bf4d7c8fa47f38bb612bc123832d0e0e08b493781bb11ba1f043f9544f87ee34b2a26d0c721de21aa26bc16f09ad512e8758716a84b12549c2886a8fe71fcc3999425042151265e0813d1605511e0e0944585f60a6410f5443963e2cc4a1c8b609e73038c79c541586565052879c51721e551062908680a4db2dac9368a90a87f184c81c543d8436056c28f8724a87704e400d801701e60aba337c5c30cde1c92a1cc24721ab0cac86a5225a44a1b6aa1bc1911ffd462e8c591850a321c92a1ac0e314c54d661969358a8672a4409e8b00a863439495391bf209a0f32a17d3a3160950b687292a70e494cfe19684af01c64cfc08f542b862e396aa14c20d1ffd484e60192131949509e25b8d2ca84b0a3408f542388a21c02a10c2ff0691507e1828716a83b0ecc624541b87fa121aa0cc69f0d524a3a321c5410c85505e8fa868d282b1f0c4089208a8270cac1998c04a4df06ec18387e4a413091c9044661977e2ffc64f8661048e0ccc34680e324dd4cee199933aa8234fdc5e2540f8fd21f9412f81dca6e3)) (q (ReplayFast.packedGroup 6 0x364aa1ec30f0b3e341aa1ac31521d94a5e18d849b252d50ce071934722c935261d28d48828f14540a3542f80aa49a26bcc0251af14c66025818d00d521f61dd802d263221f2148c13d052150b68a090aea25744ac946542ba8662efaa08c4a9098a453c67c540d88fa11bc2065405892e10349f3c47509a9291e2538a4682ff015c0bf53e588fa3bc29ebc09503e9294e2d08a52a7ab0c5c39253cf81c60cac70850bb892e113485d4def86320bbc6f753cd90ea4cce3da88cd113a4ccc6914fd3a5ee17243878fd2a78f4bec910811ea78b35ac9108cbca76f4edc1a5534984724d2266bc30519ae37566ea887ea4ff0c1411c859f24fe4d229d8c3170eba44e29d4c75928554e863aa84d8a73f170433c872aa72f0ccc927538f85fe0d1a9c3c74709cd4e0e252843909854bfe184811480b7016c97f41238666048a9afc331154119be18e866ea3631b7c8d84097805e025a978c30925e14d4e17a801f0b2e0b940fb533f804a0012759c1911d6532ce1998cb2a53f08c494f40e9809a03a2941c3052505341e2468d06a56b0c0c95a533d832a061c8054f59894e3d64261532f885649b2754ce9706fe3aa2406c44708762bea3ffc80d0ffe3fe2993c30d022d4b8e2df8ff0a583004c0068098a56b3a4408b52a9a1de21ba952c32519794a4e25492e2a2f70c948bd527188f2120c1ee526d80c20de2930c7bf098948662a284fea423111c2228c6a9e0f13fc0e28f06a3cb11f42378410a38b0c6c3954a47948e13127acd26110e53afe7ac81d71d7d455e099915684a30fec128503f80d20422129c253207d465e1c3905a9a070c34681518b8606045a8abc13703e5448e182932ea1eb147c2e850f1999a437607f8d6ca18f165c00f50b1888e312a138c31904e1342e18682351a152a862538aa09ae713bc6b94f9f865e38420a7c14f0085227e6e389b28127024c00e425184a2227a0f2c51f1f3d047625481e5023940fe3368d90a02b111c21d844518a909fe207827f08193f9e97b85d0880f101c90c4e638632398a7e8cc251ac62b5a7b5cbd71b8e30ba795c01b01e13b563da8d629c7f0b7c14047bf8f7e047a708c4a903ca047a6b3c3251ed509ce1398e109a1f1c2c1278fd0944b111c2228a78943f149c2ac499985de0b8c1404997891a46b2495c48d0916309a470c4a90989203610181ff20291ffe106903e8ffb0c1486e47f3888a2d4a3f7ced503b23eda3f5c32f05a11f9e21d844718591f8646c90b703820cec89147c58cca4e0a311c3e10c451dbe1ee848707f24d5a389cd6321be4d222fcc49f0976455c391910b22c20b7c2fd873c89b3127c7f34291811216849388d62840b42c46c2419f81121684687400b840a002c07c84bb06721cec0cf8a61177e2c7c11891e505220b1c27382a7176a03947c0429186720ae411391c517063ce40b08f70833f002c07c820506720a440cf84bb0e761a0c16391c5044e3ce426c944304623e0226cca6328722a22148c00b09764a94273819f040a03e445d85f50bf60ce439d86830e16136418a82910bf21c44270940d279d17e62fc854f0e262dbc64780d301ca110419792108e27195436a88bf119a438a2ffc32f197917e65b6832f0bf113660cf8205001603e425d92a509b21c4c18b84e70bfd1c4e102800b01f212ec45d85f50bf6067c95283390e761364273870b0bfe138487493ce8bff17fc1978aa316de1c4c5b645ff8bf243c49cb45f9a1e2329226cc4e705232974544832f244e2a4a0cfc00b01f22dac10284bb11760cbc54883390e761a0c2ea819f17fe49b41238291101e204c40687b50fea076c580831528a24f920edc22903b5067e00580f916d612ec19784e7254a322c0728cbd26d24f12005c00b09b22ad45df8bc5040a29840cf8b83282612bc8fa87c711c617e458f80ab252646aa2fcd1f50f8a1fd42ed823102c238fc06744d980162efc5e2820514c2067c5c19413095e47d43e287c70fea238c26c8b1f01564a4c9b544d9846e176c96041db83760842005c19f040a13640058a97180a504c0ed83150bfe091c07185f9051d17fe0af816116e20cdc05591868bf3034c184880f101a1ed4a2890c71951076e54b8b07027a301412394130612076c19b80ab01a6038c132926b100611948cb400b8bf215e42ff8205033e13642fc800b109e515c3d990b71ac2026c3b783370382495410f476f833e504c2ff84d90bf2002c42794570f6642dc65e8bf5096e0c54a2c400b8af2072c4cb899b1806002c9d98b308bff17e426c819f040a17fc18b8e5b058d17fe2bc8c031586167c09e82372551076e0ed8231046e2a8a2fcc19f040a17e418a8a63048e0c2406991f50f8242dc3da9451218e2a522fcc205033e1364531824728260c2438385f9286a287c19b80ab232e0c5ca2844d9833e081426c41dba64e076c54b8b0716e2301409e81bb048e1ffa0edc5f903b617fc38385db0ede15e4561476f89c21c24184813d03761ff4795859703ba1f9c3f790b7069a32f4a2b84a10edd076e0ed85ff8af22cc20edc1db160a24a4496800a83b7176c184870703b606ec3fe8c028bf3293c52e87f314c513666518a910af22ffa0cfc205066a067c5df8bc514c213643848317057213845e0854f11c22c7c05585ff0fd62ad411b93cd257645b482744d9977e2f0c2578333040a) (q (ReplayFast.packedGroup 6 0xbb41128d1b16b2080c697477d8a0618242ea82f705da1df405882251a6e346ca268db48efb165c17b82e703ee34241db81d715dd1aae00190f90fba1aac290877c8d8b1b14a29477d8c1217542cb847108fe375c31883b318920e6c20646ab800618242ea859721f21f74387870d026613fc6eb863107660db462445a7807600040ac81cb0a06000c3ee81330d5651946848607076e1e5c98a85a68d5700ec0008159039611e409984710e1e120c17c86430a4e140c02c80030fba0ecc2d38899112a44dc4468839222e3da469280310d9e390c67b839b24d1157e00186090b2e380c1d98de30baa43e43ee847108fe18c4624839b0abe1f7487c8c490baa0004176813311061aac6e0858504022d6237bc6fb0af91b1688486d1111a1e5a13cc27920990dc60fe82011a3633220b3d193263100fe0c6804b1ec64c62001c7dd00021c3c17b84830e1a0be423c82ed08e21c24385813321f237ec6e68e21007e000c712851f0b924a3c44186431bb6149429e8db9044238c4714818f0402452c52f8a5711160dc44408a5b0d32059a001cdcd1c42136c71692191bf6141c3ee80010d8a36e492a806307d60a0c1528d751c6218e429480031c521ddc6ed8d3b0c2a01342aa888b112248f48f0869b0832106c7ee8e1d07363354013819900d5000e29486390a0e0d642c48797111a44249208003245d1b166e68e2109b638b490c8dfb1b9a388428387dd0d8a223488486f71a1a376c30a944d016634ea362c52b0aaa18546ed44db80024804362403f9b9a388487c803f1a1a137c71284db1a7e38b226fc70f0e1243d226dd2191bf60eec325847108fe38d426d86fd0819136e57881d71bb500fe6e68e211bf643e43ee80011c4600fc8df8e2502b2096c2908e2d243209e46ae915f0efa137c41b8639115e38c471a84db0dce16742cf8af089bf141c8af877d2212137c8ea52198d961b4471886ed1c3934fe0008d3ea3db1c3c38486250b91474e37e876a9a5f3504699818f1a5d22b6387870928111e3e0598d368def00b4a3146c58dee4c6a32dc6fd0d89150e386870b0a860a9435f43618a0e18e43658555111a44244569467245e0d8432d878f19c1390e36591d31c85330666091d38002480498d50f98002120c23883c91c460f1a3eec37b0fba47b400091d28fbb43e46e68e0321f20e346fd46078d921b2c3ee8e0e8b4f162430385a6a3db43e466851d78c1e063c0278cb4a1f343e41bf838706f600048e98cd4a1f300046e6946d19ba0dec8e94dcd8266146c9e94d718e1a1c2c2a0945e9ab3184c2ac888d221232ec6ac80fb1ae132ee013911691071c3c38692188003068c000478f8b36000c92041af8c3218346f54001835e06143c780011b6233246da8505870e14146de86f71b9a1bb46e882a709091bb6386870b0dda220a282c3870e1e120c17c847908e204cc2828dd10c86147c2908dc51b9a185469e86d123ad1e96446855c8a0b0e1c2839331054f22348849466800314140d78ccd0f1e1e9444588811a6a32ec1ed8505035e339467881af0a0a33340c287a51116220407b8001054e43e444691090de233a48f98cd0a1f314140d7878f054e43e466c86fd19e10a9e3ee82a7198143e61c48cd4998311c423f840c89bb1c343859328854f1e3c0d78505030a14ac66687a51116220469a8cbb21f213741538ced23d2330421583db199a0bdc176870b044233941008b790d322d9287cc167040251a226ec7a5111622040d785050f1e061436487dd19d21b2c3688ced19b20a9e26e8283054e471c66044dd8e1613723d2c1af0a0a1e9466847dd8e1a1c24a3747a5835e14143c7852b030a141c3d28ce90fba156c1bf8cd48fbb06143ee8cd90e1a1c2c36486cb19da220e2a084290d791f76368916e8f4b14143c7852b035e0614386870904f6510437b94608a0b1e94440888b0fba47843eb91090f1e061444185049bff383c3688dfe91071c34384827b28821bc4a338e188a0b1414441838d070e37ea441c52b0ab2220c6eb86191bf5220e02588828f4b012c3c781850f4a0e346ed8d3501ee22a671483db1a751bde386870904f61bdca2047a58f1e061438687090f4a09eca2086f11c32009c87c47a59152012c0c2878f0f4a03dc69a8e0b07b634da454c1850f1e1e94454888d2212141491548a98a0a061402580f70a5620cc14185590ab618643648e2d090a22a4013931923da1e42454c70d0e16384c4548e0a8f4b14ac025883305061c2c6eb80270a0e43e46f687a50ab6121436486d11be213746ef47a58a0e1e9287cc5070e1a1c2413d94410d9248bc87c9446882f156420b9318a8df09eca2046c586ae1b123c7c1b11b8206bc66e8de31c06009ca369319035e337402581850e1e1c3409987910f1e442444080f71c9e14f427f8501245551b61c08e20a8d7182c65a53d38e1e1c349e9546987b63392a33c507070e48aaa32c70f09060be423c84710c86384aa31c3bb22f15186364916f19b1517e21486c6a8bb51746ff837f1c3951761c183891bf5516e238847f0abd51666f594578c1a376aa29c50b07660d822afc5210819141628385051c1d0fc61d9850d0abe0fc2a28c1d522e95136027818f03fe0082766c1d51d99341e1f1859d1a0d5126299853f036d511e295855a804314ac0104cd7864e123466b54438bb6) (ReplayFast.packedGroup 6 0x18d2906c0e314e112fe25f920ca4c3032c08a523d8e8e22ea91ac333197948be19c8738a45702ac11152018ae618d28fcc001000a07546ed517385ee45ca8f5c327256947567e191cd9fd2063c7d84d459a8a4bc28dfc08122d546ee04d935ca327512c95e518d864a4d22310c2310c41461e9d48126a2e700040f9515f86663d628a7d2df25b9445e18d9294833f0c340cf5115860a36ca882d0b9262143e61a08126a1eb10ec0728e10a0af3b5443a50218e8647e27f9cff320ae061c81050ef865e4f12875c13d048e49aa392c31d0b7a1c92870c31d24694356034810aa03b4a9407293469ed31d1c0054eff8eba16f49624ebb9a4643ac95e4d998b7a36626cac1bb045a365272bd0c52621393e46286dc9c870bfc7d44dc9864e3722711c3051f5137362f786329b930bfc9ef93e29aeb091c34790d49ae3437c08a4d5fa0ca0eec7744d5d860a47026acd01d209e063475a4d45a20a131a69fc3311eb134be06e84c8897f453c25f4d25845e45020adc1b302b5348624993c49a2b11ec26a4d11893612d43a284d49a0306540c3901299ef0cdc8c34ced875e0da2660c50f28a132ee24d8cb789621352543c0b51e3d2a0e0e98eec828f00cc0a34a7189520cac9304a5f85061afa52dc2bd024d296605b8eda8dbf1b7c97d4a1fa552358a456c12f02621f92455c2332275208624a88211a45228e32590a491330d5c3b8489581964bea43ec4d320c920e641b88751071212604d8d6e907312a4261483786221f763da88cd0f2f47bc44e4793876a0ecc43d46dfa1de348a362d3cd0985196e040887a8c0f1bd4340458f816e157e770800503a640b22aac5290706141c3678efe853b0a748c645058b16163c11244f389d613cc2e6450380ae49a226fc047071a01aa26dc5090ab10fc6187859f091a1c5a1f5c6df0a3a1c6c8dd4361876a212213cc58b27d61722120c2411526327c2a88c5c84830904548854d14e909062a7855318b5082e885849b024d059e18890e11a4500fe269865a8007012c0c6946a800304cc0b388830a0200fc6e6836100061f740008e031bc6009c1d991790c2e4452000c13302ce220c29085010002346c0fe9255007e0d8400190f90fba1c243858613041632ec884888d048237b41528df10a521b2c2aa42419976442444688350ff60ecc0138613033209045438a850aba0fc42238cd68417000c1b08dd7033200fc309813302ce220c28080011a3607f492a87dd07d60a9470986070a523aec6ac81cb04f1059e01f8dcd06c2000c3ee81670c26140c1058dd71b6a51340258d3711560f6c705420b800600fc3ee83611b9a059c3098cbb221222346af8db1033214120b3ce031bc63704013850d0766059c8bc403f9b9a0d8400187dd007e381c72580270a0e082c6e28de7082f06442958619082d082e01f81330e1a1c3c1058e550a7a13fc2908e5706c2381c0138dcd1c96000c3ee80011a361ddc0fe84db1bce351430c804700d61e443c991e122121fec4488d3d0482121471e834123d60282105c03f00020bdc17685d5041637149848d1a841700fc7038dcd1c96141c1b087dd009622ac6f3403f807e37341b0800321f21f74000870d0266388c28f88ad09be4a3c441853d0abe0ed468a8d1d1a0a3404283820a8abf04cc28f88831b9a0d843ee8e030d8a51946eb8db50c0e012c451403fa1f2000417b82ed026600fc70386c50a3e17544418dd709b608846da820114b100fe6e6836121f21f743868133004e157c725851f115a137c94788831bc6149429e8dc11c9e080401f455f86c2009c0328dcd0006157c1d090f90fba0004385850722e620c48848881111a136c5438797115a20dc3028a1e8f2f141c26d83610fba1e5c6e2852b0096511c41982830d1a35c4050479789b61f7409988830a42395c24286ed0141157e87c87dd000229c426dc4db1b9a0d840998de31bce064428f88831b61136e6e6836121f21c340998199031a392c6e088ad09be151494743619b9a000c87c800102660d8426d855f19c23344711851f115a20dc65b8883199a181429387971991157e2af8cc0906f000c87c80010e1e1c340998e230a3e22b444184ff0c0a149429e8d1d1bd637243cbc18f0f351b16387870d0266381c705851f0b4f14f427f455f80b200ec00085a689b70d8400190f90fba000438782f70e1a0bb4238847f0266392c7018cdd1c46147c68a888309fe378c1da8dc10a7a393c110820116920e6c26d840c86c31f741b0855f0d8a380c05a8d41016e378c8e68d148d8b016401d80010d8a382c2d381330e1a1c3c29e945b09fd1b1601d80010d5604cc362945b11051b1600183b30c26165c87c80010e1e1c34238847f02661b1429e84ff0a42103402c847108fe0e6c93484148efb514c3689109111a3da2362cdc91bd618c40c78a828d5701642d3c39b00ed157e1b080030fba0004387870d026633746728cd10a0614f41d984ff0a4233a41b8855f118e3da22afccdd0a5614a46648ced00c644c21b8c6cb0da233b43768cd886c3157c66680030abe33441d9835919ba149c30485d50b2e43e43ee800105ee0bb41b8863116b21e5c110805d2262136c676836119d1157e00186090baa165c87c87dd0002157c28186ab0c621df41d9887d18920e6c3cb80b10b4e344429086c51a411e5e54185d505ee)))) (q (q (ReplayFast.packedGroup 6 0x363c0ca8619110614740008d8f004a0e3401f8dff0aba22448f084df0f1d090e0008d8f0a12065430c870d0e121c2c1e382f319a20e34012841710e236d43e79135026a151444187fb109a2234947851d048615746328c6707de383c3688cd685e70bdc1738001078e07c42868e0b019236d405891d71a6d032601b82f308fe04d40d4850300ae477c06492868a1b0bdc173800103e200dc23f86270a1e143429f81a90552140c02b808d2291143e384870b012a09e2286c2f705da20ba1e3c0011b1e065430c83c719a21b2c17b82ed15c6292c31381a91c1636d41108201153d0f1e0008d8f071a009457188710c4e44d4705888d0a4e136a050c05b00d6000417b848305ce11c4384870b03e60f1c0508dfb1b1e380c70386190256143c0ea81950a4a148c37886ed15ce2ba456e891d14962b942cd83b71a1214340db8cd10a86009470988710a521a1498e450d83521432376c6cb1c05149670185250d9700fca2e45259c0600046c781951c0e07542878dfb0c3211c424183c705ee0b9c0f9870f0e1a2b74571891b14960edc31884ff289234248cc850d816236d4a268d36814311c424183c700b601ac00080a10a1a225c29185250dda185436580051c5a47e4019819510e244d490c93408d971bb430a80010e1e1c341d9837f18921f6c4e786311b4a13fc3be853b1b2e36a437e86cb18951bb600082f705ce07cc387870d1b3638840ea83b30c2e2bbc48f85a70c6114962388483078e000417b82e703e61c3c386852509fe1bb46cd8e2103aa0ecc48f46ed826a14a429586ed1b720ecc4e7489780d6016c050847109060f1c00082f705ce07cc37888c7112e14a429586ed12920ecc56e81d51b52150c6c349499c62150c6dc46ed86fe51743768e30918f01ac00082f705ce07cc02d8d9b1c4207541d98add11530df401f8e38912f14342388483078e000417b82e703e61854463837f070e00148fc8cd50066065443880590f961f3c440889711520eec68680b1006e34ec03b8d65035236e2454d1f9149a490c0d488a91aca36e2463c6150a1a00043ed800507662b740eb8cfd118e066405b8cc4918f231c2ac47db8c2a143401981d51f9502860008e251b3e392c30c8515032a0dfc4a486f10fb614a429580a10a8637124a4ce4b00021c3c38685231292149429584ff026a37124a4c00126a2367a3edd0ab0fa7008c446405b80d61bec3e981ab0b061f6c02d848308f24a62432c1d719f91f6e03587d303561bec2c1862924e11f4e035870f05ee0bb438587d30a6e0f6c314821f0c051f4e29b847108fe00fc8e3803f0df6000417b82e705da1c2438581b50fa608840f987db10ca33947208e291caa33c41c586171236391c5714865800225244328d971b7a336470c8e3c929300040028db91c4a0754100860b12912196000861110ca33246628ce1040207544a4caa5121e391a432c18500020e2c4328dc51b3e0804297804b1ec635e2432c611090611c443293d30ada0f1ca0e8e3490cb000448d894903aa08046c347db836a0614000870b1bbe36c46ed8d8b1bd633346f3852f00960e2c01285890a1e182484e8d3300ba22e420c8e51001237c43ed8865131e1b343468ded13d214649e9498f93c2391c6314865825a20cc4c78be717c61f5c34292408fb706d4666804b030a1c343848283056620cc9c687db1bda219492e4e51a1ba377a723c56d27a538d60008db51c0e33446c78e0b1c3307540014d27800236c46c58189199933c60008da303aa39523e9c6fb0c560d5c3b54791830e37d2035c0011b5a01ac3c88e51032a37d23c8c06b28820614238847f0a6e476420a406b9a4e33c48b780011b5a386428a80330fa6391c6fa8e351ca21f546c1804900d61f343c881d5221239748bc83af0fa6391c37f85370e1e1c2428b857b03da47b42e886051ba639940e58cb49c6b349c6788e351bea45bc0008dad1c32145401987d31c8e3ae47348529082e18648558dd31122230c8f0842b00d601246c14d27a2de386471a8df5000236b41b08d26a2df38648b78e5106fe38d28b7ce1922de33c41c08e34a2df14dc3e98e4708e211fc02c81b513b749a48ed84148fa73ae4734847905da0bcc23f84371c321f4c6c184350836230c6e982af051a2f741c183851ca207a467847d39c321f4c1be8e348fa7018475c8e690fa6394429b84370e1e1c3423c847122de13fc26a89daa2df10dc238847f0a3210323e9c0011b5a386429486cf07061f4c8b749db803623d44ed844713c20aec0784eb98dda15040048d831d7239447239451036a03fc678545188e211fc8e3d1d908193ae63768e471d720e2471a4eb9a8a633c49018dd3000236b40c585091d72511c446913528a237d275cc0011b5a514c67892031ba6062c28480091b061b2426e8283238e1f5c8848eb91c31514e0048d830dda03fc72354519aa6349e05b8d26a89713ac35e54419bea06140008dad0326061c67885031ba550a61fb844d0819356e0ca81d31ab5474e384870b23a5077e09e81de8127023c04954098a3e0f2a6becd7d0081472600791c89ddb3bb4a048ee107663b6aa04c3b70776416a776d07d1dda0ed483453eb860647029efc82326214ca63c59310a63312d439b531586064f8a984c4a71b094b7e2238d44a5530cc4a214f159e2a50a482a52958aea) (q (ReplayFast.packedGroup 6 0x165c6a641bd866642dc46c8d610e62026c2ea8d56835f12a43df84c082b712ec1d485f507b9051601d815a825b02cc02340c9a26a354a04bcddd116501ae46a834d25e1018e031806b1562167455b406b8b4a167c5d6406397622aec2d08bc6808f00040238d8b1a0a07646f3405b8072173a024c539035a485a01fc62b0b95008e0008195031e361a010c0010046025c01085091b1500860d7806b0046012402d803f00c6025c121823d1b620a0c0008703004204b4446888b226a22043ec832906ae03246d48025028a21c412d824724de203c162829301fe1bf4722412d8a5651642ac4021812e008c024805b00c606bc121823d1b620084000870b025a2234a23868d052d04b61438207012e008c0248db10a5604b489a81bd24810a1e024805b00c6025c0d78243004200040db88f6840f01ac011804900b600fc0318097035e090c11e8db1050e0a2c29587030e121c2c31c86870d26156c6358c6d14fa222c37882c31102398460e87d9040e0c148c18344837b01ac011804900b600fc0318097035e090c11e8db10042000438581bd052f06dc53e41bd8a560004381868d0ab6222c448888123c21f642ee81bd1c52368c012814510e2137c1838eb2848700040c881971b0d08f6035805b0046012401f8deb035e025c0318023000208f402480231b6108f60258d8b0a4e20cc440888b28ae136a0d7c02100463332064c6e709b9008604b806300d6016c0118049007e02d40008db11bb6362c6f58d33035e14240c5820d009e008204bc02300b6378a031c05b0046378c01180c8807f378c6ed8063071200fa031cde31bb6018c11e8096807f00fc6ef423d8002362c6d8818b0a561c3c17b870d05da1c2c1ed853d043e34cc301804f0c0a00fc26d8ddf11161b3c4408df114be20ca04bc0630e1e0bdc386847905da11c438589e107b614f410f8603263e189c6258de70766375a031cde30002362c2848db1031614ac2ea86c90de21b9c2ad8ded1be2223444591351102025c8f48d551ada018c01c942f0582173a031c89123c2222c440888d226a378c0008d8b0a1236c40c587030e1233340db80250fb229ec26f8871028a06ec1878eb28093008c02d806b00c6378c01f823d0e1a1c3c8cc85011bbe01243bb87a703520a8c87840499bb6377c6998049071200046c581850352333401284df23c222442ae93310d92150c6f8423d8002362c6ed870d0e1e1c2c30286132606379c10e82971a6637b46eb824306fe00cc1798049199a061490384de80c7008c02d806328b2378a031c06b00b6008c6f58de30a4e08f40248185035233346eb80011b160a9c26d404980c6230c23c847f10ba44c4024423d9bc603266ed837f1bad02860ca81871b81012601f8434808f000402388651b3d011e0ea81d31a31008e02d80010046366c7108e030142072c0648cdd0702064c3e68045008e01240258d411af6370415185450b0d032617b82e7000202dc0f840a180b6008c7018e2100d622a405040b18c4e4dc2050c05b004601ac050803f0002366c0c98cdd030a061c6e085032635028602d80231c0600046cd851500660284035870f0e1a11c4384847f007e02c42e883af1a9620ec3c0814504b610343788680816311c423f92f6804702840358001004600146fd8515032a0ab471483c7000200140ca82ad1c52032430785271bf60e1c66a823d1aa634340589270847b0004002851500661c3c38487d1226a44dc4468557243238b428e8ced0ba103263078001000a06546fd803305ee0b9c0e581f110e21f3c89a87fb111a452c1c38cd5019236e4100823c855b37ec00080050e1e1c243858627055a33541c38361039613b49b89365075e07f47168d4b10624424440888d0fb2121471886e712910d861c3862700020014019870f0e121c2c1b38871075e1f2c3e8913504f217244409137111a07f428e87d91c5a34f42428e1d0dfa2522156c2f30487000417b848305ce11c4384836080470284035800105ee120c17384710e12090c01182ad0c4e0bcc1b0c3c90dc90bce17b847905da11fc01b82f30162087c46181a924061b8c355843485e71c24385850f26e10ab61bf8001055a368c0ca80b706c10ab630c8001055a0bcc0c2818f1b0e140c9018d4f1b52155401f8d9685e7149c1bf861908e211fc179803f08190bce000870d0e121bc428e868104fa3cd46a742ad8a4e0dfc30c819526a1008e03580a104860dfc283861900020bdc24182e708e21c2415683c903e213b431382f303320d84293914b0f3622340118cfc86c300046d183611a390bce1f78ce4855b01ac02d80a104860dfc283861900021c3417982ad198a06541f78ce5052e33a401183710f490fbe0008cc5032a0fba156c06b0142090c0cc806b00b60bcc1bf86190b2e1c3c17b82ed0e121c2c20b8a7718ca319c156930309ae2f841ab832d02ce305a20bc627055b120c23c82ac87df141c1e3c7d322950bce1bf86190002120c23c81b705e6361c0ca8a770c4e0ab2179c37f0a0e186400082f705da063c53b86270442295c1008da319ca00cc20b42438c3200046c785090486074c68482f31b6a0f1c668838d004a105a1e3cdb50002363c28483c7289a02c469b43c79b6a51740588d371b1a0d048e9862724e10bce0008d8f0486074c68482f3016e3342179c1350002) (ReplayFast.packedGroup 6 0x11343e64285892a1c141808325026a005c00d813327da4c440b392b512fa208c0eb81d903a20acc7d2881701e226741428f60911712a4223848d098504b6361803f09f613c409c8133024e222c1598497127e0c6c8e2886d05021d6c3a280cb0b9a2394096899519f6286a49fc6c306063ea49888823104a42dc3da893f11d9250e06590ba927f1b0c192891f124a340c11e89ee923f225485d48ed933e285c8b290bb08c24982472c4412039222e36188a90036004406d803f024e1eec85d88e50d271a4c445901d1249239685d88ed01a6239448dc437082523b67d4896e91cb04d4099901d11ca042c03281b711da23de3da878e91db42ec24b84f709e2358c97d811113de285c040855b0af61d6c9f048e58f5e209c98846c38f7600fc0088017003604cc4e08917231e26dc18686c30566258406d80d3217626cc07980e508823cc4797810703a64f6c3d646c3802e006c16280f11316038c4e084970d86032ca1488c7931626cc37e93691ec91b0e4c589c109ee13f409c8133050242ec18d86c313661bf44e2868f0f8212547bf8f6d0f6a074c99348c5841a080c7fb47bb85821eea454c2ff0602244a451d2f112d1227ea06916a912f1b5c462834a912327fc22089ee911724cc220892491073cdc75e81d91e8921c619f8135026e36ea432cef326f9197632e93148f7700fc3c8c6e5024d1c0e11c904e8d7f005c795403f869e00fa23fc0e31eed11c62ea8f150406080478841cd888a4f3a0aec1bb230104b624e94288143115c92c403f82ba00fc050801b0022036c27884fd0e121a04238847f082902860ae82c306ae028409688e8814305741ab803f0dca0b0c15c80a1025b04d40998dd30f2236b2050c7030e121c2c09988ed1216243448088ef06161234123832d1b5a37d40e681d5102e4d0a01fc2bf057a1eec27b84f10b0215f40ae81350562028401f893310ca04d409b822912b2087c1108625025900fe0ae803f0e16268c49c84f709e215f409a8137002e006c438822912ba088431480f101c6360a01fc4fd0e1613dc35f84f10afa04d40998871007e374c0c38dac807f1c2427d84f1026a04dc0998629007e08844418da31b0e36a4100868d1285220e09a81871ba2371434681d5122921c627b84f10b0204d4432c39d1a4d1eee15e815d057e008c050c2b1121223bc27e870b09ee1afc486868d06ae39a2011c1350266008c6f18d8b031636c2011c1350266008c0508d9a8e53111c9e7415d826e04e40ae831705f6007c2cb80110032005c020809906ae1ca20aec15d026e005c09c83510f75217609a81331fe51eee6ce82fa82bb0d440ae46079cfe06347d8415d86ae21742788135002204dc00b84fd027204cc17d80411c76043c092808102ba1eec0db82bd0c0e04cc6f98dab1cce075435547bb921624244808495113a111c949415d8022005c16182b9057e242c474815d11de23b41868705113a06ec19787ba90bb007c1a890e890773eac0c78fde906704d409991d4906304d40998fe3202e061c821482f892a4e1469147fb826e04e418a9157218e0bea3edc5c7063a455a3c0c4b30f011f66008801b01b51f4e854939a84871ed446682428f9f1a64860479b88b249623c0c76109a91b9637281250f02034c4b084590f9a0c0c4b792a5216e208c3cd9315130d1e6e4b082932382257a3c0c6e5024a1d2c3b080d312c2261c4bc83030f024af499488e48f0304d42ea85db245624fa372c1250036004406d87810f361b944e2849525f6125c3d990b70f9e1d2c85289c90c960ccc99693c513651f3e22c87cd0dfa26cc1498cbd0f4b0ccc4e446e586120c943d2874b099a134c98886ed1f52208c24a86e5289e285a3d2c3250612005c00d87a508b21f3450b80f3254a03949e287c11e66124c3da843f140604444f280810ab51f3624b8cb68f4b0c941f78495278a1e9450d87bf896a1e9e24b845909a91e96258845503051e6e3c089611302125c97d87b3216e4a944b788a326591e3e41293108f0311643c047898eae0d9a3c0c01b0022036c3ab849b0ce24f9c208477d8eae35423bbc49b198e16ec94246fd913e262a378c67126591bb618493ec8dcb123c24a8a2d0eae290a365c4b927691aae49989130caa24da349c0d312251a1e25a92a28c8b27bc4ff89ad19c6281a2cac6b9000d11be2d4846f0e7a11ac23b910b05c61652237c2df05d2442c23785948beb37a48a245a78d6a105a087c10d021e00742f092f2879708941e5821e8b0f4d1497d455d9a3e047a2adc497221a115c23e840e8aaf0c8c2aac22b0e25150e9f1853f9a5a208a294c0dd0baa470a292c22b22f9148e30091aa8a1f10ec261450d852e1cea284c6b50d5e13fa26ec43b1995136e19384d7a49e1e2498a44c1860a4a02242c1c1223a087c873940903e1120e1818d71262911e63da88cd2791105e25c873687df0c9c1e3c2ff06e312549f64367893649621b0d347023d0d163da88cd25f6434438a42f38e8a0c6c39341eb896a126c39d82970e7906262fd85f509fd009601281890096337c41941e783ce07ac17d42ed8a6a191427f42ad8a6a1bac2bd40f7831a03da0f2c1e5079d0a9e04983cc852f14ec885858b22a90a4e3538cda8517162c2d341bd895e06f2143c7b31196090a11ec495256a08f40b34243913a348c11ec081040f))) (q (ReplayFast.packedGroup 6 0x13c400b801b07ee220c21a80dd01e20acc14f857d064a0acc3858303026a04dc0998347104a209c3da87af0dae032c13792fb020638ac48546d787ee3c3236ac12906060c941a388250f6a1b5452186f30d7e4bea36ac12906060d1c41184b1289d14fe37282b50dca12c400b849707ee19dc99691210869068609481a104ef0c941818275868e1bcc412864b0f6a247a0d0c275025213c4008801b09fa09dc19286fd09620c0c1a38823104a1ed41fb843501ba14fc1598d2d0aba290c23081a1022a1afe32589428a7f12c41fb86bf086909de18186e5056a267c19083470dca04a420c83031046209485b87b50cee23b213ac2750dce125c92c4275825212c418186d504ea09dc065853f0d72267c19280e327d615744128461272114fe1fb853e84ef28ec1a090bb0c9609dc3b587cc84ef1ae44cf93eb104e1e0c36b836b0892279213ac12909e2004400d84fd0dfa0c0c09c813304ea0c941a386f3104a192c3da8895050109d613a827721751b5609484b106061b54454864b07ee14fc19286f28a7f290c29f9314915304a485d80cb1152290c19393150906208c230922891530c0c47b92fa8dfb1a0406d90ba8dab220c09441a18e5a0c0c1a386f3104e28ec48587830daa153c51a820b0606290c48581a10f760c644ad8d2511511aae24a830302660d1c3798167256a20940eb90a90d551a463a58226825304a437e86910e9e1a4449f8303027204cc19293110de6209432587b525f6032c71f91508d231a4449fc49506060c947d493ed12dd24de18193288d2304dc0998937113a020486c8690926f1ef446b8d230b2e04dc09990b30d230c941818347104a23347d4869083071d2c25a818291cf1d2c3df48e588ae104a454ca0309260c0c09b8133022e02040f846fd942e1a561818fa88d2324944358a0c89af059c0eb92b482530c0c7d48128834324dc4858d0b140504a609486e5056a0c0c4ca9375143504a618181291152068419384d711ce28ec50984ab07de4c540b386f31046142c46c8731251a162434a86911c19135e0d083270dfa135c50b46fd83420c9c27e84f70d7a0c0c09a81390266125426d86f30906192c32a80cb12de0a0416f943a8343290c51f8495026e04cc0d08939117a1ed4466889d1a46219c04085970dfa261a45ec3030f1d0686181878f092a1ed446692fb113a358c6918867019602040eb81d9140e261c1a5855b056620a44f4890d0fc6154c03481a0915322a450d89a327d6208c85b8dc691530c0c09c8133064e4c54411882511b21ed446688a9249e285c0b386f325f6227487185970c96032c040896f0502353418c89ef01122492454ca1319d62672105c4b50415225e2cb8ff091231ae421a4883892e113425a88698e9e13523ddc4b525991e4641190b711b21c823bbc30526211bf618c81f88db30c1472b886684171d3c663412d9f020a3482c411b8952459204bc12d007e046c04b87bb126619f44e08301058a049c1058325099a1d142698fa9068e28fc50982bba89e208a105c97d01a627041808137024e0c9447287cd0686284c11c822b278a40745188959092610dc448898d01661dda04bc12d012e13c427e82b305761a0204bc03f025a192c08d820b06061b641608a3b012e2672379d32b068d1b6601f812d09e213f43c886808417270448b89c505820aec186849512c2262c6b580d3048e4e2208dc12d0c9600fc2788017003613f4364820b0d020acc09380f10de6245c4e2898b19f6272425a88b31316038c19588cb11aa42dc1a686fd0236358c1fb844d0f9a026c4d686d908691bce1818325068e3ea44118825216e2334192864b116624dc4cf8a171a06038c1fb84b1089a1f34501811b086a026c36cd1b11aad1a4e22392e68d0f110434786d684171a1c43482b311521bcc00d801701e600fc09386c9025a192c27b813509fa04e4192869304161d6c3a283471f521af44118a1b141a0abc46c84af1b0a0cec4a8420b864a006c00880db002e03cc09386d905be0cf419d820b0b2e220c11583431046209485b87e9254a4b3c50d8089037a27ba441c95d2676254236cc6c909ee04d427e813902660abc34186bd096a1cf44418897045622f495280e508821f0c3d787830212500436c48bd941a17c44a84897864a0d0c41190b7254a4544506488384723d247c080fd112d21a609686c9007e21a2379c03f024e1f34096867d0de51c866b0936d25791c7648a8cfb12711bce01f812709a6126c008801b01b60fdc2074687825a00fc48b80110036049c3438437088226cc25883f70cfa344406d89c9223634b44d686e18f66358a343c1270e121b2427b84f1026a004409b8017003613f409c81330cfa258416280db01a622f44a2898d0676043c05a80b3114a06dc38e87210f9a220ca1d86e11d7e1a1c22b86f2917b258406987090c960cbc45e86dd026a04cc2a381b700ca01d408589a70f56153485b89bb197a1d6c3e689b2917b0cbc1868017117a22fc85b87b5197a358c08889b3135a0204020877290d319f416246c3837a208a142c4b110d104b636187bb007e0c9409689330602049c1428a3b127e1d149888d03147e208c0de89fe927f126c1808325026a04dc09987230e4e0b7c18d82c511ca0d0c11c822b146225644c68221016a18940db48e5904642dc9528a130f9b) (q (ReplayFast.packedGroup 6 0x4405680f093df11441ba85750f8a1c0416189e98ec2049a0bed26502fa1cda4f2c6350b1618da4f0c761196d273e345924f088248924d1c04d00f63f5a0a2c1451a62146c09981e90a6e0e742bf85810cce25224cfccc103aa351a074c0e90f95267623b847522d645fc88d4997893e19c43aa93a10b6a16a4393870105c215846c884fe932b0fe46a44869896a125c2c0857d08ae21a24c7c03b1f992636086928726a506860d092f0890b0cec0e0821f02ee1c2418e8485250e04349df4485863a1c2419d81c126a644fc24249878606208c41290b70f6a132407e811493030cec17782570795099e17f8266815b0cec05641e78002079a4bec4731a2903de24b80a08097012c07b446f8e8611ba176c13905d925e631290f28de3127c3784975892e50a22e7c03d0b9d140e0d4850292df12849cf4123895e048a17bc2e905ed0a4e3a58292828b146c0a242e785ce45ca4b4c0011b0d257e0008cc492bb00046c5495b860e503a4acc3112791255624e8ce692a30ceca2242678642099a056d3230159253625b923a9293369c78349398656505a49bc33d27f909b6000826c84e70004139492f867a4c0217bc2f71e7d247e3b9810d06ee024c8bb49158972142439d48ed8972228e18b83390a19205612b86488a1b1d1c286923c8dfb12dc9b946518e82396a2dfc743227111fe19c874d044d11ae1fd840e859f3754261428f826a50ea0f5c74503d5069e18e88ec80d71bf409b8139122a01ac18a91570b2e007c0d3834f06e107be2388f2d03fe407a0d3c13702660c540f8808122ae165c0d381ef10f6256a0f7c31522ae165c09b813303e2020443d813702660c540f88081012a280c24982bf03de045c16682cf057a0ac4485828f102a211c235428f933e0584071828e83df1ed443a846a834f07bc4ad8981061204dc099831503e2020409a80110036069c04a8a030926045c3da887508d60b0c3b1890b01b60ae4069899f02c23d02235c13702660c540f88095140628ec2358125145111ae9c18a17095213141ef836b13c907be09b813302530c540f8808122ae165c43d406b8dfa01ac8ab831d08d604cc0fa808122ae0c744e2889d0f7a235c09b90b30252125443389c11166192c85488750dca26dc008801b01b613744d98451082501ae48a86fd026e04cc2cb81ef0ca20b7c18f81f1010211fc03587db123e244c4a6447f826e04cc0f880810b2e16f42df891308fd19462cb801f026e04e41b8865100d50dc6384940a80d7069c17e8319025201ac191823306e228d2035c10312b625540358d228ca3165c09b81330b7a16fc081847f0ca2256c4aa887b1a46020446a81f1069a0c6449746518b7a04dc1818323045e228c328890b12260d1c040882521b61ed4497d2f10251228e191859702cd11fe09b81030022005c00d8019140625344fa887b1a4608bc04088d511f20d3486d88a283df165c48a86fd125e02040f7887b138907be0f789450b2e007c09a81330b7a26ec11880b3016e23c40db813702721c2417d831f128a13dc27880170036049c36b857b08fe24dc19e8745131603c477e447f8dae270409b81390e120bec4a281ff08fe272499d836b136511fe09a801700360cf43a2898b01e211fa497c5970dfa04dc09981f1063a0c644e2882f12c1245648a86fd026a04dc099892f062a24ce4878cf6925f04cc49989c5124a24bc3de89ad11ae0254a018d22926704dc09c8709063a455c2cb801f05f60cec19f898b1392049c67d86d7138124be09a8133062242a449288dd0f821ef439088d7139236cc43889ba924b125409b8133113a35ac04090d912c1245637e8133026a0c0c19287912622208c412882b216e1ed48548847122a194424784a9099242bc07e84c2922b04dc09c81330e120c743ed915703e2165c040801f12260bec19f8a06921f02cc0f846fd807e245c04b88e9047608bc49786fd121d1e463c893108e3b04d409b89148dfb00fc48b8871064a24e409a81370dfa24cc38e833b122b088410f85d523751bf634a8925095e04d409c830326ea157448a80dd0d5a1bf249fcd6104064af20d3c4fb09e204dc09981f1034e455a015c02b1afe45d249bc9bb139212bc91692be923f08cc4fc891389264ad2419c135106623dc7ff818b209123de0c3819520311bde27b84f10ded1fee3fd803e8d5708cc35548ed8b7a455a470c31d1b3122a619b87fa912b04d4099930a905b21d469447d984fa0b1237ec33b055d156e8b580110036156c06d867d28191b5e94b86e48dab0c0c24981148d5712bc4168d848cb3176c8e14651820628a2094c12912c114fe32c865109d111ae08190f883431ed443a84dc8253040c4ba8981025214fc0d0887310ea42dc3da88cd215e265c065864b08d64a944b741a18fb2068432586ab132d068629f848f0606068436a8116834314fc0d086d58f6642dc23584dd12dd11ae1fb8451265a1ab42358d2f0869068618186ab0342348a355c93711ad068624784dd12de4f2424e81a1114514fe4af8321091e0c0c37991c102ce4ad432588250b2e02043da90af019614fc1e689688a7f0c0c0998a1f0fa6244a0d0c3b711c104a60818975130225f4192848f06061aac22385d2820704a4226810303421a0c29f8128820704a42788011003613f437e86d50252068434184b109ee) (ReplayFast.packedGroup 6 0x1436008850c8bf3004445145f7802223b22fac0111229179e008891e8b9700442fa428b80220a2a0c4c011031114260088508852f004414b41eb802207aa153c011054d024e00880928b5700444a4455b80224822289c0110edd13fe00885f889f700443e244f78022190a278c011126d0dc6008941886a70044a0342a180224d5a147c0110bed069e008894c82b300446d34139802224ba09bc0111bd104d600892908267004494741298022179a081c0110d41025e00885aa80d70044943403f8022498a017c01122c1008e0089154803b004427f401b8022007200cc1e702b1005e028921a802300fc0938011005e025c0c2803f0dee1d3c147802f012e061437b875b0e9e13dc6798133026e00fc37d82cb216613c42c0854700d6040c3d2801908a64d5413e8138802301ac0178097030a04d4008801702663a0403b81290a26006c1a9920511c9006e094802f034e1d6c3a78097007e144c099806b026a3a04011801b026e005c08189c91382134c05b84cd267601044d990e905420a7c8f841a7812e061401f81290a260b2c00d8137034e01ac00b8011026604d47408077005e134c05b80411a1e1dac9bd803f005e144c04b8185059604dc00d80170082343c3b5837109f613c42ad85cc834f025c0c2803f0a260b2c03584fb09e20c6418d81030b96245c4dd89c50b3e069a289c01b056a1b921b8c13702664362094c03f024d01ae00d803f0c8a04a4035833b10e21c744e4401b807e025c0c282c9005e27a400d41a7812e04d409988311f76062c7fe406b834e01aa00dc097030a00fc164837100d6144c00d4371812e061401f82c906e2144e01f8a29024d0dc60d3801b807e262c0178097030a0b2437d8135002e006c09980f101c63d847b8818b1ef5069e01f80970c8a08dc4dd41298c8a144a01fc02f012e061427b803f062a04a48ab8cf3004504e6778847d223500be01784f7034e025c0c284f1106615f436b8139024d069e1b88097030a00bc0d3803f0ba721b4165437186e2025c0c28011002e01dc2b9883286e3025c09a81332512025c09a8371030e13f60c98e8886e3025c09a81330c0d0b060c68e7e839b02cc10f402f805e04e601f81cb146a025c0358894805f00bc04b83710ba61a044e28139136e12340358237137621c44e481cd0582262a0e6c097106601ac11b89bb0ae607344d341398d02174c1b8802f012e13dc27884fd02721b94363870b10e20cfc4dd8459046e25f473189168d8f00bc34083710dca0ad44e2898b13920cb437284f7002e006c27e813301e2038c25791f5278e1f0406587b5124a227433b90bb122e074c4d986c721ed1a0601786458c8a025a2e9c02f012e174c322c23500d5174e0178513812e2514114806a86e300bc1b88097030a13dc278806b106608d4114857d10e225121b8c02f012e01ac11a82291392251404b818505920b0619d871c805f00bc04b8185026a005c0998833251206de1ce9268803313ec27880110032174404c8a0d122e26b476b402f812e061409a8011002e04cc7a48fc310664a2401781b70d921bd4375885d20b2098c28986390cbe22c489b807706f647cc81541b7812e04d409992891066061427b84f1073a160204bc09706ae025c4158df502530d3c3fd4097824e04a404b82c1063a455c2e9871b12ea0b042e98745026604a409a8137012e0c740f887db016e06dc2a386d7024a04e48ab8597003e0dc418f808110561e9448986448ba704a404b82c1026604dc18e81f10dae069c27b84f1026a02dc0db80f70af50b0609284f109fa0b0437286811056040c4e289610ba6004400d80db01a63d1a160c1390252025c18c813305820a04325813721660af486d80810b2e040c95889c4858304a415982bd0582032c3ec8103138225d4463482b8252025c0e5806a8f4b27244e089cf1365174e4e0865512c10a3e19287a4825304a4384828f11e200fc3fd88a90fb6069c18f833911d6049447c8907121a240424583e328850a3e09a8303051e24342e9806b04561e4447545d3851e2434257812906060c9409a8349104642dc46c8d610e421cc404d88eb08e2176c483875b0eaa2404484848f0ba6493c47a428f82520c0c192813512160d2441190b710561b5c3a0828f12023ffc47784c9051a371c82c86a511f920ae19281290606242c1a4882b108e242447487451202123c2e9938311eb110c47e836b11e9242e035822b13aa23ac438890691d323a4480848f095224241818325146123a648484f709e223a4483857d1216275611c806a921704a4824854d06063ea44ea8d1091d304a41a081a711d20c047d488fd09ce0b22147c33d051d04a609488f10206049a094c90b026e04cc094803e94770d248548824946b04dc0999253007d28c6223915c935b27142d289ac945b459485c90ac94531b5c081428f89ce1a9c147447b85d611ec39e4a1b81123fd46b1402b80f600aa50bd2dd229e422c1c38ea6942716740b34a0d922e02244d64a0789221302501c49708ae13524ffc5ef228527e618c8d0e93ab115c22689d493eb0fdc226843493df12c49cc46e78ae60082056c0ad0be60dd425b80ab0446495411184510d5a0aa48f84171892e1e02057c171015e088a056c5750be602b43738634815b12dc05683a9253102b625b845123e20ddc4f785f30036)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11e405089e309a61f3442040c5864e0f0c23c8a010142278c42088eb096228f44108a33037a208c9c7918d12fe24d433e80c49083285427f88b088f30f0c4208459092e20ac5048499108202844f5832508f210fc50e87cd0fb61d5c51c8021148a125493f893b121b1dcc04a935288f30c9418188b1143a1f343ab8a4508f2444a484c8b113e121061e18841121222c447589f1140a242e3ab87cc9213210405088ed08b222c4475877d143123c605088ed8042179a420c437108212c415d4841886e0f0c050884111d61df450c843f13cd23ae257849511d921064e8843f13e1106e42f841b19f120865008a3d0eb6331a3d8c287092a2142248c7b110810f0e41088eb09220c0c1e18745146e0c947d486f3141e4c44325882521761ed406586d48787125c24884b507861352475c4910e9e1f3424883c30142150e3a784b50bde241465f854125a112461e18821092e12442a188f11471150e24883c310420284193890913be23ac3ab8a330ece283c1fb890b26f625ec25882ff0a85242e38d897491d723ac484c491092e0f0c478c75b24b123ae410849110da25ec193889589261bb23b3c43d11e1124624b83c3104212cc484878109aa22545228a410e0a1244438876714392256050870711d622544f348eb878612cc4758a3d08920aec47d48ed8e0e23b2484ca39146e23ae3838895895e23aa27fc43f089228521e1c44d112a0f0c50e843711610f0e484890b24b6134c2268437078622c449343c389260d641ad80891ac61ee442283c30b2e13fa485c44d096a134c48492a3086e22c44a98a190646244c0b38081076e357a484c821086e11344588a0e91f722c450c48f5895e214244ac44d112923ae1ae835b092223aa44ac341112919ce50e89710ce62852410c3af0722208421b88b109a6124c19286ed089a21b44b848b1895a0a348ac92a4904302844108303075e0e442268fa91431208624983af0b3a2082454c7571cb520ce1ac835b1065157611c8ec11ac5128e18191411ad50e4648488b101420c0c2ae8d1109460e44454870713d60f841ac8df887231d5c19280a106b212bc4f58a4107c215341a38449105220fc1c844a3864a124c24b886d11ea22a425184d491eb1c1c37689888abb125c05089e707c223d42ae88a90e0e29122aec4b506063ea450c83f70ab923d605089e706b212bc522882b147a112482d48a989260c0c1ae835b115122c64848a05060622c42578d11141122c619288fb0692208c85b88d9064a047c06e8d111162106447a48fb8466253c11d823911f6248418e890b14124fe49ba899292170cfc0f54909892a20c619280a1104216744848831141124264858325014220842ce83050e0a0d741ad8233121222aa485c32524fe0284410859d121524263fe8823104a192c42887b5095a04544a189f090430c9493f835d06b64a0c26084af046624244108a091217253c945892090430d641ad83e1104124264a589eb25162472483c825262923c61ae84ab0d164d34927471d8e3a192c6db940d0b2e196c8b5485b8f4a216c20f47538c961c5c2cb8db681431d4c05088f10936115c68889cb0ebe4962478c75308ae3444050832511e232f41b58a1c91e30c0c88248a390460d1a050c75301421d5c3af88a313861c1c1b588f11369228e05087530eae228c1b588fd1402136c4f849018b8e3fc247ec1bd11f3208c98a40a18ea6126c05048f5997a27c2451c4570ea6126c92c87530ebe0dac44ac895095e1c1c1ae835b136a4c5424992ca912b12bc199870701ca124c42fc35d06b611a43e4811e8ea703dc42f8753148a1c1c1b58a1911e228f43b289c71c8649344c182b513410aee15d93148ea7217c3a9874b138e28f4448836b1431224625692a508821f0c880828c8abb4c4441190b7064a15748b280dd1122268242fc12510be228c25784ad143a1d9c22b89cb064a22523b3c3110ece272c13ac32504e923c6220841d10e1228e42f88a291df0fdc69688e888b701d422d48ed86ba0d6c475c85111d3208c3bb48e5864a1572463c059003522c650489f113de4a32451c70506ba0d6c24a831110a220743d9882311961f0497d87150196192c1ab88a301ca4c4485d89b491474df408f83251395217e382835d06b61d3c24a831110be228c454c85127bd228e1928457095a225618886f3068e059c32588250b2e1ed46db92fb019642ec507859d13e1217e24a874b0ea61c144e1885f10e30d741ad84ad0882207442d828c90bf1d4c1b589b490bb165c87e4831895e20c241dc59d1a4520ce2ce882090631c141ae835b08d2207c941878b11c6448c3058730905712d43a584d4833704f40cd44218d1e0cac0758420883b107442f93968ff712b414688610f9248d2146c35d01ca107a012c28d004910c6680883a84ab0704170825503e610c4873479182de1e423edc45513c11f6685b88d9127d18be0e081290c5e4e023e2cd6b246e43023d2c35b06ba207220ec46308c21a2c20e476f85fe034c74881108e3b127485288b30196235491891068b5f16bc00e46f780ba22e2372c49b0e5506de02c81b5036d1b5e24f85f68d8f450408b450d86720c5c250850c8d431d3491746818e964c62322c59d140d05960ff804f02c906960d2898e8c8714742c6801c802300444cb448580221212303c0111319) (ReplayFast.packedGroup 6 0xd741ad826725de2374253872f0d06123c383876d088a106c40f88d50e0215cc32588b3108a4ea44f3484588361d8c1ae835b04ce4bbc46e84a70e6221062ea92008e03099c253848f06ba0d6c97788751a521c1c3b6844509ba283c1b589de8ae7099c247835d06b61c1c253876d088a1fec3de8d6b083610dc3b18701057e15cc4b2441b86ba0d6c13392ef104a4c5413384a7091e0d741ad92ef0e0e1db421b87c111ba4af420d8d6126fa33e42ea89b5013603743418830907b0c5c2ad4833893e00bc39147fb84ce123c1ae835b0e0e129c2344795a5aa28da3beca451472136422880110b6a16a4354c6a90d3e0072133c0a104ce049a3b3c3f7284d099e0508267145e1c1c25783330ece282c07287fb10be110424a8a27275228aa3b3c0a10ece12542498a2b13ee1c242f347678142099c5178333095e1c1c3b3885f0f66038c6b5899b056225da361c35d06b61b0a3b3c0a104ce20f4517426781421df451584bb072a26e418182671f52282a35cc4930112195e19292b484cf02843be8a2b0e1612e435c88330e821d0c3a38a27144226e41818767229a1cfc32b832512ae0b7c17482eb133608cc65c882510521ed43c3849f1f6a1dcc4fb85570daa244c49680cb01021e54325871b0cfa07e44bb813b04cd1e5624f80a10e5647942cb844f0c4627723b3c0a10efa28ac3b386790ece0624050877d0cd228aa3b3c5d501421df451588330e8e26e418186b90ece21040c483fd0c92095c4cd879523812106050876710661df4515874713721d0c51086b910a60c0c0508cb926f220942cb85c30b821fa449689f701124a6a3cac8290f0e02843be8a2b10661d1c4dc874314421d0451386b9093e1cac2cb87950466214a3cac0a10f2a18723b3c0a10efa28ac419874713721d0c510870b05ca0c744968239064a1c4c3b3483381421ae425c873b05be105c3be8a2b093e1c9c88586790cd20a2a011c70b0e7a11ec16f8023090e1634885446f8bc611ba35cc0a10d72266c3be8a2b09720e544dc83210d4a127c1fb86af0d6a20cc14b91a105ca0c7497a892d005e142468187230b8227da419c0a10d72266c3be8a2b09720e544dc8321093e0fdc35a870b0bce27dc681892d063a20cc01785090b861caa419c3a90b6222223bec0a10efa26e418884950e221c2c1928841144e20cc2568a0b068e1bcc0b392b5104a192c32a85970f6a25dc97d80cb0bce27dc50f8845076e24b48c88dbf2516266c481818112ae08bc0b08ff6908302843be89b9064a12543888833095a282c96a92d31442255c11988ab108a130441289f70b2e1ed49c5918a906712541ad835d0e0a214441180a10efa1ddc4dc477d892a1c14050835d06b61df4513847f141612b440e87c1014211fc505874d219e21023bec0a10e0a12543be887114151df6050931714421c2c2f389f710660f843be4853800e255a422c0a1144226e4515859d098208cc66789569083371c4cd483d86ba0d6c38388f490634b846d042978e6a0a5a410c44714791ec621d8a148873286421c8a3c88370d741ad92230666106a3cbc5d521a635823cac54d0efb0dac4ee47678ee627da369ca1908fe271a2fcc35d06b612a43b6450d8eb21d044e5441da62e28da169c35d06b6130c20e887305a6214220ec35d06b60b3c16c876c872b127c2fc43938976143215dc4bb0bf10a364d489df13a24ec44f340c582c20a52050c393018a04944da84ad072a272c05089a9087e039414688610f9232f416c832f0576251c24a89c7077b1d1407c4395824a0e5406289c3072603144da84ab06b60d7438383bd135e124c40e87c124690ef60628459077a1df44e343bd872603144da84ab0e0e0d741ad87b0872b0ef40928395018a02844d4843d08390efe2a686d2877b0e4c062812513690e561c980c5014226a44da843d0e0e0d741ad84ab0d161e521c9c44d024a03141c989cb072a04940628393139634444e388f1135e20cc09280c50726272c38583bd0bce26ba1dec125018a0e4c4e580a113520f841cac88313790e4e06280a1024a26a41ae835b0e0e23c44d78767024a031447889af0e0e02844d4835906ba0d6c24984af103a214c428883d108a1ecc1de83bf1ac635ac2cb80811232258c8b888f300d20e4c1ca84490aa2270c4de84970fb51d9e1f089bd092612bc42887b31196358c48c925b138e0c443cb46c3a5f612547af440781fa4bea15dc35d10b5031606280a10576101c192889106060d1c4eb8823104a12c41fb86bf1a5a1b0c4f346bf919a1ed497d86bf11651b0e68889ea880f031415d80a1089a22444eb43c38eb621b21c8c4b113e90aee19280c5078612cc1c882bb13f620c424b84d50e9e1d6c5048a050ece23bc4f842bb8722028436182bb116223b450742bb8d860e9424c84b30142008415d8cc708f21f3447d91390b760b94203872285771d3c269875b096611e447d82bb14891b0e22480c4850f06f414344ff8d8646321c8c8410722208418180a1018a008419286c9068e208c0de85e709fe23ec68888b11439210641884d3086e2084181844d11f622c4436931112e2209406987b5022202048974831886e0f0c2268908904312544188479864a08f2062c3c3014211e44f18a01018a290438588211a22082c51e8a33064a210424a927f121a24d2062c0c51043)) (q (ReplayFast.packedGroup 6 0x7fc804492f82920b22496cb11143e321a493cf25206607fc0c0900e924b2b6c50f8c2892431ed44668958923f3c9c48ed01103fe40e248dcd6b1715187e2d0861e8a4b0c04292461f845a187a25fc447094e12fa48cc683086e004248bd1b5051505de0e08176922b113c8f8490d8622341a0cbc1971f85062e0c580049213176c69f49038e1e4d8212ac25526050096298802491f706640c6901891eb06640c98fe891e7178c2fa41ef83de3c52478c0010ee523be09982e691d718d4319851706d60dd42c048b1888a111c5a846038ada00722c5c58b0a661894301418ba67a062a457c51d050122ae7aa8f9701f63a9a448c2e71c3d17d619c85f483173fdc0c5902e84ab07147b3417782ee09546be82fa84af45945f3425584ae05e412a427384e607c2443c709093e3ed2441c11b14a921c628b93aa902b4f3c5f943fd87fa2052430c1f70ff6172240ac6b31029217e1c28d68886310c47db8ff9031640ea42dd3bd03ed215e2c581a690ab3ffc824818b1f850966240825890a713ac7f7485190a246ba282c33703820c5487e87fb0a0a1722428c615210a183c84646158c1618548434845a0ea07d2410c58d1b41207e2388d928ff707dc28f81f08f931a8c2d947b1891a122c5ae425987fa096488c801c8f4b091c9e0438f871e0e0c74a41af888a06ba3d1c6350c6615840994799888e321a3cac76722511e361e88f3c8eff04349a5477d89521e32076c0ef01da006a3bdc46d0f45171612782ae8b6717142d9801c8eeb0ff421a41f9838a07e23a9c1c103e113f627e8fb08e834bc45dc4731853a1a8c09482208cdf17ac31a4663a1be462a317c755063a16f4392866f0cc618ba391c3a9005d1b1e18186c68e2b038c5f4469d8b8616c400e45759a5617c419f85750e92372c39c869d02651c0643591bd110d1bc63a892a28da717e433846cb8b3a167c57546c3849a205a353c50b0cbf197c45786648d471c3489f46758e1a2652011c023134514fe011853e8c9f008c327467380461dfa338c02310ad13a601184e88ccb008c42a465180461dd22fcc0230ef5117622e882a8b4f0cf42c8c74f22a115ce57d8a1f18e114369788bb688d31d4c38a435b8e920d6a221c2b1163910e643590c526910956099825483d70c740f5441d8b4a286a20bd41522c90816193823304090d763da88cd113a44f4691435b920a17bc34e86a3026616ac2b4862c86b3013404e82fd8f6a233416cc0230622125497d81171b6602ec014879885a7070419d90cb216a39f4173817902650a3682b8d2882e311640b842678f6621cc465889d23de1312050c44f0e39008e133848f0952008c05085f909861c144398875216e1ed417e89c71ad60a32050c02304ce0b4c38282d91042008c50c80a10e16099c25486cb0da603743ca84c9216e21cc2f38d2914090b6621d826685a7028401182670952123c1ae835b08d2207c3e488d505a6246c32588b305b210646e3843913421a9c33a866506a50b661ad835d04ce123c25484690f1645ec011835b06ba099c24784a9103e2354169891b0c9622cc50c83f70f4a21d421b80a1138e446c5028d2908390b4e13384a9091e1e9443a835b06ba11a43de80a10046032c36190af09ba111c3698a3c851b260c158916513410286011826709520a34247835d06b6291438283110d8611a440f87a50bf2032c3de88d510ea10dc08b88b30e2e131404091ef0c96165c8d98a088047099c254828d091e008c261887310ea42dc3da80a11ad645944c489a505a60ac44e540a185b2127c2fb80a080470b641fb849f086e14341ac84b908864bdc2b987270cd20a2c20b85a7004515ce25c82df05ca1cf497a85f4888712e41fb849f0e121c8c885867905be0b942fa85910e790d66286849f05b2099c254828d0ae6290422189eb06b2032c9764359851a21b44c4830904ce123c1ac835d06b604543d98e1710a115ce146886d13120c2416c871104ce4ea4378877d1cb6272c065831d064a50b411c893a8a1b0bf428640a18142049a286c28d0a1a1c044e1874714810bf605090f885b319cc2b982670f6219cc21b826709520a34247835d06b64ea416c84690f921ef417e89cb254a287217ec67104ce123c32882fd022a032c20942d984ce123c16c90f5051a0d6450e87411c2d19ce2b9826709520a3424784c310ea1ed424f873125e219ca398c267091e17e416c90f48ae70a34133848f01421c042fc82d91c22049c2b980e514391c0622382668ae70d643a38e16883710dc418428d84ce129c247835d06b64bbc43a87070eda13742238445051a28541b589e2851b099c24787fb0f7a35ac1468267091e1fec3de82cd022e020408a80cb0836129c1ae835b25de21d426287070eda10dc40f88d527524e942b982b1130647bc4b5457384ce123c3fd87bd059a045c19684a706ba0d6c9778875098a1c1c40f88d5134247bc4c9428d84ce123c1ae835b0e0e129c3b6844508364bbc43a84c5103e235446e8731051a15cc4ef93a90c12348c4f34573851a1c041ae835b04ce4bbc46e84a70e62123c38387fb0f7a35ac43a84dd0836131440f88d50ae61824691836b275228622b9ca0f12f627ec33b9354851b1c041ae835b04ce4bbc46e84a70e5e1a0c24787070eda111420d8341103e235430285730c9622cc422828c8e03) (q (ReplayFast.packedGroup 6 0x3b5420d41a3817a0f8c1ef918f03461f3c23f86430fbb0dac63347cf834602f41f183df07821ab43d4c36b07c60f7c4a48c628ef70f8c4a48cac8c87068c05e83e307be0f0432186ad86d631920d1c0bd07be0f048c786ad08fe1dec0d1836b18d9068e23f83df09160ae41b58be7106e4f3c3e081a28ef7463c1e080bd07be1ab4245877b0f520dac57347a98ec60ae41b58be501c6106c8e187b50baa4bc43d1866717491dee32180bc8d5b0f7c24586ad0ef64c5c65884470952186c67f879585622f323bec75109cd1dee3bd836b088e31a23bdc77b25ce129c26188750f6a0dac5f292f105622e923bdc36b18d11ab632186ad088e0f7c98b836b18d51ab624588388c87122c4a6463b894e122c3ee84c28c472ddc4378aa68c3f111463643d5a5e22c8212bc48b0c4620ec4b240bd86d602f20bec48b098a21d44668b7b16f225c44338988817b463c05e817d08fe095c1ea844516a90f5621b848b07a9095e245918f078202f40be82570c3e188c24584a9098a21d4466883b12fd187e8c783c1017a05f412b82b1091612a42628875119a25fc41d825484af11fc24584a9098a21cc85b825722ca0ae459c4257891612a4262887510e642dc1998a4726fa1a0c06e8257086e1dec49087f284af1d8c228908282fb463c05e847f02fa10dc24584a9065e131443990b7023e03743ca84b723e21ab40d1c4a9088a095a0bec48b065e1df404d80bd126a463c15c80bda31e122c0be80bd0952131443993170f5102f6762918f02fa0f0405e86430346131c43a87b50916188c31d8977097222ec3e7898502a642a20d1c61f097222ec3e787f90345187e245861f12e1190e05e8ec50c8520062dc8e5e8ff316e4163856d0c6d190e245896a817b131c43a88cd0f6a3b148c7817d0c0a0f04245834108320ac432184a91ac6095469192fb113a22cc38283b10776207405e902a8c87139c141848b065e1df404d87f90c86247a3fcc4c7128621ca3d4d211086e1d9a31dc4c710e642dc9be8d61009a122c1998f59154214b443a88cd0f6a4f3c06f89411289188e9e78b368c3f131c43990b726fa3584026848b06663d64550852d10ea23343da893d01be251412a461ba79e303a11fc48b065e1df47ac85d5124d02f611f863b017a20043fc42559a8a2c920d1c4c710ea1ed44b1417d8916463c762861f02fa22c43d481810972095445d417d903e463c19c8ec509721cec34188bb0baa068c30f817d0782122c30d832f123a1df230dc4c710ee1e0c43c87870916220c4b286230db6186c2ce8b76930b4f3c4c7481f8c3e3b141e0848b103e25ae197877d0136060448f481f898e21d446687b510e6236485b848b12e24f3c6b08cf9257a4df459a8941166e0134296868501be168a30fd18f09163b1427387a9098e21d446687b503460f04158898d065e3e7c3be809b013e027468d881f1ac635145e68bc9130a0bf20d1d18f1d8a122c0d188b10f5212e445d84e7030209561ed891e8347463c0d184b91d8a0ce439d84292105068e762896b098e21d4466918f0782122c15e8351131a0cbc3be809b2072247c10181a3212a095430f496b856e463a462c96b118a3c4c1008f0e910721cc85b88828c4715442a78b508c3f122c19782d1098e21e43c388750f6a4f3c421861f132626543118ac6932b2b9496f8aae932716742d08ac8931f358c54e498d9a8a2c9441d8b2092c735146b18a9a8783463c1e0875d062e127c88585a912c524f66a2893c92c70dd441e43c1a31e4ea41b5896309160f043d4898b87be0f8c2238c628f5348443cac43707ab129c3ca43c186d6122c8c783d5094e0f041ef83e318c64f3c5f082b119fe2e821e0c48b07aa463c1e087a912fd210e6b18ac48f53129c26188730fb20d5c81c43c1862e02fe24592a9094e130c43990b70e0e10648af941126fa35841ba804d01361ea41d183c1017e1db23d4c5d51b410f0624f848b098621d442183a307521db4017863d0e560fd42cb87a91faa0f021eac96306d6261c8c7848b131a0f544c5498d891625da443cd631595190e68d82b7057a35145c443d592c60dac4c3849f231e0c5c7628e3322161c9c44389030cd2190c81c898d212a0f54981891e931b183c100908b0a724042311c54d0c46080c30d498b9a8a4f3c5e482b1181526261588b26930f0f7c1f18c66930746d4785497f92ca35141588b2092fb4ea48c7497b8ac618d24bbc971056235145934971a79e2ce24b5d033201e07fc7924965a79e2cca4b1c6d7231d245e3a3869d1f8a4f5228fc4452161006628f801891e7123c4c348dba3ee245a3e7c75111e5185630b86148cff16e433f47a586121e92317c32d0f9d06ce46d862e828b06cc0a246f386061bca3e7c0e70f9d043e175810e92c3313c1f28c8292b32d241f28b5892af175404d91dd1a5919e63348679126d254e62583e518fd23e63b388f8929f111c1674831a6be3d641688e110d06175404d80dd1061253641b841b895223743e0887519f24af49be8d6109861a0c2ea80dd0136106a4a5c0d3278d252644587dd86221f7443a4947888e3d624a2c8b30c72168e44e8d23010e020c2cd85a30da520c6228883092871f6481c493b9ac62b6a49bc159034d249e04d8181118a249a497c0bb00451cd649790a88cf71cd433d8508926b11440c0902d1e3e) (ReplayFast.packedGroup 6 0x4fd416f90ec8bfb0c0c47993108b7b1ed46218d6b21da0c645cc459b81564b6a0d7cd6b1ac62aea05fc0bf035e02f42cd847f0b7a12a49d4848b195e34a443a82bf0f6a35ac5e645bda75212a419b85bd216e4fd48b281c105721aba2dec4a909161ecc4398d6b1a520afc5e3459b815a02fa282c0ab0be64daa1e5c0ab0be60f2c11181ab0c690a4611b829088e721cc43a90b70f6a459444343cb8be623aa0d8c317066e070439288e10b7a166c9c081b10c6d0b662ea922a817f12a428281af017a0cdc24580bf079617f423982d9088e33fc9e784c310ea21dc3da87831ac6221c4218aad09721d1c15e873b14921a0c93b42d989521b5c16c44738952122c2398447279e1abe564828d181117f6254848b0bfa4e1c3578447098621d43da87528d5f2c441468cac8bfb12a424587a908e6111c26188750f6a358c1588aba88e72c3c1468caa879712a405e833709160c540e0877b0f621c242398447098621dc3c185fd0c7e429c98985970b86007c7248e7d00d6029c1e545fd866e12e43a3923d0e7617f434186af122d11ce24587f31ad611cc9e780e30eda29c2239cc0d170a1d1c23947f389521ecc3da90b710ea45946948c068f6302f43bd848b2516186c2238cb08f5312a49788cff0f6a20b4655477b85621dec05584848ef712a42ca8cb119fe2f3205fc4a9066e122c3bd887310ea42dc9fa87b522ca0b8c0e08d6b1ac61ea41588ac5159202fc56347a9956e2ae455d80bf87c6111c05f477b8952122c26184c50edb0dac4c5459b8b7a4c4a282c0bd0b36122c254867b0a0a1db44398875216e1ed48b28753110d1db624584c306d648423a9c2b10e61141605e81af0cf612a42458753216e14148b2841b0f6a35ac6b18aad266e2b223a9c4a909161ecc4398d6309861114223836b15c9141605e82b7066e42dc46c93f50e42085c1ab88ea835f14140d780bd0622287c23f83370952341c3a98b0d04ce0a2415c8ac484cf0c4424582668ea712a423f848b062a43b49d98875098a0dac4c347319ad6358c55e46f181c60cac4a5463f90e621d485b87b522ca35ac5c44505835e02b605680bc835f02f40d785050c7e4a2c34dd3a30622287c223848b09524f3c6838ab705622b1231fd28b095218fa282c1af017a07f420c8505088e1a6c43a9435037d1a6e24584c3098e129c3bd45058a0a24b4253863f943e0c446838b088a0b1c440558505010221ec2ce93b3195906be05e81af0b3712e437841af817a07f420c81af0cf606fe9d18a1f111606fc4398875157a244485b88d90f6a23349be92bd19f2038406f852d128906fe9d18311143e111c382848b0952222c9e7887310ea1ed4466889d022a22cc691808307620334326859b0eda206c1fa82b1037e1e145658333102d06be05e83370cf624b496b836b03721c142458a1f062224c45728333083606bc2228aa11eb21f943da88cd01c2037c296863f0b4519ee19b81c125ad19e60e0875326a61fec000873083b70ca40b081da88e712e419c873b0d6a1abc2fb8473117619ec34e81c511210b6660682d91621190e0ac86328c7b358c044933487bf0c3c2d287051ac602243d987b92562205c3f691e285b34ce48b241af87be06ba0d1cd6b156102f624780bd231e0b640d1836b1692256422284c7279e21d459687b505624bc458d42d9891e0b6216ec68306ae1cea16cc63d231e02f416c847f0f52463c16c847f0c7a02f434d42d9817a147c8c780bd034618f416e84a9279e0b6431e918f096e02f43218bf3072a2fc2321d18f017a18f433c83a3270e190a33ccc87190a139c5f742d98952130c43a8f9f0fd6027c04e88cd07e21ed405e86790f62264416c47b1919a4b1c1f887b5017a463c158896705b119e61f880bd13fa0b6216ec4a9190611fc63f844709864f3c43a8bed119a4e1c16e8c808c7b123c0d180bd231e19e43d887f325520f9431e47f38f624ea464047b186621ec42538c7f088e4b9c3eecbed0f9f0ac467f8bac8cf3463c0d180bd0cf21f3c98485db22be23748e187b5080d1f3e3e7844506d631223e7c331106119e619886790f63176c95489470d5b0dac4a9467998fe111c973888b17da21d446682dd85624b1c5d641a3817a463c98b82dd16be19e40d193a90f6119e625386ad16b50b768c79317017a0b7433c87a90d3612349d48c888f5311141b58c4e8d370ae440a4679891e321c3cc84a9102a0e8e1588cff17650b76247918f07461d8c16e80bd0f52111431ed3a906d631321d1c2dd231e02f424783a30a3f0dac28f43a388360cc4253870708324f3c3f58aa11eb2384404d852d0baa037c6d084e50746207431e8819116a1a6c32183170eba19e4393464397e20ac432142dda31e02f416e8763091a106c3da88cd0f5211143b182bf1a464bc42cb916317351ea619887eb1eb2026c23882b903010b76246841b119a1ed419884a70e0e10643d4844719f6251c44592c70fd62a8470885d50412211c04d868501be36841d1881d07ea1e1418882dc8f5312349788baf06d60ac428f93cf17dd1ab667d8b2d056233fc58d464399fe2ec20d1c7630572068c59643c19ad62c6a0d1d3cf01c611148e18841169102f61e081a3017a0f8c1ef918f0c861ab41f183df0f5211fc3ee41a3a31e068c05e83df0782190c98b836b143e31b2321c1a30916)))) (q (q (ReplayFast.packedGroup 6 0x12f40cd8127015a122c25483310876130c43a88cd10e642dc20384431076186c9a7863e8887371c6054407891612a4198843b098621d43da8d6b119a101c221883b0f2a1d4c245843b098621cc85b88490909110e1588bc8880f122c25483310876130c43a87b51ad62624245851e866312a42458c971a5221cc43a90b70f6a45946b5852317f9066e01a80ad097a049c2458103094e122c0cd8473088e0cc41f18d2925520a3443990b7080e32cc8b28ac0880f0f2c13343318662099a0cdc4a7080e110c0cd8d288887129c245819b0a7e130a0cdc87310ea1f843da82b90335101e253848b080e0f8c69492a910ea1ed46b58442880f122c203853f8572467a203c4a7098621d43da82b10a19099e245840701c6459453890b707c6099c64a44738916130c43988d906664f3c16892bd17ee026c2ea83e325520a3459791ab1581101e5fd890d17ed0f2e9d48b6486634ea48cf423f992a287c57c41bf8c961a1a0d9c0a900de02e20bec447193100d6056803502fa1c940d981bf09ba21cc43a90b70f6a48d449d41bfa5ca122c6188ad11ac6287c3d987b5185e236443a8cf91232130a0d9c48b036606fc26e887310ea1abc3f085bc837f4b946188c2f04ce42dc3f091f517a506c673e812882fb00d425e8127095205f426e81b110ea1ed4245867b0e620ac423941b18916040a0bec0ad0952122c0be8c9b088e33fc29185a282fb02b4254848b02fa1d740d8819b0f6a21d426183cb2029066e2458d6b1ac6203457d8ab325ce0ac4560417d895207f4245867b02fa111c26188750f6a358c0df8afc82070ccc87a4035806a02b44be819a80234e8400885b50b52040a0cdc4a90916066c11f83310876147c4b8433189522ff42b98c9c847f122c11f84dd10ea1ed46b5851f168e0afc593423f857230c20cdc5fd033608fc6178bd32566099a11fc48b047e111419884c50ec6101c46e87c1257a45942ea920117b9101e24587b5106e35ac15f8bba866321d43da8873216e45949be840717f508fe24584c310e642dc8b28b2f09160cc47ac85d5098621cc85b91650fd62fec31d8926833712f415c8126806b00d4056848b0952066c11f844719fe1ab422392e726762f4c99b8b80847f12a429f85fd17f230b48b287c10f6a4cdc3a0419b8952122c0cd8447098621d43da8d63047e1e4c3cc851f168d1e6624593e90ea51e4e61893e915fd08fe254819b19fe4cec11f8ab3266e2b4211fc4bd27d2049a0cdc4a90a7e17f45b28c2d05620adc5dc8741151a1ecc3dc87b5216e23643ec87e310ea4df46b092bd098603fc10693e90336203201ac0ad006a122c254823f0a7e111c356c9710a3e168e9e78bfc847f122c2d1844725ce130c43a933b165e2fec41b823e8b47168c2fec4dd10e642dc91a45a397f232642b9d165216e099a0bec573193100d605684a9006a122c0be853f088e130c43a8837193a147c5bd453f96f2326c28fc32f21e905f605684a9006a122c262887310ea42dc3da8d6b0a3e111c0be8c310bfe2d1a0bec48b0952131443a87b51ad605f419790f50a470ac45de451f97960ac4620403589160ccc87a85a3006a111c4a38cff09862a84708852d10ea1a1406f80e10f6a233441b851f056230ba01ac5a309160ccc87a870716ca30b45088c990a461e4c133831111ba1f0443a82b119f24af49be812109862ee43a0852d0bba037c070809d041203fc07e87b90f7a205c85288d704be14fc8f780350ce5168e245833321ea13145238d9310e621d429690b70f6a23349be8d6b01be038429186850a3e0ac44d88945185d148e3da8741056230b228fcbbb12da168a263c3251ca512fe49593cf17a10b3e181848f09520c942fe82ce87471e645f980bf891e4f3a056c0ad231d02f63ac9116815b02b405f83a3017a11fc24784a9097e13141b58960897f12a443990b722ca0ae45f940bd817a02fc1d180ab097e0ae428f83e5098e470c07186ac8a3f0ae4199848f1b26131e2ea82230586495225fc3a3094e02b405f84bf0f664bc415f8bac897f42dc8b282b917d90e8e05f84bf091e02f405687a9088e02ac25493cf098e147c1f286ad0b2a0e8a28fc447091e4f3c25487dc898f111c05f848f0952130c43a88cd279e02b405e84c70a3e205407c87470a462fc44358abe8a3f0ac428f44c7888e123c9e784c717d91ea60558c8701f2148c254836b12a61ea23e7c88b22060fc23d4cc8718fe3214a1e8af08a3f233496f8bb3270e2ec443594351561131e15887a8897f02f405f84bf015a02fc263851f19f62fb41f286ad86d62f6a28fc0ad098e02fc28f83e50562129c05f8cff06d62e6a28fc4a70f9d131e05f86ac897f07f4199851f0ff2111c67d84c7132221d424787b51966384416884bf264e037c3f947f997de123c906451f83fa147c22384c710e621d485b87e10f6a4df46b082b101be4b7c4b38ab1091e4c9c3f9c0850045147e28f8d4505622eba3d4d2df17591c963b182b90e490f2e24f87a8815b02b41ab83cb01791ec69788b7e897f2bc425f8abe8e27168461d44fb84721c4a1bac37509f51ea636b92c50b5220f23bdc33b23351db63ae9337107a05ce0bc8173058d1c962f9929502ed1b5e2f6897a82ef02ac9b54001800205da05fc0bf231d1abe254887310ea21fc85b878b22ca45ec0e08bd917ae) (ReplayFast.packedGroup 6 0x1cf221ec74918fa2f1460280e32826329c6b184930f6e1f1413388070d9a1e920ecc77b024e1c240ec843d0e9218fc2ed91c30bce3ce221ec1d90ef610f4093463f96622c7c49c8b6c887b002c3ac843d19f618fc5f541d988ca0764093477b824e0ac43a04753861a16846b1863d0f6606e49fa47498eb2002a3a0c12706ae002a0ecc70916e22f14069832f033e31f400583a509421d646539213192212dc3bf81d9015302a404983c88e7f074c088446588ca4c14093443d887a31e239ec8050f4911967b4812686030c841808464839f30040e78bc08de710fc2208c5c839f034c12381ce88cb034ca108247039e2092134c3a504d10bc625793d884d31dfc0eccecf11b60ddc37941cf900a1ed408a811104ca09a423281d9039e256a14bc4b909421c241d2877f06ee024c896415b92de12ec250924502b617ec14b8189005e0bc433a473189761c56055936e8de7024c8fe46c785f6085c15746af97be47d463046ada4a20aba352c13d14c51a6e054801a8d0f124c363448386060c9c3839315104a22b4257830309260c9c98a92b511ca120c4118087017642dc01181208d03176c1199054838b07148ad467ba4720312323c1c3014918fe561819f166118ee1d48888876f153c1db443d833e2db2098c3fb003504be0978131102d0efe9cb868b087a237c3c183be8c47176c8c9462181ea3dc230ec0f51f01186e37b83dc8c07125c20845bd8c8e1dda169c31905a50d161888344826b0cf466d873d026a1ac435b85e30c0618da2d1c44d0ecd15d63ec87b28ae702249908d628a7f4fec9f94523826e1cfa287c24f05011436249918a876f18741db862084e309c49c044c9863a170c28c872a897f417483d83851d3d122e165877b059111ce1da903887c7211417788ae87ab195437943c18d4a1a021d1c0dd07210d6e072826784ce35aa198c4632185095e8c781a383460f0405f41a38662123c12b81a3000e095443990b7087612fc07284c886630f5412bc257057e02fa12bc0070346123c12b80ad0746095443990b7087612942458473097e0c14192894e84af123c056800706b6068c12b843b01ea4f3c072848f04aa21d446687b517e22fbc691851f113a165c596808121fa2afc3e781d717da1d447c0425797d21ca463840bf84ae068c0568007097a461c19884a5087602fc069943319fe2fba05fc0bf16fd0cc65d48c71095233fa12bc1a3000e02b424782570876095443a87b5279e1ec212bcc7317d2095c5d441a3834612f4198812707834c141ad4331800e02b424783c1074609544398875216e1ed46b583308783123c0d1835b000e02b43a383e304aa21d43da851f01f20f021f1c4a907c5131698b835a87c70f8c5d441a38346463a245d2a5184d11ce9528c2486634a945c641a38562123c056800706b60cc412a8875119a1ed443990b721ea147c6b782cd0782026c22184731ad6045c5d8808107e21c5c42e81a288e7123c6b58bac88871d442f888b6866312a419883e399fe3d7463843d5800e02b41d1c2cf183d0e5625387b30f6a1ef446c887511ae4af49d384c486b70b3c1ad8007072a123c12a887310ea42dc3da8d6b0746095443990b7246a0afc61443a3a46a2eca1cac35b000e123c1ea839502060e8a1cac007091e0ac41ca43d5820630a21cac25510ea1ed443990b7246a35ac5d9435b815a12a40038c75091e307c056800706b631c41ca93a918e50e561ca82bf17510e5619980d3278e0ae438a435b888e4b9c67f8be906630ac45d4428d81f22d12133c0d32689095e25486f083bb06ec11481dc84ab12942874007859e001a11fc7490be215d485f8eca827319b4278406386ae3e5a01ac74310d9001e8c7803500c604e411f9305006a0d6c15f848b08761294261887310b20394003848b0a3e10ec25284c310ea23343da86230d36358c554423f80c604e401a9305006a02b498b826709764f2c11f84a9051a2bf434d8afa800f001c3418422835f02ac0b792d880c712f40938139006a0e5424580ad006a4c5c12a843b094a130c43a88cd0f6a06bc6b580631a4509561ca848b047e12a469488750f6a233441d81ae827304e412a918f006a4a2c01a930506b6095c198435ba62e00d2198c035015a4c5c982826684ab04e4056825509160cc4252843b098621d43da93cf25e22df2198c48b17a6110c3d990b70235095612a8139091602b401a835b0876129426188770f5e0cc212bc48b087612942618875119a147c12b43318876147c9e7833101a62c521adc35b072b12ec1ca435ba62e099e25482668273463c158813904ab4a2c01a4139806a02b4245835b04aa0ae409c4255894a10ec26188770f5e147c19880d3162d04e624584a50876130c43b87af10ea1ed428f833108e604e41f1931707a904e624584a50876130c43b90f5059a147c3c18875119a0cf412a8139131911ce0698b2284ab1d449f4848b094a10ec2618875119a1ed412a81170e2e02046af435b88e612a424584c31a52143415c835b185514363f39317233d11ce245887510ee1ed43c18443057212a419e8741088e11cc09cc747097604e439d84ef09d61a0c48b447389164c5c286890d1ad62eea221cd6b171d00d61678034880f1de433243cb85fe08d409e8e0905b60992198c43b27b9077e11b81de83370f2c5b34035806a)) (q (ReplayFast.packedGroup 6 0xaec12b82d1057e123c0be82b1121217ba168c48f012a4d4c1978339057e05f4168809b05620af41ab921d03de12ec2fd85b28577240412b4007875e001a05ec0bf231e02b412b80bd05762be44918afd0bef1aec04e42bb85760afc0bec4370e3a05f215dc48f0952130c43a87b50de64c9a05ec48f017a12842fb8af9101a242415d8afe8bef02f424785f7233e188e9e782b117ed17de05e84a1091e0aec15885ef2612242446e84370f6a19f431e93268bdf326c3948bfc8bcf0e5408a40ad852e02b2262c70b0bcd0c3e2f7863485fb2094270913a841f06ec114820e85f31fdc0ed42698b3e0c3c311409d891e0cbc2548e1105a2130c026809d10ea233413442978c7e0be42f3426990d60bf20eec4b70e12128414b8268833b4ec426240bf8bee07740ce80bf163a10ec34c8b25091a040c9e78b271eba2c5205fc5f7033a02fc0ee847f164e0ccc34c8b25091a1a4c222836b16311a660ee93a90bef06740ee8b230bee1a6458e933b0d5d1a660ce8b2303ba02fc2fb93b1164a222c43990b7088e12349e78b150efa2c9c1998797128d17de0ce8b23017e2c842fb8b1d0d322c94246888b0f9e43d443a8a9b059a233444b87168d33067499d8b27017e0e4c0ee45f7833a2c8459180bf0bee2c9444587cf10ea2a6c04a935311e242a22fbc19d1646111c05f81dd094217dc5938333091e1a4a0eec19d059e2c5a0cec19d057e463a0ced18f033a068c9d8869916ee123c35d81dc8d33111c0d193b1262e123c25493cf098621cc43a90b711b21ed446682b116722cdc4a08d6126fa4af467c889d25f622cc691807b01c2037c2c486850d1200a432986d2833b06748c74693a2be43fc168419d833a123c3498b7902062d940ee836b11611a4e0d1869311621a6424e85f701422dda349c48f03bb4f3c1588b34833b068c37081dd056212a42238693091e4f3c2618b37033a21d20eec1a30942077415886938952111c24793cf09861a4c4a08b3910ea0c3419987b5022a045c70882d1019a034401146e183464c1439c888b10ea1b840cec8cd03391b86223848d279e0ac43704739888e4c1424793cf05622cda379c3a5237d1b8659b8a9d0f9e2cca35dc4370e390c6e18d91388d5f4c5c59340bd894202f234cc44708762d92349caab154e1a4c54e466f89ea4e4a31fc77306d6008231ec081113d17ae2f583a50cea025c7784573812e0f3a16dc307092615cc16d926a8b673fc433a85b28c5b0c9489d8823104a42dc0908359023d183e1928438833b491c7f8416382c60844293819c8bcb17941c7c60f071e12fa307c37d07120e2c74c45e59d523a722dfc06101e501ce07d8f5280df01cc037801a8a931bcc2a48c8c8a3b024471341cf839e226c43641cf839e049c9f48740876f08c41db40db801a036a0eec0950b8e47f20e7c1dd039e4cdc09344e191ba1f0449f446f8be648aa19ac5bb0e8611bc2df883305be17a439c85350c5909ae05192e8813f027c04e86d283c712dc3bf809283bb049c9d481cf024e078c0ee8ac3156a2c0c1358939160d078e09393a903c50976910937c83c709740e7812727620c5c3ae81dd093e1c9c325826b03c62eac9bf8bc483c7078c3d292b31005078e0f190fb0f4909ae3ae849f258a16a418b8727005e17a416385650c6909760e7812703ba2e0c9d88beb062e1d740698d630f6e201c24f92c50e4e16a4325802f256e298c2b2866e83c7358c63e41dd839e049c0ee875d062e0ae424f92c50e4e14742d486690eda04a491541dd839e049c15c93b1056e077455a8aa3149e2c0c576849301a635ac87787b715ee1ebc1b58ae1089243520eec75d056e4ec40ee8a61163e2eac0dd8229061a097431e41dd8eba0c5c9d8830703c604f424f92c50e4e165c32580d304d6202440587ed069a358c0ee8b5683c71d7415b82b91526297419780d324262a2447585e50bd620f2083c0d3020e078c133425f8f6a25520e7c1cf0c1e328c87c8c3304be2ffc9d48cfb193d097e12f81cf21f20ac4619425f839e43e4619825f0e92327a12fc25f039e2ffc5df860f1272328a12fd0f9039e30cc19a863f28562a445df8b01060e183c65183170e12034c19984af2426322c24f869916d60d5c2708727258a192c28e8669256e200c85b811f0242037404d89511302097c17b4699845206ec2b985e718ed18fe0e78bbf0c1e328c31f893917fd18fe87c81cf056e30ca307c1cf21f230cc3a3886d039e43e47b48c3288cb29841238a62887b13cc8b640eb866603ac34c91a526b10cc65b88c0502c22a5a0f1c3310f55073e87c8465039e2b4c9d481e321f22b4c158935a83c72c1c87c8ad3156a078c15c82c3158615e452741e3960e1c24581933b26b62bdc0f185e715d9097e35d8de483c72c0c87c8ad3056e293c2a7933b15ee2ad42498d6b0f7220fc1b58ae1089201a41f0839683b30d5c88f41cf824e4d3c3bd812708ca07643a4843d03c64fdca09830704be30048fa80d501a61f043da873f039d097e384933b19f6179c5fa41e3887a0cdc9fb830703c624e414486e118f1078e183870728262fac60085a11ac602243a9933b0f661ee43db8bf5216e23649fa87ed0f064af40dc836b03c6183c40b86af04be112436e443d8e1230145e2843d0c7e4ea4653463f9aea179c6484417a2ca105ca1987c10d9a) (q (ReplayFast.packedGroup 6 0x2e5a0f2c7c72469078e0038c3701ee001c61b87610e9e30fc621933b06d630ba0efc28d1885077628b91948347126c3ab84d483431c34387801c83370cfc3ce41898a361e82094c2df1da504761e98f3c8237240c1ba41038bca0e3c08184bf0702419a081c38d232d02fe2598486815b1a2c19992aa8127001c049409d8b3e167456740938d4a2b0a003c093000e095c04e85c7017e02b404e811d231e095c003872526662ee443a888a815b001c12b809d231e4ec408e80bf0b8e2eea04ec09d091e095c05f8103015a046c14b8bb68237129c188848f04ae001c0fe81e5072a032c06880cd113a0b440408873098610dc9d240ad815a123c04e81030236095c05f800717762edc0be8ab30bce111c9d48bb8813b046c12b80bf013a2f24094818910ea13740d14189817e001c04e87b5119a22741f88d230102217455e4129815a027405f800704ae2f340be8abd061a123c5de84dd10ea1ed43798116823702fc08d848f04ae02fc1678103052e2e3a08dc09d059e2e6205fc11b04ae04a405f80070312111c97887b5104a171c08e809d193a32649f98725185d062612b843b088e11140c4829718ad062697887b90fda095c14b82571932325422d8a8f1fb63c142cb8081012a077c57e4129a31e4ea48c78257000e0c5c19b80bf0612068497884470f660a5c12b896f000e027464d84a702520a245fc412986661c2419d90b711b24fd4397872105de0bd40e4868302f22294017c02f0e3d02fe247929325e100060e0833b0d4604a40e0833b0d4616140bc8001026607ca003c0070312046c05f41898312001c05f84a9091e0b3c0d092f119fe1ed420d819a8313001c04e825703120a5c5b44007800e12342548257266621d435d84c283470a5c5de411b84ae0c4424692f101a61ef435788d7086e11a2003c00703ba068c08e825703c6046c14b8bba82370b3c08e848f09524bc467f87b30f6a42dc20d811b185e326415c8bfa83c7095c2dd8fda8347095424780070346078c6b58bbb178e0dac95483e51749078e3d987b511b2106c95f8c9483470b3c247832f000e095c08681a3176e2e3c2ed93a9128e2ee20d1c2cf09524bc43d988d9257e068c9d48c2a83bb123c003809d04d60474185811d065e12a4003825703c60772135c48f000e027412a826b06172f3464e830901a61abc1b5861e84d70cbc254800704ae04340eec48f013a2ef43768cff18624ea464d410d8c7e077408680a88313068405f415b89760aec0ad80a9031249120adc2bb0152056a04ed18f013a1cc412b41a3834233fc64940bd83820c5487e93530f91027604e839304ad0276003826b017e068c2479317013a11fc18580bd176e25b42fb40bd817a068a185c51f177502760d19317061602f437e84c5177225b4223809c8dfb02f42628bb68617123c28f84c5177509ae13580d3061612340d186bb0d5d09ae0d092f10f6642dc135874d08fe433c08d8bfa84d7034c184848f09521abc67f826b06d632622fec8a50c66145c31a44a1816a05b20f1c4a10e124f441d2837703c5171e05586fc894b230c237419d812e18ca0bec0950b8e0c74873411d887612940be819d0e7a068407280930876123c16793cf0a3e04745cb8b87017e026c221419d887612940ce817d891a05f4261419d8342024c39f819d0bfa2f3239fc1a101260b3c2fe8b988e7b0cd412b4739a67630fa394c0951e091c4e24f840c8d37191c34d427185de09c2194c2ff2541083e194820e871f10dc1c7449da5c650c215dc49d057519c619286708bdf02442f742f189520bc2365c0bf163d001e12d80068c8f023432341d78d961fbc0eb8ecc8d973f84541903c8d5f12a435784c28ceb1694389467186660cbc5a345e78952123c26189090bcd18f646d91dc8bcf21cc85b937d10ea1ed4247830d0c7a4c9c04280bb05a342dc3838333025e0b420c4c2e50cea06242e08fda8bc34c3c33843df83760f7a0cdc19b167d0aee08683fb057512f6621924d17ad0e9e57c86cb15f90b469be80231ac105de49d8c28815f43b43e04093897a096c003809304ae049c18c81c1066e02549a982728127095c8c782b101260a5c07a825104b6001c19b85f3015e05da135c447088a31a2049c4bd0126049a0f2c48d0622179a049c2bf0125065e85c918c8127095c76284bd093a049c15e80930b06079421b9015144a0b441fb827f032e3f3436241e584b6001c76284bd024e0af40498583056207f413580f508be3e6c820909b074e3abc05a80b703ca05b477790830c32356a1d3d0410332233c1c6908284d723b4049c4bd024e0ac437080f504a23c141b78092838f40e400281931d4d053e05385e0811f071c05183a7011e01fa057c26b015e024c00d80d900e2053a370d35504fa4d9a362c855239a23dc42a46afa72221d20cbc19711ea4be20cbd049032e3a4a34cd2c911f650dc82446938446087c29982f6807700ec907463d861a123c08a45678ace15c400e462381ae006a2f7c1c106324c92168c3f726ed02a624e83a50151001e05f8255000d0aee38584bb24e90956247851e82fb21d49998256817b12349e68254800f02b48c78007033a095c15f84a9091e05f405e93cf05622fea05ec17d0d89001e05f918f015a02f400382bb05a231bc64a80950bde10dc0be8677113d17be246862285a3) (ReplayFast.packedGroup 6 0x3fac9d6839f0e3a104c3f5882c89fb1a647f282c189fa4a240c382c090f30ac415c87110ed2002a147c3570e220adc15c82b1245e0b54147884910f2179c1ca9425095121e643c93a3022521e638893a30d6a08dc2cf92bb12f2413a147c1c1062a0cec42e86070d461c2c9178951051e02cc3fd487785720ac495780a70d5921d61b08873a7460c5a433d0fb256d21868e182ce817f12641d280be8b4b16944308a53150921862cf859d149916961e98a510b4a2a6242ec33b24bd21569d184a89093111c22e848d284a1082423c5e50d6a287c35746ad86761ab2422c52f2265210e24b8fb48b833e0482080fd1e910cb614681df065a205c18a90bc89fb13f47ff45af8b8216ba1d6c319075a07d21f1c3190a3a05441d6c3e303e1048618883ad024121062ff8b1689071aac241483f8e961e9a287c2c90cfa143a1acc5db257e470c9ae835911b904862578707024120f61fb827e8a9315242c1483989661e9a419cf9d1d6203ec7ad4831982612b407293c68fcf03947798cbc826f0cf409b85c50595143e18c850e8a470cf42914661a392477a1d6c4af0cc107e618e85b103f100be017801c811b0f4c6128c29077e307a03fc1c3011a01fc1d6886087a70f4c3f3812518451f9e1e987e70606113441847e786061f9c64188f910633ea463747e787a620c424b84b509aa09dc3f348318d2a31ba416c0cb0dbd207e0e787c88d171a2c40dc32722551d9641183f7089a34b2179c49b05e519de33b90ba8ebf112481f47598ebe1bf43e4875907291d7e3af8c390eae30ea3afc7650ebe32aa40cc73904661f3a381c59f0e052056827943f20912036118822d08b9202e82986172125153e2a6854f14e504862ce81209013073c26e43678eb60d9a401c4a9027a179a0f0c30d253a078215dc4991fb1099612380d304c902a615d80a913fd1fe62ce86de8fef0f6405c4121862220ec36f887b119600a485b812f023e24bc09046158c2a21443088619213d17de1ca823107c915261b6857c85c30b848dc41138bee152408945f78a922e4c18185f71f522eda2fbc7cd0bed152609285f6800f001c2a44465800e1192198c0070661073e00381ce8483001c12047f3800e3ce2005c00700151fbe00394128fd7001c78447e7800e443a3eec00717e91f6e00389288fb3001c55147cf800e2dba1f4c00707d11f260038ca08f63001c51147a9800e32923d0c00718f51e760038c788f33001c4f9444b800e112a3cbc00716611e560038b828f27001c5f5477f800e2f7a3bec00718011dee0038c028edb001c6024753800e2bda3a4c00718a11d0e0038c8c8e83001c645473f800e323a39ec00719211ce60038c368e1f001c610470d800e305237ec00718651bbe0038c348d77001c4b946b5800e2ad2357c00717551a960038bb48c3f001c5c845f7800e2efa2f3c007178117960038bc28b7f001c5e2451f800e2b0a26ec0071609130e0038aec897f001c56944bd800e2c02254c0071605129e00388fe891f001c544448d800e2982234c00714b911760038a4e88b7001c5314447800e2a52222c007152d10ee0038a808843001c548441b800e29d2208c00715250fb600383ec87cf001c1f3440f800e2d5a1f8c00716c10f960038b6c87a7001c63b43a3800e2ffa1cac007193d0e4e0038c5e871f001c6514375800e31f21b0c00719510c5e0038ca68617001c5b842cf800e2c1a166c00718b50a360038c608513001c4ec426b800e311a12bc00718b907960038b9e83c7001c5a641df800e2b8208dc333095e1afc46e87c119f2047c08ac6830745044e0038b93177e0c0c7d49311176e208c41284b1089a0fdc69686bf17921d145e340f38cfa1c4a06bc75b0f9900062cb85b9003e0002063c007186e031c06b844d185d035e00380c7095a039461b84d301ae1f0c8808007086e30dc211868308b230fc345868f1886336c5eb40d7a46a17fc0ef40c7800e035c61b8113022a125c08d91b701e6031c207411b8226018408ac007022a035c61b811b092e12cc0f18c3b0042306c7c68d7707c2309c1d28d4907f602a41ee8fdd00b239dc1c08f8483c7001c6178c370a861e0439c8c428237035c0728c2e8227045460d8437087e30bc06bc007186e045460d849707ee25d4207864b01961f3406b8081016e040c2a386ef187e112414b8c270926044c85087b681af0a5c0038c370f9a125c1fb840f0962045460d8c270926046c3ed874f187e310c2248d2d1dda1ecc3158d631ad6040c56c8b9700b200e403b80d7233a436a08dc007184e30dc3e6897507ee125c2588115183630ec1f0811b1fa6214c70d8df7239e381208dc007186e25d424b8eed260e112408d8c3e837f1ad48b4411586d6001c61b8457000e30dc61781e5092e117461f81150196078c0038c2f088230dc24b8bd71ed610843e183f30f0606fc20841e3800e30dc08a80d3172e032c61781e5092e117461f844101ca12d40f18c3b067a095c1598a6d0a9e3e647fd93af10d1095e0038c37022a032c24b840f04ab0fec2df4115800e30bc0f28c37092e117461f81150926309c12a832f0e622d1212ad213185d04560038c37092e117461f8441095a03941b082cd268a04520f2c007188607944718c3709660ccc0f18c3b267630fc95e85d50bb62d140559245184e124c25e93c5056a))))) (q (q (q (ReplayFast.packedGroup 6 0x95c62588370a1a0eec43e9404871f1e3c60c435198320f1c5d1431b98320c945098c4a85f703e45a842f784ae08d40928c18846b08d463584c506060bea11ac32504ae0c0c17b8c6912020a5c0de8ae518aa208c92683490a4a463408a823516a2318c2cd8a7885ef0a1c12b42dd98a61afc632429d8eae0a7216dc2f705b60b74152830505f73ea462a42f785f60bdc0e78757252e0c0c8bd8fa9104a2e743f4880509b249ec069859707962b7a17dc4af060a131c7d4811507de0ad45ce42f78d2a315a16ec2db054a31a216dc1cf05b60c0c8bd8fa91046314c24181bd18890b6e1a0818506661d6c92d82d50606342c7d48c4506360b2a16acadf26762b92166c49708b20a8c66942a798b20a9c34a8c1c854f049414642a589b6315c4e98029860a0c9c1a3882311b24af425790b71b9e239441288cd0f6a4bec69188b3113a142c32680290cba038406f807b0d12162436942a388da4f9a008c7110c0a0044151818c802300440e742a38eaa0a7624d879a85372abc2aa8b9a802311640084299893611341fb867d08190a163ad828484eb12ac3454207864a0c1410382750691081e30788250f6a233444e91151a4602041038adc84eb183c11d8a4b04662a7c1828d5d022a09d43c8859515d109d613a8295904a1dda13ac325060a233488a8fa9047b08f46224115852a2f3c08a8be5060a1dfc14c827517b90a6614a8bcf022a388c5f24115822a1dfc6888295179e1dfc1818fa9089a2f7208ac295179e1dfc1818be7095e045214ac1250efd04567d4881b11ca04545ee429187a2210a0dfc4b905460ce415e8893037e0aa2147c8e7029d0a0642a86b4844b18e42c486970d4d088630282b9031908763a6800a843312541348358842f1d6c65d42158cfa26620edc4af145907663e784dd0f42111c114813d05b507461888a3a8127024c3ca41c9a7fe1e920c6c14f031a049c0e7877b0392179498b836112721ea41618579088d07260e7877b039207440e7832b095e47d43e388e303b21a3415f87a883b31ccc2ea86348393073c15f82bd088e0d3c0e481d1a62e0d820e4c1cf0f521dec071832b0e5a12bc8fa868d0f861f1c3d7881111c61d7c06282950e660e4c3e7815f0baa1b5c2b58585044218cc0e482f70ba2094c37086c0839b16fc67d85e683230c0c9ba418d824e053c3a8875d0ec605ce1b0877b19f61ea20a7c1cd029e0e8c071832b031a0d040b98191071e12bc67d894b0eb106460e6818d032205ca0e6c18d02e6096c005419181a6053c1d182470e9a1d1c1ca84670f91063637e881f029e0e8c19083c702e7044c0b9812682f30ce425c92b90e761754341867b03b505ce0bc82bf02e505e60a780e3074505ce0b98741072a053c1d18cfb071e12e419c818d05ba05e20c6c311103d05e60bc844906d60b320bcc81f092a053c1d18cfb071e0c4c0e788c10b0e192c06581790f6a233444e87170102165c0c6828103220f343f5419186720c4c9a9911902a60d5c2fa418d8b2e02040a783a30656207c38282451bde1f940e884bc82f3053c1d187ad101e22fc08482950db6064415e842082e70e540a783a30d1e11040aac32b197a12b43e191010845053e09382b9072a073c158811327461f22077c1b50b0502f6405860b0c1240da050c1250001011e277944a801f411c30690508003000439280a1001e011c34182b101de16fc67c88dd119a053c9d980bc829f003c15880470d0602842df8cf926662372077c0a1001e21cc023868319f223743da939d001d02f635a886f0d5d028619b8357008e1adc358870b053600042f8835108f617f2000c1cf06ae011c1528001056e003c15882a5039e212427e8ed10e3a1b12007c1cf001e0adc223400f839e0ac42f28047030a03bc152800109ba4394953904d02aa003c00680a1054e1f2414887a08003011c19b8315038233dc2c280b3014614ec87e87fb017a00048ca40ef808e0a940e780ef09ba0c540e0893281df0ac40e785e5014207643e440a18562073c2f2813d01a60c2402382b90f52028411184430baa14ec1b0923f066604446b1921301021e8439f86b30ae502860e782b90f520d441ab804705360ac42f280d3066e02d40a7921f01420bec10c86330c6a145c29a85cb05ee0d84359833324261cfa050c96912ba06344af4047824a0ac402383570015011e09282b9039e02843d482b70562179419b835706a20b54069830906c20ccc909873f01de05e426e81cd054605cc14c8215043a175410b923f0222358c04087a10082011c3518096808f010402386c6843b073c2f28225039218cc0e7844709ba0c2406986350a2e16042e8844f26aa245432588671339085619b814f043a085490f86330c6a1a8c28b801c839b073c22382d506c2073404d80b51ac21f043da8d630f42127416041cd8d5a14a4111417986a20cdc0e08179039a19e2077c0ef10ed097e82186092089067624d81ce82f305e419d81c1062a181c35188ef0539028614783110e220adc15c82b103fa21e41ab882d0b2e06742f385bf27664cec42386a5014218cc31b85d50bda476495e825f11b9067615c828f10f20d5c06993a3273a429418b87b30c964ecc85b88d90e3e12a495e8721143e17540bc819d0f3920b624a83110e2e21ec36f88cb01a6034406682d10b7d1c7638882b70572) (ReplayFast.packedGroup 6 0x124c0088135104a1ed4402918b010207c409d8329040a08cc239902a840b043406b90f90e8a0c7493c817d04f62c6209ac10d01ae43e401f93eb022904360088135021a445446b878b0eed043609a8495021a00440be90f916920c944e68233227649fc3168825095a1afc6224135a1f200440be8b53021a313411983250c0a0c0c0cf84930d0e0d2457380811046209485b87b50daa032c24b84a3197a2e9462b83ad089a20f2086c01121f20c0c086832304660d244128243104642dc14b8cbd18ad04360be90f908f22d4a06bc01102fa035c1538b55064a08cc0868c6d0c8a0a5c627410da1f2035c19282a7021a313c44a8299174d043600880d702fa0a9c302810c806b007c31f401181ae43e401a819121f204d41028745064a00443e683030686208c85b8207197a314a103d0f90e8a21b40be925b066a408408a82a506020a6c58c4205a1f2126c06b82a7050a319a09ac011045604d486b801102fa0c941028207169e2b8c20e83d31c9a13146294207a1f21d3c3e6817d21f2388c5a58adf0aae08f2102d0f9002231943a78276826b0044102820721f20c0c115874f026a09de3e68e4d18ad08ae18180d7045643e2103d0f90606035c103822b854e31b419286bf1a25081e87c83410b4e0b22102d0f9060600440be8b4f18ca0c8c1a488251c460b72008c17d002209dc0c88207169e3194191822b045e0c14571820514ed081e103817d05aa2d4c24a8295153e0c9426b4295a1f205f45a9849503221d3c09a832507aa059c95a8b190b2e02043198637100217a4434413582fa43e414a813516550b5687c82070e9e0c8c115822f052a2b9c53d830f21f21d3c16d8135022a0b5448242db8b5a178c31942d58d0615b42b28191003a1424176864118ae371ca1c87c3174a1ebc18c8149242a3d9209ac74f096a04d214ad0f90e9e059c2cb8dcc840f06440be80d716aa31b4191822b045e0c145748a7d07aa081c5d3427781ae43e401ac0350ec209dc87c80350ec21efa01ac0d721f2239c633401182fa43e401a8011169e08ac93d8ae2806b05f406b90f903220a5492d8035022a4084574822b16a900d687c875b02fa035c152822b16aa00d43e68b191aea2d2a152d0f90eb6496c06b8ae9006a1f345578d7515bd0a560be80d721f22d3c633822b0e8a34445718437007e213c08a83d301c6124c133886d174108161028207856605243e9811482fb081c14a817d054a183c07c90f9040e12d43a2871518990a9687c8295040e1eec25a871507a50a5635c817c84af1ed445e4207864a05f406b8257189e081c27d8c66840f035c1038c6d21f21d6c13bc7cd054d095e06b8297054d081e06b82a704ee43e2102cc6507aa2e820bec0d70682081457481c1064a00841038c6d063a05f46278257052a2e9c489808126a6436c2454295864a035c1038c6d02fa2254627425781ae43e494b8895174d081e19280d7040e0f1c5d34207863216f2102d0f9077a08149458ae6840b43e43dd820525162b8a102d28b040e43e20dec7570f4d035e06b81bd04ae08142418adc840b0c0c1029375022908161028303064e1f84451420581ae0c0c257820504ae120c5a4425791fa43e20dec1bd052a035c19393491046236412b8191249e42dc2ae90f9188a12cc2578dcf12ae4af214ac0d7064e4d2441188d904ae0644927855d21f206f42268c4484af06f406b855d064e10e487c829d189906f606b83272692208c0de90f881af0c0c06b84af04ae0a54008819121f21d6c92d832726760b549b18d030baa31142dd863281af095c14a80d721f10a5614a82fb21f10a5687c8257054a1d8414a8c5701ca0b6c8e18a7b0baa4a5214ac257092a43e43b084970f4e116423a834505290a96152819084af43e412b819109b6314c17dc4b10eca4c5212bc25718ca0a7487c4257860a095c7d48c5284af046c87c412d825a3ffa079c191024a03cc12b82f7a676304a12bc2570322049407982f70eb6136c17d40f389620fdc2268d2d10460bf498a80f317150bf622683f7096234b43d9945485ef21b417b84b107ee113469687b310464c54249891a85ef21b417b925b2676304c17dc48318a50bde5668aaf1b922b7a12bc257039e287c1c942579daa1f0446e8191092602249be80dd095e0ccc9cb872f0d060e4409291eb182508d60e7839283230bec60c819115ca0bdc62582350aba318a11ac257046a31a43ad87cd04ae08d4634875b05f6306462a886d1c862e8a11ac31b032308d463584af05f6306412b830303222d441028c6324b631a417e8257046a31ac25782fb18320c0c0c88b51040a318c92d8c69092a4b8c62587b5119a0cfc44e83b1283d064611a8c6b05f630641a880ab18d212140c8811486a308d463582fb1832241c0e090ed05be4fd4474433f9896095c92d8c69092a08d463584af05f6306438387b5119a20dc40e850d283e0fcc1dd887d092e0d1217dc12504ad08d612b82fb0e8a08d217dc257024a306417d8235846a31a217dc32505ee312c12b849b05f62b9487081eb18c60cfc2498b510466128c4368ba285f70c9417b8c4b04ae0bec63187bb0aaa2d4217dc2f71896067c17d4235846a0c6e57282f7143e312a11ac257024a30641a88c63046a0c6a1a8c257024a306419283110e9e0d441c790a904f608d44668d230f6a)) (q (ReplayFast.packedGroup 6 0x30a108c04f1089077631281dc831314e40c442078786073a102c2f3039d07e60ce91c483d74a5c0e741e5892a0d120f1c1a11cc5077e16888ca839b0b7c93c41c98d56008c9db41bf812a4d4c2d940db992630b457d8c9b09fe2bec2ae8c70802b005406d41bd8a6205aa0c8c1910d220bac1e0870b0521064e1be8000832311fc093415d86221c140ae886a8307034c19580e30306118420b41838392099c36687c482f31bfc08a41758d3e1dd20aac15502b70c5c9d185be82ab12bc0aa877d27461e520aac6f10399052e30a885104be2144306861320950416267811c82070f6c31a4071823a0de2036c07100da006a06ccb6316ea136c5a040c38cd23782048c0ff0326217c7c1407582060e84000404380ea0244061814b03f207d403881cf0966067418e8043020a1c9c06c84d3081a0e841fc8566820b06740e7871b0816135206cc0750186052c18e809103e203640e78125115201c40fa85c324b60b1417482e1033a1c9c4ba84d323921c4c1fc869d02ea4bac15682ae81b3036410a40c380ea073c2598125018605440de82ca818701d40e7812501860b2c06c850e81870a740e7408d87c2000203ac08d06da073c25981551a22067426a80c3030602e404680750c8e496c18e815b0e56170c082840c82b74d4c18e87090e3607d409482710a42086c3358e6282ab023422b81ce820b064402c8401003502360e784b3011a067426a80c3030602e43238105081a1c6c8a981f4820b0fec463408d8002073c0ce831d09a6442c39385b10b8606fc226886d0ab6100c20586690516073c061818309a610dc05c84b3024a191c02c91ff0a8a006c39b822303be03740e7925b12020494061818303c60c740ce87270c9602e4032808d02aa15340ad8179077e2e3a046c0d3020a1eac3d687af10b21ed44138d6b08c2118c249841f011a4fcc63a41e387a6044c249826683bf451c16241bf839e134c41c41918c7a0a848ee41838d36030c9a9819d0e120fec1ec417998622e6461486711a41056e727917a82ab2c8c5ca8681179504d60728c2a822b0e7c07740c38186073c0ce831d022a442c32380b709a604d41b7846b0035030e0e7819d063a045488586e50966191c38480b7026a0db41b786070036030c3918486826b073c3ab925b033a00040ad84c902f1045605b8135039e1d5c08a85c30c8e496c0ad836f0036030c0aa415b8002056c0bc4135822a073c259819d063a04d208ac5b1039e0c7408a80b701ee156c29b817d942e000208ac709033a073c92d84b30b861d1438d811482f3134c081415b8a6e15ea08ac597003e10540ad847d0d3604520adc3fb082905560e784b30b2e007c384819d090e1c6c269940c826b38dc26a41158a2618f2086c32f129503e6302800b030a0ce43028313057e0ac43be832b01c603e494585f707ca48740b08daf1ee203d495c84b90baa1cec34180c5101e204c3da87f5113a084404081b904e503e615f82b1095208dc07c877d01c6061419c83e5243a05840bc862081e70ac400540e78326117206bd3a30f9d02b6244849509263bfc3d040698b6e025c0d0941a807f01a40004011895a02b2000c01100021c340738c130f9a004400080d7183a039c60984c5002200040798c1b0e1a035c60e80e7182611340c18191092e4e8c5c5874f182e0fdc608803f04fe287c43d86df159a020406583ac81cf004400080d7183a1c34073833d021a03cc60d8591182e20ec50f88cb159a42dc94585ff1675039e00080110e1a035c60e84b501ce20fc0c840e7822a1a3c22080e702a90436000801118220044000870d01e6306c12187c10002004438680d7183a12d42ff8715167503ce008800101e63044249870d01ae30743a2886d1716043421b844d06b6304a086c01100021c3406b8d11183903ce008800101ae056c60e40d78022000438680f31836035c08d8c1281af035c99d819081e7035c0c8800100220bdc06b800100221c3414b80f31821035e000801101ae306c0088001053a1c3206bc00100220ccc386810d182e1d8406b87cd18250436000801106661c3409082871821035e20c849500220004386876110624f1406582cd171500060928001021a1f0409a82b1022a47d406b413583ca08d49d18191026a0ae408a41358002079411a8705273a1ecc9d1819101a61b7c2cb87b7100e04d424a90eb0586106a09ac30903be0ae418a8115048e099409d832d03e608fc0dc91fb03c5043600087b5026a0794069939d25fe0e4c249810c826b04d415f8190826b0004158811519f6035a000c3570002045419580e3039e0e4c09a828d19f612bc0c8894b02f904d600081150656073c1c98495067204d41138749278a05f615f81e4826b000408a80e3039e0e4c0c893a303ca05f48e58135057a06fc8ef841b0b061a620bec2bd0482160c7ce413581ea117c0038f9a8003073c1c98495029e0a2400081e3065e0864146817d09ce1d249e2813482fb053c14481cf072600040f18219051a1d340c893a3026b0ac40f2410da76209aa06bd317051900fe0088c110b3a306a008c011060643e406b810d0e8a00fc7d487cd188900fe06b815b0219004618190f901ae04343a2801102fa00fc2ae8a9f064a08cc1a488250f6a1b54069886d155d00fe086831d21f2035c0f582e90e8a49e4325803f022a) (q (ReplayFast.packedGroup 6 0x309411c902903260b7a045c06d0e2215c404685170ada15bc052816d0e1e022c3b8870282db02940368571011a146c28b8519043e0b440eb808d04ca0b7c11c822d167a21ec4ba80ab0102074c0b680b885bf413c269903c85a3087c03682338cb621c210fc06d0ae2023428d85190b3e185c01382652746051c4ba902b1e7640920ebc2a7159d02960368571011a04949d182bd0d5d01b62b8808d014a01b40e787a080db049403640a58a2e3f6a036c571011a146c28b806d039e031c3d083cf27ae3f64192808109ba1224331934880db15c4046851b0a2e14642b782bb043e01b40638c2500863ebc1328acf09a60b7c0eb406d857612cc11980431f5e1b943a28303054e134c16f82e3064a0d2413d80a503ae208c03681e904ca0ffc168423386063ea44ba8c72843f145c15d8571011a146c28c856f0c2e0b8411c8233054e330c438804301662d740e081ab043d0b860638c2500863ebc1328acf09a6075c15680b71d550b7e26980b704f50b760718bd285b727b40148c74839b1d1425a821d0696209c3c186db0dba1a0c32581cd0e75081633e820485ab14644ba42d19a5a321a14ac08d043a0a54269908a859b3e4c12f8f88858b3ab483f825f20d50b0e01f810883371d140cd4047808e1ba2157ca8f18e6342c57e42ad84be090483442a189da1694851429f800a4cfc0198e94813b031c04e8ad50b3e19d41e9428b89a641f2144d07d265e3e42143c27f20da420c12f8eae84ff09fc83282411d3509fe0c982771d4d09f619e927c830f01d4888818684f703bc812902d04be3a3a137cd6722f5093630f93a30ddd05e63e785ff0e7d00d60e782150fe6038c01a87ef0eda048414b8792806b038c0e782150fe605e43cb928b0a3e287c2cf80350f2505e607187f301ba0934069879501f6032c093817904620af422d417983221df43028357057a1704749845b02f24c32126c0e3039e08543f986df0b2e16742cf87930a3e025417393530ee50856071877a84270afc10a41b7845206da108c1bb045a1c020fdc2df2495022e387808b0f3906de09e802682770a841ba411d823a1bda08acf2104d63c5a080ced91dc609ac77040ff862e16fc32a836081af0f9406b86ca81e306d429b81b71de903be077824103263a2a077ce8d04ee408a03ec04310a500c6095852f042216243eb87df0c9e3b22013c0ef1cf6009c7b0803101fe3eda013c0311f6e03bc73d8fb312ba3624030800502023cdc03e8ec7076a009a03ec0c1007a173c00d807d027603c2013c0ef1cf600c47db8fb304ee00140138289022a212a0b1c84d051103be00280ef00623edc7d98163073a3ee47e185070da21b3c7df8fc103f6480c7b08fa50a5603f479b827d07d63eec1d9861304260614145827b111d084e0188fb702c603bc1ce8fb90da23efc7e186cf1f8207ec7b080fd1e6e1b2428841639f4e3ecc109800501de00c47db802d076a058c13f4213883212820b1c863050d03be00280311f6e064c7d9403181de3ecc0b1839b1cf6009c0188fb90a0e084c126888c842709bc10980311f723ecc283800502c60f6c1aa8fbd0a4e0a2a137c2131f66058c1cd8e7b004e00c47dc8507000a3c0468b84de849b44246a1421382c60e6c01881851d02346c92a81d18142049a0b1c0311f7200141238fb2822b442414340ef89a63f0a018c00507320744018839903d2115407781e9006225746c48115099e1e3208ac03103d206d422a84d311d500c629b8399006209340f48059084a045410984e504de276a08ac24d02c60452126c00507320742018c005073207441cc86f71b1225743b98fb3049a3f041cc83db1f7a14b402e800502c614dc0da91db0b0249a47df85010a2e3cdc31c8fbb006216241d987990bc109be0da81d1000909360b183990852117a109c6291f85074673d825f1f65058e37c8fc282770a7c137408b854e0ab4045879302760c8418286c906820d1c39a882482770c8409d408b855a0c94045813b87aa1aba045c2af054e0ab4162840f05860c6412d8495064a0a0c18287050f3245f43fe84c11046209441486530c9a165c3f887b50fc6074495a92fb0276020406880cd03ee06e440b8163049a1de43cf86650116162403d8212858b1e64945802906e90b0e11782af856610ea156c2a700861e82153c4c3060645ec4118825054e2bd47d485a315d50a9e2618fa915d61afc2268d1115e50a960b0803f1ce5083610682a5040607fc7ba42a59dee080477d420d9ee23df41068ef881b303645b941f195aa2c3457c84db16110066127831926a607042f790cd067600640f841d983b21792150cd63059d092e208844519f6116a124c6670c85083e18692c2813f083c124824b013d0a7614b875285370b3c50f837485331cf42ff830a852b023410e907a84f7213413d428d851a153c1138a8a851b324c1398a8c83170c640fb41878862062c11a8193200a409c0c38fc885170dec2ac428986f60fa2143c37b06c50a161bd917884ff0dec225427b86f60f9a000c3970001019e033800084ef0e1400042738aa20002138c387000109ae1c1800084cb1124000425f87020002123c37f0001090e1af800084830e2c000423f887e000211ec38d000108d61c480008457152c00042278aa6000210ec54d0001086e3148982842b4c5c10e40c3893e) (ReplayFast.packedGroup 6 0x165c00f8d23119642dc0738111246a18fc352411181fe165c41740e7815a056a01dc0ff0b2e049c056803b0222073c05080d7065e039c42341119012073c2f283070142035c0dd87a106c2022424980d3022e15d40f040ff839e049c05080d7065e00ec07f811101ce0adc0ec40e7839e039c9d183df0951044607f81cf015a21d407f8309024e02840e7829701a60f3c04081110f661ef485b88d7246a05e4871874281ff073c056803b0b7e179c423933b052e1a92077c1cf0bca111c0db8808807700ec056d317024d00ee09382b1023a073c05080d7065e00ec056815b06c102b60e780a101ae12bc97180ad024217942f386bb0d5e4294459901b2676034406688cb11a2020c35290b711b21d9c3c1836b1ac2047c95e8cf9086e013429685dd0d0a1b74339822b09d100ee0e7811d0c9603fc97181cf0142035c05681210bca179c99d86a507fa051c2ea815926ba4af404d88dd215200ec0a6835701dd051e1ab86330c6a14dc09941219ad61ecc85b88d91ac24af404d82b706ae346c238411da1f2073c12680c680d30e9425b806882331fcc30e410583820b4c42e860681df49249dd863681cf1e849d1879c81ab126c3ad84d4812f0fdc04b813325ee3f9c0d0858d085902f61998120814b12bc3784091864a065c08f408b86562212039c79707ca33ec185406d88d21e5c36585790615019e18580d50f2d0146028819304d640ba028d023046a409a025ce810dfe03bc747403d85223f72012c6310296053a003c1d301cd000e0198368800300f40008067036a1f540018e951e9603ec7c14003807a000421b80670a2e15c42758003000e01cc144400780ce146c0da829f000a001c28081850049000e01e80010a36019c0da8005000e145c28c8ea11d4a39c40ea82630006051a01ec51b00ce06d414f8005000e06ac28b85710ade13bc2808185007a012c750802599821f4489b8024809700f413b900920fa33043e58881009641fc1ed8f1f02ca3594141853121024684143403da0b6417c74a9001198207543e58881009641841ed8f171aca14c483180090121009600183688003102428b8fd90ade15c40188021004a0002018c4272465009628d8067000a001c28b85190ada0b9417a801f1bee1cac0f981d50fd6000c09281d68003146c03381b5053e001400381ab0a2e15c42808185023a005c1ee88c5075600c43ea800120be3a540128f8280634034807860b133d00063ea80011f2239d470c82cc800310dc065854700620004248810a80630094791908d009614bc3eb88a7226a3b941b2803d1cb1009602881d5133e51ac01280bd212a10a479d4007836a019c2b880ef1bb240b47468ddb0faa3de407d8f43000e0f5c00b400780ce06d42b880ef205a3764811856f030a146c0138519206a3a343ea8f7901f63d0c280851703563fdc2048ddb000e04747899031053e231481982230062000c5ad401787a21012003c1b50ae203bc033902d1d1a1f547bc80fb1e86145c2048fd88007005c00382bd0a32145c0fc80030ae2019c03683bb0b3a031c19285190a2e07e448980c6802f15bc2b8856d000e0af401085190a2e07e400180670a361dc41d790911c6640e42ce87eb1032330c4504007836a019c28c856d0ade001c00b8413039e1f5444c88aa802f001c0e7856d00ce14642b780171132425a00bc56f0ada145c03380030a36001400380cb039e0ebc045859d0fd6179413080168117073c44c9090802f073c2b788710102124c08c87b50f7a209446b93ef0f5245ec39c82b703061dea003c2d5000606ac03385170ae215bc0c28007039e005c036c1b51d4209dc036401789d613bc28c8517039e022c35e8043075e0eec2d08599002e3b9c96088b8802f146428b81cf01161b947d7851b014a182c08280050a6213ac280812b06ca1f2c44080170ca218e49368f94820b403c10d80ab03f50296013812b06ca1f2c7fb85010a62194431c9034800f019c28b857109d6001c0da88b924da00547c880731d41001e001800707720eec2ce8657018d001e03385710ade0adc07a812508be001c3f98f8c81171d147d740038ada15c412181ab036a019c28d8519030a022c052814f000a000c08284d32072247c4cf4105829e25d437b400384f63a7480481d5133e000c0ff907f07b63c7a052c08b0ae2090c0d581b500ce146c0c2827701de0014742899f03fe080473683db1d45022e2b881b500ce145c04582771d41022e28b856d029e019c036c28b2121019e28b85190ada15c403680a507a6019c0a783b3011604140a7406780da15b40a7851900ce04164ba81e880cf15c42b7856d0a32145c28d806d043e019c120814f030a04140b6823309a641dc7e78f1d133e07fc0d590068467053c120816d004206141568fc71e3237f44cf820303fe0b1480183d11086230a082c5710ade15b428c851700da02941e9821f048204140598eec820b15c437b806d0ada02941e9814f0042145c05993070209087e74d814f09a63a5c11f826512ea324a0b6d02b09a64092052c5170ada01b415d814e8117064c12f8eb509a63aaa036c5171fb601b42b8808d0ade022c052859f0c2e2bc44388081092a0c440b68c25224a462a0b6c56f011615c404681250f3902962b78571011a022c0368517014a08cc57840a5811a1e74092808d0f3a)))) (q (q (ReplayFast.packedGroup 6 0x126005804900ce00ec0a786f30421019e093802700d9012601d81cf0fd6053c005822d09da226c8274027824e002c01d814f039e009c3e7859f039e1f3c15f882f0d95009e109800b0076053c013886b092a232c46a8269216e0d34073813a804f0ae4062400b8fb20cbc3ed81cf09ba001c01d814f062212541ac82cf00161fac27684c310f61c5c46588d3216e1e1c65e87530322052c25490f9097e1f6401d814f0baa0edc035400b874a002c3e08cbd0539002e0e7835d09b9001e00381ab004e049c15f8027024e00ec37d800a804f049c1ab80070a7200ec8b68189024e009c18a81f3038203cc8e840278076001c29c857d0a0245b402d8189039e0124013904f20561fac01983af050a40e40b188348093001c29c8127007606248b682a9029e073c40680930562012403387eb006a3e82033c1cf079e0204033887b042a3e82033c03b029e019c30b81c68127073c16380a101ad016e2c180010af5001e09380e300b6001c05b8871012600ec2a4405b800e06d401d805b000e0e742c1405b80b6024e0da800680b71bec0038d3101de009c37581270dea1bfc15c82bf0126104c02d812c81df049c36480071a6200ec0a781cf101a1bec07785970c16019c11b84dd0fb203e4050803510c103be09386fb0dd6073c07782b903221a843f980f512f23e82077c03b029e20340868237059e1f64050803501dd04360e7844708d2111416c8eba800f001c09340ef85b2470a056c03b029e073c0564007800e038e1ab80e281d74df47f88374819f00ec0a784a7019e11a2071c03b057e002a067c2190889031601d814f039e0854056c3610cb21f3a055c1cf02e5012e1a984f1038a0aac2cb801f2231001e01d8357069e001c0c282c10a364614933804b01e60292025c03b030a146c2be84f5230a073c34985850166012c1e787eb1ab1029603981850076053c1188fff20aa176c1984007869e0d5c01d806d012e0af4158824b24ce145c28d806710f63ad47f6904f010221c4003409786ae00ec005406d839e1ea422381cf056e0af43bd81830bc901ae0e7845d09ba0af41404067839e111c01d814f0b3a167c21d93d708b9012e01d81cf25f900ee093931700760afc01d876300ce4804052863300d600fc04b80c5015a012c11082b90f460dc4036803b211e16fc3ca8161019e09149dc404b812e03140e7804b0f9e0c2c3658333095e252a025c03b0ec6019c31a8569015a055c319806b014a480401f8597003e1b9c06281cf0ee635cc05582291a36069c05a804a815700ec3b180670c6a15a4056815701de025c16786b5095e043204bc03b01ba038c15f803b00d60ae43b6876300ce18d42b086330f2a18140c68597003e00ec0e7939d0f66114485b8d61096e026c0ba91f109ca025a052c03b015a029407182b908b5029601d82bf015a111419984af0156073c0528446815702b40e7811d088d01ae03380ad039e01ac05580eb065e0444223845b01ca0bc408ec2b112961232088c06700d6039405580eb065e073c08e83610eda0ac4088411d80761d8c0339201007e01ac11f886481d700ec3b18067240201ac11f80c5015a11a418580e501d502ae01d876300ce4804035823f018a02b407180ab08d20c2c075c03f10c902ae01d876300ce18d406280ad0506474407a80e3240201ac11f820d013602ac22281230f86204431782bf091902ae0b086ff1ee501ae01d87630c6a480406280ad091e0fc403587f301ea47443ee82a5016a0832033c03b018a02b430285d500ce01ac0c687f3057e02ac036832f022203ac35285790fb903ae25580eb12961e52075c16101d504462df82f1129503ae8d193588157116c222846501d6123a035c2b90075019e01d82b900760afc03580ad0baa02ac9538066815700ec03583710c4a1d8ca118605031a0c4424a806b0b2e02aa035c5d500761d8c05686370ad215840358111062a216c17782e90b260964354801d0dea1922088c0ad1fca019a035c03b0ec618dc2b4824880cf18140c680c5015a029403382cf0a3e15e435a406780ce1b2c3ca82f900d5019e0db813d00cd029622d8445014a1232062c0ad03a21412056d167007502ae32587191196235485b834d273a01ae2df91f50f2900ee056806b00761db418b81110f82371c39e880f0f5a049c302818d01560c2c08e8081113a1ef446b90e3116616fc15e844501c60314366836b05850476035860500760634093876d062e04443e08dc70e7a02ac08e830a81570cdc2e385f30156447414d411d80d600ec3b6831702221f0440781270c0a06340aa8dc70e7a0af422280e30116031404d82970d060a6c1298801126d04460938605031a1ed4466889d21c6348c04085bf0b2e04448b890cd06624ccc1ba883703020d5c8084111a6660a6a035c03b024e18140c6815504b60c4c03587b10efa47d407187c10f8e470c46688e31166348c1128cf881ff177c2ee865e80d7096c25783330c0a063467d933b0fba0a5c3c98a1f0a3e03fc46e87c1257a33e46b0937d0baa1a0c04d80dd06ee094c12881a700d6200207fc49506221c143da88cd25f622744598d23019a02041d8864d0b2e20740fb83f503721e143f2403b824e0ac401d40e7852e0a6201dc1cf01ce17943d48127007603fc2cb801f0142035c19792270c7e1cfa073c03b01fe) (q (ReplayFast.packedGroup 6 0x2dc88891350202354c002402d8072009c078805900ee0614011805103fe09ac7c780b722220404002807b005a03a4271402781e2009c01c82350326008c7018e0100b201dc0c280b71dba01ec464803d20dd009e11a81930046057c0198051004e01640049071016e061c29888a71db900ce29b80070057104c0a691cf0279008e0038023005600cc01b8193046a038c8024037800e00cc800826b01c6402a019c033200209dc742403383260904741402b800e00ac01982350326001c28180370a7206b49d7857e806f1b8c0134033806600dc02685030081013607e86e31f0609ac7c740419e9609ac7a84037800e0102019c007005702c403a4023800e008c80488c30a8a02b42a288c3000e01c40d288c31c3638740198f8d085e02fc05b8005205a41ec0ca905b0a2a04042af802b1dda017c06c4033800a40b483d819520b61454019812b009a02dc2c7810122ea01ec3e880df0bf1008e02b824704be035c0759013034a3f7c01981a51fbe04ac2a280590a0606a43718f5700ee05fc7cc803703fa02ec0118eea81d7001c02b825f01ae038e29b807103d1035e00380751d0e02c62a280711185015e00390031186151402b80ad80e201d202bc5451186409400381a51f8e015c8338619015a060405b8f051db60f4c6ad8eed0406017c0b6906b09ce46d2056d02520ce18640d28fc703fa356c52c4057800e01c2020c539035a01042bf8039275d010602b9272800f035c020805302ca001c05380ad0c563f62055c0691fb5001e97180f70166230c05080ab1fb6031423780070161035e00e804081ab03541239024808301d402c80d7016e010401080e300be00f431840e38142027c03540d9a13641b4123908281af01d403ec0b71e09007629b807300fa03cc06b816100be18a428c802107ee029c04f83770c7600743368641086a173c0608041272a1fda03ec073013e14dc45c81e90dee028407180eb0222004c0068cf50c5202641ee91dd281a053428c9257002a094c2d54073813e14dc02d80a10df601aa038c0f3239e035a032c065115608f4419404981e6230c01d803506f23f7445c80c50a8201240a582230e6e07bc06c405d80ba01c202fc07300b201f40b88597003e017c03392ad00420fdc0b091e702f20fac9f8407380e64ab403a407d80e64ab403a81710e36017c03392ad0b2e008402c83791fba214c03e866f003e05e405a91dc82f3121c8f3814d0756188a0b8c073255a05c4275807500b2035c1bc4175820241ec8168f1f0aee40220b9c0c715ae287c612417180e6019c95681710c4e01d405a91dd081905c603992ad00ea05b602c80b500920de40b680430b9a13e442b416d8b924654410407380be14dc28b862b239e016c03985c903ba163406b861a82cb014c1e783c90c5611dc03541638c32185c84c416187ee053206ac0512075022611b808914c9001e06a800682bb0734003415b8336001a0abc295000d055616f8006807b00f4003414f8f12001a0a6cf0d000d051e1b3800681b7036c00341418cee001a09fc603000d04f615180068277085c00340bf817e001a096c7a7000d049e4858006824b068c003411b8236001a091c3bd000d048635f8006823b20ac00341198722001a088c543000d0436501800681f305c400340f78416001a079c7cd000d03be07b800681d71e0400340e78526001a071d259000d035e4ba8006819f344400340c59aae001a056ccc7000d02ae6a88006814f12c400340a588ae001a051c453000d02862598006813f125c00340978eb6001a049c74f000d023e25a800680ff1d14003407d8ec2001a039c757000d01b63a5800680d71354003406789a2001a031c4cf000d017e266800680a71264003404980fa13ca01dc4cb000d00d60928006804f3d347c380fd20cd0096226800680171164003c127012e049c1588049004a03140038027004a00ec0a787c10f8e2334471883b081e4afc1ba4007804a0124062803b029e00d400380270016073c029801f10f61b7c04080cb075a0d3c1ab826d1f41014e005803b029e165c2ce80ea800f012401282bd01ba02b40678027000e00ec0a781cf057e0ac40bd835700e602941188279102901261ab8049056203d425c833908661cea024c0070076053c1588357006a3e047ce861900c5009e52d8127057e00ec0e780270ed20ac401281810016001c0a780c5006a01cc06782310d321b14893811902a20dac8ef4027801612ec01385fb037d009e19c83572191009600583190076073c012808f014601fa012c127057a002c945803b039e049c15f8769029e028401a83370382001c01280a700a6017c73c8f811f3a066412540258016049c19b80a10bde070418c86071e0638bc44881e7121d002e003803b029e00942cb81cf0fd6052c2ea800b03a21cc401a88610b3e009a012c0070076053c0e7802500921da403384ed209e428c30c909080cf0094024800b1e0a02040e8887b015501260718126804f470c1b040258016001c01d81cf0c021cc42768024801700ec0a781cf0016009c3e7859f10f6287c0408f05081d009e09380270016001c01d814f039e0124033806b0f51019e005803b029e21ac46587f10092365409f81410256167c1868127000e0cbc0ae929f0bae176404f806700d70d5c95d4067824e009c40182b10ef9) (ReplayFast.packedGroup 6 0xb40f88043004100b600a86b907a5009e013800b11f1009e1818fa9002a0f4c1928303112a4dd408982b517ed00863b580ee802f06cc1f1801b07f6334a00ac0151fb6000405280c306da16ba00ac07d000202940138074802712b40728090801b0004026811d04f900160778001800a003400292ad00020014956817c80031f54000400da55a00540068013027a053200ac39b00020154005842b005a02d4024401381e634e2006c0ef0003000405a800101e60164002800b005a0122000c001001a00e4753400d84e208f48324001802e3ac429b801719de3ac4002800b0042016c3028033006203cc00a88b90dee230c0c28013001a01147378e8900020f4475b852f1d26229c65a8e591cd5000600a8001013e186c01b84868067001400580171d62016c67780310075005e019908b000a002c02b86050a6e00c47198021007600fc455806300ba005c79383dd212a0eac81c86330a2e07b4808852f2312229c0e581431dd100ce00280030066002c29b803100ae097c70a8021007600fc07d8f4f00c6017400b83dd1e3a41e41d586330c0a145c0f6902b200e462429788a70396050c76f403b8a6e014c7ed83a50c4a01a430d403787f20562019c25f0075000e7cb8f8b007a000c02980331b02064c12f8f9b1cf214dc00580370156016a01ec033073200f2019c0ef006500f67cd80ef0325000e07780031cf2097c7c5400381de3e2c019803d028a3dbc00180b71d85000e28a83b507da212c8848002807b3e0405086050c2e18447d08fa303ba14cc0ce8047007a016a038cb99017a044a032c0e500c901ae0d9919c80cb3f4412e8c4080c3039416e405f8022002c093819100be0c9447c83c71911017e614811b184d0046008800b00c2017c60f8c2901a612b40728333278e053c6134061811e01b4096405f9c86002c63a83ef029e31ca008c05f00220994032832500d601849f984af104e1ebc069826f0ede042c04d93c280d7017c008826500ca0c9472183d5030631cc5f480432042075c1e9823902b9019660f835b244e12b4072849526760cbc0838c2718522cf4341815a8023017c0088c1f26764e8c6148c27003f0294067401180220f4c02f82ff064a3ea49c789ed10460f54376876f216e31cc230811f0086029406f81d7019e08e404281c900c1004602f804d003e025c0088c7305b6307a00fc04d00be0194614801f183d019602682ff064a0184257853f04ea4d8c40d8be90baa1a0c9d1809f014a18cc31a8c73027a4bdc017c5a90ac600ba030d22718e9017e6128e4318e100462208e43184e30a432a801080af14dc02d4051813a031c18884951a46464c46a834d02ed013e85b88d9197a4af4618404d8126023c08640478016049201ec0a500d500ee74d823d20e5009e7ed8f050e5202cc013403780b23f7405a80c480673e5c1238f9c804b029c051806a803f0ccc9134015802a3c1400a809f1fb2029400580b3255a009401d8015006e00cc0248061004202dc2cb83c5003e1014455883300ca00e61238e9a806f160c25280a9248a162c7ed4015804a02949568037005a02940058035255a009401d80370072230c37b85370faa22e405c85812582145c28d8dcd1986011c00a402d80b200b201cc6370b2e007c4f28635013e040c16583d11fba14f405c8013001a02642dc813309ee094a01bd2ad006a002c01280a5006e00e401e804d04e60874535404d814a002c01b92ad0b06422a01ec583026a30e4534803f044e3a7c3308f8e8073160c8458695051900de00580a50b064ab40128039006e00f4026827304764122026c025007200dc1e9804189260c0c8bd8fa90cae209464a88cd23dd00f601e808d1516388c54c403d86063ea453f4037801602942c18035086e00dc5358a6502ae29a201bc035001602942c192ad004a00fc01b808d04e6307c0728eb10cc23e7201bc0a5007e002c01a8039004a10dc61581351872042443282270f5630f401b90b7251617fc5a0403980164ab401a85d2806f002c0528583255a009421b82a1007e160c01a82cb10da13b41508037013a0c943f383a7055e167c68583d2806f160c85140338c6e18d42cb801f0bd500b60f48fdd0c6900ae91a8c4080470c0c9b1401d8606239200ac2cb0b8a0b22004d03d02c641f2003c035018e027436f4005805603c40028075000e00240c98235016a3c6a004c00700ea001405a8114800f01d40028a8700ea001405a8f29048e3c62002c005003a036400e8015000a0354003800900ce44b402f81630045002605b800880473bb41e94015802a00760788008802b008c002902d0012057c04d907b031e02dc0ba40098136002400380750a6e01c403a80070a6e016c05c8379029e005404f801d1f5a02549f2802792f20312004c007001201d2002c007000a01d429b802700b500ae003807300e9009e37d827e800b00b40198004801314dc0154005805a009c028804100b203f48888005007209ac01b80091f1d00e6011905d1a6a02dc3eb80c9020100de013805922220014011815f030e01440ff804f04d6422429880b702d204043eb913509c500b60138023007203c4028805900ee061401680090182006c03c803704d606f4844403780720164060801b00f201dc0c2802320ba14ac0b5402d804e03c402c8051004600b482e8d350fae))) (q (ReplayFast.packedGroup 6 0xc0c7d4825b0012000c000867f000a0054052809f064a013464e8c750eee059c48988250b2e02040f2851d0252062c9a98def07f60fe40f18373233900260028303002a001c1928707095e4c5499d8cfb00461974137801d10461a1407080df025e00a46398bfb12261f84043808316ce17e410486c2800f00141818007064a000400180f9009a00548bd8fa9104620945088c9b18e242dc3da88cd095e008c32e8d0326fa14b457d80e101be010c4a28c98800f00040528005064a000c07c804d014e04ec1fb8303068e208c4128d2d024232c2002c0010006013400a8035002200140038c291862124c07284ad0882099c5cc8207018e249433f800b0f8245940048bd880170004052809f106e079412a8f8c80130c640008003009a00d465e8d6f063e19c404d81c110ba17bc88e810f0361001e00280110002000c0268015006a0ccc67d933b17a6307c00380c70086025c5688d630f6623640278cf90baa1a0c31986350b6a00ba003c011006a0054002933b183e33ec5e98003143e4e8c5688b8f000e041459f4007806a0054002933b0022307c50f8ad119f62f4c9d18b8f05660c444d883330e0e0004001804d000e1ecc3de90b711b2013c46b937d1ac233e42ee85df041222cc06f8685102e194c20340078c8e000405292fb113a02040d99353000e23743e084e1257a4df46b085d501fa1ffc6ef836d2415001e00080a5013e42a40f28151026100160088001000603e40268015006a30944df8c41185a124c19980e5278a48d403291c3172a1f043e380430632233447180c721da22cc6918cf91686142c31c80fe8007003c00a8035000200141e98007187a000c56a8a1f1ac6031c3d9819d00fe048c85b8025168217fc6154003801e00d40028007187a000c61c801507a60004021928b018e2d0400893a3065e04d461581131b86110404f80a506321f0439a90a9106e079419e81531f1a0fe40254007802a00141e98493001e00d4199801118564cec92693c518722f5415a8112800b02840078015006a002402380c70622000c0028007013a014449280cd01a2348c43d85db03bd000e01a819101ce01b403080f500050016323800f006a02840048047018e002c00a8001000a019c006859d0ff221ec06580d30102005c038400d802a00d461489ab00be2e3408d82190632307c59e80af2469002605080350032010c01380a10042006400780350086031c9458011003e02049a9800103661c2c00a80132746191c0508067255a00ac69186df1196032c85b8009171e0f8c1d6801b02a60fec1288487027e03d41d4813880134d4c0218015006a11044208dc7197a17fc1f183ad1e060c7c59481530292079c006800880574ab403380350086031c00f8081002a4e8c2cb859d03ea2e3459e8c1f02a217fc00d87c107f6079200fc311092a005401a811710f61ecc2ce90b7167a17fc60f40198032007c00c8013001e005401a8001018e13b4003809d0196348c43d88cb010242dc0158a1f014a00b456884411dd900b605281608057005401a800103ae02940158161183d00ae00a80350882371c2ff815517a22cf40d78088804f1dac01040198026003c00a80350022006467d933b17a6307c56885a1033e358c59f87b30f720cec85b88d90fda4fd439081b902de083c11b8a668033003c00a8035185230c456d81770926039422085a10f661ee413390b70fda2e646e38dc317b20b5c1078237056629ba009c00f002a00d40008c25002605cc56b8fd1033e1ecc5a190b7024600ac1b580da8027005401a800f184a000402180c7062236cc05e88cb188242dc9458b430bfe0dac616400f801e00461b58000801f00640138013000a4ab401380190606005401a876b00863ea498880db104a1ed40168d630472004463a8ba903b64dec33e84af0cba008c5f482b3087a46a42ea800f0c1a1b3481d402d802a2bfc24182a680270c0c7d48031002600b2018c303002a3ea401a848326ea00445f482b5175100b6192801518ea284c64e4013864a005402181eb002631d427d8afe80270c9400a801315ea348455e4027811e00849568067004e00641928303002a00047d49311104a1ed40168439078e284c0b3889d03ca2bac5d48597010212041fd89f90a3a01aa016c303262220a43c388250f6a00547d48027067a039c00c801f011e0c9464c8c7309f6244c44a86d515fa02045dd80cb06320acc9459353049e0eb488c8a8f16ce054c29185d5076d009e00c801f064a0c0c00a800101ea027c052811d1f524c4441190b7004e31cc5fd84fb122622540458afd01022eec04d82510c8e01bc05c402786064c4441280151f520c9401a8439078e284c57587351751007e00f8000804304340004019804200541e98325112a044c12b86d5019645ec41190b7254a00640a0828f192d006600a832507a62254089802104ae358c8bd8825104642dc95280270a1a020436a80cb00860eb40a480350592008400a832507a6225408982571ac645ec4128823216e4a94013850d01021b540658043075a054c9a983e3119a124c00082b3003200b464b8c93151632540208b63014a023c19e927d235a08bc8d3402d808600d4016876b01e500b61278319006a0cf44fc91190386346c0768136804f2be45868121040a2c2a010c00106d6009c39680350002) (q (ReplayFast.packedGroup 3 0x349888825000e002c6818c88801723340008003009a0054437812118e9001e0028303000e4c4441190b7064a1c1c257881b26fa04bc34180dd023200a40068009001e001400a83251a0631ca004c005002a0c94005800d002212bc009865d003a1a0c06e81190012225463940138e0e00140038325060a1ddc411812f005100460068005000e0004001804d06064c444128011092a1b640908bbc8023001419280010006013400a8bcd112a3222007c00f000a001c0008003009a003457e892300522bfa007c005060600040528003009a029c1fb93111046209469681211625002e008800a801b1a54002400b800a) (ReplayFast.packedGroup 0 0x6000405281470012003c0028303002a0c940008003009a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37328 : (runProg 6 (evenMask 217) (s37328,get4 s37328 0) p37328).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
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
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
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
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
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
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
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
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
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
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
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
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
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
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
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
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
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
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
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
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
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
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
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
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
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
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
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
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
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
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h15 h28 h64 h72 h76 h79 h80 h88 h92 h98 h99 h103 h104 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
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
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s37328 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3561,(R (R Z7589 u98 98) u104 104),(R u1 Z3 1)⟩,⟨Z1155,Z4611,Z1155,Z1155⟩,⟨(R u109 Z2128 109),Z5699,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2833 103),(R Z6546 u98 98),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z247,Z3765,(R Z7801 u104 104),Z247⟩,⟨Z1358,Z5385,Z1358,Z1358⟩,⟨(R u109 Z2324 109),Z5812,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2994,(R Z6806 u88 88),Z2994,Z2994⟩⟩,⟨⟨(R u12 Z580 12),Z4294,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1502 29),Z5499,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2522,Z6052,Z2522,Z2522⟩,⟨Z3099,(R Z7083 u88 88),Z3099,Z3099⟩⟩,⟨⟨Z986,Z4462,Z986,Z986⟩,⟨Z1831,Z5592,Z1831,Z1831⟩,⟨Z2678,(R Z6290 u64 64),Z2678,Z2678⟩,⟨Z3328,(R (R Z7342 u64 64) u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R Z7631 u64 64),(R u1 Z36 1)⟩,⟨(R Z1196 u88 88),Z4695,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2212,Z5720,Z2212,Z2212⟩,⟨(R Z2865 u64 64),(R Z6608 u104 104),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3821,Z7835,(R (R Z323 u8 8) u39 39)⟩,⟨(R u92 Z1393 92),Z5422,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u109 Z2363 109),Z5864,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3029,(R Z6858 u104 104),Z3029,Z3029⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z4335,(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u29 Z1554 29),Z5517,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2557 113),Z6092,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3202,(R Z7146 u104 104),Z3202,Z3202⟩⟩,⟨⟨(R Z1015 u28 28),Z4507,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R (R Z1870 u98 98) u104 104),Z5613,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2750,Z6386,Z2750,Z2750⟩,⟨Z3382,(R Z7391 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3660,(R (R Z7672 u64 64) u88 88),(R u65 Z69 65)⟩,⟨(R Z1226 u8 8),Z4727,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u12 Z2252 12),Z5751,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u113 Z2921 113),Z6640,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3860,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 Z1454 92),Z5448,(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨(R Z2457 u16 16),Z5968,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3048,Z6918,Z3048,Z3048⟩⟩,⟨⟨Z896,Z4373,Z896,Z896⟩,⟨Z1606,Z5538,Z1606,Z1606⟩,⟨(R u113 (R u99 Z2615 99) 113),Z6148,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,⟨Z3291,(R Z7226 u64 64),Z3291,Z3291⟩⟩,⟨⟨(R u93 Z1070 93),Z4542,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1948,Z5644,Z1948,Z1948⟩,⟨Z2777,Z6428,Z2777,Z2777⟩,⟨Z3462,(R Z7510 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3724,(R (R Z7744 u98 98) u104 104),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1325,Z5347,Z1325,Z1325⟩,⟨(R u45 Z2297 45),Z5782,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z2972 u42 42),Z6692,(R Z2972 u42 42),(R Z2972 u42 42)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z3884,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u93 Z1485 93),Z5468,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2497 49),Z6012,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3080,(R Z7009 u104 104),Z3080,Z3080⟩⟩,⟨⟨Z941,Z4426,Z941,Z941⟩,⟨(R Z1733 u42 42),Z5572,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2659,Z6214,Z2659,Z2659⟩,⟨Z3307,(R Z7308 u88 88),Z3307,Z3307⟩⟩,⟨⟨Z1119,Z4578,Z1119,Z1119⟩,⟨Z2042,Z5668,Z2042,Z2042⟩,⟨(R Z2810 u39 39),(R Z6470 u88 88),(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3508,Z7547,Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3568,(R Z7605 u104 104),(R u1 Z14 1)⟩,⟨Z1164,Z4619,Z1164,Z1164⟩,⟨(R u106 Z2175 106),Z5703,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2843,(R Z6554 u98 98),Z2843,Z2843⟩⟩,⟨⟨(R u14 Z267 14),Z3774,(R Z7806 u104 104),(R u14 Z267 14)⟩,⟨Z1376,Z5403,Z1376,Z1376⟩,⟨Z2329,Z5816,Z2329,Z2329⟩,⟨Z3004,(R Z6817 u64 64),Z3004,Z3004⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4302,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5503,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2526 49),(R Z6064 u98 98),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7089,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z992,Z4467,Z992,Z992⟩,⟨Z1835,Z5597,Z1835,Z1835⟩,⟨(R u49 Z2682 49),(R Z6354 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3337,(R Z7358 u98 98),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3617,(R (R Z7647 u88 88) u98 98),(R u1 Z40 1)⟩,⟨Z1202,Z4702,Z1202,Z1202⟩,⟨(R u99 Z2223 99),Z5724,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z2871,(R Z6616 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3829,(R Z7848 u64 64),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1400,Z5429,Z1400,Z1400⟩,⟨(R u45 (R u15 Z2386 15) 45),Z5868,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3033,Z6863,Z3033,Z3033⟩⟩,⟨⟨Z830,Z4349,Z830,Z830⟩,⟨(R u29 Z1564 29),Z5521,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2577 49),Z6106,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3208,Z7152,Z3208,Z3208⟩⟩,⟨⟨(R u92 Z1023 92),Z4515,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5619,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2762,Z6396,Z2762,Z2762⟩,⟨Z3390,(R Z7493 u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3689,(R (R Z7677 u64 64) u88 88),(R u1 Z90 1)⟩,⟨(R u29 Z1266 29),Z5315,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u12 Z2262 12),Z5757,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z2942,Z6654,Z2942,Z2942⟩⟩,⟨⟨Z455,Z3868,Z455,Z455⟩,⟨(R u92 (R Z1464 u76 76) 92),Z5452,(R u92 (R Z1464 u76 76) 92),(R u92 (R Z1464 u76 76) 92)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5980,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3052,(R Z6949 u98 98),Z3052,Z3052⟩⟩,⟨⟨Z920,Z4382,Z920,Z920⟩,⟨(R (R Z1630 u16 16) u64 64),Z5542,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2633,Z6156,Z2633,Z2633⟩,⟨Z3295,(R (R Z7237 u64 64) u88 88),Z3295,Z3295⟩⟩,⟨⟨(R u93 Z1083 93),Z4550,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1972 u98 98) u104 104),Z5649,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2781,Z6436,Z2781,Z2781⟩,⟨Z3467,(R Z7525 u98 98),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3737,(R Z7749 u98 98),(R u12 Z161 12)⟩,⟨(R Z1330 u28 28),Z5369,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5786,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u106 Z2978 106),(R Z6712 u64 64),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u15 Z524 15),Z4254,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u93 Z1490 93),Z5472,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2505 49),Z6020,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3086,(R (R Z7015 u64 64) u104 104),Z3086,Z3086⟩⟩,⟨⟨Z959,Z4434,Z959,Z959⟩,⟨(R Z1737 u42 42),Z5576,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2665,Z6242,Z2665,Z2665⟩,⟨Z3311,Z7314,Z3311,Z3311⟩⟩,⟨⟨Z1138,Z4586,Z1138,Z1138⟩,⟨(R (R Z2052 u8 8) u39 39),Z5674,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2818,(R Z6478 u88 88),Z2818,Z2818⟩,⟨Z3528,(R Z7556 u64 64),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,(R (R Z7611 u64 64) u104 104),(R u65 Z22 65)⟩,⟨Z1170,Z4681,Z1170,Z1170⟩,⟨(R u106 Z2185 106),Z5708,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2850,(R Z6562 u98 98),Z2850,Z2850⟩⟩,⟨⟨(R u72 Z285 72),Z3799,(R (R Z7811 u64 64) u104 104),(R u72 Z285 72)⟩,⟨(R Z1382 u28 28),Z5408,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2337 45),Z5856,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3011,(R Z6823 u88 88),Z3011,Z3011⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4317,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5507,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2530 49),Z6076,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3158,(R Z7106 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z999,Z4477,Z999,Z999⟩,⟨(R Z1839 u35 35),Z5603,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u113 Z2719 113),(R Z6370 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3352,(R Z7372 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,(R (R Z7662 u88 88) u104 104),(R u1 Z44 1)⟩,⟨Z1208,Z4710,Z1208,Z1208⟩,⟨(R u99 Z2232 99),Z5742,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6624 u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u72 Z380 72),Z3848,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u92 Z1440 92),Z5434,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u109 Z2409 109),Z5872,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3038,(R Z6873 u64 64),Z3038,Z3038⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4357,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1568 29),Z5527,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2590 49),(R Z6122 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨(R Z3235 u64 64),(R Z7176 u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u92 Z1030 92),Z4529,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1934,Z5623,Z1934,Z1934⟩,⟨Z2769,(R Z6404 u88 88),Z2769,Z2769⟩,⟨Z3439,(R Z7500 u64 64),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3697,(R Z7682 u88 88),(R u1 Z102 1)⟩,⟨(R u93 Z1286 93),Z5323,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2271 106),Z5774,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z2953,(R Z6672 u64 64),Z2953,Z2953⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z3876,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u29 Z1470 29),Z5458,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u80 Z2477 80),(R Z5992 u98 98),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3066,Z6955,Z3066,Z3066⟩⟩,⟨⟨Z926,Z4398,Z926,Z926⟩,⟨(R u92 (R u80 Z1644 80) 92),Z5548,(R u92 (R u80 Z1644 80) 92),(R u92 (R u80 Z1644 80) 92)⟩,⟨Z2647,Z6182,Z2647,Z2647⟩,⟨Z3299,(R Z7266 u104 104),Z3299,Z3299⟩⟩,⟨⟨Z1105,Z4555,Z1105,Z1105⟩,⟨(R u103 (R u99 Z2015 99) 103),Z5654,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨Z2785,Z6444,Z2785,Z2785⟩,⟨Z3495,(R Z7539 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3756,(R Z7757 u98 98),(R u72 Z179 72)⟩,⟨Z1342,Z5373,Z1342,Z1342⟩,⟨(R u109 Z2316 109),Z5804,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u106 Z2984 106),(R Z6756 u104 104),(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4270,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1494 93),Z5478,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2510 113),(R Z6028 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u92 Z3091 92),Z7029,(R u92 Z3091 92),(R u92 Z3091 92)⟩⟩,⟨⟨Z968,Z4447,Z968,Z968⟩,⟨(R u99 Z1799 99),Z5580,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2670,(R Z6256 u98 98),Z2670,Z2670⟩,⟨Z3316,(R Z7320 u88 88),Z3316,Z3316⟩⟩,⟨⟨(R Z1142 u88 88),Z4599,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2056 u8 8),Z5678,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2822,(R Z6488 u88 88),Z2822,Z2822⟩,⟨Z3536,Z7564,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3591,(R Z7622 u64 64),(R u65 Z29 65)⟩,⟨Z1190,Z4687,Z1190,Z1190⟩,⟨Z2189,Z5714,Z2189,Z2189⟩,⟨Z2859,(R (R Z6568 u64 64) u98 98),Z2859,Z2859⟩⟩,⟨⟨(R Z298 u78 78),Z3816,Z7818,(R Z298 u78 78)⟩,⟨(R u92 Z1388 92),Z5413,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u109 Z2357 109),Z5860,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3018,(R Z6842 u98 98),Z3018,Z3018⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4327,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1531 93),Z5511,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2550 113),Z6084,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3183,(R Z7130 u98 98),Z3183,Z3183⟩⟩,⟨⟨Z1008,Z4494,Z1008,Z1008⟩,⟨(R u99 Z1852 99),Z5607,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2737,Z6378,Z2737,Z2737⟩,⟨Z3372,Z7377,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3639,(R (R (R Z7666 u64 64) u88 88) u104 104),(R u65 Z63 65)⟩,⟨Z1216,Z4719,Z1216,Z1216⟩,⟨Z2248,Z5747,Z2248,Z2248⟩,⟨(R u49 Z2895 49),Z6632,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z3855,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u92 Z1446 92),Z5440,(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R u109 Z2420 109),Z5958,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3044,Z6887,Z3044,Z3044⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4366,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1583 93),Z5531,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2605 113),(R Z6138 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3259,(R Z7205 u98 98),Z3259,Z3259⟩⟩,⟨⟨Z1042,Z4535,Z1042,Z1042⟩,⟨Z1941,Z5640,Z1941,Z1941⟩,⟨Z2773,(R Z6420 u104 104),Z2773,Z2773⟩,⟨Z3455,(R Z7506 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3716,(R (R Z7687 u64 64) u88 88),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1304,Z5331,Z1304,Z1304⟩,⟨(R u106 Z2280 106),Z5778,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z2964,Z6682,Z2964,Z2964⟩⟩,⟨⟨(R u106 Z505 106),Z3880,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u29 Z1476 29),Z5462,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2491 49),Z6004,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3076 u28 28),(R (R Z6993 u98 98) u104 104),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z932,Z4410,Z932,Z932⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5555,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2651,(R Z6196 u98 98),Z2651,Z2651⟩,⟨Z3303,Z7273,Z3303,Z3303⟩⟩,⟨⟨Z1114,Z4569,Z1114,Z1114⟩,⟨(R u103 (R u99 Z2021 99) 103),Z5662,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z2794,(R (R Z6462 u88 88) u104 104),Z2794,Z2794⟩,⟨Z3501,(R Z7543 u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z194,Z3761,(R (R Z7765 u64 64) u98 98),Z194⟩,⟨(R u92 Z1347 92),Z5379,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u109 Z2320 109),Z5808,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u106 Z2989 106),(R Z6778 u64 64),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4278,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u93 Z1498 93),Z5495,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2515 113),Z6038,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3095,(R Z7056 u88 88),Z3095,Z3095⟩⟩,⟨⟨Z980,Z4454,Z980,Z980⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5585,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2674,Z6270,Z2674,Z2674⟩,⟨Z3321,(R (R Z7335 u88 88) u104 104),Z3321,Z3321⟩⟩,⟨⟨Z1146,Z4606,Z1146,Z1146⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5695,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u103 Z2829 103),(R (R Z6539 u98 98) u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩,⟨Z3545,(R Z7571 u88 88),Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3563,(R Z7590 u98 98),(R u1 Z6 1)⟩,⟨Z1158,Z4614,Z1158,Z1158⟩,⟨(R u106 Z2165 106),Z5700,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2835,(R Z6548 u98 98),Z2835,Z2835⟩⟩,⟨⟨(R u14 Z256 14),Z3767,(R (R Z7802 u64 64) u104 104),(R u14 Z256 14)⟩,⟨Z1360,Z5386,Z1360,Z1360⟩,⟨(R u109 Z2325 109),Z5813,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2999,(R Z6808 u98 98),Z2999,Z2999⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4295,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5500,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2523 49),(R Z6054 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3105,(R Z7085 u98 98),Z3105,Z3105⟩⟩,⟨⟨Z988,Z4463,Z988,Z988⟩,⟨Z1832,Z5593,Z1832,Z1832⟩,⟨Z2679,(R Z6292 u64 64),Z2679,Z2679⟩,⟨Z3333,(R (R Z7354 u98 98) u104 104),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3614,(R (R (R Z7644 u88 88) u98 98) u104 104),(R u1 Z37 1)⟩,⟨(R Z1197 u88 88),Z4697,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2214 u35 35),Z5721,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R Z2866 u64 64),(R Z6610 u104 104),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u72 Z329 72),Z3823,(R Z7836 u64 64),(R u72 Z329 72)⟩,⟨(R u92 Z1394 92),Z5426,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2382,Z5865,Z2382,Z2382⟩,⟨Z3030,(R Z6859 u104 104),Z3030,Z3030⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4345,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u29 Z1555 29),Z5518,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2574 u98 98),Z6094,(R Z2574 u98 98),(R Z2574 u98 98)⟩,⟨Z3205,(R Z7147 u104 104),Z3205,Z3205⟩⟩,⟨⟨(R u92 Z1017 92),Z4510,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1871,Z5614,Z1871,Z1871⟩,⟨Z2751,Z6388,Z2751,Z2751⟩,⟨Z3384,(R Z7394 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3672,(R Z7673 u88 88),(R Z87 u98 98)⟩,⟨(R Z1227 u8 8),Z4730,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2259,Z5752,Z2259,Z2259⟩,⟨(R u113 Z2933 113),Z6644,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3861,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u92 Z1457 92),Z5449,(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5974,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3049,(R Z6931 u64 64),Z3049,Z3049⟩⟩,⟨⟨Z906,Z4374,Z906,Z906⟩,⟨(R (R Z1627 u16 16) u28 28),Z5539,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2616 113),Z6150,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3292,(R (R Z7230 u88 88) u104 104),Z3292,Z3292⟩⟩,⟨⟨(R u93 Z1076 93),Z4543,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1949,Z5645,Z1949,Z1949⟩,⟨Z2778,Z6430,Z2778,Z2778⟩,⟨Z3463,(R (R Z7511 u64 64) u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3726,(R (R Z7746 u98 98) u104 104),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1327,Z5358,Z1327,Z1327⟩,⟨(R u45 Z2298 45),Z5783,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2973,Z6694,Z2973,Z2973⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z3885,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u93 Z1486 93),Z5469,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2499 49),Z6014,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u92 Z3082 92),(R Z7010 u104 104),(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨Z943,Z4427,Z943,Z943⟩,⟨(R Z1734 u42 42),Z5573,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2660,Z6218,Z2660,Z2660⟩,⟨Z3308,(R Z7310 u98 98),Z3308,Z3308⟩⟩,⟨⟨Z1120,Z4579,Z1120,Z1120⟩,⟨Z2044,Z5669,Z2044,Z2044⟩,⟨Z2815,(R Z6472 u88 88),Z2815,Z2815⟩,⟨Z3512,Z7552,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3569,(R Z7606 u104 104),(R u1 Z18 1)⟩,⟨Z1165,Z4675,Z1165,Z1165⟩,⟨(R u106 Z2178 106),Z5704,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2844,(R Z6556 u98 98),Z2844,Z2844⟩⟩,⟨⟨(R Z270 u8 8),Z3793,(R (R Z7807 u64 64) u104 104),(R Z270 u8 8)⟩,⟨Z1378,Z5404,Z1378,Z1378⟩,⟨(R u45 Z2331 45),Z5853,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3005,(R (R Z6819 u88 88) u98 98),Z3005,Z3005⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4306,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u29 Z1507 29),Z5504,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2527 49),(R Z6070 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7091,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z993,Z4470,Z993,Z993⟩,⟨Z1836,Z5598,Z1836,Z1836⟩,⟨(R u113 Z2708 113),(R Z6356 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3339,(R (R Z7361 u64 64) u98 98),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3618,(R (R (R Z7651 u64 64) u88 88) u98 98),(R u1 Z41 1)⟩,⟨Z1203,Z4703,Z1203,Z1203⟩,⟨(R u99 Z2224 99),Z5739,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z2877,(R Z6618 u104 104),Z2877,Z2877⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z3830,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1402,Z5430,Z1402,Z1402⟩,⟨(R u45 Z2394 45),Z5869,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3034,Z6864,Z3034,Z3034⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4350,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5522,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u49 Z2579 49),Z6114,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3209,Z7165,Z3209,Z3209⟩⟩,⟨⟨(R u92 Z1024 92),Z4517,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5620,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2763,(R Z6398 u64 64),Z2763,Z2763⟩,⟨Z3432,Z7494,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3690,(R Z7678 u88 88),(R u1 Z91 1)⟩,⟨(R u29 Z1267 29),Z5317,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2263 u42 42),Z5758,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z2946,Z6656,Z2946,Z2946⟩⟩,⟨⟨Z459,Z3873,Z459,Z459⟩,⟨(R u92 (R Z1465 u76 76) 92),Z5453,(R u92 (R Z1465 u76 76) 92),(R u92 (R Z1465 u76 76) 92)⟩,⟨(R u80 Z2468 80),(R Z5982 u88 88),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3054,(R Z6951 u104 104),Z3054,Z3054⟩⟩,⟨⟨Z921,Z4383,Z921,Z921⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5545,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2642,Z6162,Z2642,Z2642⟩,⟨Z3296,(R (R Z7249 u98 98) u104 104),Z3296,Z3296⟩⟩,⟨⟨Z1095,Z4551,Z1095,Z1095⟩,⟨(R Z1974 u104 104),Z5651,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2782,Z6438,Z2782,Z2782⟩,⟨Z3488,(R Z7527 u98 98),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3738,(R Z7750 u98 98),(R Z164 u8 8)⟩,⟨(R Z1333 u28 28),Z5370,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u109 Z2313 109),Z5787,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2979,(R Z6730 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R u15 Z531 15),Z4258,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u93 Z1491 93),Z5475,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2506 113),Z6022,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u92 Z3087 92),Z7016,(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨Z960,Z4435,Z960,Z960⟩,⟨(R u103 (R u99 Z1796 99) 103),Z5577,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨Z2666,(R Z6246 u88 88),Z2666,Z2666⟩,⟨Z3312,Z7316,Z3312,Z3312⟩⟩,⟨⟨Z1139,Z4587,Z1139,Z1139⟩,⟨(R (R Z2053 u8 8) u39 39),Z5675,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u103 Z2819 103),(R Z6480 u88 88),(R u103 Z2819 103),(R u103 Z2819 103)⟩,⟨Z3530,Z7559,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3577,Z7612,(R u65 Z24 65)⟩,⟨Z1172,Z4682,Z1172,Z1172⟩,⟨(R u106 (R Z2186 u98 98) 106),Z5711,(R u106 (R Z2186 u98 98) 106),(R u106 (R Z2186 u98 98) 106)⟩,⟨Z2852,(R Z6564 u98 98),Z2852,Z2852⟩⟩,⟨⟨(R u72 Z286 72),Z3800,(R Z7813 u104 104),(R u72 Z286 72)⟩,⟨(R Z1383 u28 28),Z5409,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5857,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3012,(R (R Z6828 u64 64) u88 88),Z3012,Z3012⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4318,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1527 93),Z5508,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2531 49),Z6078,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3180 u64 64),(R (R Z7110 u88 88) u104 104),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z1001,Z4479,Z1001,Z1001⟩,⟨(R Z1840 u35 35),Z5604,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u113 Z2720 113),(R Z6372 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3353,(R Z7373 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,(R (R Z7663 u88 88) u104 104),(R u1 Z45 1)⟩,⟨Z1210,Z4711,Z1210,Z1210⟩,⟨(R u99 Z2235 99),Z5743,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z6626 u64 64) u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3850,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u92 Z1441 92),Z5437,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5907 u88 88),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3041,Z6876,Z3041,Z3041⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4358,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5528,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2602 113),(R Z6124 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3237,Z7181,Z3237,Z3237⟩⟩,⟨⟨Z1031,Z4530,Z1031,Z1031⟩,⟨Z1936,Z5624,Z1936,Z1936⟩,⟨Z2770,(R Z6410 u98 98),Z2770,Z2770⟩,⟨Z3451,(R (R Z7502 u88 88) u98 98),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3699,(R Z7683 u88 88),(R u65 Z115 65)⟩,⟨(R u93 Z1287 93),Z5325,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2273,Z5775,Z2273,Z2273⟩,⟨Z2957,Z6674,Z2957,Z2957⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z3877,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u29 Z1472 29),Z5459,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u80 Z2480 80),(R Z5998 u104 104),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨(R Z3073 u64 64),Z6957,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z927,Z4399,Z927,Z927⟩,⟨(R u92 Z1645 92),Z5549,(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨Z2648,(R Z6186 u88 88),Z2648,Z2648⟩,⟨Z3300,(R Z7267 u104 104),Z3300,Z3300⟩⟩,⟨⟨Z1107,Z4565,Z1107,Z1107⟩,⟨(R u103 (R u99 Z2016 99) 103),Z5657,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨Z2786,(R Z6448 u64 64),Z2786,Z2786⟩,⟨Z3496,(R Z7540 u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3758,(R (R Z7758 u64 64) u98 98),(R u72 Z180 72)⟩,⟨(R u92 Z1344 92),Z5376,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u109 Z2317 109),Z5805,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2985,Z6766,Z2985,Z2985⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4271,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1495 93),Z5479,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2511 113),Z6030,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3092,Z7039,Z3092,Z3092⟩⟩,⟨⟨Z969,Z4449,Z969,Z969⟩,⟨(R u99 Z1801 99),Z5581,(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨Z2671,(R Z6262 u104 104),Z2671,Z2671⟩,⟨Z3317,Z7325,Z3317,Z3317⟩⟩,⟨⟨(R Z1143 u88 88),Z4601,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2083,Z5679,Z2083,Z2083⟩,⟨(R u103 Z2823 103),(R (R Z6490 u64 64) u88 88),(R u103 Z2823 103),(R u103 Z2823 103)⟩,⟨Z3538,(R Z7565 u64 64),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3593,Z7625,(R u65 Z31 65)⟩,⟨Z1192,Z4690,Z1192,Z1192⟩,⟨Z2199,Z5715,Z2199,Z2199⟩,⟨(R Z2861 u64 64),(R Z6602 u104 104),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z300,Z3817,(R Z7822 u64 64),Z300⟩,⟨(R u92 Z1390 92),Z5418,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u109 Z2358 109),Z5861,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3023,(R (R Z6847 u64 64) u98 98),Z3023,Z3023⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4330,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u93 Z1533 93),Z5512,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2552 113),Z6086,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3195,(R Z7131 u98 98),Z3195,Z3195⟩⟩,⟨⟨(R Z1010 u28 28),Z4495,(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨(R u99 Z1853 99),Z5608,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2742,Z6380,Z2742,Z2742⟩,⟨Z3373,(R Z7382 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3641,(R Z7667 u88 88),(R u65 Z64 65)⟩,⟨Z1219,Z4722,Z1219,Z1219⟩,⟨(R u12 Z2249 12),Z5748,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u49 Z2901 49),Z6634,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3857,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u92 Z1448 92),Z5441,(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5960,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3045,Z6903,Z3045,Z3045⟩⟩,⟨⟨Z883,Z4367,Z883,Z883⟩,⟨(R u93 Z1590 93),Z5532,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2612 113),(R Z6140 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3260,(R Z7207 u104 104),Z3260,Z3260⟩⟩,⟨⟨(R u29 Z1044 29),Z4538,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1943,Z5641,Z1943,Z1943⟩,⟨Z2774,Z6422,Z2774,Z2774⟩,⟨Z3456,(R Z7507 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3718,(R (R Z7741 u98 98) u104 104),(R u65 Z126 65)⟩,⟨Z1307,Z5334,Z1307,Z1307⟩,⟨(R u106 Z2282 106),Z5779,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z2967 u42 42),Z6684,(R Z2967 u42 42),(R Z2967 u42 42)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3881,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1477 29),Z5463,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2492 49),Z6006,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z6994 u98 98),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z933,Z4414,Z933,Z933⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5556,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2652,(R Z6202 u104 104),Z2652,Z2652⟩,⟨Z3304,(R Z7282 u64 64),Z3304,Z3304⟩⟩,⟨⟨Z1116,Z4570,Z1116,Z1116⟩,⟨(R u103 (R u99 Z2022 99) 103),Z5663,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z2796,(R (R Z6464 u88 88) u104 104),Z2796,Z2796⟩,⟨Z3503,(R Z7544 u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3762,(R Z7797 u104 104),(R u1 Z195 1)⟩,⟨(R u92 Z1348 92),Z5380,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u109 Z2321 109),Z5809,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2990,(R Z6794 u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u12 Z567 12),Z4279,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1499 93),Z5496,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2517 113),Z6046,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u92 Z3096 92),Z7064,(R u92 Z3096 92),(R u92 Z3096 92)⟩⟩,⟨⟨Z983,Z4455,Z983,Z983⟩,⟨Z1818,Z5586,Z1818,Z1818⟩,⟨Z2675,Z6272,Z2675,Z2675⟩,⟨Z3325,(R Z7337 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R Z1147 u88 88),Z4607,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5696,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u103 Z2830 103),(R (R Z6540 u98 98) u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩,⟨Z3547,(R Z7572 u88 88),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3564,(R Z7591 u98 98),(R u1 Z10 1)⟩,⟨Z1160,Z4615,Z1160,Z1160⟩,⟨(R u106 Z2166 106),Z5701,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2840,(R Z6550 u98 98),Z2840,Z2840⟩⟩,⟨⟨(R u14 Z264 14),Z3771,(R Z7803 u104 104),(R u14 Z264 14)⟩,⟨Z1374,Z5388,Z1374,Z1374⟩,⟨(R u109 Z2326 109),Z5814,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3000,(R Z6810 u104 104),Z3000,Z3000⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4297,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1504 29),Z5501,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2524 49),(R Z6056 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7087 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z989,Z4465,Z989,Z989⟩,⟨Z1833,Z5595,Z1833,Z1833⟩,⟨Z2680,Z6350,Z2680,Z2680⟩,⟨Z3334,(R Z7355 u98 98),Z3334,Z3334⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3615,(R (R Z7645 u88 88) u98 98),(R u1 Z38 1)⟩,⟨(R Z1198 u88 88),Z4698,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u99 Z2217 99),Z5722,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z2867,(R Z6612 u104 104),Z2867,Z2867⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3824,Z7844,(R u103 (R u72 Z330 72) 103)⟩,⟨(R u92 Z1395 92),Z5427,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u45 Z2383 45),Z5866,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3031,(R Z6860 u104 104),Z3031,Z3031⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4346,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5519,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨Z2575,Z6096,Z2575,Z2575⟩,⟨Z3206,(R Z7148 u104 104),Z3206,Z3206⟩⟩,⟨⟨Z1018,Z4511,Z1018,Z1018⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5615,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2754,Z6392,Z2754,Z2754⟩,⟨Z3385,(R Z7489 u88 88),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z88,Z3675,(R Z7674 u88 88),Z88⟩,⟨Z1254,Z4731,Z1254,Z1254⟩,⟨(R u12 Z2260 12),Z5755,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u113 Z2934 113),Z6648,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3864,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u92 (R Z1462 u76 76) 92),Z5450,(R u92 (R Z1462 u76 76) 92),(R u92 (R Z1462 u76 76) 92)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5976,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3050,Z6946,Z3050,Z3050⟩⟩,⟨⟨Z907,Z4378,Z907,Z907⟩,⟨(R (R Z1628 u28 28) u64 64),Z5540,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 (R u99 Z2617 99) 113),Z6152,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,⟨Z3293,(R Z7233 u88 88),Z3293,Z3293⟩⟩,⟨⟨(R u93 Z1077 93),Z4546,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1960,Z5646,Z1960,Z1960⟩,⟨Z2779,Z6432,Z2779,Z2779⟩,⟨Z3464,(R (R Z7523 u98 98) u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z141,Z3733,(R (R (R Z7747 u64 64) u98 98) u104 104),Z141⟩,⟨(R Z1328 u28 28),Z5364,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u45 Z2300 45),Z5784,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u106 Z2975 106),(R Z6700 u64 64),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z3886,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u93 Z1487 93),Z5470,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2501 49),Z6016,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3083,(R Z7011 u104 104),Z3083,Z3083⟩⟩,⟨⟨Z957,Z4431,Z957,Z957⟩,⟨Z1735,Z5574,Z1735,Z1735⟩,⟨Z2661,Z6238,Z2661,Z2661⟩,⟨Z3309,(R Z7312 u104 104),Z3309,Z3309⟩⟩,⟨⟨Z1121,Z4582,Z1121,Z1121⟩,⟨Z2047,Z5670,Z2047,Z2047⟩,⟨(R u103 Z2816 103),(R Z6474 u88 88),(R u103 Z2816 103),(R u103 Z2816 103)⟩,⟨Z3521,Z7553,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3572,(R Z7607 u104 104),(R u65 Z19 65)⟩,⟨Z1167,Z4678,Z1167,Z1167⟩,⟨(R u106 (R Z2183 u98 98) 106),Z5706,(R u106 (R Z2183 u98 98) 106),(R u106 (R Z2183 u98 98) 106)⟩,⟨Z2846,(R Z6558 u98 98),Z2846,Z2846⟩⟩,⟨⟨(R u72 Z276 72),Z3794,(R Z7808 u104 104),(R u72 Z276 72)⟩,⟨Z1380,Z5405,Z1380,Z1380⟩,⟨(R u45 Z2332 45),Z5854,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3006,(R (R Z6821 u88 88) u104 104),Z3006,Z3006⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4310,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5505,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2528 49),(R Z6072 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7093,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z995,Z4474,Z995,Z995⟩,⟨Z1837,Z5599,Z1837,Z1837⟩,⟨(R u113 Z2713 113),(R Z6362 u98 98),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3341,(R Z7370 u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3619,(R (R Z7660 u88 88) u104 104),(R u1 Z42 1)⟩,⟨Z1205,Z4706,Z1205,Z1205⟩,⟨(R u99 Z2229 99),Z5740,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R Z2887 u104 104),(R Z6620 u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u103 Z342 103),Z3843,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1406,Z5431,Z1406,Z1406⟩,⟨(R u45 (R u15 Z2395 15) 45),Z5870,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3035,Z6865,Z3035,Z3035⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4351,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1566 29),Z5523,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2586 49),Z6118,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3211,(R Z7169 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z1025,Z4518,Z1025,Z1025⟩,⟨(R u109 Z1917 109),Z5621,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2764,(R Z6400 u64 64),Z2764,Z2764⟩,⟨Z3433,Z7495,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3691,(R Z7680 u88 88),(R u1 Z99 1)⟩,⟨Z1278,Z5318,Z1278,Z1278⟩,⟨(R u106 Z2269 106),Z5759,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z2947,Z6658,Z2947,Z2947⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z3874,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u29 Z1468 29),Z5454,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u80 Z2471 80),(R Z5984 u88 88),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3055,Z6952,Z3055,Z3055⟩⟩,⟨⟨Z922,Z4386,Z922,Z922⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5546,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2645,Z6178,Z2645,Z2645⟩,⟨Z3297,(R Z7251 u98 98),Z3297,Z3297⟩⟩,⟨⟨Z1096,Z4553,Z1096,Z1096⟩,⟨(R Z1975 u98 98),Z5652,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2783,Z6440,Z2783,Z2783⟩,⟨Z3489,(R Z7529 u98 98),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3739,(R (R Z7753 u64 64) u98 98),(R u72 Z173 72)⟩,⟨(R u92 Z1335 92),Z5371,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u109 Z2314 109),Z5788,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u106 Z2982 106),(R Z6740 u104 104),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z554,Z4262,Z554,Z554⟩,⟨(R u93 Z1492 93),Z5476,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2507 113),Z6024,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u92 Z3088 92),Z7017,(R u92 Z3088 92),(R u92 Z3088 92)⟩⟩,⟨⟨Z962,Z4445,Z962,Z962⟩,⟨(R u103 (R u99 Z1797 99) 103),Z5578,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨Z2667,(R Z6248 u88 88),Z2667,Z2667⟩,⟨Z3313,Z7318,Z3313,Z3313⟩⟩,⟨⟨Z1140,Z4597,Z1140,Z1140⟩,⟨(R (R Z2054 u8 8) u39 39),Z5676,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2820,(R Z6484 u88 88),Z2820,Z2820⟩,⟨Z3531,(R Z7560 u64 64),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3578,Z7614,(R u65 Z25 65)⟩,⟨Z1186,Z4683,Z1186,Z1186⟩,⟨(R u106 (R Z2187 u98 98) 106),Z5712,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨Z2853,(R (R Z6566 u64 64) u98 98),Z2853,Z2853⟩⟩,⟨⟨(R u72 Z289 72),Z3811,(R (R Z7814 u64 64) u104 104),(R u72 Z289 72)⟩,⟨(R Z1384 u28 28),Z5410,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5858,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3016,(R (R Z6840 u98 98) u104 104),Z3016,Z3016⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4322,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1528 93),Z5509,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2532 49),Z6080,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3181 u64 64),(R (R Z7117 u64 64) u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z1002,Z4490,Z1002,Z1002⟩,⟨(R Z1841 u35 35),Z5605,(R Z1841 u35 35),(R Z1841 u35 35)⟩,⟨Z2731,Z6374,Z2731,Z2731⟩,⟨Z3357,(R Z7374 u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z61,Z3635,(R (R Z7664 u88 88) u104 104),Z61⟩,⟨Z1212,Z4714,Z1212,Z1212⟩,⟨Z2238,Z5744,Z2238,Z2238⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z6628 u64 64) u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3852,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u92 Z1443 92),Z5438,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u109 Z2411 109),Z5954,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3042,(R Z6877 u64 64),Z3042,Z3042⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4359,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1580 93),Z5529,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2603 113),(R Z6130 u98 98),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3242,Z7202,Z3242,Z3242⟩⟩,⟨⟨(R u92 Z1035 92),Z4531,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1937,Z5638,Z1937,Z1937⟩,⟨Z2771,(R Z6412 u98 98),Z2771,Z2771⟩,⟨Z3452,(R (R Z7504 u88 88) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3701,(R (R Z7684 u64 64) u88 88),(R u65 Z116 65)⟩,⟨(R u93 Z1292 93),Z5328,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2274,Z5776,Z2274,Z2274⟩,⟨Z2959,Z6676,Z2959,Z2959⟩⟩,⟨⟨(R u14 Z476 14),Z3878,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 Z1473 29),Z5460,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2482 u104 104),(R Z6000 u104 104),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z6975 u88 88),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z930,Z4402,Z930,Z930⟩,⟨(R u80 Z1648 80),Z5550,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2649,(R Z6188 u88 88),Z2649,Z2649⟩,⟨Z3301,(R (R Z7271 u64 64) u104 104),Z3301,Z3301⟩⟩,⟨⟨Z1108,Z4566,Z1108,Z1108⟩,⟨(R u103 Z2019 103),Z5659,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2787,(R (R Z6454 u88 88) u98 98),Z2787,Z2787⟩,⟨Z3498,(R Z7541 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3759,(R Z7761 u98 98),(R u72 Z186 72)⟩,⟨(R u92 Z1345 92),Z5377,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u109 Z2318 109),Z5806,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u106 Z2986 106),(R Z6771 u104 104),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4274,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u93 Z1496 93),Z5480,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2512 113),Z6034,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u92 Z3093 92),Z7054,(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨Z971,Z4450,Z971,Z971⟩,⟨(R u103 (R u99 Z1808 99) 103),Z5583,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨Z2672,(R Z6264 u104 104),Z2672,Z2672⟩,⟨Z3318,Z7328,Z3318,Z3318⟩⟩,⟨⟨(R Z1144 u88 88),Z4602,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2107 u42 42),Z5693,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u103 Z2827 103),(R (R Z6492 u64 64) u88 88),(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3540,(R Z7566 u64 64),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3594,(R Z7626 u64 64),(R (R u65 Z34 65) u97 97)⟩,⟨Z1193,Z4691,Z1193,Z1193⟩,⟨(R Z2210 u35 35),Z5716,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R Z2862 u64 64),(R Z6604 u104 104),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u15 Z314 15),Z3818,Z7825,(R u15 Z314 15)⟩,⟨(R u92 Z1391 92),Z5419,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z5862,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3026,(R Z6856 u104 104),Z3026,Z3026⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z4331,(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R u93 Z1535 93),Z5515,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2553 113),Z6088,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3197,(R (R Z7136 u64 64) u98 98),Z3197,Z3197⟩⟩,⟨⟨(R Z1011 u28 28),Z4502,(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨(R u99 Z1854 99),Z5611,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2748,Z6382,Z2748,Z2748⟩,⟨Z3375,(R Z7387 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3653,(R Z7668 u88 88),(R u65 Z66 65)⟩,⟨(R Z1224 u8 8),Z4723,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2250,Z5749,Z2250,Z2250⟩,⟨(R u49 Z2907 49),Z6636,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3858,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u92 Z1450 92),Z5442,(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨Z2435,Z5962,Z2435,Z2435⟩,⟨Z3046,(R Z6905 u88 88),Z3046,Z3046⟩⟩,⟨⟨Z894,Z4369,Z894,Z894⟩,⟨(R u93 Z1592 93),Z5533,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6142,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,⟨Z3261,Z7209,Z3261,Z3261⟩⟩,⟨⟨(R u29 Z1057 29),Z4539,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1945,Z5642,Z1945,Z1945⟩,⟨Z2775,Z6424,Z2775,Z2775⟩,⟨Z3458,(R Z7508 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3719,(R (R Z7742 u98 98) u104 104),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1315,Z5335,Z1315,Z1315⟩,⟨Z2285,Z5780,Z2285,Z2285⟩,⟨(R Z2969 u42 42),(R Z6688 u64 64),(R Z2969 u42 42),(R Z2969 u42 42)⟩⟩,⟨⟨Z512,Z3882,Z512,Z512⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5464,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u49 Z2494 49),Z6008,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z6995 u98 98),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z934,Z4418,Z934,Z934⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5557,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2653,(R Z6204 u104 104),Z2653,Z2653⟩,⟨Z3305,Z7285,Z3305,Z3305⟩⟩,⟨⟨Z1117,Z4571,Z1117,Z1117⟩,⟨(R (R u103 Z2027 103) u104 104),Z5666,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2802,(R Z6466 u88 88),Z2802,Z2802⟩,⟨Z3505,(R (R Z7545 u64 64) u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3763,(R Z7798 u104 104),(R u65 Z226 65)⟩,⟨(R u92 Z1349 92),Z5381,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u109 Z2322 109),Z5810,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u106 Z2991 106),(R Z6798 u104 104),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u12 Z569 12),Z4290,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1500,Z5497,Z1500,Z1500⟩,⟨(R u113 Z2519 113),Z6048,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u92 Z3097 92),(R Z7067 u64 64),(R u92 Z3097 92),(R u92 Z3097 92)⟩⟩,⟨⟨Z984,Z4458,Z984,Z984⟩,⟨Z1829,Z5587,Z1829,Z1829⟩,⟨Z2676,Z6274,Z2676,Z2676⟩,⟨Z3326,(R Z7339 u88 88),Z3326,Z3326⟩⟩,⟨⟨Z1148,Z4609,Z1148,Z1148⟩,⟨(R u109 Z2121 109),Z5697,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2831,(R Z6542 u98 98),Z2831,Z2831⟩,⟨Z3559,(R Z7573 u88 88),Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3566,(R (R Z7596 u64 64) u98 98),(R u1 Z13 1)⟩,⟨Z1161,Z4618,Z1161,Z1161⟩,⟨(R u106 Z2174 106),Z5702,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2841,(R Z6552 u98 98),Z2841,Z2841⟩⟩,⟨⟨(R u14 Z265 14),Z3773,(R Z7804 u104 104),(R u14 Z265 14)⟩,⟨Z1375,Z5389,Z1375,Z1375⟩,⟨(R u109 Z2328 109),Z5815,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3003,Z6811,Z3003,Z3003⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4298,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u29 Z1505 29),Z5502,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2525 49),(R Z6062 u98 98),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7088,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z990,Z4466,Z990,Z990⟩,⟨Z1834,Z5596,Z1834,Z1834⟩,⟨Z2681,Z6352,Z2681,Z2681⟩,⟨Z3335,(R Z7356 u98 98),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3616,(R (R Z7646 u88 88) u98 98),(R u1 Z39 1)⟩,⟨(R Z1199 u88 88),Z4699,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u99 Z2220 99),Z5723,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z2868,(R Z6614 u104 104),Z2868,Z2868⟩⟩,⟨⟨(R u72 Z332 72),Z3825,Z7846,(R u72 Z332 72)⟩,⟨(R u92 Z1396 92),Z5428,(R u92 Z1396 92),(R u92 Z1396 92)⟩,⟨(R u45 Z2385 45),Z5867,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3032,(R (R Z6862 u64 64) u104 104),Z3032,Z3032⟩⟩,⟨⟨(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80),Z4347,(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80),(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80)⟩,⟨(R u29 Z1557 29),Z5520,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2576 49),(R Z6100 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3207,(R (R Z7151 u64 64) u104 104),Z3207,Z3207⟩⟩,⟨⟨Z1019,Z4514,Z1019,Z1019⟩,⟨(R u109 Z1906 109),Z5616,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2757,Z6394,Z2757,Z2757⟩,⟨Z3388,(R Z7491 u98 98),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3677,(R Z7675 u88 88),(R u1 Z89 1)⟩,⟨(R u29 Z1255 29),Z5313,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u12 Z2261 12),Z5756,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u113 Z2939 113),(R Z6652 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3866,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u92 (R Z1463 u76 76) 92),Z5451,(R u92 (R Z1463 u76 76) 92),(R u92 (R Z1463 u76 76) 92)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5978,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3051,(R Z6947 u88 88),Z3051,Z3051⟩⟩,⟨⟨Z908,Z4379,Z908,Z908⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5541,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2628,Z6154,Z2628,Z2628⟩,⟨Z3294,(R Z7235 u88 88),Z3294,Z3294⟩⟩,⟨⟨(R u93 Z1082 93),Z4547,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1971 u98 98) u104 104),Z5648,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2780,Z6434,Z2780,Z2780⟩,⟨Z3465,(R Z7524 u98 98),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3735,(R Z7748 u98 98),(R u12 Z156 12)⟩,⟨(R Z1329 u28 28),Z5367,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u45 Z2304 45),Z5785,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2976,(R Z6706 u64 64),Z2976,Z2976⟩⟩,⟨⟨(R u12 Z522 12),Z3963,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1488 93),Z5471,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2503 49),Z6018,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨(R u92 Z3085 92),(R Z7014 u104 104),(R u92 Z3085 92),(R u92 Z3085 92)⟩⟩,⟨⟨Z958,Z4433,Z958,Z958⟩,⟨(R Z1736 u42 42),Z5575,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2664,Z6240,Z2664,Z2664⟩,⟨Z3310,Z7313,Z3310,Z3310⟩⟩,⟨⟨Z1128,Z4583,Z1128,Z1128⟩,⟨(R Z2051 u39 39),Z5671,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2817,(R Z6476 u88 88),Z2817,Z2817⟩,⟨Z3527,Z7555,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3574,(R Z7608 u104 104),(R u65 Z21 65)⟩,⟨Z1169,Z4679,Z1169,Z1169⟩,⟨(R u106 (R Z2184 u98 98) 106),Z5707,(R u106 (R Z2184 u98 98) 106),(R u106 (R Z2184 u98 98) 106)⟩,⟨Z2847,(R Z6560 u98 98),Z2847,Z2847⟩⟩,⟨⟨(R u72 Z277 72),Z3795,(R Z7810 u104 104),(R u72 Z277 72)⟩,⟨(R Z1381 u28 28),Z5406,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5855,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3009,(R Z6822 u88 88),Z3009,Z3009⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4314,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1509 29),Z5506,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2529 49),Z6074,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7099 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z996,Z4475,Z996,Z996⟩,⟨Z1838,Z5602,Z1838,Z1838⟩,⟨(R u113 Z2714 113),(R Z6364 u98 98),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3351,(R Z7371 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,(R (R Z7661 u88 88) u104 104),(R u1 Z43 1)⟩,⟨Z1206,Z4707,Z1206,Z1206⟩,⟨(R u99 Z2230 99),Z5741,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R Z2888 u88 88),(R Z6622 u104 104),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u103 Z345 103),Z3847,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1412,Z5433,Z1412,Z1412⟩,⟨(R u45 (R u15 Z2398 15) 45),Z5871,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3037,(R Z6868 u64 64),Z3037,Z3037⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4354,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5526,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2588 49),Z6120,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨(R Z3234 u64 64),Z7174,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u92 Z1029 92),Z4519,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1924,Z5622,Z1924,Z1924⟩,⟨Z2768,(R Z6402 u88 88),Z2768,Z2768⟩,⟨Z3434,Z7499,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3694,(R (R Z7681 u64 64) u88 88),(R u1 Z100 1)⟩,⟨(R u93 Z1281 93),Z5322,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u106 Z2270 106),Z5760,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z2950,Z6660,Z2950,Z2950⟩⟩,⟨⟨(R u14 Z465 14),Z3875,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u29 Z1469 29),Z5455,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u80 Z2474 80),(R Z5990 u98 98),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3060,Z6953,Z3060,Z3060⟩⟩,⟨⟨Z923,Z4387,Z923,Z923⟩,⟨(R u92 (R u80 Z1638 80) 92),Z5547,(R u92 (R u80 Z1638 80) 92),(R u92 (R u80 Z1638 80) 92)⟩,⟨Z2646,Z6180,Z2646,Z2646⟩,⟨Z3298,(R (R Z7256 u64 64) u98 98),Z3298,Z3298⟩⟩,⟨⟨Z1101,Z4554,Z1101,Z1101⟩,⟨(R (R Z1976 u98 98) u104 104),Z5653,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2784,Z6442,Z2784,Z2784⟩,⟨Z3491,(R (R Z7530 u64 64) u98 98),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3741,(R Z7755 u98 98),(R u72 Z174 72)⟩,⟨(R u92 Z1336 92),Z5372,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u109 Z2315 109),Z5803,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2983,(R Z6747 u64 64),Z2983,Z2983⟩⟩,⟨⟨Z558,Z4266,Z558,Z558⟩,⟨(R u93 Z1493 93),Z5477,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2508 113),(R Z6026 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3089,(R Z7021 u64 64),Z3089,Z3089⟩⟩,⟨⟨Z967,Z4446,Z967,Z967⟩,⟨(R u103 (R u99 Z1798 99) 103),Z5579,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨Z2669,(R Z6254 u98 98),Z2669,Z2669⟩,⟨Z3314,(R Z7319 u64 64),Z3314,Z3314⟩⟩,⟨⟨Z1141,Z4598,Z1141,Z1141⟩,⟨(R (R Z2055 u8 8) u39 39),Z5677,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u103 Z2821 103),(R Z6486 u88 88),(R u103 Z2821 103),(R u103 Z2821 103)⟩,⟨Z3533,Z7562,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3589,Z7618,(R u65 Z26 65)⟩,⟨Z1187,Z4686,Z1187,Z1187⟩,⟨(R u106 (R Z2188 u98 98) 106),Z5713,(R u106 (R Z2188 u98 98) 106),(R u106 (R Z2188 u98 98) 106)⟩,⟨Z2856,(R (R Z6567 u64 64) u98 98),Z2856,Z2856⟩⟩,⟨⟨Z292,Z3813,(R (R Z7816 u64 64) u104 104),Z292⟩,⟨(R Z1385 u28 28),Z5411,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5859,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3017,(R Z6841 u98 98),Z3017,Z3017⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4326,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1530 93),Z5510,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2549 113),Z6082,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3182 u64 64),(R (R Z7129 u98 98) u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1005,Z4493,Z1005,Z1005⟩,⟨(R Z1843 u35 35),Z5606,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨Z2734,Z6376,Z2734,Z2734⟩,⟨Z3359,(R (R Z7376 u64 64) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3637,(R (R Z7665 u88 88) u104 104),(R u65 Z62 65)⟩,⟨Z1214,Z4715,Z1214,Z1214⟩,⟨Z2242,Z5745,Z2242,Z2242⟩,⟨(R (R Z2892 u88 88) u104 104),Z6630,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3854,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u92 Z1444 92),Z5439,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5956,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3043,(R Z6880 u64 64),Z3043,Z3043⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4362,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1581 93),Z5530,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 (R u99 Z2604 99) 113),(R Z6132 u98 98),(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,⟨Z3258,(R Z7203 u88 88),Z3258,Z3258⟩⟩,⟨⟨(R Z1038 u88 88),Z4534,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1940,Z5639,Z1940,Z1940⟩,⟨Z2772,(R Z6418 u104 104),Z2772,Z2772⟩,⟨Z3454,(R Z7505 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3706,(R (R Z7686 u64 64) u88 88),(R u65 Z117 65)⟩,⟨(R u93 Z1293 93),Z5330,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2279 106),Z5777,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z2961,Z6680,Z2961,Z2961⟩⟩,⟨⟨(R u106 Z495 106),Z3879,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u29 Z1474 29),Z5461,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2490 49),Z6002,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z6977 u88 88),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z931,Z4403,Z931,Z931⟩,⟨(R u92 (R u80 Z1651 80) 92),Z5554,(R u92 (R u80 Z1651 80) 92),(R u92 (R u80 Z1651 80) 92)⟩,⟨Z2650,(R Z6194 u98 98),Z2650,Z2650⟩,⟨Z3302,Z7272,Z3302,Z3302⟩⟩,⟨⟨Z1111,Z4567,Z1111,Z1111⟩,⟨(R u103 (R u99 Z2020 99) 103),Z5661,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨Z2791,(R (R Z6456 u88 88) u98 98),Z2791,Z2791⟩,⟨Z3500,(R Z7542 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3760,(R (R Z7762 u64 64) u98 98),(R Z191 u76 76)⟩,⟨(R u92 Z1346 92),Z5378,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u109 Z2319 109),Z5807,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u106 Z2988 106),Z6772,(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R Z562 u76 76),Z4275,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1497 93),Z5494,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2514 113),Z6036,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u92 Z3094 92),Z7055,(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨Z979,Z4451,Z979,Z979⟩,⟨(R u103 (R u99 Z1809 99) 103),Z5584,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨Z2673,Z6266,Z2673,Z2673⟩,⟨Z3319,(R Z7331 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R Z1145 u88 88),Z4603,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5694,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2828,(R (R Z6538 u98 98) u104 104),Z2828,Z2828⟩,⟨Z3542,(R (R Z7570 u88 88) u104 104),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3595,(R Z7629 u64 64),Z35⟩,⟨(R Z1195 u88 88),Z4694,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2211 u35 35),Z5719,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R Z2864 u64 64),(R Z6606 u104 104),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u15 Z317 15),Z3820,Z7833,(R u15 Z317 15)⟩,⟨(R u92 Z1392 92),Z5421,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z5863,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3028,(R Z6857 u104 104),Z3028,Z3028⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z4334,(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨Z1553,Z5516,Z1553,Z1553⟩,⟨(R u113 Z2555 113),Z6090,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3199,(R Z7145 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R Z1013 u28 28),Z4506,(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨Z1864,Z5612,Z1864,Z1864⟩,⟨Z2749,Z6384,Z2749,Z2749⟩,⟨Z3378,Z7390,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3656,(R Z7669 u88 88),(R u65 Z67 65)⟩,⟨(R Z1225 u8 8),Z4726,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u12 Z2251 12),Z5750,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u49 Z2908 49),Z6638,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u1 Z421 1),Z3859,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u92 Z1452 92),Z5445,(R u92 Z1452 92),(R u92 Z1452 92)⟩,⟨(R Z2456 u64 64),Z5966,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3047,Z6910,Z3047,Z3047⟩⟩,⟨⟨Z895,Z4370,Z895,Z895⟩,⟨(R u93 Z1594 93),Z5536,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2614 113),Z6146,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3263,Z7213,Z3263,Z3263⟩⟩,⟨⟨Z1065,Z4541,Z1065,Z1065⟩,⟨Z1946,Z5643,Z1946,Z1946⟩,⟨Z2776,Z6426,Z2776,Z2776⟩,⟨Z3460,(R Z7509 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3722,(R (R Z7743 u98 98) u104 104),(R u65 Z128 65)⟩,⟨Z1316,Z5339,Z1316,Z1316⟩,⟨(R Z2293 u76 76),Z5781,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R Z2970 u42 42),Z6690,(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z3883,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u93 Z1484 93),Z5467,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2496 49),Z6010,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3079,(R (R Z7000 u64 64) u98 98),Z3079,Z3079⟩⟩,⟨⟨Z936,Z4422,Z936,Z936⟩,⟨Z1725,Z5558,Z1725,Z1725⟩,⟨Z2654,Z6210,Z2654,Z2654⟩,⟨Z3306,Z7307,Z3306,Z3306⟩⟩,⟨⟨Z1118,Z4575,Z1118,Z1118⟩,⟨Z2041,Z5667,Z2041,Z2041⟩,⟨Z2805,(R Z6468 u88 88),Z2805,Z2805⟩,⟨Z3506,Z7546,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z244,Z3764,(R Z7799 u104 104),Z244⟩,⟨Z1353,Z5384,Z1353,Z1353⟩,⟨(R u109 Z2323 109),Z5811,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u106 Z2992 106),(R Z6805 u64 64),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u12 Z574 12),Z4293,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1501 29),Z5498,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6050,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨(R u92 Z3098 92),Z7082,(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨Z985,Z4459,Z985,Z985⟩,⟨Z1830,Z5589,Z1830,Z1830⟩,⟨Z2677,Z6278,Z2677,Z2677⟩,⟨Z3327,(R Z7341 u88 88),Z3327,Z3327⟩⟩,⟨⟨Z1154,Z4610,Z1154,Z1154⟩,⟨(R u109 Z2122 109),Z5698,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2832 103),(R Z6544 u98 98),(R u103 Z2832 103),(R u103 Z2832 103)⟩,⟨Z3560,(R (R Z7577 u64 64) u88 88),Z3560,Z3560⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37328 ok37328)
