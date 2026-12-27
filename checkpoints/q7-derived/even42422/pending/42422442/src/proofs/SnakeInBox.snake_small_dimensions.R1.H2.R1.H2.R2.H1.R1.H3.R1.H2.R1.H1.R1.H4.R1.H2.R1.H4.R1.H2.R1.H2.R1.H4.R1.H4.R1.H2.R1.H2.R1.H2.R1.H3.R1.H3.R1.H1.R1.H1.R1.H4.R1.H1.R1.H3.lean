import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s31211 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375413) (lf 135252279214136) (lf 57349)) (node (lf 8117414155484147122316) (lf 1008916274136809539) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094009373) (lf 10603642910) (lf 4094009373) (lf 4094009373)) (node (lf 1892581) (lf 16846340214) (lf 1892581) (lf 1892581))) (node (node (lf 84122371432583) (lf 3260771) (lf 9076843016143592292400) (lf 84122371432583)) (node (lf 7046733833) (lf 9371657637358869921808) (lf 7046733833) (lf 7046733833)) (node (lf 1026937276495052932) (lf 9371756733043346669614) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040943787) (lf 1130531062973005892) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361898509) (lf 1144021517400522768) (lf 44531361898509) (lf 44531361898509)) (node (lf 131403384971407) (lf 774702702415675416) (lf 131403384971407) (lf 131403384971407)) (node (lf 1513262256791027728) (lf 17046683702) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 13724904574675183108148) (lf 7674638242969750470664) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 6641530511650192507012) (lf 1144021518340046878) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857885867424645268) (lf 6641611578635998052380) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1827037) (lf 1130538755527983112) (lf 1827037) (lf 1827037)) (node (lf 141304358772929) (lf 127553281785876) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1204363) (lf 3408193) (lf 130857453863016) (lf 1204363)) (node (lf 352291) (lf 17046683715) (lf 352291) (lf 352291)) (node (lf 4228309023) (lf 139648580960286) (lf 4228309023) (lf 4228309023)) (node (lf 7047258149) (lf 1130500274633703462) (lf 7047258149) (lf 7047258149))) (node (node (lf 7453250302387237781643) (lf 3285391) (lf 1153049061244076102) (lf 7453250302387237781643)) (node (lf 15772000427) (lf 9371729694952907980816) (lf 15772000427) (lf 15772000427)) (node (lf 40136939708425) (lf 7896107279136445759534) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114718439) (lf 1130534363923857512) (lf 17114718439) (lf 17114718439))) (node (node (lf 114908697059465) (lf 1008889885857701912) (lf 114908697059465) (lf 114908697059465)) (node (lf 3288702993) (lf 810731499434704920) (lf 3288702993) (lf 3288702993)) (node (lf 1744981) (lf 9371900858127027437632) (lf 1744981) (lf 1744981)) (node (lf 17114783959) (lf 1153029265873731592) (lf 17114783959) (lf 17114783959))) (node (node (lf 118207768879251) (lf 13087653934) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953558581) (lf 10469425180) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321749) (lf 1044920335097200652) (lf 6510321749) (lf 6510321749)) (node (lf 3547567) (lf 17181098006) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 3162443) (lf 1153012775078117412) (lf 11074084997)) (node (lf 810742502000967812) (lf 5756068777307456864272) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1441187619047702576) (lf 8264952087519248678956) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892455) (lf 1130538757541249062) (lf 1892455) (lf 1892455))) (node (node (lf 774698310208405636) (lf 3416479) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915728511141) (lf 7822284257551779889168) (lf 103915728511141) (lf 103915728511141)) (node (lf 15638012101) (lf 1008905279020384308) (lf 15638012101) (lf 15638012101)) (node (lf 17248936113) (lf 6051198663690790535176) (lf 17248936113) (lf 17248936113))) (node (node (lf 10134659219) (lf 10469531676) (lf 10134659219) (lf 10134659219)) (node (lf 3557187603) (lf 7896107267041817853976) (lf 3557187603) (lf 3557187603)) (node (lf 14430134471) (lf 139652339056726) (lf 14430134471) (lf 14430134471)) (node (lf 17248985273) (lf 6493893502061884063756) (lf 17248985273) (lf 17248985273))) (node (node (lf 10330428896601853558792) (lf 1144021519816441908) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 499763) (lf 139648446742556) (lf 499763) (lf 499763)) (node (lf 8523603999) (lf 1044920335634071572) (lf 8523603999) (lf 8523603999)) (node (lf 3211543) (lf 91270471270436) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9597689991) (lf 3359067) (lf 1153035864956862502) (lf 9597689991)) (node (lf 1035923583015338118) (lf 6641530507245635469328) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 680003) (lf 8265042159511796252716) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 140754334122032) (lf 16577781959) (lf 16577781959))) (node (node (lf 87420906365063) (lf 711647910458277904) (lf 87420906365063) (lf 87420906365063)) (node (lf 61026184060971) (lf 7084252369413516525592) (lf 61026184060971) (lf 61026184060971)) (node (lf 16040845521) (lf 8265096207105371308084) (lf 16040845521) (lf 16040845521)) (node (lf 1153052362061512880) (lf 135249057988616) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 46732801187861) (lf 878307491057238046) (lf 46732801187861) (lf 46732801187861)) (node (lf 64325255864341) (lf 7084261378811794538524) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761433) (lf 792708304429342728) (lf 1761433) (lf 1761433)) (node (lf 2089087) (lf 101164599672846) (lf 2089087) (lf 2089087))) (node (node (lf 237595) (lf 900825489529700416) (lf 237595) (lf 237595)) (node (lf 2056383) (lf 783713200205316126) (lf 2056383) (lf 2056383)) (node (lf 193520556818512) (lf 13153894427) (lf 193520556818512) (lf 193520556818512)) (node (lf 3326245) (lf 135251071254566) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 286739) (lf 3522869) (lf 127556503011396) (lf 286739)) (node (lf 10551960982613777399830) (lf 14228414548) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953559213) (lf 1144001175226859550) (lf 12953559213) (lf 12953559213)) (node (lf 1925351) (lf 747687708499165220) (lf 1925351) (lf 1925351))) (node (node (lf 684626317392527492) (lf 3211625) (lf 8560181064089500958776) (lf 684626317392527492)) (node (lf 7046897673) (lf 7084324422609508073488) (lf 7046897673) (lf 7046897673)) (node (lf 12027736542807803314182) (lf 954858784151748654) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315693613) (lf 1130538759554515012) (lf 7315693613) (lf 7315693613))) (node (node (lf 26939175837705) (lf 783715955561054232) (lf 26939175837705) (lf 26939175837705)) (node (lf 8781505959783715651750) (lf 7895981166252251250712) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101206673) (lf 1008923970718318646) (lf 15101206673) (lf 15101206673)) (node (lf 1103514964915290292) (lf 9002803816279254106120) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7822230220957885309060) (lf 864785697394393132) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 65424767508503) (lf 7822203199355556839452) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810587) (lf 1130484879725854732) (lf 1810587) (lf 1810587)) (node (lf 17248821441) (lf 1153011674492731412) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1597587) (lf 3522881) (lf 135255768875116) (lf 1597587)) (node (lf 1400995) (lf 1008922871206674499) (lf 1400995) (lf 1400995)) (node (lf 8523341855) (lf 9371909846634584522782) (lf 8523341855) (lf 8523341855)) (node (lf 7852564549) (lf 882796796832153638) (lf 7852564549) (lf 7852564549))) (node (node (lf 24740957888523) (lf 3277173) (lf 24740957888523) (lf 24740957888523)) (node (lf 59926672416811) (lf 98965710602256) (lf 59926672416811) (lf 59926672416811)) (node (lf 57729796874309) (lf 117659421818926) (lf 57729796874309) (lf 57729796874309)) (node (lf 17114718383) (lf 5239505895649074839560) (lf 17114718383) (lf 17114718383))) (node (node (lf 114910844559501) (lf 1144021517937393688) (lf 114910844559501) (lf 114910844559501)) (node (lf 97318524526737) (lf 8264952076524132401176) (lf 97318524526737) (lf 97318524526737)) (node (lf 12544200348022960848916) (lf 116561655005256) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1144050111280365782) (lf 1153030365385375752) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 118208171532423) (lf 1144021519413788718) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953558553) (lf 1144000075715231772) (lf 35737953558553) (lf 35737953558553)) (node (lf 6241820701) (lf 140747891376140) (lf 6241820701) (lf 6241820701)) (node (lf 3326217) (lf 6789149499130388987926) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221601413) (lf 3178833) (lf 1153018272636338212) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 6641512492847125954576) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197728441) (lf 954857684640120876) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047274535) (lf 1130504673351368752) (lf 7047274535) (lf 7047274535))) (node (node (lf 1171471) (lf 3359103) (lf 1171471) (lf 1171471)) (node (lf 130304812916909) (lf 7822320286348798918672) (lf 130304812916909) (lf 130304812916909)) (node (lf 128107132035209) (lf 8265006135112823734324) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906709681) (lf 6493929528659879837704) (lf 15906709681) (lf 15906709681))) (node (node (lf 14161207443) (lf 963877533110681628) (lf 14161207443) (lf 14161207443)) (node (lf 92487031301390908245950482) (lf 117657945423896) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16577650887) (lf 9371954912317672259668) (lf 16577650887) (lf 16577650887)) (node (lf 2105577) (lf 91268860657676) (lf 2105577) (lf 2105577))) (node (node (lf 1261038683667202056) (lf 442403) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 516139) (lf 8265105201110486532124) (lf 516139) (lf 516139)) (node (lf 15101321375) (lf 792718756635082774) (lf 15101321375) (lf 15101321375)) (node (lf 3375389) (lf 127554355527716) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10134610055) (lf 3539291) (lf 7674674293757002055728) (lf 10134610055)) (node (lf 7046750245) (lf 85771570872336) (lf 7046750245) (lf 7046750245)) (node (lf 1728707) (lf 139649520484396) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 1130517868027969592) (lf 1908841) (lf 1908841))) (node (node (lf 11745239183) (lf 89619861782544) (lf 11745239183) (lf 11745239183)) (node (lf 25841409253391) (lf 8264843990133075312664) (lf 25841409253391) (lf 25841409253391)) (node (lf 14966907023) (lf 9371954894725486215220) (lf 14966907023) (lf 14966907023)) (node (lf 7986896947) (lf 6789140484234552836104) (lf 7986896947) (lf 7986896947))) (node (node (lf 99516339626131) (lf 10603749406) (lf 99516339626131) (lf 99516339626131)) (node (lf 93091568025198314593337364) (lf 7895918118056491204636) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295834777) (lf 1130504670667014152) (lf 14295834777) (lf 14295834777)) (node (lf 1720444884026638398) (lf 130851414065166) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1302683) (lf 12885450816) (lf 1302683) (lf 1302683)) (node (lf 1400987) (lf 7822203200455068467230) (lf 1400987) (lf 1400987)) (node (lf 15101305041) (lf 13288824902) (lf 15101305041) (lf 15101305041)) (node (lf 3195179) (lf 108863462883376) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1138821) (lf 3506487) (lf 127556637229126) (lf 1138821)) (node (lf 855771350710796430) (lf 14362632278) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12684992669) (lf 9371810767442782191646) (lf 12684992669) (lf 12684992669)) (node (lf 1990891) (lf 882795697320525860) (lf 1990891) (lf 1990891))) (node (node (lf 900803498022609030) (lf 3195245) (lf 8560181070686570725444) (lf 900803498022609030)) (node (lf 10920940896786848186376) (lf 9371720687753653223440) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 13490512007) (lf 7379562416274619760686) (lf 13490512007) (lf 13490512007)) (node (lf 130307833233580) (lf 1130531063107223622) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10035244958226898321416) (lf 107212584697880) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1450033) (lf 783709901670432792) (lf 1450033) (lf 1450033)) (node (lf 15101206673) (lf 7822320312737077985344) (lf 15101206673) (lf 15101206673)) (node (lf 69826975162455) (lf 7305739390291907379208) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 47830836387863) (lf 1144008874291871788) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424633159703) (lf 810733698457960476) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826971) (lf 1130494775330652172) (lf 1826971) (lf 1826971)) (node (lf 3227907) (lf 90170020102166) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409359877) (lf 3227973) (lf 135256305746036) (lf 1409359877)) (node (lf 3020201989) (lf 1144030866671910996) (lf 3020201989) (lf 3020201989)) (node (lf 12819226783) (lf 7084333445201925619756) (lf 12819226783) (lf 12819226783)) (node (lf 15638241445) (lf 1130517866820010022) (lf 15638241445) (lf 15638241445))) (node (node (lf 86321394720907) (lf 3252619) (lf 86321394720907) (lf 86321394720907)) (node (lf 59926672416781) (lf 864770297587744784) (lf 59926672416781) (lf 59926672416781)) (node (lf 13490512069) (lf 8265096203806836424750) (lf 13490512069) (lf 13490512069)) (node (lf 17114718383) (lf 7231754255613330292744) (lf 17114718383) (lf 17114718383))) (node (node (lf 7674638247921714299016) (lf 878297595318222876) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11879702673) (lf 954846689523843096) (lf 11879702673) (lf 11879702673)) (node (lf 16443416725) (lf 7896161336625625464904) (lf 16443416725) (lf 16443416725)) (node (lf 17249001705) (lf 1153035862943596552) (lf 17249001705) (lf 17249001705))) (node (node (lf 963853893275631750) (lf 878307492533633076) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3825639449) (lf 8265006121918684200988) (lf 3825639449) (lf 3825639449)) (node (lf 14832803997) (lf 1130511268139532302) (lf 14832803997) (lf 14832803997)) (node (lf 3244303) (lf 9076590800270807924758) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1105927) (lf 3391829) (lf 1153049058962374692) (lf 1105927)) (node (lf 6912598055) (lf 83572547584016) (lf 6912598055) (lf 6912598055)) (node (lf 1153027620231151800) (lf 105564659515436) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986798663) (lf 1130512369932877872) (lf 7986798663) (lf 7986798663))) (node (node (lf 25839664226311) (lf 3473791) (lf 25839664226311) (lf 25839664226311)) (node (lf 8707709976289488486564) (lf 123154966773776) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1486246156182241290) (lf 7896107282434980642868) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 17248886993) (lf 90169080578056) (lf 17248886993) (lf 17248886993))) (node (node (lf 29139004465171) (lf 774708756708950046) (lf 29139004465171) (lf 29139004465171)) (node (lf 1089970077883973778) (lf 9371900836136794882072) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 135804116066455) (lf 1130481580922486792) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153056760913526968) (lf 127552744914956) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 101715094462601) (lf 117660831105078) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564861) (lf 6641602572536254922782) (lf 1564861) (lf 1564861)) (node (lf 2089183) (lf 11007123492) (lf 2089183) (lf 2089183)) (node (lf 3490077) (lf 17181212708) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355901063) (lf 3440993) (lf 9076626843361478115376) (lf 13355901063)) (node (lf 3825524745) (lf 6346391609265000529936) (lf 3825524745) (lf 3825524745)) (node (lf 11953940559313576148996) (lf 8265105209906579554348) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1908965) (lf 1130534360702631992) (lf 1908965) (lf 1908965))) (node (node (lf 96217938911367) (lf 9663963152) (lf 96217938911367) (lf 96217938911367)) (node (lf 91276186993368266130636814) (lf 711652307632373784) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1071971074081079438) (lf 1008911876090232886) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16309182643) (lf 6494001586253917896712) (lf 16309182643) (lf 16309182643))) (node (node (lf 99516339658901) (lf 963857187447529502) (lf 99516339658901) (lf 99516339658901)) (node (lf 101716973625493) (lf 6641602571436743295004) (lf 101716973625493) (lf 101716973625493)) (node (lf 1646745) (lf 1130512367248523272) (lf 1646745) (lf 1646745)) (node (lf 9445881521099733975230) (lf 6789194530728616263694) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10478020865789331144716) (lf 963875884313002048) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1548349) (lf 810734797969588254) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 15570108443) (lf 843877) (lf 843877)) (node (lf 3457325) (lf 135251742343216) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138823) (lf 3506491) (lf 134154378182736) (lf 1138823)) (node (lf 8191210140077751713934) (lf 15033720928) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592303) (lf 8265042151815214858270) (lf 4362592303) (lf 4362592303)) (node (lf 8929278100447367282850) (lf 1062939682415673380) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5033287691) (lf 3162479) (lf 1153035866970128452) (lf 5033287691)) (node (lf 7181033515) (lf 7379481334988652527632) (lf 7181033515) (lf 7181033515)) (node (lf 8486466154191170060422) (lf 8265006131814288850990) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1648378493627318318) (lf 140754334302278) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 79724190736521) (lf 10201096216) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362477615) (lf 7822203197156533583896) (lf 4362477615) (lf 4362477615)) (node (lf 16309215443) (lf 123158187999296) (lf 16309215443) (lf 16309215443)) (node (lf 13798700558169410289718) (lf 7305793433487435923464) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 47832447049751) (lf 878307492130979886) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104703966975552176150) (lf 7896017197248293535772) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2056395) (lf 1130504670935449612) (lf 2056395) (lf 2056395)) (node (lf 3350935) (lf 114359276273686) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3211591) (lf 6789149506826970382372) (lf 4630683653)) (node (lf 99517413499013) (lf 1144031961552699427) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581121) (lf 9371729710346070769708) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 1130533259983028262) (lf 16443547845) (lf 16443547845))) (node (node (lf 95117487743109) (lf 3187075) (lf 95117487743109) (lf 95117487743109)) (node (lf 90673421238059478307651596) (lf 1008885487811084304) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13490512009) (lf 9371954891426951331886) (lf 13490512009) (lf 13490512009)) (node (lf 17248936169) (lf 6493893499862860808200) (lf 17248936169) (lf 17248936169))) (node (node (lf 1543675923) (lf 864780749122306076) (lf 1543675923) (lf 1543675923)) (node (lf 12953460881) (lf 8265006119719660945432) (lf 12953460881) (lf 12953460881)) (node (lf 65426780905495) (lf 117661971955796) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577798329) (lf 9076842994153359736840) (lf 16577798329) (lf 16577798329))) (node (node (lf 13745439023113) (lf 1008905283517022260) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416622745) (lf 9371846795140289593372) (lf 12416622745) (lf 12416622745)) (node (lf 8523620447) (lf 738675560972320788) (lf 8523620447) (lf 8523620447)) (node (lf 3457297) (lf 1153022669743390742) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1543626759) (lf 3359063) (lf 9076590809066900946982) (lf 1543626759)) (node (lf 95668720124038) (lf 9371630615761105649680) (lf 95668720124038) (lf 95668720124038)) (node (lf 1597507) (lf 9371810775139363586092) (lf 1597507) (lf 1597507)) (node (lf 15638257863) (lf 1062946279485440048) (lf 15638257863) (lf 15638257863))) (node (node (lf 9961448981879698046982) (lf 1335363) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8707709976289488437388) (lf 9371909838938003128336) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027415695) (lf 117659824472116) (lf 14027415695) (lf 14027415695)) (node (lf 1153052362330144976) (lf 107761266884616) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 46731190542357) (lf 86865915330590) (lf 46731190542357) (lf 46731190542357)) (node (lf 64324987412517) (lf 6346391615862070296604) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430150809) (lf 16845438984) (lf 14430150809) (lf 14430150809)) (node (lf 7852630077) (lf 82472901722126) (lf 7852630077) (lf 7852630077))) (node (node (lf 10268876937) (lf 139648916504630) (lf 10268876937) (lf 10268876937)) (node (lf 2056381) (lf 7822194193255813709854) (lf 2056381) (lf 2056381)) (node (lf 1585320401457348688) (lf 11812429872) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3440927) (lf 114360350015526) (lf 3440927) (lf 3440927)))) (node (node (node (lf 40133852274697) (lf 3539297) (lf 1153035865627951152) (lf 40133852274697)) (node (lf 3288637449) (lf 7084261372214724771856) (lf 3288637449) (lf 3288637449)) (node (lf 1026937276696404162) (lf 7084360467899201519662) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7315742795) (lf 1130512371275055172) (lf 7315742795) (lf 7315742795))) (node (node (lf 6420178585566483398790) (lf 1008885487811190800) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015240155303) (lf 7895918115857467949080) (lf 105015240155303) (lf 105015240155303)) (node (lf 1712209) (lf 1008916274136809526) (lf 1712209) (lf 1712209)) (node (lf 7852679221) (lf 1153012773199069192) (lf 7852679221) (lf 7852679221))) (node (node (lf 99516339626117) (lf 1008895937332641822) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857885867424759972) (lf 7822194192156302082076) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 778323) (lf 1130531058946473992) (lf 778323) (lf 778323)) (node (lf 17249067233) (lf 96766955749396) (lf 17249067233) (lf 17249067233))) (node (node (lf 846763051944411276) (lf 13422362659) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 532541) (lf 8264952079822667284510) (lf 532541) (lf 532541)) (node (lf 843811) (lf 16846258284) (lf 843811) (lf 843811)) (node (lf 3506479) (lf 114361557975096) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 90117) (lf 3391797) (lf 17181376568) (lf 90117)) (node (lf 1302559) (lf 1144024264971190307) (lf 1302559) (lf 1302559)) (node (lf 499757) (lf 954849988058726430) (lf 499757) (lf 499757)) (node (lf 1990885) (lf 2097179) (lf 1990885) (lf 1990885))) (node (node (lf 110510650499207) (lf 3309923) (lf 1153056756349190192) (lf 110510650499207)) (node (lf 3825606665) (lf 6420241635954756255760) (lf 3825606665) (lf 3825606665)) (node (lf 1630279) (lf 864786790262161454) (lf 1630279) (lf 1630279)) (node (lf 9224444023324234301610) (lf 1130533261996294212) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 26939175854089) (lf 711652308504789016) (lf 26939175854089) (lf 26939175854089)) (node (lf 105015105872015) (lf 7084324427007554584600) (lf 105015105872015) (lf 105015105872015)) (node (lf 1712329) (lf 963886874261880886) (lf 1712329) (lf 1712329)) (node (lf 16443662517) (lf 8560081958509419560968) (lf 16443662517) (lf 16443662517))) (node (node (lf 7822122132367603810436) (lf 783720904101576748) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 31339772796951) (lf 783712100693688348) (lf 31339772796951) (lf 31339772796951)) (node (lf 1810643) (lf 140754333794312) (lf 1810643) (lf 1810643)) (node (lf 2105569) (lf 134150351650836) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1335435) (lf 3440961) (lf 135255500439656) (lf 1335435)) (node (lf 417827) (lf 17047249022) (lf 417827) (lf 417827)) (node (lf 8523341879) (lf 8265096195010743402526) (lf 8523341879) (lf 8523341879)) (node (lf 7852630117) (lf 828753594659684379) (lf 7852630117) (lf 7852630117))) (node (node (lf 1155085) (lf 3342703) (lf 1153049061915164752) (lf 1155085)) (node (lf 11745452171) (lf 810727101388193808) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874311) (lf 8265042160611307880494) (lf 57729796874311) (lf 57729796874311)) (node (lf 1958119) (lf 1130537662458789992) (lf 1958119) (lf 1958119))) (node (node (lf 114910844559503) (lf 1008913529116033048) (lf 114910844559503) (lf 114910844559503)) (node (lf 35737416605713) (lf 7084360455804573614104) (lf 35737416605713) (lf 35737416605713)) (node (lf 64327135158293) (lf 8265105220901695832128) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781975) (lf 7674737322161552801800) (lf 16577781975) (lf 16577781975))) (node (node (lf 87421443301511) (lf 1008901984982138926) (lf 87421443301511) (lf 87421443301511)) (node (lf 3825655861) (lf 954848888547098652) (lf 3825655861) (lf 3825655861)) (node (lf 794717) (lf 1130531059214909452) (lf 794717) (lf 794717)) (node (lf 3178761) (lf 6789140491931134230550) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221568645) (lf 3195211) (lf 6789194542823244169252) (lf 13221568645)) (node (lf 1026919682631049378) (lf 5829855753602429288464) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1441187619047669808) (lf 9371756731943835041836) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7449944167) (lf 140748629696550) (lf 7449944167) (lf 7449944167))) (node (node (lf 774704907479523466) (lf 3441021) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 97318390243469) (lf 8265006115321614434320) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490495625) (lf 1144013269854765108) (lf 13490495625) (lf 13490495625)) (node (lf 16040730801) (lf 8559955857719852957704) (lf 16040730801) (lf 16040730801))) (node (node (lf 12013707411) (lf 13087506460) (lf 12013707411) (lf 12013707411)) (node (lf 7717953587) (lf 8265042148516679974936) (lf 7717953587) (lf 7717953587)) (node (lf 14430134423) (lf 139653010145376) (lf 14430134423) (lf 14430134423)) (node (lf 2007273) (lf 7674485122781442850828) (lf 2007273) (lf 2007273))) (node (node (lf 1261021641035644936) (lf 105557411676195) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 499755) (lf 7896161312436369653788) (lf 499755) (lf 499755)) (node (lf 15101321431) (lf 1130531059751780372) (lf 15101321431) (lf 15101321431)) (node (lf 3326231) (lf 96768029491236) (lf 3326231) (lf 3326231)))) (node (node (node (lf 10134560903) (lf 3391835) (lf 1153049059096592422) (lf 10134560903)) (node (lf 3288653861) (lf 702640710331105296) (lf 3288653861) (lf 3288653861)) (node (lf 1614019) (lf 116559775957036) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 882806692436803640) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731956871) (lf 878288798419763216) (lf 9731956871) (lf 9731956871)) (node (lf 26941189316623) (lf 7379400274593406222360) (lf 26941189316623) (lf 26941189316623)) (node (lf 14966988943) (lf 9371900851529957670964) (lf 14966988943) (lf 14966988943)) (node (lf 1153051262549885104) (lf 17180983304) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 83418980840614172431630340) (lf 900827138461597726) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64324987297813) (lf 7379409283991684235292) (lf 64324987297813) (lf 64324987297813)) (node (lf 1843413) (lf 792718755695558664) (lf 1843413) (lf 1843413)) (node (lf 69826975227999) (lf 114358739402766) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 253979) (lf 900827140743299136) (lf 253979) (lf 253979)) (node (lf 1466539) (lf 7084333437505344225310) (lf 1466539) (lf 1466539)) (node (lf 193520556802128) (lf 13154607172) (lf 193520556802128) (lf 193520556802128)) (node (lf 3326247) (lf 17181229094) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548883) (lf 3359031) (lf 135253084520516) (lf 548883)) (node (lf 10551960982613777399822) (lf 14227767363) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953559197) (lf 105563719991326) (lf 12953559197) (lf 12953559197)) (node (lf 1990887) (lf 792723704772952100) (lf 1990887) (lf 1990887))) (node (node (lf 7379382255801213173892) (lf 3228009) (lf 8560226100085774745656) (lf 7379382255801213173892)) (node (lf 10920724719606016802824) (lf 94567664025616) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 98531217821732469624815622) (lf 963865983540707374) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1639370194860933164) (lf 140754334285892) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 44531361882121) (lf 810737553325326360) (lf 44531361882121) (lf 44531361882121)) (node (lf 8781442908838841073806) (lf 8264916047727113371672) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1712273) (lf 1144031961552699446) (lf 1712273) (lf 1712273)) (node (lf 2023543) (lf 9076590792574226530312) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 11544059948) (lf 1237015) (lf 1237015)) (node (lf 30239992635415) (lf 7895990175650529263644) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827027) (lf 10403020812) (lf 1827027) (lf 1827027)) (node (lf 3187075) (lf 6789194534027151147028) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 17181802604) (lf 7158066364012550996100)) (node (lf 1466531) (lf 1008922877850550356) (lf 1466531) (lf 1466531)) (node (lf 12953575599) (lf 9371954882630858309662) (lf 12953575599) (lf 12953575599)) (node (lf 6778560549) (lf 1130511269750145062) (lf 6778560549) (lf 6778560549))) (node (node (lf 24740152582149) (lf 3162487) (lf 24740152582149) (lf 24740152582149)) (node (lf 59926403964941) (lf 7822230214356251344912) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535120437257) (lf 123156980039726) (lf 44535120437257) (lf 44535120437257)) (node (lf 1958063) (lf 5460866824533992112136) (lf 1958063) (lf 1958063))) (node (node (lf 114910844559497) (lf 734173611149213724) (lf 114910844559497) (lf 114910844559497)) (node (lf 11879702701) (lf 9371756720948718764056) (lf 11879702701) (lf 11879702701)) (node (lf 12544308438262509879316) (lf 117661166649416) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17249001717) (lf 8560226073697495678984) (lf 17249001717) (lf 17249001717))) (node (node (lf 711652314142883974) (lf 98966985687092) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3825655833) (lf 105563585773596) (lf 3825655833) (lf 3825655833)) (node (lf 761885) (lf 10403037198) (lf 761885) (lf 761885)) (node (lf 3244301) (lf 7674593214670058078230) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074183301) (lf 3211601) (lf 7305739405685070168100) (lf 11074183301)) (node (lf 1368103) (lf 684626311821590544) (lf 1368103) (lf 1368103)) (node (lf 141300197695665) (lf 963864884029079596) (lf 141300197695665) (lf 141300197695665)) (node (lf 7986864231) (lf 882802294390292528) (lf 7986864231) (lf 7986864231))) (node (node (lf 17043571204107) (lf 3383707) (lf 17043571204107) (lf 17043571204107)) (node (lf 130304812884133) (lf 8265042144118633463824) (lf 130304812884133) (lf 130304812884133)) (node (lf 15638012041) (lf 9371810779537410097204) (lf 15638012041) (lf 15638012041)) (node (lf 17248919761) (lf 7231799291609604079624) (lf 17248919761) (lf 17248919761))) (node (node (lf 7748434236364146507923) (lf 1008895937198424092) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 123155503644696) (lf 12148170899) (lf 12148170899)) (node (lf 14430036119) (lf 9371954913417183887446) (lf 14430036119) (lf 14430036119)) (node (lf 17248886969) (lf 96766418878476) (lf 17248886969) (lf 17248886969))) (node (node (lf 84122774184073) (lf 1335350) (lf 84122774184073) (lf 84122774184073)) (node (lf 516123) (lf 9371909845535072895004) (lf 516123) (lf 516123)) (node (lf 1827031) (lf 1130511268676403222) (lf 1827031) (lf 1827031)) (node (lf 3391773) (lf 129753378816036) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 8560118009296671146032) (lf 11208351879)) (node (lf 3825606695) (lf 7822122127965194256400) (lf 3825606695) (lf 3825606695)) (node (lf 1613893) (lf 7896161321232462676012) (lf 1613893) (lf 1613893)) (node (lf 1621353597059760200) (lf 1044936279022436408) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 96217938911371) (lf 79169333936144) (lf 96217938911371) (lf 96217938911371)) (node (lf 61026049810471) (lf 9371648634557661675544) (lf 61026049810471) (lf 61026049810471)) (node (lf 16040648847) (lf 900825483422728246) (lf 16040648847) (lf 16040648847)) (node (lf 16443662547) (lf 8560027915313891016712) (lf 16443662547) (lf 16443662547))) (node (node (lf 117108525670547) (lf 13087522846) (lf 117108525670547) (lf 117108525670547)) (node (lf 101716973740197) (lf 8264852999531353325596) (lf 101716973740197) (lf 101716973740197)) (node (lf 1745049) (lf 882790748243132424) (lf 1745049) (lf 1745049)) (node (lf 14093884494345342271550) (lf 135249460641806) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1269907) (lf 13087801408) (lf 1269907) (lf 1269907)) (node (lf 2056363) (lf 7895990176750040891422) (lf 2056363) (lf 2056363)) (node (lf 17248821469) (lf 16845946950) (lf 17248821469) (lf 17248821469)) (node (lf 3326251) (lf 114361021104176) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 135253218738246) (lf 1204357)) (node (lf 999886538786652302) (lf 14362001475) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 864795044384964764) (lf 109961766567966) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1925315) (lf 891802896575283236) (lf 1925315) (lf 1925315))) (node (node (lf 900803498022609028) (lf 3244397) (lf 1153030369411907652) (lf 900803498022609028)) (node (lf 1400875) (lf 6641611572038928285712) (lf 1400875) (lf 1400875)) (node (lf 15503909063) (lf 105564793733166) (lf 15503909063) (lf 15503909063)) (node (lf 1957999) (lf 1130533262130511942) (lf 1957999) (lf 1957999))) (node (node (lf 10035389090457605750796) (lf 864780748853870616) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 3288719405) (lf 7084333434206809341976) (lf 3288719405) (lf 3288719405)) (node (lf 5839167571) (lf 8265042170506912530496) (lf 5839167571) (lf 5839167571)) (node (lf 69826975162423) (lf 7674674271766769500168) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 30238247673863) (lf 810743601377476654) (lf 30238247673863) (lf 30238247673863)) (node (lf 93694038668630720082395158) (lf 7084360458003596869660) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728715) (lf 792718755963994124) (lf 1728715) (lf 1728715)) (node (lf 3260675) (lf 96767089967126) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630585349) (lf 3260741) (lf 17181868148) (lf 4630585349)) (node (lf 6778363941) (lf 1008923970718318627) (lf 6778363941) (lf 6778363941)) (node (lf 17114325167) (lf 95669054717996) (lf 17114325167) (lf 17114325167)) (node (lf 16443613413) (lf 1044926383417786406) (lf 16443613413) (lf 16443613413))) (node (node (lf 95117487743115) (lf 3277175) (lf 95117487743115) (lf 95117487743115)) (node (lf 59926403915789) (lf 9664118800) (lf 59926403915789) (lf 59926403915789)) (node (lf 110514274869385) (lf 9371900848231422787630) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040960233) (lf 7674476113383164837896) (lf 16040960233) (lf 16040960233))) (node (node (lf 936845489248256140) (lf 878300893853155356) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 106114751766673) (lf 1008889885857595416) (lf 106114751766673) (lf 106114751766673)) (node (lf 9003002017000365523092) (lf 9371900862525073948744) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105591) (lf 8707908112678497615880) (lf 2105591) (lf 2105591))) (node (node (lf 963857191877664902) (lf 12080930868) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 4362543129) (lf 9371810766343270563868) (lf 4362543129) (lf 4362543129)) (node (lf 123160135106716) (lf 1044920335231418382) (lf 123160135106716) (lf 123160135106716)) (node (lf 3326223) (lf 1153018271696814102) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1006706695) (lf 3424597) (lf 6789194543922755797030) (lf 1006706695)) (node (lf 30239724199943) (lf 7822104113566684741648) (lf 30239724199943) (lf 30239724199943)) (node (lf 1153027620231151792) (lf 7822284272944942678060) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7986798631) (lf 1130517867491098672) (lf 7986798631) (lf 7986798631))) (node (node (lf 25840603766799) (lf 3506559) (lf 25840603766799) (lf 25840603766799)) (node (lf 8707655931444491223180) (lf 139647641436176) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1925323) (lf 8265042163909842763828) (lf 1925323) (lf 1925323)) (node (lf 17248886961) (lf 91268592222216) (lf 17248886961) (lf 17248886961))) (node (node (lf 46731190509587) (lf 810734798842003486) (lf 46731190509587) (lf 46731190509587)) (node (lf 1482805) (lf 8265105198911463276568) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 1130484879457419272) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089211) (lf 135249326424076) (lf 2089211) (lf 2089211))) (node (node (lf 10268893321) (lf 123151745204259) (lf 10268893321) (lf 10268893321)) (node (lf 1548467) (lf 774706000950558750) (lf 1548467) (lf 1548467)) (node (lf 1826975) (lf 16845668388) (lf 1826975) (lf 1826975)) (node (lf 3522845) (lf 96768163708966) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13356032135) (lf 3473761) (lf 1153022671488221232) (lf 13356032135)) (node (lf 7046897703) (lf 6420178585559972954128) (lf 7046897703) (lf 7046897703)) (node (lf 97926681115941660810297348) (lf 9371909854331165917228) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241481) (lf 1130538758749208632) (lf 15638241481) (lf 15638241481))) (node (node (lf 10671480967) (lf 10939924496) (lf 10671480967) (lf 10671480967)) (node (lf 91277957943850287122169894) (lf 7084261376612771282968) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1071978771065159822) (lf 1144019866924613686) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 9224480056519836713138) (lf 6789149491433807593480) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108525703317) (lf 963857187447791646) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702591025317) (lf 774704901438930972) (lf 134702591025317) (lf 134702591025317)) (node (lf 1008923978503880856) (lf 936833943771676680) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 9445881521099197104318) (lf 7674638246268285353998) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10478164980977407000588) (lf 1008911880586788928) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362575925) (lf 7084360459103108497438) (lf 4362575925) (lf 4362575925)) (node (lf 827459) (lf 15570526312) (lf 827459) (lf 827459)) (node (lf 3359023) (lf 17181311024) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204359) (lf 3522875) (lf 135253889826896) (lf 1204359)) (node (lf 1335331) (lf 15033172035) (lf 1335331) (lf 1335331)) (node (lf 4362592287) (lf 116558836432926) (lf 4362592287) (lf 4362592287)) (node (lf 7315726437) (lf 140748494503963) (lf 7315726437) (lf 7315726437))) (node (node (lf 9597722763) (lf 3211631) (lf 1153049061109858372) (lf 9597722763)) (node (lf 90068884478223274941366282) (lf 95667175669776) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1646665) (lf 9371810776238875213870) (lf 1646665) (lf 1646665)) (node (lf 17114718443) (lf 1044949473161969744) (lf 17114718443) (lf 17114718443))) (node (node (lf 97316511015053) (lf 13087473688) (lf 97316511015053) (lf 97316511015053)) (node (lf 3288719377) (lf 7895990173451506008088) (lf 3288719377) (lf 3288719377)) (node (lf 14430134419) (lf 139650862661696) (lf 14430134419) (lf 14430134419)) (node (lf 17114783987) (lf 7674728314962298044424) (lf 17114783987) (lf 17114783987))) (node (node (lf 84022336846697872777953286) (lf 900815587817930787) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93696104730989123407757334) (lf 8264952078723155656732) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1663131) (lf 882790748511567884) (lf 1663131) (lf 1663131)) (node (lf 3416479) (lf 127553416003606) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630814725) (lf 3227975) (lf 8560036937906308562980) (lf 4630814725)) (node (lf 125906229502117) (lf 1144031964036055126) (lf 125906229502117) (lf 125906229502117)) (node (lf 11806208975238779568176) (lf 7084360466799689891884) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443547813) (lf 1130534359494672422) (lf 16443547813) (lf 16443547813))) (node (node (lf 95118293082253) (lf 3219847) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292621) (lf 1143993478645465104) (lf 97318390292621) (lf 97318390292621)) (node (lf 128106595147913) (lf 864790088797044788) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040927441) (lf 7674485120582419595272) (lf 16040927441) (lf 16040927441))) (node (node (lf 3422724115) (lf 900827138327379996) (lf 3422724115) (lf 3422724115)) (node (lf 864788446912544912) (lf 9371810764144247308312) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12618104422856248672326) (lf 123159530176596) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2023609) (lf 1153049057083326472) (lf 2023609) (lf 2023609))) (node (node (lf 31337759301653) (lf 1008905279020490804) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953526425) (lf 116558702215196) (lf 12953526425) (lf 12953526425)) (node (lf 6510338079) (lf 747682760227078164) (lf 6510338079) (lf 6510338079)) (node (lf 3522833) (lf 7674728322658879438870) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4764852231) (lf 3408215) (lf 1153018272770555942) (lf 4764852231)) (node (lf 126455515504802) (lf 5829873768000938803216) (lf 126455515504802) (lf 126455515504802)) (node (lf 565315) (lf 109962706092076) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 1130533260654116912) (lf 15638257831) (lf 15638257831))) (node (node (lf 87420906365067) (lf 878285499884830736) (lf 87420906365067) (lf 87420906365067)) (node (lf 1433647) (lf 9371954874934276915216) (lf 1433647) (lf 1433647)) (node (lf 14966988999) (lf 123157382692916) (lf 14966988999) (lf 14966988999)) (node (lf 1153052362330144944) (lf 108860778528776) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 46732801155093) (lf 107212987351070) (lf 46732801155093) (lf 46732801155093)) (node (lf 64324987412501) (lf 6420178592157042720796) (lf 64324987412501) (lf 64324987412501)) (node (lf 1843415) (lf 738675560167014408) (lf 1843415) (lf 1843415)) (node (lf 208914994659388) (lf 90169483231246) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 12416393365) (lf 139646432993334) (lf 12416393365) (lf 12416393365)) (node (lf 1564851) (lf 7895981169550786134046) (lf 1564851) (lf 1564851)) (node (lf 1585320401457348688) (lf 16845766704) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3473695) (lf 127554489745446) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4899086345) (lf 3162467) (lf 8707908134668730171440) (lf 4899086345)) (node (lf 7046832165) (lf 86871082516496) (lf 7046832165) (lf 7046832165)) (node (lf 954873085387358340) (lf 98967723868206) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7315742763) (lf 936856480001851419) (lf 7315742763) (lf 7315742763))) (node (node (lf 1187857) (lf 1008913528579162128) (lf 1187857) (lf 1187857)) (node (lf 97318524477583) (lf 8264852997332330070040) (lf 97318524477583) (lf 97318524477583)) (node (lf 53331750363153) (lf 14227767350) (lf 53331750363153) (lf 53331750363153)) (node (lf 7852564565) (lf 6789194527430081380360) (lf 7852564565) (lf 7852564565))) (node (node (lf 117108525670533) (lf 1008893184392585246) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857885867424759956) (lf 7895981168451274506268) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 778267) (lf 1130533257969762312) (lf 778267) (lf 778267)) (node (lf 17249067201) (lf 101165002326036) (lf 17249067201) (lf 17249067201))) (node (node (lf 990878240020267148) (lf 13422362691) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094074925) (lf 9371756724247253647390) (lf 4094074925) (lf 4094074925)) (node (lf 876611) (lf 15973179502) (lf 876611) (lf 876611)) (node (lf 3195187) (lf 127555697705016) (lf 3195187) (lf 3195187)))))) (node (node (node (node (node (lf 548871) (lf 3424565) (lf 108864805060676) (lf 548871)) (node (lf 10551816850382935736334) (lf 1144024269602144328) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 499741) (lf 963857187447685150) (lf 499741) (lf 499741)) (node (lf 1876163) (lf 2097307) (lf 1876163) (lf 1876163))) (node (node (lf 84122371432581) (lf 3342691) (lf 7674728341350577111096) (lf 84122371432581)) (node (lf 7046897713) (lf 6641602564839673528336) (lf 7046897713) (lf 7046897713)) (node (lf 12027736550504451858498) (lf 900815587817996334) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1941613) (lf 1130537660042870852) (lf 1941613) (lf 1941613))) (node (node (lf 44531361898505) (lf 878288798956634136) (lf 44531361898505) (lf 44531361898505)) (node (lf 131403384938639) (lf 7379472332187444281368) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027399313) (lf 1008922871206674486) (lf 14027399313) (lf 14027399313)) (node (lf 16443547829) (lf 8707655911099364409352) (lf 16443547829) (lf 16443547829))) (node (node (lf 7822230220957885309074) (lf 810742501865848876) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 31339772698647) (lf 7084333436405832597532) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810635) (lf 1130481581190922252) (lf 1810635) (lf 1810635)) (node (lf 2105537) (lf 135249863294996) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1597579) (lf 3473729) (lf 17181769832) (lf 1597579)) (node (lf 1351843) (lf 963886881576763476) (lf 1351843) (lf 1351843)) (node (lf 4228243487) (lf 9371900839435329765406) (lf 4228243487) (lf 4228243487)) (node (lf 7315693637) (lf 828753601303609382) (lf 7315693637) (lf 7315693637))) (node (node (lf 15944059559947) (lf 3482023) (lf 15944059559947) (lf 15944059559947)) (node (lf 8633859947400709554314) (lf 7084360451406527102992) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120453641) (lf 9371846805035894243374) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911023) (lf 140754334580840) (lf 16040911023) (lf 16040911023))) (node (node (lf 97316510998665) (lf 1144003925751349272) (lf 97316510998665) (lf 97316510998665)) (node (lf 4362477585) (lf 7379508360984463310872) (lf 4362477585) (lf 4362477585)) (node (lf 64327135043605) (lf 9371909865326282195008) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204310421719) (lf 8560181037701221892104) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 118208171548823) (lf 1008913530592428078) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772813337) (lf 963856087936057372) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510321693) (lf 1062934733606715404) (lf 6510321693) (lf 6510321693)) (node (lf 3211529) (lf 8707601875600417259542) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000375941) (lf 3244363) (lf 8560081973902582349860) (lf 10000375941)) (node (lf 1026915284114751620) (lf 6346364587667236257808) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1441187618913452080) (lf 864785690750533676) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7986815079) (lf 140754334040102) (lf 7986815079) (lf 7986815079))) (node (node (lf 774704907278172292) (lf 3506557) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 130304007577765) (lf 9371810759746200797200) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595131529) (lf 7379562419573154644020) (lf 128106595131529) (lf 128106595131529)) (node (lf 17248919785) (lf 1153002877594271752) (lf 17248919785) (lf 17248919785))) (node (node (lf 14161191059) (lf 954848888546943004) (lf 14161191059) (lf 14161191059)) (node (lf 3691405331) (lf 9371846792941266337816) (lf 3691405331) (lf 3691405331)) (node (lf 14967038151) (lf 8265105231896812109908) (lf 14967038151) (lf 14967038151)) (node (lf 16443580601) (lf 81373255860236) (lf 16443580601) (lf 16443580601))) (node (node (lf 1261038683667218452) (lf 105557613084726) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 499739) (lf 8265096193911231774748) (lf 499739) (lf 499739)) (node (lf 1843423) (lf 10403102742) (lf 1843423) (lf 1843423)) (node (lf 3408153) (lf 101166076067876) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208302727) (lf 3440987) (lf 7231952435987167510576) (lf 11208302727)) (node (lf 3825524773) (lf 7084252365015470014480) (lf 3825524773) (lf 3825524773)) (node (lf 1630403) (lf 117659287601196) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 1130511270958104632) (lf 15503777959) (lf 15503777959))) (node (node (lf 96217938927759) (lf 774708755769425936) (lf 96217938927759) (lf 96217938927759)) (node (lf 61026184060967) (lf 85772107743256) (lf 61026184060967) (lf 61026184060967)) (node (lf 16040730767) (lf 8265105214304626065460) (lf 16040730767) (lf 16040730767)) (node (lf 7986913395) (lf 6125057697579801018376) (lf 7986913395) (lf 7986913395))) (node (node (lf 86321931657363) (lf 10603487262) (lf 86321931657363) (lf 86321931657363)) (node (lf 93089501971846011145191444) (lf 86871887822876) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15101239449) (lf 1130500272620437512) (lf 15101239449) (lf 15101239449)) (node (lf 1720444884563640382) (lf 127552879132686) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 221203) (lf 12885426211) (lf 221203) (lf 221203)) (node (lf 1466523) (lf 7379481342685233922078) (lf 1466523) (lf 1466523)) (node (lf 15101321425) (lf 16845930564) (lf 15101321425) (lf 15101321425)) (node (lf 3375401) (lf 101166881374256) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408183) (lf 17181474884) (lf 77978150488493595035746308)) (node (lf 86441664369572064459407374) (lf 14228676692) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12685058221) (lf 7822284265248361283614) (lf 12685058221) (lf 12685058221)) (node (lf 1892547) (lf 828752495148040219) (lf 1892547) (lf 1892547))) (node (node (lf 900799099506311300) (lf 3309929) (lf 1153049060304551992) (lf 900799099506311300)) (node (lf 10920940896786848202788) (lf 7822194185559232315408) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 14430052551) (lf 1008901980485500974) (lf 14430052551) (lf 14430052551)) (node (lf 15906726061) (lf 1130517868967493702) (lf 15906726061) (lf 15906726061))) (node (node (lf 44533509398541) (lf 89620398653464) (lf 44533509398541) (lf 44533509398541)) (node (lf 8781505959783715651726) (lf 9371720692151699734552) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15101206729) (lf 1144037459110920246) (lf 15101206729) (lf 15101206729)) (node (lf 69826975260759) (lf 1153018270757289992) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 30238247673875) (lf 13087637548) (lf 30238247673875) (lf 30238247673875)) (node (lf 65424633258023) (lf 8264925057125391384604) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827019) (lf 738675560435449868) (lf 1827019) (lf 1827019)) (node (lf 3195139) (lf 1153018271562596372) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1089541) (lf 3178821) (lf 135255903092846) (lf 1089541)) (node (lf 1351717) (lf 1144030864524427348) (lf 1351717) (lf 1351717)) (node (lf 12953575583) (lf 6641611587432091074604) (lf 12953575583) (lf 12953575583)) (node (lf 15906709733) (lf 1130512369261789222) (lf 15906709733) (lf 15906709733))) (node (node (lf 24740957921293) (lf 3211639) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941055082509) (lf 8264952072126085890064) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259970569) (lf 139649654702126) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114718443) (lf 76974940848136) (lf 17114718443) (lf 17114718443))) (node (node (lf 792713258540826760) (lf 878288799225069596) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 106114751783057) (lf 864774695634255896) (lf 106114751783057) (lf 106114751783057)) (node (lf 16443416773) (lf 123158724870216) (lf 16443416773) (lf 16443416773)) (node (lf 16577896681) (lf 8707800026287440527368) (lf 16577896681) (lf 16577896681))) (node (node (lf 7895918115861830975622) (lf 107214463746100) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543157) (lf 7822284264148849655836) (lf 4362543157) (lf 4362543157)) (node (lf 15101305045) (lf 1130494775464869902) (lf 15101305045) (lf 15101305045)) (node (lf 3162383) (lf 1153012774138593302) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221666949) (lf 3244369) (lf 8560118002699601379364) (lf 13221666949)) (node (lf 3691372583) (lf 7084234350616960499728) (lf 3691372583) (lf 3691372583)) (node (lf 869299194305118384) (lf 1008900880973873196) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7449927751) (lf 1130511270421233712) (lf 7449927751) (lf 7449927751))) (node (node (lf 25839664226315) (lf 3408255) (lf 25839664226315) (lf 25839664226315)) (node (lf 130303739076749) (lf 116557896908816) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560226109437932765320) (lf 109963242962996) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 17248919729) (lf 7674521149379438624776) (lf 17248919729) (lf 17248919729))) (node (node (lf 1220629) (lf 1144003926019784732) (lf 1220629) (lf 1220629)) (node (lf 16308936883) (lf 139648178307096) (lf 16308936883) (lf 16308936883)) (node (lf 16577650839) (lf 698134917183275016) (lf 16577650839) (lf 16577650839)) (node (lf 2105529) (lf 101164465455116) (lf 2105529) (lf 2105529))) (node (node (lf 101715094462613) (lf 116553870237750) (lf 101715094462613) (lf 101715094462613)) (node (lf 417835) (lf 9371954881531346681884) (lf 417835) (lf 417835)) (node (lf 17114587351) (lf 1044920335768289302) (lf 17114587351) (lf 17114587351)) (node (lf 3440925) (lf 130852890460196) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355835527) (lf 3375457) (lf 8707691961886615994416) (lf 13355835527)) (node (lf 3288653833) (lf 7895909104260166680592) (lf 3288653833) (lf 3288653833)) (node (lf 11953940565910847266882) (lf 8265096202707324796972) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1908967) (lf 1130531062167699512) (lf 1908967) (lf 1908967))) (node (node (lf 10671480971) (lf 900799095143424016) (lf 10671480971) (lf 10671480971)) (node (lf 61026049810447) (lf 6420178589958019465240) (lf 61026049810447) (lf 61026049810447)) (node (lf 1071978771065159878) (lf 12885426230) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16577880275) (lf 9002749773083725561864) (lf 16577880275) (lf 16577880275))) (node (node (lf 117110136283283) (lf 954849988058832926) (lf 117110136283283) (lf 117110136283283)) (node (lf 99517816152213) (lf 9371657643955939688476) (lf 99517816152213) (lf 99517816152213)) (node (lf 1843401) (lf 1130511267736879112) (lf 1843401) (lf 1843401)) (node (lf 9445881521099734106334) (lf 17181032462) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1269899) (lf 954868685058244672) (lf 1269899) (lf 1269899)) (node (lf 2056347) (lf 8264925058224903012382) (lf 2056347) (lf 2056347)) (node (lf 17248821457) (lf 13959913552) (lf 17248821457) (lf 17248821457)) (node (lf 3375405) (lf 127555160834096) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 17181491270) (lf 1335429)) (node (lf 999903581552459926) (lf 14362894422) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564735) (lf 7822320294045380313118) (lf 1564735) (lf 1564735)) (node (lf 1990851) (lf 1130512369127571492) (lf 1990851) (lf 1990851))) (node (node (lf 1006739467) (lf 3309933) (lf 8560226106682844512324) (lf 1006739467)) (node (lf 3154485291) (lf 783705503623921680) (lf 3154485291) (lf 3154485291)) (node (lf 14430036103) (lf 7822284274044454305838) (lf 14430036103) (lf 14430036103)) (node (lf 69826438324271) (lf 1130534361642156102) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10035389090457605750792) (lf 900827138058944536) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 35737416622125) (lf 7379481339386699038744) (lf 35737416622125) (lf 35737416622125)) (node (lf 5704933395) (lf 116561118134336) (lf 5704933395) (lf 5704933395)) (node (lf 69826975031351) (lf 8560117987306438590472) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 47832447000599) (lf 95668450803758) (lf 47832447000599) (lf 47832447000599)) (node (lf 93696104730989123407855654) (lf 7379508363183486566428) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2056403) (lf 1130500272888872972) (lf 2056403) (lf 2056403)) (node (lf 3293443) (lf 101165136543766) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409392645) (lf 3293509) (lf 17181884534) (lf 1409392645)) (node (lf 3557072901) (lf 1008923970718318659) (lf 3557072901) (lf 3557072901)) (node (lf 17114325151) (lf 7895990184446622285868) (lf 17114325151) (lf 17114325151)) (node (lf 15906676933) (lf 1130531060959739942) (lf 15906676933) (lf 15906676933))) (node (node (lf 95118293049483) (lf 3342711) (lf 95118293049483) (lf 95118293049483)) (node (lf 90671650296583557193433100) (lf 954842291477331984) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912455614601) (lf 8265105211006091182126) (lf 114912455614601) (lf 114912455614601)) (node (lf 17248936173) (lf 1152998479547695112) (lf 17248936173) (lf 17248936173))) (node (node (lf 936845489248256136) (lf 85766403702812) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12953460909) (lf 1143997876691976216) (lf 12953460909) (lf 12953460909)) (node (lf 1761367) (lf 8265105225299742343240) (lf 1761367) (lf 1761367)) (node (lf 17249001657) (lf 8781695088973470040072) (lf 17249001657) (lf 17249001657))) (node (node (lf 963857191810515078) (lf 12080144436) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 106115288703129) (lf 109961632350236) (lf 106115288703129) (lf 106115288703129)) (node (lf 1826911) (lf 1130531059349127182) (lf 1826911) (lf 1826911)) (node (lf 3375377) (lf 7674674279463350894614) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2617319431) (lf 3490133) (lf 8560081975002093977638) (lf 2617319431)) (node (lf 56628540203047) (lf 7895891089861657165840) (lf 56628540203047) (lf 56628540203047)) (node (lf 1153027620231119024) (lf 7896071249239915102252) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6912794663) (lf 1044931880975925296) (lf 6912794663) (lf 6912794663))) (node (node (lf 25840603750407) (lf 3539327) (lf 25840603750407) (lf 25840603750407)) (node (lf 8707709976289488486540) (lf 8265096187314162008080) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1663115) (lf 9371846808334429126708) (lf 1663115) (lf 1663115)) (node (lf 15638077617) (lf 96766150443016) (lf 15638077617) (lf 15638077617))) (node (node (lf 15944596496389) (lf 878300893987373086) (lf 15944596496389) (lf 15944596496389)) (node (lf 31339638579221) (lf 9371909843336049639448) (lf 31339638579221) (lf 31339638579221)) (node (lf 15101255893) (lf 1130485978969063432) (lf 15101255893) (lf 15101255893)) (node (lf 2056435) (lf 17181016076) (lf 2056435) (lf 2056435))) (node (node (lf 12416393367) (lf 123156241842230) (lf 12416393367) (lf 12416393367)) (node (lf 1548459) (lf 7084324430306089467934) (lf 1548459) (lf 1548459)) (node (lf 17114587295) (lf 11141341222) (lf 17114587295) (lf 17114587295)) (node (lf 3359007) (lf 101166210285606) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1122313) (lf 3490145) (lf 8560172052492199690288) (lf 1122313)) (node (lf 7046750217) (lf 6641539514444890226704) (lf 7046750217) (lf 7046750217)) (node (lf 11953940565910645915652) (lf 9371954890327439704108) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1908937) (lf 140754334187576) (lf 1908937) (lf 1908937))) (node (node (lf 11745222791) (lf 9664225296) (lf 11745222791) (lf 11745222791)) (node (lf 91277957943850287122169870) (lf 86871619387416) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1071978771065127054) (lf 13422362678) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2007157) (lf 8560036922513145774088) (lf 2007157) (lf 2007157))) (node (node (lf 99516071190661) (lf 963877533244899358) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702322458773) (lf 7084324429206577840156) (lf 134702322458773) (lf 134702322458773)) (node (lf 778333) (lf 1130517864806744072) (lf 778333) (lf 778333)) (node (lf 9408965512754617893054) (lf 8560081961807954444302) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10478164998020038606868) (lf 1008913531800387648) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362575917) (lf 98966650126366) (lf 4362575917) (lf 4362575917)) (node (lf 876647) (lf 16846225512) (lf 876647) (lf 876647)) (node (lf 3440943) (lf 107764488110136) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 17181573200) (lf 1335431)) (node (lf 303139) (lf 15033983072) (lf 303139) (lf 303139)) (node (lf 8523358271) (lf 117658348077086) (lf 8523358271) (lf 8523358271)) (node (lf 7852597349) (lf 140748495478820) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624254603) (lf 3244399) (lf 8560226107782356140102) (lf 13624254603)) (node (lf 11745468587) (lf 7822203192758487072784) (lf 11745468587) (lf 11745468587)) (node (lf 44535120453701) (lf 109962840309806) (lf 44535120453701) (lf 44535120453701)) (node (lf 1958123) (lf 1130531063778312272) (lf 1958123) (lf 1958123))) (node (node (lf 114908697059469) (lf 1008889885857439768) (lf 114908697059469) (lf 114908697059469)) (node (lf 35737416622097) (lf 8264925054926368129048) (lf 35737416622097) (lf 35737416622097)) (node (lf 16309182611) (lf 7896161332227578953792) (lf 16309182611) (lf 16309182611)) (node (lf 16577880279) (lf 8560172030501967134728) (lf 16577880279) (lf 16577880279))) (node (node (lf 84023517546404981246148614) (lf 11677319203) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730988573316399126) (lf 9371756723147742019612) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224371956932425629850) (lf 891797947766325260) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3449251) (lf 134150485868566) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9463472261) (lf 3293511) (lf 8781397866791225835556) (lf 9463472261)) (node (lf 125905692565637) (lf 1144031966183538774) (lf 125905692565637) (lf 125905692565637)) (node (lf 11806208975238779568176) (lf 98967589650476) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15369543845) (lf 1098969578946330662) (lf 15369543845) (lf 15369543845))) (node (node (lf 95118293049477) (lf 3375485) (lf 95118293049477) (lf 95118293049477)) (node (lf 95119232770189) (lf 7379562399781945344016) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027399365) (lf 12080037940) (lf 14027399365) (lf 14027399365)) (node (lf 16040927409) (lf 8559928836122088685576) (lf 16040927409) (lf 16040927409))) (node (node (lf 3422740499) (lf 10469269532) (lf 3422740499) (lf 3422740499)) (node (lf 1466419) (lf 109961363914776) (lf 1466419) (lf 1466419)) (node (lf 12617996332616565440534) (lf 139652204838996) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 17248985321) (lf 1153051256106614792) (lf 17248985321) (lf 17248985321))) (node (node (lf 31337759301641) (lf 1008913530995081268) (lf 31337759301641) (lf 31337759301641)) (node (lf 105565532881048) (lf 117658213859356) (lf 105565532881048) (lf 105565532881048)) (node (lf 8523604055) (lf 1130494775867523092) (lf 8523604055) (lf 8523604055)) (node (lf 3391763) (lf 8560172038198548529174) (lf 3391763) (lf 3391763)))) (node (node (node (lf 4764917767) (lf 3424599) (lf 8560118003799113007142) (lf 4764917767)) (node (lf 1035923583015338118) (lf 6346382602065745772560) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 581699) (lf 7822320301741961707564) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 1130534360165761072) (lf 16040911047) (lf 16040911047))) (node (node (lf 96216999387275) (lf 878287698908119056) (lf 96216999387275) (lf 96216999387275)) (node (lf 26941189349415) (lf 6420169582758764707864) (lf 26941189349415) (lf 26941189349415)) (node (lf 16040730823) (lf 139650057355316) (lf 16040730823) (lf 16040730823)) (node (lf 1071986469257216176) (lf 114358336749576) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 29139004465157) (lf 864780749256523806) (lf 29139004465157) (lf 29139004465157)) (node (lf 31339638464533) (lf 6641539521041959993372) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101255833) (lf 747682759421771784) (lf 15101255833) (lf 15101255833)) (node (lf 208914457788476) (lf 91268994875406) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 12416393353) (lf 139651063988278) (lf 12416393353) (lf 12416393353)) (node (lf 1564843) (lf 8264916051025648255006) (lf 1564843) (lf 1564843)) (node (lf 193520556818524) (lf 12349300792) (lf 193520556818524) (lf 193520556818524)) (node (lf 3490079) (lf 129753513033766) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4899151881) (lf 3195235) (lf 8781695110963702595632) (lf 4899151881)) (node (lf 3825508361) (lf 7822131135164449013776) (lf 3825508361) (lf 3825508361)) (node (lf 1026930679425286276) (lf 7896017207143898185774) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449960523) (lf 1130517868833275972) (lf 7449960523) (lf 7449960523))) (node (node (lf 9346855575561) (lf 1144003925214478352) (lf 9346855575561) (lf 9346855575561)) (node (lf 131403519221927) (lf 9371657641756916432920) (lf 131403519221927) (lf 131403519221927)) (node (lf 184724396580936) (lf 14362001462) (lf 184724396580936) (lf 184724396580936)) (node (lf 7852564533) (lf 7231916385199915925512) (lf 7852564533) (lf 7852564533))) (node (node (lf 117110136348821) (lf 1144003926154002462) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002839869819446395028) (lf 8264916049926136627228) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 679963) (lf 1130534357481406472) (lf 679963) (lf 679963)) (node (lf 17249067233) (lf 107762072190996) (lf 17249067233) (lf 17249067233))) (node (node (lf 990895282651873428) (lf 13423370312) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4094074909) (lf 864777994169139230) (lf 4094074909) (lf 4094074909)) (node (lf 942147) (lf 16846274670) (lf 942147) (lf 942147)) (node (lf 3277107) (lf 129754720993336) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 286731) (lf 3506485) (lf 114362363281476) (lf 286731)) (node (lf 10551960965571011592206) (lf 14227767331) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953559221) (lf 1008893184392478750) (lf 12953559221) (lf 12953559221)) (node (lf 1876131) (lf 2097403) (lf 1876131) (lf 1876131))) (node (node (lf 110511187435657) (lf 3178857) (lf 8560172056890246201400) (lf 110511187435657)) (node (lf 7046832137) (lf 774698304369164304) (lf 7046832137) (lf 7046832137)) (node (lf 12027664485213765386246) (lf 11677384750) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7315742765) (lf 1107993268392067099) (lf 7315742765) (lf 7315742765))) (node (node (lf 44533509398543) (lf 774708756306296856) (lf 44533509398543) (lf 44533509398543)) (node (lf 7010555477762724118670) (lf 94568200896536) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1843409) (lf 1144030862041055286) (lf 1843409) (lf 1843409)) (node (lf 16443416757) (lf 8781442887394336833544) (lf 16443416757) (lf 16443416757))) (node (node (lf 7822230218758660702340) (lf 94568939175980) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 65424767508519) (lf 95667980976156) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056413) (lf 698139315498287116) (lf 2056413) (lf 2056413)) (node (lf 17248821441) (lf 17181081620) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1335443) (lf 3506497) (lf 130857722298476) (lf 1335443)) (node (lf 1368227) (lf 1008922875703066708) (lf 1368227) (lf 1368227)) (node (lf 8523341871) (lf 8265105202209998159902) (lf 8523341871) (lf 8523341871)) (node (lf 7315693605) (lf 1130504672680280102) (lf 7315693605) (lf 7315693605))) (node (node (lf 24740152582155) (lf 3178869) (lf 24740152582155) (lf 24740152582155)) (node (lf 1417261) (lf 7379508356586416799760) (lf 1417261) (lf 1417261)) (node (lf 57729259986953) (lf 116559910174766) (lf 57729259986953) (lf 57729259986953)) (node (lf 2089199) (lf 1130534364192292972) (lf 2089199) (lf 2089199))) (node (node (lf 114908697043081) (lf 1143997876692082712) (lf 114908697043081) (lf 114908697043081)) (node (lf 106114751783085) (lf 98966247473176) (lf 106114751783085) (lf 106114751783085)) (node (lf 12544308438262509879364) (lf 9371954901322555981888) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 140204310323415) (lf 8707754990291166740488) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 118208171532435) (lf 1144009973803499566) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362543159) (lf 1008892084880850972) (lf 4362543159) (lf 4362543159)) (node (lf 761941) (lf 1098963530625744908) (lf 761941) (lf 761941)) (node (lf 3227913) (lf 6494001593950499291158) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074117765) (lf 3293515) (lf 9002803831672416895012) (lf 11074117765)) (node (lf 1026919682161262724) (lf 6420151563962208682000) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 141300197744825) (lf 11543167020) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047274567) (lf 828759098861748272) (lf 7047274567) (lf 7047274567))) (node (node (lf 774704907479523460) (lf 3539325) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 103915728511117) (lf 109960827043856) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027399305) (lf 105565196386356) (lf 14027399305) (lf 14027399305)) (node (lf 15906709713) (lf 82472499068936) (lf 15906709713) (lf 15906709713))) (node (node (lf 12013723795) (lf 954870333855924252) (lf 12013723795) (lf 12013723795)) (node (lf 7717969971) (lf 116558433779736) (lf 7717969971) (lf 7717969971)) (node (lf 14967038103) (lf 9371909876321398472788) (lf 14967038103) (lf 14967038103)) (node (lf 2007225) (lf 90169349013516) (lf 2007225) (lf 2007225))) (node (node (lf 1261038683667218440) (lf 109964249595958) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 516147) (lf 9371900838335818137628) (lf 516147) (lf 516147)) (node (lf 17114603743) (lf 16845553686) (lf 17114603743) (lf 17114603743)) (node (lf 3424537) (lf 114360215797796) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355786375) (lf 3490139) (lf 7305739412282139934768) (lf 13355786375)) (node (lf 2617548809) (lf 7379400270195359711248) (lf 2617548809) (lf 2617548809)) (node (lf 1663171) (lf 123156845821996) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 1130512370469748792) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10671497359) (lf 783715955024183312) (lf 10671497359) (lf 10671497359)) (node (lf 61026184060943) (lf 7895909108658213191704) (lf 61026184060943) (lf 61026184060943)) (node (lf 13624729743) (lf 9371909858729212428340) (lf 13624729743) (lf 13624729743)) (node (lf 7852679219) (lf 6493992579054663139336) (lf 7852679219) (lf 7852679219))) (node (node (lf 99516071190675) (lf 10940039198) (lf 99516071190675) (lf 99516071190675)) (node (lf 93091568025198314593337380) (lf 7822131141761518780444) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1745097) (lf 828747552714588168) (lf 1745097) (lf 1745097)) (node (lf 1720444884563509310) (lf 129751902421006) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1286299) (lf 12886237248) (lf 1286299) (lf 1286299)) (node (lf 2056371) (lf 95668115193886) (lf 2056371) (lf 2056371)) (node (lf 17248821471) (lf 13288128539) (lf 17248821471) (lf 17248821471)) (node (lf 3457321) (lf 107763951239216) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1106053) (lf 3424567) (lf 114362497499206) (lf 1106053)) (node (lf 105014031999119) (lf 14362001443) (lf 105014031999119) (lf 105014031999119)) (node (lf 12685058205) (lf 8265006123018195828766) (lf 12685058205) (lf 12685058205)) (node (lf 1892515) (lf 828752501791981604) (lf 1892515) (lf 1892515))) (node (node (lf 900803497552822404) (lf 3178861) (lf 7674737355146901635140) (lf 900803497552822404)) (node (lf 10920940896786848202760) (lf 8264916043329066860560) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 15503794375) (lf 1144009971319881774) (lf 15503794375) (lf 15503794375)) (node (lf 15906676909) (lf 1044943975603830854) (lf 15906676909) (lf 15906676909))) (node (node (lf 44533509398537) (lf 83567380447256) (lf 44533509398537) (lf 44533509398537)) (node (lf 8781505959783715618958) (lf 6641611576436974796824) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027399313) (lf 109964048269376) (lf 14027399313) (lf 14027399313)) (node (lf 69826975260727) (lf 7231952413996934955016) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 30238650343447) (lf 1008900885470511148) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424633258007) (lf 9371729701549977747484) (lf 65424633258007) (lf 65424633258007)) (node (lf 2056415) (lf 747682759690207244) (lf 2056415) (lf 2056415)) (node (lf 3219847) (lf 1153055654958497812) (lf 3219847) (lf 3219847)))) (node (node (node (lf 872488965) (lf 3195205) (lf 17181818990) (lf 872488965)) (node (lf 3557138469) (lf 1144030862041055299) (lf 3557138469) (lf 3557138469)) (node (lf 17114341567) (lf 783720896786710572) (lf 17114341567) (lf 17114341567)) (node (lf 15638241477) (lf 936839992360697894) (lf 15638241477) (lf 15638241477))) (node (node (lf 9887652990688889487364) (lf 3228023) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 59926672416805) (lf 9371756716550672252944) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729796874249) (lf 7896161322331974303790) (lf 57729796874249) (lf 57729796874249)) (node (lf 17114718439) (lf 6493884492663606050824) (lf 17114718439) (lf 17114718439))) (node (node (lf 936828446616682632) (lf 774708756574732316) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12953460911) (lf 10200989720) (lf 12953460911) (lf 12953460911)) (node (lf 14295802005) (lf 139651399532616) (lf 14295802005) (lf 14295802005)) (node (lf 2023669) (lf 8781587002582412951560) (lf 2023669) (lf 2023669))) (node (node (lf 963857191877664914) (lf 864790088998453300) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 35737953542169) (lf 7896071240443822080028) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101304989) (lf 1130504671069667342) (lf 15101304989) (lf 15101304989)) (node (lf 3211535) (lf 6789194535126662774806) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221798021) (lf 3375445) (lf 1153022670682914852) (lf 13221798021)) (node (lf 3154436103) (lf 7379382255796850196496) (lf 3154436103) (lf 3154436103)) (node (lf 9445602264933595545776) (lf 1144008871808253996) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7449927719) (lf 891809493645049904) (lf 7449927719) (lf 7449927719))) (node (node (lf 17043571204103) (lf 3441023) (lf 17043571204103) (lf 17043571204103)) (node (lf 6936768500368374268044) (lf 117657408552976) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1663051) (lf 7822320306140008218676) (lf 1663051) (lf 1663051)) (node (lf 15906513073) (lf 8559964864919107715080) (lf 15906513073) (lf 15906513073))) (node (node (lf 46730922074131) (lf 1144021518205829148) (lf 46730922074131) (lf 46730922074131)) (node (lf 16308920467) (lf 8265096191712208519192) (lf 16308920467) (lf 16308920467)) (node (lf 118211661586583) (lf 1130480481410842632) (lf 118211661586583) (lf 118211661586583)) (node (lf 1908921) (lf 114358605185036) (lf 1908921) (lf 1908921))) (node (node (lf 10268893333) (lf 116561319460918) (lf 10268893333) (lf 10268893333)) (node (lf 11584834534455200006170) (lf 6420241643651337650206) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 14967038111) (lf 11006148635) (lf 14967038111) (lf 14967038111)) (node (lf 3473693) (lf 135250937036836) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208417415) (lf 3408225) (lf 8781478938181588418608) (lf 11208417415)) (node (lf 7046832167) (lf 9371648630159615164432) (lf 7046832167) (lf 7046832167)) (node (lf 11953868501719538221060) (lf 9371900847131911159852) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15638257865) (lf 1130533261190987832) (lf 15638257865) (lf 15638257865))) (node (node (lf 11745222795) (lf 900827137522073616) (lf 11745222795) (lf 11745222795)) (node (lf 61026049777679) (lf 6641539518842936737816) (lf 61026049777679) (lf 61026049777679)) (node (lf 999913480043151502) (lf 954868679756480566) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16577880243) (lf 1153011673687425032) (lf 16577880243) (lf 16577880243))) (node (node (lf 86321931657349) (lf 954870333990141982) (lf 86321931657349) (lf 86321931657349)) (node (lf 103916265447589) (lf 6420241642551826022428) (lf 103916265447589) (lf 103916265447589)) (node (lf 1843353) (lf 891797947497889800) (lf 1843353) (lf 1843353)) (node (lf 9445881521099734106302) (lf 7674593210272011567118) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1286173) (lf 954870336271843392) (lf 1286173) (lf 1286173)) (node (lf 9224227824150015983770) (lf 9371729702649489375262) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1153045214564942032) (lf 16846028880) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3391789) (lf 130853695766576) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1597573) (lf 3440955) (lf 127557308317776) (lf 1597573)) (node (lf 999903581552459918) (lf 15033172003) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362592311) (lf 7896107270340352737310) (lf 4362592311) (lf 4362592311)) (node (lf 1990819) (lf 1044925283906158628) (lf 1990819) (lf 1990819))) (node (node (lf 2885787659) (lf 3342701) (lf 8707800059272789360708) (lf 2885787659)) (node (lf 3154468875) (lf 7084333429808762830864) (lf 3154468875) (lf 3154468875)) (node (lf 15503777927) (lf 7896071250339426730030) (lf 15503777927) (lf 15503777927)) (node (lf 69826438291503) (lf 1107994367903711259) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10035389090457605734408) (lf 10939990040) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 26941189365777) (lf 95667712540696) (lf 26941189365777) (lf 26941189365777)) (node (lf 14430150867) (lf 117660629778496) (lf 14430150867) (lf 14430150867)) (node (lf 13798732086116386390102) (lf 1153022668803866632) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 47830836371475) (lf 107214061092910) (lf 47830836371475) (lf 47830836371475)) (node (lf 93696104730989123407855638) (lf 98966515908636) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728667) (lf 828747552983023628) (lf 1728667) (lf 1728667)) (node (lf 3326211) (lf 107762206408726) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630618117) (lf 3162439) (lf 6494001601647080685604) (lf 4630618117)) (node (lf 88255274414894044026257412) (lf 1008923977362178134) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1144019871287591070) (lf 8264925065921484406828) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15906676901) (lf 1062940781927301158) (lf 15906676901) (lf 15906676901))) (node (node (lf 86321394720901) (lf 3449251) (lf 86321394720901) (lf 86321394720901)) (node (lf 90673421238059478307651620) (lf 963849490866290704) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638012103) (lf 9371909855430677545006) (lf 15638012103) (lf 15638012103)) (node (lf 16040960177) (lf 78074452492296) (lf 16040960177) (lf 16040960177))) (node (node (lf 936845489248239752) (lf 107212853133340) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11879686289) (lf 105563317338136) (lf 11879686289) (lf 11879686289)) (node (lf 65426781003799) (lf 9371954905720602493000) (lf 65426781003799) (lf 65426781003799)) (node (lf 2023657) (lf 9003056017858387312648) (lf 2023657) (lf 2023657))) (node (node (lf 1253401) (lf 963877534721294388) (lf 1253401) (lf 1253401)) (node (lf 12953526453) (lf 7822320292945868685340) (lf 12953526453) (lf 12953526453)) (node (lf 6510338135) (lf 9932333076) (lf 6510338135) (lf 6510338135)) (node (lf 3408145) (lf 8560117995003019984918) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4764803079) (lf 3539285) (lf 9002803832771928522790) (lf 4764803079)) (node (lf 88859811120685952352403462) (lf 8264825971336519286800) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1153027620096901296) (lf 8265006130714777223212) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16040927463) (lf 1130531061630828592) (lf 16040927463) (lf 16040927463))) (node (node (lf 9961448974183116652550) (lf 10939293750) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8707709974640019669132) (lf 9371900831738748370960) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027415751) (lf 116560312827956) (lf 14027415751) (lf 14027415751)) (node (lf 17248690353) (lf 101164197019656) (lf 17248690353) (lf 17248690353))) (node (node (lf 29139004497941) (lf 89620801306654) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325255864371) (lf 9371954879332323426328) (lf 64325255864371) (lf 64325255864371)) (node (lf 1761493) (lf 10402988040) (lf 1761493) (lf 1761493)) (node (lf 2056427) (lf 7674638245168773726220) (lf 2056427) (lf 2056427))) (node (node (lf 101715094446217) (lf 123158389325878) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548443) (lf 94568603549726) (lf 1548443) (lf 1548443)) (node (lf 1843297) (lf 16845684774) (lf 1843297) (lf 1843297)) (node (lf 3408159) (lf 107763280150566) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1677860873) (lf 3514795) (lf 8560181059691454447664) (lf 1677860873)) (node (lf 3825606693) (lf 711647909585862672) (lf 3825606693) (lf 3825606693)) (node (lf 125907571875973) (lf 810743594062610478) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449976939) (lf 891820483057057819) (lf 7449976939) (lf 7449976939))) (node (node (lf 11745353871) (lf 13087408144) (lf 11745353871) (lf 11745353871)) (node (lf 97318524510375) (lf 7822131139562495524888) (lf 97318524510375) (lf 97318524510375)) (node (lf 1071978770662473870) (lf 963880277192015926) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7852679253) (lf 9002758780282980319240) (lf 7852679253) (lf 7852679253))) (node (node (lf 117110136316053) (lf 1008893184392323102) (lf 117110136316053) (lf 117110136316053)) (node (lf 6936804533563976614036) (lf 94568469331996) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 761883) (lf 1044920334828765192) (lf 761883) (lf 761883)) (node (lf 2105599) (lf 82473304375316) (lf 2105599) (lf 2105599))) (node (node (lf 10478164998020038606860) (lf 1144021520621748288) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362575901) (lf 7822230222052832739358) (lf 4362575901) (lf 4362575901)) (node (lf 843843) (lf 15838961772) (lf 843843) (lf 843843)) (node (lf 3457327) (lf 108863999754296) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597575) (lf 3375425) (lf 129757942218856) (lf 1597575)) (node (lf 319523) (lf 17046986878) (lf 319523) (lf 319523)) (node (lf 4228309039) (lf 123155906297886) (lf 4228309039) (lf 4228309039)) (node (lf 7047258181) (lf 792724804284579878) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476787339) (lf 3260783) (lf 8707800060372300988486) (lf 11476787339)) (node (lf 11611234443) (lf 8264925050528321617936) (lf 11611234443) (lf 11611234443)) (node (lf 57729259987013) (lf 7822320302841473335342) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943791) (lf 1130533264412213352) (lf 16040943791) (lf 16040943791))) (node (node (lf 97316511015049) (lf 1008895936929988632) (lf 97316511015049) (lf 97316511015049)) (node (lf 4362477613) (lf 9371729699350954491928) (lf 4362477613) (lf 4362477613)) (node (lf 8929188018558074372242) (lf 8265096213702441074752) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17114783975) (lf 8707745983091911983112) (lf 17114783975) (lf 17114783975))) (node (node (lf 87421443301523) (lf 11678277678) (lf 87421443301523) (lf 87421443301523)) (node (lf 1515577) (lf 864776894657511452) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 936833944040112140) (lf 1810525) (lf 1810525)) (node (lf 3514795) (lf 135249997512726) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000343173) (lf 3342663) (lf 9002758795676143108132) (lf 10000343173)) (node (lf 125906229436549) (lf 1144037459110920259) (lf 125906229436549) (lf 125906229436549)) (node (lf 1441187619047702584) (lf 7822230229749414133804) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 9003074085041038983332) (lf 1130537658029604902) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 702640716170477700) (lf 3391869) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 130303739125925) (lf 105562780467216) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455598217) (lf 963869282075590708) (lf 114912455598217) (lf 114912455598217)) (node (lf 17248936145) (lf 81372987424776) (lf 17248936145) (lf 17248936145))) (node (node (lf 82814444134824463330082835) (lf 10940022812) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3691421747) (lf 7822320290746845429784) (lf 3691421747) (lf 3691421747)) (node (lf 12618104422856248672278) (lf 123159664394326) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2105589) (lf 78074720927756) (lf 2105589) (lf 2105589))) (node (node (lf 31337759285257) (lf 1144013272338382900) (lf 31337759285257) (lf 31337759285257)) (node (lf 516157) (lf 123155772080156) (lf 516157) (lf 516157)) (node (lf 6376054815) (lf 792718756500865044) (lf 6376054815) (lf 6376054815)) (node (lf 3277077) (lf 8560226081394077073430) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4765048839) (lf 3490135) (lf 1153022670817132582) (lf 4765048839)) (node (lf 126455045701766) (lf 6420169578360718196752) (lf 126455045701766) (lf 126455045701766)) (node (lf 614467) (lf 7896107278036934131756) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 140749300785200) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731956875) (lf 734173610343907344) (lf 9731956875) (lf 9731956875)) (node (lf 26941189349391) (lf 702645108377616408) (lf 26941189349391) (lf 26941189349391)) (node (lf 14027382927) (lf 7896161325630509187124) (lf 14027382927) (lf 14027382927)) (node (lf 1153052362329948336) (lf 127552476479496) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 46731190509573) (lf 864777994370547742) (lf 46731190509573) (lf 46731190509573)) (node (lf 64325255864357) (lf 711654506655629340) (lf 64325255864357) (lf 64325255864357)) (node (lf 1761481) (lf 1130494775062216712) (lf 1761481) (lf 1761481)) (node (lf 1711431637323710524) (lf 96766553096206) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 828746454143238280) (lf 900825483422728227) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564827) (lf 9371720695450234617886) (lf 1564827) (lf 1564827)) (node (lf 1585320401457348688) (lf 16845832248) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3522847) (lf 130853024677926) (lf 3522847) (lf 3522847)))) (node (node (node (lf 79791760533807327459983364) (lf 3228003) (lf 9003056039848619868208) (lf 79791760533807327459983364)) (node (lf 7046897701) (lf 8264852992934283558928) (lf 7046897701) (lf 7046897701)) (node (lf 8412670170696942895236) (lf 8264952088618760306734) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040960235) (lf 1044942876092203076) (lf 16040960235) (lf 16040960235))) (node (node (lf 26939175854093) (lf 1143993478645571600) (lf 26939175854093) (lf 26939175854093)) (node (lf 96218744414351) (lf 6420241640352802766872) (lf 96218744414351) (lf 96218744414351)) (node (lf 184723389874192) (lf 15033172022) (lf 184723389874192) (lf 184723389874192)) (node (lf 7852433461) (lf 7305703361494888349704) (lf 7852433461) (lf 7852433461))) (node (node (lf 117110136283269) (lf 1144001175226966046) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857884217955877012) (lf 9371720694350722990108) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12765570287955020955674) (lf 1130537656016338952) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 17249067201) (lf 114359142055956) (lf 17249067201) (lf 17249067201))) (node (node (lf 990895282651873420) (lf 963880284506996808) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 499765) (lf 900806791724974110) (lf 499765) (lf 499765)) (node (lf 106994141370981130044981282) (lf 16510050422) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326259) (lf 130854232637496) (lf 3326259) (lf 3326259)))))))
set_option maxRecDepth 524288 in
private def p31211 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44920ebc1d7237d46660389198a39713a42ce512b88ca01c42a88498916b19dc43ec6990bfe226c45d887c912310743e1c5b92255002632586770e3222b445a88bb103a21f43e185ff0012067227ac8bb112113c6278858d09e9454e021862f22a615ac04747ad91721eb244ec8b11139472615886252375471e0ec91bea35f18bc8d751c58efa171c2f751af8a5e46ba409c8cb10260f3a8e1c42f0efe114a2f8c5f10911121e22e8486a383076401f808aa1f3089c87c51bf807e023a23fc46308fd20be06b87b1107519562d881fa80bf20bc45d805f0ca946f616d8698a37719dc34551998cb2119425b91988c1f1834307802aa373193434c51b78c9a12228dac71b0c3122ae45d887d0bfd229e38c88a7117222aa32ac8390ca9446e22d803308e507360e6911aa35f118c8d751b38f961f5a8acd159105d46be02691aea363196c89051af898211fa8d6c1dd012146ae21a91a98baa44c2163c2c705760fba2a3d0fb1071150e2a385430b39469e8a58886a2a3119425991508a5b18e42969152a34b194429c848aa347074c8d0c063011d467e33080670931467601e811922e51ec645887b0a337185430591998a9612628cbc013001e06aa8cac00f03590f4e265809087031c840d7437d87020f4c1be50f980e643e28c9c507232317142f747178bfe1c5c43e88bb1159463e2e886a70ed9440e2199102a31b0fe42018c3aa31700f404481b3803203020d7c1b3003606ba8c4d18923163f2413e8ffaa3170a041448fc4a3133b7c76b827f1da1461e8198fd106c63e1a8c2c225008e09028c1c41b0b7644d28c0c3b107460eb459647f1914a1fc28bfc29505e945f631e8248842f0f5c1e885c9042d45ee076802a84c310c41305179828206b289ec58f09dd08560f4913d04291e2e3c58886a2ef05f41bd5175813603e28b9c09b018145a60b59168a2e3089c3318260a2df16042c284ec842b174c10a481b879e20ac40d516d872e45ae467880f916e203a8b4c5b10885459e16882d9053e02fa882c431220907fe0f381fea2cb026c05f516384520a7c01551618856113241bc0e302691e2e3c588370911457e00e86188cab1954244c45d091122a645088a8a25b074c896515d844e197c30c515b8292150c28f425d8cbe019412e515991761e928abd14b10911e8e41b88b90f45455629388c310a722dc429515388c6130c8a8c04308fd453e30c87550dda167245fc41908791e6e45f879b229b21bc2ee447188b611c2242c45d0909452e45c8836a29345248a58fdb04c63f228a5c27b04de3f028a4cfc31fda09a47e9514780c6022a8a2c06100ce13ba52aca551496066452146eb8eaa1baa8a1c45b0c3e12a423846eb8dd616728a0c29d013e03e289fd13f021a03fc7b1513f9e7e041c7a7513d8282060a89dc1a50b9e0862063c5d5086a1dca061c0c30022031a89ad1350bb944e60f18421031e082288ec419223944de2ef9135888244ce43a8877104d44c60f48214a25f10bc3b944578a7e1e743ec418989a61d5c2e886ad0ee60f743414185830a004c0c44455844a010431d8373048d024e22b83d108a90246049800f012144b603180908f1f013423d478d801a1e3c3c6512b8bbe44a63b49127919221b23e3c8b70f8d44962198774a24718bc23c5121844e097a88fc2270cb6097217fc09f05fe03e288ec3f90881446e0a081b08eeb1d4c3ba5119844e0962240c4630901445e2318225009e00aa885c63508f1226631a84808a9f22e444c44db89ae136c2a7859c906b18f4027847c8fc321ac41a414382860fba3ccc7990fc10be601580a183da028217bc2f905ee0fba3efc4df09ba0c323d0c7df0bbe1e8443c47d5a2161f5288ac6930619444e331825ea223089c13047b78b5e1eda887c0f70619443620881fca217232c436510982f605ac01541fd8b6207f2883cfeb1ebe137c7f451058ba607a407b8216a2071d4c2e886b10ee54406113866504c143fe2058452a1fb20c43d5c8b10f5520ce0b188330f7f22843df48939162224a404c7a1101143ee45d882ea1f3199412f50f790da21664658858a1eb1f2c43747ef91821fba42fd0bd10dd217643b885e8f3b1e7442e481190be21dc40850f388124382878c805116e1f323b7c7530edd43be41788bb111142be2ff90af111d43b640288b7118543ae14e8308a1d3111446250e781461a1487050e5919222f2859c3b52165438e114822b07dd438614e82d4a1bf09a47e750dda19e10fa86dc8210f9723043e550d9a19e10f2401c8c11005435e23384690b394356289853ea1a70a7420683eea1a307842d581f4a19f42f441050cd881e432e0b88442a19307fc0fd840f030d321620c84171909431e17a83cd072d43162d5875aa187235421e88298f4220a243dc78b10f617fa3fbc8a50fed1fce46587f2a183050401550bf83d2085a85ec8c1117d42ee40f90b991961f5285bc8d30fbb21dc3ee48c99196232285ac0a305a942ce203844ca163103416850af917221ea856c8c91196207a3dbc41103fd1e7e20c83f703c20c5422080ad104e07dc222c79f0fa1044e0f080ad03ee044c3e588c10f6d07f60f3817303f9110e0f381fc877f11141df8442a15707842d283f703e9178e0f185bb083608222f0c5e30aea1782854c3a9082e110a853c68307d21672852c4d309d9) (ReplayFast.packedGroup 6 0x1ac186529f88224a7a952c8c90ed14a8e1339054a5431f4c42b529f8b5e498294ec0bb03f20b54167816f253718dc1235299880a16ac342875ca52f05c41bd526f88120c9c937529589261862949c6f506f54a461268394a51f02ec0fc528d866a4a2e3c292898776024a8c8c50923214a1e0bb837aa4fb16bc93e52858f0a114a941c8c5250321542ec527f876e024a93ec7892325499e2189266a4f710a43b39279a16e082a93bc15703e949d68768368a4e70f8c1684781885e1e04229417d82fa110a938c8530a4d49be2158452a4db16bc900526b8e2a1d9a934c33f1025499e07288baa4cb196c12d5263a4be070242ec85d11a5498605d81fea4bf1f2c3e2525d8096090292dc6310485496612182410c02003c88852578b5e07fa92ac7b90fb547d631891e58082091225dc4bb23c9430603490c088e7149423944c1898247d2182c06b0609494e0238244a4a318ec121523f8c7a48fa927c5cf217d49360078246a497216c29d5249809211ea923c63d009e1202922c6810549490e2ce81450a3d49060a08371030d48fe027847ea47b135c2a2c5450a82167291dc52f0f1d472e27391caa4730dc4123462b8c5611c291bc2c12242180412387a386d60bdc88c42c185820dbc120405380a646dc3d1807ea4470774911523583a6451a919c1d30111438620690e0834306840a552318c620912917c063011148b60e58088a1cb43943b4522b8c7a091a914c63d0489489e161824483a3018c0e88088a44b010412052238972023a910c0650111487e03384bb011948762e99130a2f3010c262808c9163018404442d982820b648bc4305860a22c290dc0370be148662ee9217902e21ba2f8c4ff1096212487d914b0be120be02d91b705ce20ba90ac58b0b2613ca909c5910b3613ba2a3c547236d48461738698a41f43bc335520d885a114a87ec625012a00dc15880af21fa11c2905c42d114148169029142a4131f2c85552078c3619aa902c831109a13fa901c037228511ce314847299ef2ffc60b818f19ed2ffe0ca819117fd1e463c880d6a3e7010c8f952018816110a8ffc42d042147f635584f0a3f70d2c0a551f9807a02328fbc065011947d62b5847ea3e718bc23e48b7916e413481c826f208547c62928d288f231ec43c8425d85fa097217cc2130b160be28f7c5c9042547b6443866aa3cb019c44042f98422084c1ed83dd0b1a052c17c4e158baa0862709ce131c2a16728f1c5d3042517c62f88470a3bb004c0d851a58cba1262280d1570a01454e31a847ca193162c2c984eea14f135401548cb816200aa460c789012522ee2e490be917316bc0fd48b7916e4114135903a916f09cc142903691670bf4458c65f222122963c280928f7f174c21a90be801b1efc00648a18ba642fa442c89d0d31220e33284989103196424c487f8b4a177212cc06f04b121de0f390c88227100408948758982454a435c757214d21a603591e490cf00f48f1486580c24772415c45d234907d60f081f4840b078c102420b83c6082a11bc21d046d07de0f081f683e307840f841f383c207ca236c45b08d911be22d846e88eb116c23a420d83c60832104c1e30411081e0f1820684af087c12b448b88ba122a3e9c82b0fa51eee41587ba903321dc40c485590ee21d240ec87710a91fa640e87e88f2720743c94797903a1e5a3d9c81d0f651ea640e87a88ffb21ac3fe479590d61e5241ec86b10791f9e45287e68f7322943dc4805916e201240bc8c1102d1fae46087ea827f230409f484191962102405c8cb10151ef645087bc90c7228445944d191621342426c8b11099205645d8814869322ec1a4429b91760a6a3ffc8b90ffd17fe44285fe90c3220c2ff4847910217fa422c87f0bfd15fe434857e908721942bf484190c215fa40cc8670afd205e431857e89a321142684815908613423ffc84109a11ff642384d0879f20641e747fb902e0f3a3f5c815079d0d263fd83488fd31ffc1a447bd8ffa0d2214dc7e905351e4e3f5829a827f1ef409f400d8f2600323c8c79100191e563ca800c8f2f1e5c006465583ce19528dbc05b236d466e038919a87a707741e94261844e09828bec22522f90976113825ca2b711a48ad518f8ea6463a89dc1e922751e3e231878ea25f1d4c897510b88c6442a44cc4631131448e2319122a3d701bc89042ff80d60bfa3dbc1e70f6d052e0f5814a8de71d5437942a584520a923b6c7530ed91dc63a987708ee71d4c3b9425b844e096a0fcc1e703f107ee0f381fa8403079c1004249844a0922123c225048d090e1128242848b0894122447b88c611ea341c7570d051266232849886a308ac1a8451f88d2147a120c2250481084e0f48212843307a410c421183d20842862c405218911f6231847c88f3118c23c51258ba24492895c6612255031e3a980c6a3d301cc880483588c620d212cc227035e039412c51e7833e00aa8f2c11f0119478e092808885b3036c01542d385a60f5416c51e18b0a13ca8efc6ab0db9477608f8088a3b7047c8d6519f897211942a4919ea3b316042c284ee8fa31f441e788771031475e032825f844e197c12f47e3903a1f8a3c5c6470f154756032808ea3a7164c2a94663844e198c12d5113844e444a8e8c86f10a3230442851cfa1b610ea239c45b08e547363238488a37f02742ce51258d62)) (q (ReplayFast.packedGroup 6 0x38ca6ddc2831cd536e68cb8dcc9b53363c6f98da78d8e08da6d2c59b0b2213da6cbc2790506383a6c7cdd9050e355a6c3c6110d2135ae08781091b3d35362cd859109d920be04a80ff105d122e02b848a931b09a4705489583d607a42a581ac80ab015c02a8e4f21f2387a435c2890502391c91c8e0a897b18d425e847c8c1f07ac0f6860e8f33182434842379bb208dc6fb44e5821a2a2a057c09501fe02ba11bc3d707d20b544c6823709ca355c3cc80431bc600fc02082b110d636e4131825f1b7521ae43584c709ba316c44a8de9093e37ca435c8950086010401f886b03ce2ddc99883051a9a2c1c0ab8159187a1c1c6314d4d810a44fc54548958086010401f874310d7079c5bb83d70b120f942cb837f0a6630f40b08c628f3335340218041007e36946c6827b1b421e6439e8da88f33361c6c68d9b07ae16241f285971b4e0dfc2998d8e89cb362c11b898d0f3221ac44a8d6b050e13946d94d6b850e35ac73f804f1ae709e470b4d6b8212128487e489589ba0a1c747486b82120ac403a83d707d20b5409b8a8a8f331e6403a9339056226341eb83e905aa07ac2c4859703da445c0258631050621ac997853304da38a46dd8e3d0a4a318a435c26d1c491e6611b865722410f4e381837a846f263400a801707ae0fa416a859b0b220f7c2c4859710d608dc18483d304f20a1c141889507ca165c6c68da11b2e18c432d91130f3122561f483df046e0f4c18683d705aa042415880e915151f8644a87e108e11e6630c932f0de50f4e1f483df046e0c242c485910b36165c435898d002a005c1f283d31ad611ac3cc827b04ee35dc6b3865b0c5e444c30c8d6f8e8a1bca6b5c3d31a9a0ac41eb83e905aa0f7c11b830d1bf619dc16d8d6b2392223c2a780e9151646e46b743d387d20f7c11b830d01d226340218dfb1ae61e6413d82771cfe0f4c7314d7387d20f7c11b898d0082369418482db1ae5363e2928363187d35ce31286770d16223c2a786990c8244826b7c3e907be35346b7810d0fbe35ca3ccc799009e010c6ad47999ad6010470842379b1e08dc3cc8d5b26720a1c888865b1c2d1e6611b8d8f267209e413d91110cb635da313c5bb262508de4c683d707d20b546c78dfb1b4a08dc61982e50636382472c8a8a846f098c313803f0cee00b40f38c3316ee1a2c18d889715161e640428e59046e2c1c0ab8dba9b1f37ec0f681eb222e2634020802d07ae0fa416a8e2f1a9a09b46c791110cb60a1c6d04e2f856238dc31291c918662254172831b0fc22a2c2388e591aba12ac2858e2e9cb3444432d850b0db938de6b5826d1c52444432d82871cfd386623284f69b4b38649998da49c330ab41588e18931b0f5c1f482d51c6e39646c993351c160acc4c6533f84ce358a99ac3d707d20b5499e4e3787ae0fa416a8e37266a4cfc9a0533d83d607b499e53419b1e098c1378d8d2462368299fc2b113194cf612282250c0a00aa99dc41b087d26360f581ed131626340155339a672098c13c8d5ca67338241368d5aa6634cc413d826f1c114cc670b82631c6538de1eb83e905aa4cd40f581ed1c6e4cc4015822526714cc61eb83e905aa4cd471b93312673098c70c533583d607b4113802b0c0a4cd46d29339048a386299cc2ad13194cd699a82af13194cde13d8da0a66b181499a82b113194cd61228d8ca6670abc6c653318c0a0912103c191040d4cbe1b98242a65b168c86e875ca3fb140c24680f723f94cae20b8393087e203c41153298b4a49da993c1a7035200aa992c2a306194c8e2db85b91a494c862e781a504254c7e2e781a522614c762d2930ca63716949869319a1ea177298bc5a5261a4c5687a85de8f771eec43c531384164c463ea85dca61f232485c842925c6082c34980c909ed474e2e591d309ed4c3620080ad03ed42562dc85bb18213cae84a8f2b09424272985c4ab09523cea84cd0991e4212bc84d530981c6125427853078d221b72982c5130a554c0e0b8837ca58716042c292c2a603184438452ff8b96125427b430f8e4217343b8430b861e0f7418552fd82e6195296ec40f25b94bee3bb8721231d4be63909124a5ef1df497ac6a925e915fe414857ea5eb10cc3b952f38b5e4332978c8cf0ecd4bbe85687669003202c40052ed8fe60bc2975c3770e0a494a40ec3bb103908362e084290e2a0832974c407076a1142973c06b22314b9687c84f0a5834b0446152e3885217043b452e1900a0d9a96fc4d501414b760b881f8a5b718dc12252d9829a4a4a965c42b25951bb6376851e841b06643b590b7041944560649114a32316bc8c852d7876e114296ac63704851fe63ee87f8a5a7093417850eda1da0d9a968c5af23254b3e19c88a4a59b1dec881481d88161142403c42b065e114a2bec3691002201c409881d0afa14aa965c32d21654b262d792b8a58f1bfc93a52c38a164b0a962c3c706d14b0e35580e909e54b06429852a81bf135406f52bf8f2a218295ec68f0d1a186295dc41d0ecd4ae63c19192a4ff1e1493f52b787fe1bfc3ad453f90ba14fa94ec411017607e40b2816f24c21614040802b22c64a7408f80a0a56b1a9c36f52b381724aca358c29d065203a4358843306194ace059802a81bf037c05052b1a1b21d6a957c43d255b433c3ae527587fe49d43ad52ab901e1f62954c65f04b54a9e35484330612) (ReplayFast.packedGroup 6 0x1e962118dcc8f1b10143d2462b8ba21e3225ec067097900ee01d862a912b01c444a4e258b4e4ada239c03908e5387e208926082fb16c40be482b80ba20aa70ec42d1175193632682e70cee1a6270bc40b03f936ee2e98dba9c2b013c91444c5898a47ca441c0731105383e027917c9c1710b498f4df7888607fc04d910882f705ec1004df388521d9a6eec4050b561f2c85e81f525b243126eac5a702b210140fa4dcd8b7a49aa6e4c3f5064610ea6e0c5a9261936fe2e090b9119208241c487669b7710c407b82189b6716e42ee4da581764b726d0c77f225d365e0c785e29b2716dc43f4d8d8d5235ce3bb80c688af115c1044d6791921da43b2857b071a204a6b1c3a7077d35761059255022900d620781fc801b025401a800c9ab716fc0c882089aaf039c0974ccd8666114a4c6c5d310d7039c85f485f8bba20fe89387668f63175421a87708f5f44cc2ef47a98d4e031a3d3c40d24e60de23d2c5ab03ed1e36357871f0ed91a863e988c70eb918b6390876c8bf301ac8b8459b880a07da2c4c4330d521dba272c71f236912fe21a85d5018e1dc435091b4873710d470a439987360f1c1cc44bd896a367a237c637059609121f2c0630282072c0d8437380d206d20b1c18f1b8901fe00f915e80ab0154524815914c101560b0815b148100be42f875c805b37dc272802d097a1e9402a82cd046e01cc01684bd00aa0b3411b87a500d600ba02ac0551caa0a047054055850e35ca017c4bd0b36164427b867f005a0f942cb87a50cbe058c8f58055050e09e47478db31b9a385c22e8057020618dc16682371b42007c007802f012a4574123837106e6370437981b90272198c16d80d70f5e1ec43c6883b0f4e17e46d3807f1cfe0f7e24d883480ab00b42c48dc91c9e395402a82810c8e382c2448637059a20fc11b846f1b261ea4007802f00fe21ac0dc8dbe82c7058c14482871c8d058e6dd8e54805b1acc4c682cd046e00b46ab8163097e01ac0398da482c71ce40b1802d1aae196c7074163931a0b3411b802d1aae18b43a581631b1a0fa41ef806b061a096a316c62d131a0b3411b800f048e007c0168d57044a0fa41ef83e50b2e12fc035825b061a19fc30c87030de512fe66684bf1c3d333613682711c8d0b3602382cc931b00b44c68d631ab600b413b8d66931b26347058d970e9638724c6c27d04f2391c3a58e5e8c1f4ce470f933f1c1513963078df6897b00b46ab42cd8c6e0b34122402d931a1b242728dd500ca00b46ec8237097a3572272c02d1bba09ac13284e4931b00b46ee8df304fe0a14272cdd103da3762016c1dd005912f61668ccc83db0104709402d805a00f425e402d805a07b443384bc8997060c1bf41ed80ce00b44328e25242500b67128e2f1c5238940478089005a04640f684cb131907b62cd81eb0b2207b411384e49c5f166c2c89144931b4cc472a898d1c3d38a6712859b0b2218dc7098245059a451411b4e259c4a049c095823700ca1b1c6a64e25898e0242709c2c525b538463a7837a9b731af427b4dab87d20f5c0f381ed017e030c6d4c04705a1369e25084889b3f049c8fc4d9d819213ba6cdc5c1041535de33590ef240512f625e860f8d9a381225ec4bd0c1e35da6c7c5ab080a1d726c6ce5f04da390a6c5d0bb087d35de11b806d0b361644276823700d601846ab86c70f49162672a84a71c9d12f630785890d9e1b1c2818d770a1608dc00791ad1aae37cc2568287097a392a6bbc3e907be0c346ec8dab1b1637ec6f9826f105e37548f48de89ad7208421d45898c1e16226a6cdd91be609bc6ea47a58f4a387c1438e328f4b09b413a8e548c1f1ad470245898b36164427944bf850638920b1c01d003e195c717400d801a058a237c2371bb2362c07f81091b5601846ab425f8c6a010c25f847c846f11bc12f8041046e16246ec425f846e3764137860f2242375211bcdf31b4e00b611b825f0059162613d8dd089cb00ac23284ee805b366c2378237044e37640f581ed005a3a6c6a684650056010413d8fc6805b11bc11b82270b3607ac2c881ed005a01042c4402d9bb211bc11b8d9b005a0fa41eb83df059e3534880830d1b1a03a4272458980560ab623284ec805b0a9c6668d8f044e35dc6b5802d095236841568e16805b089c6bb8d6b03d607b43d2858908ca00ac0168d8d021a0ab49028e169b1b4cdc6c64d9ba36208da6c7cd9f055a3f1a6b5cd6b1b3535766e882771bb908de6ec82371aba4cc43628e048b13166c2c885890b2e36741568e129aef07ac0f68463008600aa6b5c2ad1c2135766f681ed03d608942378041005635746ec81ed03d60894020802b222e378c24e89fd1baa09bc2658df29abb11946f44ccd80824cf23d2c4831a9911be11b8dd91b1e36a46ae846f0d663532237c1eb03ce07b40f48da11aee3a6c747802f1ad6129422e8057199a0ab470b8225222e133473f8bb513f227f4054802b0096370423787a500fe06dc0dc8db888df43ec3c6815308dd33366d08d771d363a3c6b58057094a00bc0f581e703da09e470b8225222e133473f8bb518b627f4015804b04723704666815702c201fc8ac846e9abb43e46ae4e098cea22026aece291aba38246ec826b1acf1d3c6b34e2f8c5a0f942cb867f0c321d1439c86f29c533824707cdd904da0a0c3a78e249c13363c6ec8d7704da))) (q (q (ReplayFast.packedGroup 6 0x16049a7c21323cf068c8f34097a4520fe404b52938cf6032420683f9063a447441090bd269e05c486585810b3e42fc3ad83db25254d3e18e911d10421f2c40f88c90cf6032439083f9269e05348688bcd174e1e949908bc8a69f0c7488e8821217a19ec064840d07f24d4c1bd83db11414d2e18e911d104a1f9c41087cb103e23243d28bc90f1a0e9c12680fd051519ee91487210cf64d2c65c8c8d064a0fe4220881f11921e942b08cb4a6971034865859f25ba02f405a80a302e20fe418e911d1042209485e87b90eb6044437a80751c5e4c0c0ef822b06960b0c0d18fe5269600aa33dd22907f24edc04bcb8d269e16ac20682a710424e943e590bd0f1a43143ae80970c4619ea9dbc72107f20c7488e881f104223243e593b7029a43445e68ba70f4a15845e453b7863a447441287e7104242f440f88c90e420fe42b8935306fa08b49db856119fe4ed618e87a5049a4ed29dcc06101194ed669a83a727694ede18e8d0d1a6e0e9c12693b580f60a2a1c5c1e3040a0a541c592eca7672dac0698b8c8e431a9c39053b184761c141be53af81a6307a9c4d12725f634221c5c38b10254dfe5ee8e7f16d54dbe61b8e7f171949de9c48c4ca2f703cc8bd47218e421ddc8c74721864a35cc91483f90e3e1c8412d927726fe32345f68cb526de06642df843b272742ec104537f81a6301c1d39392a4ef1c843858d7324520fe49bf922924ee207c67f83f9275b0e9c21d5277a17249dc60391271a1149de40587f3049a0e9c93b537f991a2fb465a936f03324dfc21d53ab8ba21dca9d4c5750416307a9d3c5750b56082c5b5489785260b423c9c5ab0eb919ee33d8793112e1a2a9d2c821103e07846ee833d10254e8e1e682eb07294e86212820aa73f42fc0239172a1a707ac1a590d2a73b16ac202939103e94e6e17883cd07394d8e0789362a73308e40ba837ca72f3dc49739052a71b0eac9c95339a71a4ce46a1512781a61094893538da71a27cc4fa8d430a061a9c33a8777231e18ac36c871b25794e567b092e71fa94e4e1268fd4a72343a4862538f8fe21f3a9c6c57124c14e2673f8ba6a4ef4a441e682f0a2cb08e48b25261a6ee350c2c893890d4e140c930927706754e2e8ba800f22e549de3bb918f0e36140c35386750db218ac2e882ad0d1a1a3c95e927712f2268c0698f651ec24e2c7b5855f035e3d641c483b316654e2e38f825b04e63d729c4d2551a854e1e6ee87d6a5db106488e829525da207a9c2c5ab0f3d4e0e463882922394e060b4817900554dfe85d8204a6fb436c220537ba17611028bbc40f22ed4de685d820aa6ef45146a153758832106c5f65373a64e44c29b8cc3726d231329b7c3a719194db637a8707268f4d1c3ad536b864a3fca9b4c24d074e414a9b3cb5303322bea9b2c3e307aa0de29b1c0eb00554d860b3802a9c33119c70c535fa66a0f8c1ea9358a6bb2ccc6848191180d4d6e1a686f2a6b30de41bd9357809609129aacc4d07522c2a9a9c6f50e0e1d6c86285a717894d462d58bbea69f0c94220468389a61a0a9a6c34b00554d2e1d389d6a6931c143a853478b4e34ea9a2c2f1071608129a1c6750db11a8620185ab0d4239fa9a0c821267f1f2c73f533d8dea0dfa2c8cd4319b6164499cd1450d4e140c19d9260a66f164c276533586124b641864f499ea209a47a45333a02e3f1c1348fd89eb73d747ad82691ec94ade22192b703fd4cc620d8417180d4cbe18e8323186d4cb60239230a453106491452d980d6448295bc04501811a960ff8443008a45ca2c8c6a513ea27cc2c8868d0d1e49ac36684e5231d4a7664c831b1ebe19ce64c8cf125ce19be126831b1fa51646352839f0b22326492a8c0f01a61ddc21286a70a0627cc4fa8189231e1b6438586730cde33c430c824d0e4a348c2df819904164aac1cc5297849a3d72352c39f07f21a94346868f24d60c4435b86cf0d9a0cac06385d1231e0ab43b984150876207c85c83b909ca247c4bc89a3222e275293bc62b0e36139403f9276a4f73d6c7b2828104d23adc8be8f5ca4ef008c07c526b8a061a9c930c6750eee1b8292ac7770f5148a620b8c8ca44f042c7a5521b869a0fba909c0d3041548160cc820485af0b5c1bf42ad88ce0ab28fcc23b05a547ce6c591388b2310343a984330d520cac14e90eb254e0b441b5911321a616443ba46a58eee19d435386a4a36f221c8a591b6a37342ec21d51b5804206c28d8c24d1daa3f4c8bec06522310a9604f82a4a2e30dac1f7515f8baa10d43ba515d8e0222a44235159863a44726fbc5b11bed45163bb9102a27f105c86e512f905210fa893c5bf0415445e069818f0409440640f843aa1fb0c941df50ef808e489a0bec40f02f93a6e0cc85bf04113a3e145822d06fa05340e44e7f8b564c32735c3b3077d0b5e1f182d69cc71bdc4554e5f8d3a1a8c30c4e59881e110a72ac5cb09e5393e206832b04760a7416846a58a061b6234fc69f0d4a1862725cda52539391e24e921a8c5f0fe499644c18c5e1302721c63908f133362168ccc9c7b16dc86a4e378c86481a6d3c0571b4d081e2df82069c67170493d4e2f881e4a5a714c3fd24ed37ce0a381b0827f079409f47e984461fa23dec2230f790d2611183488f2708843c9429b84420a6a268c45f09a1205622f88148ffb117c3fe47ff88be1ffa6e6c5c11be5) (ReplayFast.packedGroup 6 0x34c88c8c0f208b068c8f14ee79dce41149518f029dcf3b9c13a8281206d51362d483f7289705640fa544984d23f52a23c32506363262a22d11920a5510e786905b04ce4122a0cc40d06d65062773cee704d23bc2a20c481248e0124167414f881a08e40a753bb881a08e49dd543f802e00a40c1543d885a1142a1dc3db08a150e600c91188b1b1634a1bc0b5014150d6141828704da4172a0ed41d0fb150ce0c88ec6a8634b9c88c942f80de478a310d4270c4150b68bd91e2a85710148685429891e13c2a13c3b7066a2292a12c5190e3a1c0c9ad5423a57a1a0e3418618a84309347f150b78852170485b92e2a83f161c72c4f23893e3c8aa0ec7c7038d506e18d824d1de1506615f83eea82f174ca0ad13100d242faa09c40d02f202f40fc541181123d04a07c03f03f1503645e8fef91921e927b9cfd31ebe0bbc7f74f41807a022275cceb91e82042c7b951759e0235a41428d789eeb16042c284f69ee33ae47ba8f709e03359472482891cad3abe75c8eaf02023c027bac2891ee945068a0917505a9502e1448feca7b74f6c77c54099672157c69187a527ab45ac9ea5407919a1e92a02c3891ed5500e00880f8a45f0eac0c78f951dae465c91754018ef611429ffc51f0b394ff62df84290f4a066485b53fba7f609f41388fc0a7f73b4c1328ed0a7f34fe413982711dbd4fe67ed82891da54fde13f8fdaa4c7101493190d0a7eb19d47ed46218c42346234dc5d322621a6c85f53f384fe3f029f8c06b00de3d623b9c6930ee54fbe03c8d12a7d7018c0d853df901e0e629ddc03d059d49862178450a3db198c3b747c590a21f12887d3bb1e2d0e76955839c8c4310e43104e8f8656393e14e8a009a6b1a3c7274621864a025c9e4862106563f943a68ff2940310c4887414f817a0b3a09fc18d029e04fa4ebc18f072d188619283f9012e03ec91493c90876207c41288c90fe6202c3f3926113ae4f147478091195601dc3108cfe88ff11fc14746218f4a0934147828b27ca08743108d3508fe28048f6447f8e9a3be48f4825b22323ca4300800f0aae127c23f8f209a6b34d43a68ef923d24f7a9eed2a927b93a3e03b93eb1d1d4fb62e09138a7d733fc9f4c49b0f4a0934147828b043a18849f291ed0abe28d28f6d3e70eca4a4434b834723d94f9e387871323db21ec8f653e585321a5417953c581f62c74599824d0f4a2d4c2af8091168601ec3a68ef92713198c95491e922324b9c03791d2a6db003c88c49d7a4c248a419283f9012e4f2421d88230f8e20943f38821217a207c46490b901f64e2403b93c513ae3a3e64687a50abe32d24ebc077081a484c9b68e8f13ae275460385d3039205341be837b04724ef2747c24d1d1d4f8e19e8376a71303ec59987a516a6157c0488b4300f63b5a930d229064a0fe404b93c90876208c3e3881f21720d4c07d926101222d2c03b8d4324aa4e246468bed27c3063c0e353898eee4f849c48c06a7c301dc1268ed30cc6463a9efc25b22323ca4300800f093e11f479053dda3d24b9c27853db9dde09a479d53d98eee4eba9ebc417075210fa99ec14d26794f560ca871507314f4e8be8ee2a7a306a410953cf85e20f341c953cd89ea1a2a9e5c0fb240e126c03d93c4a7930ecc1d38b32a78f01dc03d8b42a78b024476b50c78baa031c3d89131217e1a4c385818b0192431a9e1c3f90eb51dd635387748af715ec3b353c197ba484c61b510f8d56443a6e0cbdd1b82308a9dfc3f707ea2df29dec3db069645ec85f53a3a7461d929ddd17d20bd1a6e0cf917a897f031c34d84bea76f414c932906aa54f0cac14e92a6a4f749ec9328f5ca76b1c2c8c753af8d4e4eaa9d4c0d30715025e1dc8096a54f1aac9538433224a444c87553a7a25e235204bc097083a0fe41928441103e232467f87a50ac234fa9d2c48d09e142de85b8208a73f1f2c1919370a6ef08b41be5371904211029a5c22b26994d163d28d3e8cf7107433d5115a5c644546cd41a5834a36ea981d0e90f19025e9bb8096a197167c86649a58eae0a841f74721881a08ec38283788717078c85c87f3268a204a04bccab2452025c99783f90882208485e872101f6269485793af24524cbc1fc8441103e42e41c58d9b183d0e2e1fc8441103e42e46868c75071630aa857c40f25ba432c2c0859f0eb61bd4717930307b64e7a4d2d229012e4cbc1fc844110421f2c40f90b90e422694857937f2427170490952939ace0bca89dc6930db942be390809724524cbc1fc844110421f2c4d29277217a03ec19d9353215e44ec0a690d1177d44ee064837d045a4d2c89d83db07a20dea857d229265e0fe422088210f9649dc857824d25d942be1d3937125ce3dc24d2cc751cfe2f3204bc097195519ee45e88c705db36fc8974097812e4ebc1fc831d223a208485e82ed103e42e404b92290e424ea43ad86f52606350c4d2822d063a447441287e70cf6207a176c31d223a208485e881f1192025c20682a724521c841fc929301a64ecc4bb897b1856301c2d593a5218a1d7414c82ed0c461d94345870f0e2642ba949c31d223a20843e5881f21720fe4949814d21a22f346cd8b6aa5270c7488e8821217a0fe440f90b9274e1d6c37a88250fce0df46a1822d0cf626966cd8c068cf723242b885612769025e206867b01924a4c4d189a5012e4b7486580b5017a)) (q (ReplayFast.packedGroup 6 0x315c5858c4d07f210ec03b824d103e209446487f310161f9c3d293e918e23184048847ea52b0ee41185253a6aa315a857c3f5088138ce3ec88a18f8e0712118c2310eee22824fac22504560de212ac4f309e2134c94a42319a864e3c65593f526de0c5c2018231081e188407d82550ba644c4a0a90bf01da38cc4fa90af0362004c0a0917303f138ce20181a71c664ba48bbca19143a00aa719c40f0dea346488e8821217a1d6c2cf92b684ab32ac9fa936f062e0954719934519fd38ce201881f0ee634624fac8c71c6620a43b98cf084ab08c49fa8cab062e4e3c50e936f07ba0f6c207917706f60de49748169044a08b48bd8cff0b9e100c14a82131a3206a488e881f104209543f78693056a386405189f4a2ef32ac9fa936f062e100c11883db22ee34649c19252a2ef1c1c8bb534591924d12929c6f5268d38ce45e88c7119220a43d287731a450e3699c925306ed0bc60f180d3242638cc3eb87db0fd61fdc1c682f0a71f18849b788b1271e025c949d37525264dd41fa8441103e42e49ca82952752307a9cacbed19722c749f68c8ca71f34649b7c78511414ce61bb863b06f54cbe26a84f6a5d7174c9de52e9881e05e41be804703f14afe03881b093eb4b7c01548a18c4227d445880fb114122c699788b119314a4e62b8c7507f21dcc85d93c0a4c342e410349f58462103c93089f4879f1f741e7511785561faa772c3790c6e4d624fac23113ea3b945a591170462103ca1e862108a22fb41ed9359180e180412683ab04b63f5288bd29301a608c4207943d06ea27d477286212896445c5a55293846227d47728b4b19721704118840f00ee11441ed837b191a05340c79139075607063ec87c703813b9671783db25d127d69ca8231081e50f460f8cab1dca08c44fa840f287a0dd40699117a22e1f6c3ec87f7101e4a4c67f5117a426445c6865293831e09341d593ce9dcb1884a2549f58c422d2c207817125ba4ba41ed92ea91630c7418b8c5685734e3c15c423184622efa450c33b1fe5095621387f3252508c62d5823104aa1e7c9fa42558872025c310932f07ee0d4c61b936f015a1f3c3e587b910421dcc65c8b1d087203ec12a93390f7e328c064807902211dce20e844084ab4dd4220423183c208c431083530ee622c464c8c57080a02b418b82951cfe3b949df89f507a2095406480d31142303a12ac3170f9e1ee407d93f102224ce49f7425384aa094c95f53e580d206aa772c4010f921fb40f88ee5056927d6200837906f608b40a689f4a747107c464880b2746204a9bbc16d06f549ee217945a91631dcc458510f852a0ad24fad27b03e122c63c2840713ea22c4216844f062208c40f08405221e02b414a8e7f0f921f3c3f882b5045a0de419e8813275e4eca887c6211616313403b83ab049a443a772c14d26ed22c63c284070462188407d845107b610bca2c837906f64d64126822d009618043388ee504b64fe44588f5c93eb101c3c2943b13e94d262e7821893eb1e14310936f0f9a1f1c58e840704620dec0a68451085a32345f6818f075627ce03b81c08ee7078411886212692326462b84031cfe02b418b82950f921f3c3f882b5045a0df40ba93bf06f20f4414a83171cfe1f244f989f50ee61a6c6074773a172034c21292131a4e1ddc3b953bf867a204c20f8cf0a6934d249a9c42f0efe4ba29a4c407046218843c2845107b60de49ac86030c0218c49a485610e5108c69f282310c422ec499793bf171a10645d88441104242f49a953f7a19e11029f7d3ef16714fd63108c66a7e3109c14a83170f921f3c3f987b90fe20bc4088826705694f9611886f50c424e4462b8c3707ee4cbc20c844127c7433c8625297885a42fa119c7050e06397a118c231085a517a118c407046632ac118837527c61bd49c88b6b252e2e9a9f1c62116162df463a93c10fae1f2c6ea870718d94ece20f84271a191dce21290b90fe6082c17a85b50ee54ea685c93a9242634329cac42f275d4e469c88e7ea52f100c14a8317275222f49a9527ba71e0ad2772c0d328ae0c5c5ee4dc184fe4152118c407046210b4a2e4375884a109c6154231880e08c4119c42f280108c61ba8621080e49ec11880c925ce08cca2c824d089a11449ca8fc10da64fda1a3cef31dca09fc77a423186ea1884203823104660d1ca2c42318c424ecc0f0929728b2034c20f8bdd26fe37041185297991a32e42118707046149ee1ba8621080e03ec1ed837702ea49ec06492e70466516412693951f824fec13f806127ea023293dc375080e0f6c1bb8177082a1884118823328b24a5c88c86631ec250149f842318c42512c9d981e11956515ca2c80d301a203341184233991a32e421182329b83101414a87c9102605dc9f14347849a49ea119ccb917da4dbc8d98d9a846308741268bdd12f630ac6e08405052a08c411987c910261fcc1a2834727ca0bcc3cb86970bfd0dd631084070c7609141ba8013001e0104a29945ca7f34fe47fd939504ea3b5aa2fc40728bb1e14228545b8efe4ebaa2cd2771a1a301c3e484272172484aa2bd3b301a64dfc5ee84050f9e02b4a2ac2950fe20ad2a29c42d289d51469fc8ed71faa09d47fd544f83be15840da544b86360c8461b52a390a214aa94ed0db087d115e28985bf08ad497e92f81c88ce716a4a25466f99e23264339929d0cde) (q (ReplayFast.packedGroup 6 0x30aaa29c0e70f7d4d561899354a5370b54025929aa6ab0a5417941c1867e055c1b2945304ce07021b2c33f07fa055c9f6935506c9514e214818f29011e4e20287cb217a1e343c980a328a50b1e163945e90d7174c216886aa903486c9f642e9a172202c409820505d20e4aa3fc33f28c14d768c2925d03f14d169a2935ca8c71084a3154038b6207fa9f2c0612806022a377c6ef07dd4d9ea3893e4a68b4d149b3547d877a3f92a3dc0bd28f305bc0fc42c78f62102ca1e84350baa44c4a0a87bf018e079c3a986ef07de027c16381f9061e0732a3bc2811da951d67a58ed501fa3d7aa39c041011151c6010801b01f11bbe0a386ef06a14aae19f842125553b2621187151d9245ac9484b6b83c2078c5b550c3a1861e92a37c3f90742389486788bea50f1c1c943546d833205729b9c5cf26e551ae1ed838c82f716c420880bd02f551a6126917d1fc5519e216921ca837108c7645213884e484a9d1c15728351d961178fd08383108c2e0818f03820822329c22f1f85193e32786530ec915ee464857b274551961fc875ca08b45ec822802aa29f19848a7530582b64c12a31c7d9101e275aa30c29507f61faaa2fc40b2419275e19f83a513ad200e3eb880306d151761d091b8a1e30ff487893c0a8b746cc89354598046007407c5457874a0e5aa29c68505a549a620f9268a89738a420f833f0fa14e561fe8157272a38a2378c6f10a360d429e2c327085610249e2538f88524e3aa24c33f06cd47862c091e0a4f3107493c451d8a3a1bca7a6cf4d1ff204347f2543b8e6650ea995c33f265550ee39f86f2a6570e849955115a172232488a52758dfe169c0ad9274a8630e941b24ec98b7a3b223afc6850dea1d7aa0dc15b178950269e090e91c4950161d7929d1c515006180912ea1e3058487853f9832a0572970c417083a34323fdd2e10ff54fd60b08f44a7e316fc6a546598cb218628b6c3d1217d43463bd8770914322843e64301880a434204fc301013d0576211871522da1e920a8c15102ba1e5a9f7c41b08754fa620d8440a78f18dc9e353cf85a24f2e02393c98c62091a9e3c041048d4f1614e90e7119a1f5c88a50d18f9642f4868836121894f061fe85a902c207d28a3d1471cfd4b1e2d58161258d4efe41093bd882e10fa873c4050b561f2c85e90e6a22b10a488a53b3807e060274dc4211d35439e3c690e70eb94ea6140908ca457013c91553958f9a20141b252ab833216fc1cb92ab04114dfe197842b089d4d5640287d8a68f4d1c66083ad19e14d1e1d183a7199143c68788368a683004c00d8088a4ef008c00a80bea4a751247fd51f7808e01141bb51dd820a3b527ffc1591d7d3ff66df91dd01813c2e00781829b930dec02583789b7f006400780c09b371704214820892ef10a46df491d807a47da118c4291b35025e1189105012d1886785804106ed11fe0b8838d25b9025e67f8231228a025c4bb8ffd24a6188460f817d073e08c416d8353084234646e4881f1042208c85c88c9217a1f1c48e818f27da11fc0e3491d880624744908b4f16ae169c3ae875b1b9a4b8c34486870dee1c4c43e4621846218848a28ffea4a70ee404b4ffd92ee025c1cf86211ffa313467892772662451e86d8dc89ffb025c4bb83b9046218849a391450c423ffc2018ffd1856303c9bf90db0ee53ff68a384211ffa4fb46a1514788062ce45748b5726821dca7ffd25317b925de1db809792ee025a7fec7d721721f2c40f8e7f15d22ec41d48dc89d73465c8a34977a28a08c204bc621012e4d5475c8c0712f625dc5ee8c2b181e2bec20183230ee60ea44108fe520061f2c85e86c10d9a1b4c9bf8fff1ffa3fec0be86890d0e190c61193cb0b4e2224731875aa4a7108462b9253161631d41fc938f887e42ec9f64eb98c424d549a3809727063f9475c823105b64e0c80186c10d9a1b4c7ff8ffd1ff61a1c32193cb110e153c34c5383a79233c41d58b38a6ab08c4203936ea45f0eac7ca4eb9989a03ec5858eb9245d025e9aa80971a314d569aa840f04624dbe215832f089906ce0ef8571007a06cc04653558c424dbc04b8c5719e2303c6938bb108424d529b7d36f04620cbc859536f8462188420a842b012e315c6788c0f1a4e2ec49aac5c11cfe1f2485c8209033215846914ef984e63be29a3c3250642315a9a2c195031e309a96fc69301920c2a94ad2e506154a4e0bc823f06f949e69d3876885470a8c96f52458452089c184521ba5560e4a7abd2e30852170493c4f0b86ee4ce41224ec98e2a1daa1c7c4230b8237341c782089d5f1d5490d466f808a011c1be45919dbe3b4c1348ed085e3161426a92b684633abc07d862106763abc33782f10ec21884118944b06a603ec23f8ed50b22024223fc0fb0b224f1a04fc09f24890bc61788eaf01f61884118944b252a0cec7f9873508fd3ae603b8b0a85e31884a258eaf0cde4a4c64c8c5719e2349c60793b3052a100c178466f8c4203ec04b833b0cdd3abe1db82309ac33abc75c80fd020a3d5a0f2c1e5068a204a458c6a709e511fe6558cff1a8608c431088b1276611fc201934500ee0a5407d833b073e4d1c21d881f104a23243f9880b0fce4fa40488d6128363c2c4099119071e01bc7645347849a0e7c07d943128120244a0d5345873e2ce45ab843b103e23249e2447fa76622c41cf80fb18ea) (ReplayFast.packedGroup 6 0x49cc8fb446f844a45221b9c079038d085656394bc81df03bc3a68d8706561b4c39840ef8f0a361c23780ef077208543a4940b09f21b2c2b0873f06e64384a3b437382e238bc0ef834b06e5502e07783b9042a1d24a6b421581de0ee43a480f70e6103be3c28d8708de175c3a682150e92536427186cb09be168ca0585730e661cfc3d38239295e03d407790e1299611a401481ab0aa552be06494af295553663a68749042a535e23780c90eee168ca058ac71dba0a1c80b42158e9a03dc10a86d10e6153568889450842b03dc2e9874d1b0e0ab410a8731a5ce514210ac0f301da19b4398873d0d8a1e9c11c94cb042945d68ba8283050e39b2778d3810885139e2738ef0a1c31034077829d21c20b4402380bea9a70fdc0fb54d184520b42a50c5a11a29316e62d940b24a7528419292528ee70fe43b954cf8c6e1a42a64c7490db95276431871898b716eca5285df10da4c3c68d4ac7958e316a6c3c5a30f0a03243a68d870dae1b44a64949d2815532607b9055952e502a6c3c74d0b461e14064877729921d2482a86dd2816462416684e91b0d53363379172a99311bc3a687850ba603dc07680f3055a0cec54b94c90dba1e648888ef0a9931cf4a6492e929954b6e76a8fed04ea3f4a55ec011152e4b6c55e549f8b7244d2a1ac79922211a0e33686710e7a1b149ac822b07c61a0a96cc6850059068628d81a0a20f29a4545943508022b4c96c8abe96df441c5ba831d16dd441e19183171709316e53d94cd15a52b1e27d8c13299a34ba089ced51fda441c08984a7158d044e2f088730f720454089807b18b5044e2f088730f72045403d81131769361e6c3949f181653362148626a993448c7f3c0c309d23f9c7f58ed509562b1a99bd3370aa552f67fc901705123b72a20c32528173f94a058ed48c7320d423c878f0c720df2a1aca83157d147e28f847aa5b316e420e9134a4c310749fb489995222a8418a8ac4890316942d08bba88df140c23786750e9a1cfc266889924c21b3416b92470902180496c8346a7ff16e420e936587f244d216bc04f05ad498620686dd0c6a51049239364913311bc2818675099a1cfc3a687851c2a0df4026889920ab0cec779c2fb28a1361e5409313158911be23786d31de60cac8f48d86842b1034076934b0e420dec0c1851d042a060c1ee802728453d3e36994509de71e1423786d306760bec6c3c74d28a1217e2dc885e8a3f103c0bc804903f111be2b8846e89d33d3c82a44e7a86a139c13782851de5139ea1a8ef504d63c52237c78508dd12de1a5926088df12dc246848f09d2139c23285030192175c33a86dd0d0a00b428f874d0e661cfc9ff8d8708de43e48a453ff84560f6c1f1834d25d64cd495e94bc9b0f3b941bc837b0e421a3411281830a3a186244cc8990db9147e24680130e9a1cfc9ff8dc907b210342d9859d0a3e180c6c353ff802616cc930c3e7069a4ffa25bc571081e1234036846501921ddca6484b70f0a1d3439f94cb013603b407791e91de207fca55859f24c1532e207934b06f60de41129380a9931d34a63c73f25d149862dd86270bba10a4210886d1a16498459a54c187f24ceaa5ec0c30b465304605922707f23d2c7f58ed5021652f2a62c83506f9530e0618fed1e963fac76a84af02162b1aa60c5bb0c4e4c4c21285dd192e2c4c930886ca3cb18dc8f241a1869606823ccc6010f31459e16982d122ce0f8c8fb54ad9ebe040c0838edca8ef178443c882910da42e40648011277251dca558c0b1fda3b5414483bea8ef16ec105841b2959494e538831f294132469298fc4957b3f0ca3b8fec8023004400780f895332a64192831b19212a6655e8319153144ae2e8915f086a44ac898462187b60f443105361808a4d82976c31525d952fe01f9361011d52a601f837ea9273f4c7e182671da936aea4994a88a8b040c07f8eac846f135c2a284951b5608daa5ed18314f5529e0cc9170a623019c8eec04101191f563ea82089ebf3d7c8ee8feaa2e316ec9888208a07701049dc503986de45c2775cc4515624c6c5cf43479dd640ec81c826905020d1a81dceeb051209cc1a350399dd209d481c4eeb9dd640ec132827d068d40ee82e82671e293bae826903b04e23baaa44c17502ce45ea16bc40d0092013416b5227a94e52227a7d2271e9e042476e5227821a043c75650559fd6489c76a4ef1a97a414c82a82891de152f6a5e8f0304e63beaa5ec27504e241aaa4ed49d064a527e989949ea97709947e154b39d362ac254bd4b3152d52e620781e7269b438c9a683eea96f0b9c1718fdea9132f545f1831714f12a5ea448c3106422a5aa5ac3bf29670c9454153f787f24fdc9e154afa95e189aa58c07b022952be98994ad884a108464154aba95a0c94a5554ad94e60c6453c54ab86362f8aa54cbe306262f52a53d4a7179e0c7453854a7862a0c8c53954a58b76106ca51c5df0faa082aa50cbd5064229e2a4fc31f14e1184620781e70c220a94757549d9816189c2108ceca9370e9c5f05499884a189aa4bc4fb19394a4620f9290a92b142c05d8136a9270c6418f8bcea62716ec20d9312a923164c27b548f90aa1782541c319063e2a0aa46c31d06462bfaa45c5b70a7546d600c91b4a9130c6c1898a88a90f16c470f5485a78246cc74d548381ce4c82174c42503c60ba2a40c41d0836))))) (q (q (q (ReplayFast.packedGroup 6 0x1d3497487330e921cc42b985cb1c32509420789f50f4e02d411d875929960a848e9806f0ccd1cc62e5840f05e208cc27b40bf8bba21bc85e9465157d001e2d18749017e1b74342873f0e6603bc90a935b09e21194003878501b21d343bb873109262adc20689f525792ade2d19295220d1cc639884050eba231442a85dd1b2616e456c466f8836356a05fc0070f0a077c27c85e110da42e443786cb0e9a1cfc3a480ef0eee2adc2ab80bf06da178443787cb10da42e45288a6914f62afc1fc8d970ce62ad205fc5cb1c3249dc061866f017e459c11d92bf265d2ade3e58baf14a229ec55f8d970836356c55b4baf86da028c3c68bae83bf1d343a480ef0ae215840ef84f10697220c27341df8ac21d3439f87850e92001c077877709f21b2c2d181de83e70c6488e41df83e643340b88e2f1eea077c1a58071036907ce2f08879105221bc3e58e37081a07cc3988a6d9bba1e341f190b48e6329b45378a6327fa296a0f9c40d06da028c39880190042513c0a681f3175f51045cf8bb3175e4ff45b04e3781860db453d8abf07f2460ca60831f074e2a1a62dc0d32741040e6b0810301fe041c7594a9988ca395424a90a69407163c2cc84f293bf1b4435c84f08fab043c0868ea88b17162ca48469d80e212622a2c7d50bbd134e3328618896f31149fe8c54892316ec3e487cb217221bc10581070bbd0db6a3a85451d6e042479f4233a1f251420b6c4290f8503667af94ad1d6e043c7b1400781de174c269840d000e1ad435f86a30d3a1b04563816d0e9a1cfc399856b0aae1e9c06c823b219213bc9ad84670c3105b61b680070d82134c20686b5158e1afc35c85d301de175c3a6816d219213bc31c84670e7e1ccc31f935b1cbd05b6360840d0d6a2b1c23282330f4e12dc11d816d1cbe50942b9436d8ace001c36086bf0d721ad4269874d0e7e1ccc2b88c5b0f4e08e411d840d158e119424884b71cbe0db428e81830056458c05a82d4896f103456387a706f608ec7f3416d839e478a003c4d3081a174c07785d71c321cfc3a4874d0e6627d400386cd0dae13cc278859309aa4d6c0b684b70eb2155c8ba8ee68eb30b5c2b9863f257d12de2789429096218fc150400789a6103439f874d13ea174c0778e190bae41b400386cb0d1e13cc27884d5257e05b406c857282db10344fa85d327324d3a003c0ef0ba6134c836840d0e7e1d344fa87330e9238643d3823b000e15ac2ab80d909ee164c773935b02da0a84a17866681b345d41bd83db069647da003c0ef0ba6134c836873f0e9a1e9c41a823b0e921b74727840d13ea1ccc3c28e1904061ddc2eb85a3096e13dc2c9935b054219043ac89df000e03641428efc81b33c3c24f8f10800f3c0c79c8f371e6a3af478e8f331e4a0b9c37286230cee116c02d864d1136228c45587b3000e03624efc9df050e0a24256906493bf277c1419075094241da4efd087094242223acca991df63dc43ac8f031e0e3c1477f91b71c6d1d66144907b210241d483e907720fe1b9422d86250cee369c41c88ab1336277c50187590832527a25bc40d13ea174c70c81e909ae4afc2b991610b6612dc8f181cf06f541b6206873f0e9a27d43a48e190a0650a427986dd257a164c1a6943a9df741ac8368efb20de41948338e37234e369a95fd42509260a8231fc7050c7d0b5e16b847a8c7f08ec31f42a18c320a84a115167881a459a940c5b9226d49ce1fb9136a3ef4afc1084ee78b261614773517582da01c48f14efd9dfa127c77f4ee7a98a14ca341c601093105b60bb816d0362478a269c0ef0ba61a0c35a86cb09e6134c27886cd0d8a4a5c348929521f218dc773468381de174c8ba8682a3bf10040fa5175a52e45b6882833aa2cb4a04469483f907e177a82ac31d064630e2341c6830e9a1b443c2910520a9458671783db217d1a0e3c2874d01de45948b0868323be502a341c5d322da1a0a8b0c74d01de174c20791610d0719c439e86b926b238641a68682a2cb1d3433a91618dba477c8a0d2a909cd43861ed83d106f13f9e1a68e5e9dcf2a5c7734f018b722b4a779d133077d03de0108013018103be07786c10e9a03da62dc4cd0e7e491c3d34ac7844a534210ac40d05a2459416a40f78d7203d618284e681df03bc07a82150dae1b2c07b817d21c12af68ba8f0081ef03d410a86d70e9a1b44365840d01ee450403584e6842b03bc07a80f70e9a03243bb8abd02fa2b1c36285a304292b1e19590e0957b1e1407780f70eee2af436286cd0b4603242b38ac728ed2af6077874d01ee168ca6486d301921ddc10ac5670429138e232817f8b1e166427640f581ee1d34064877701ea13e436b84e30da2137c26c87850b46316a07ac74d02fe03d43698ef281eb03bc3a6817f01ea1c1c7f391df0f322af4890863722913f9e383866d0ce22af69af83db07a24d620bfc785067603bc07b878502fa00440bf86c5157905fe36e86750ce211f454b8fe68227101c8b040f78e9a03bc2e980f701e61c1c089817f0c1a0ab436894d482ff10348fb837906fa08ac0bf92eaa3ef103407980ed044a08e48bd934b26ed044e077878501ee47dc27c85030dae1b442d1817d01922a5c08951f781de1e1407980f723ee0cec3c2817d24e6502e54b94c2a4e71e143368a9722223f9c41a9492a3ef159c0774d8789f62ed2398c0bf0472) (ReplayFast.packedGroup 6 0x1b1c00b82d50489097e75b826d1bad01463638051090616642c784c923ea1aec06e903b09ed08ee2c784830d76221206ec3eb07b208ea028c7491b05008606e80212456126c91f91af04bd008601080511bd635642508de484bf0f641f387071c21037606e8df482a339e46b8849f1ad9037602880211bd6129c6ac402180a2126c1f583d9008200840a893c9048248ac123863701ba3a4473e852d012208ee093812b05a903760a8922b00824f24010806500a2126c06e825f0a92049c0488de5093e395c0ee823a84bf01440a8922b00824f2406e802100ca04ac12f849f1be9097e24d8e811c5646b41398e6482a30084030858f00a216640a884ee81bb39f406e415180a2126c1f583d902a20244093812b1bd6125c24f8de51c2a097c16a449780a20084030801f0b1e1d5c2cc8755044a125c6fa4151804201842c7801f00a21d5c2cc8755044a05443f18e91092f18c424b86188fc70084028852d80ca38b413981dd1ccd0546010806502a2127c3f1839f04e60f641f38e2b03b214b23f1c3d907ce07740ec8e650a5b14b41bd415182a21f8c6fa48858b3213da3f1c02100c201442cc858f1b71054601080610b1e01442cc81511bea125e32b84f6847738d41358e6c82a30f841f5802100c201941838081003e1d5c3aa82250c3218c411d8e5721662a5a010c04100a2008430282470936023c1ec83e702a21d0c6fa8497093e37aa24bc4631bc90376740849d1d39008624d8041011e0f641f38021092e48aa010c49b008202343f18021011e0f641f38225238e077406e92b3071a090206ec0410936023c028859907d602343f1888503ba028408f80dd25ce22bc6f2849d1bd522be7298e6904d638c2442cd9f024202823f1c04109360f9c2ca822507be00aa2a4c3eb07b20904123863705a90f7e8d191c70295014602883df1bc9125e296815087db38d41368e5684af1c6433b8885115d014623287570eaa08940288619092e08943aa875708ca014430c865d0c82163c2c3859907da453c2699141095212b430f845b0936095c6ba8d5f1b0235f426f8d5105de152410f86cf1af619dc34c889b11561b946bf82730e8e35a2330c6d71b0515261378d6484af089423283eb07ce16540209311048a468c8e3814b00564acc06f4151a38e07741bd4051a28212a4256849b00a235d40208067011e077487c8e6904e638c2028c63b0c6e187c22d84df02a20144038807300ce35546af8d7b1afe354432484dd1afa19dc17782570cc2360212bc21f0dca0e442ff87e304ad054630084df0c7618dc30f845b08d60f642c38595093213748b080410096011c11f8d7b1afe35446be8d530a6608046a78ad90a92190c33b8525012a35546c08bbb19ae281c02c86e502a217fa8b0c60109be18dc24c8d59034311941f5859907b2089498884bd011e04ac05082d50056068412051418cb237d2746c3eb0b320f9c2ca8121024e028401594bf2346052a32cc2250c621962330c7550ea6198474651298066450a269c7570eaa1194269510780964902868c49f08e519663ab875508ca196285ac0470586429e08d9172a11305040e781b09d1b15243944e79894e12b473c4e7d9cfa128c2548e789cfb3a3424f8e7c9d0b3a4474084a11af1187630f861d1d09420603291dca0fb1e141db937e8913102c0fc4001893a1894244800108e141ee1b89184a0ef164414082751f810ba620d83f3067e10ec174881ea0eb36cc89993bca0df056445086728787102419a845285eb11041e182f4a0db106c2dd91369fcf209c7bac85510fd3dc621790d09ebf172421691309c67063c89c83a51c653d3e28581328fc300dc3f091c89e7f3f147ea82671dad3ce69be90aa9e6f10742de92ef0ee53cd63e5942a9e6716e48b292ba9e2308bc1d890429e17102ca014f07a77213da41fc5b9107d3c1600d8f0a9e0710b49b94eff831e10848b84efda85646cc1044efb867e4fe23b7c4330edd3b9e71286ff25813af61fe81f49d6f01ac88f4eb3884e217a754c25b223218049264e4f8842481248ec125123938de205943c999b168c9a8451d881233321f4c3fd26510d3e1a7851c87af0fa4016868507ae0b526b3c4231acd365e2e0930e8be312742f842d980d20b625fec1e706e2507c81c40f58e9a03d235cc42319050a8e1fb82a285e3039c09a40f585e21b0435c80ef0a1603d409a4baf8b7244a42ee4ad98a961a72178c2f10da6514407782f115b20cc49734ad981de0bc4198850b09e247a47a74ab7883a106420b8c8e95331814309869093eb100c3ad42f185e21b14077850b026e0b348c447a7880207da3acc3f923051cc65fe87a5182100be01785dc8ccf27fc4e38a0527fa258a247c17504720dda178c0ef0a165322151d29d03ed06860b381a0846716e42dd85b71851077e2d185dc81df03bc00386c10dae13c43a686d30465001e00386b90e9a1aac8a040bf81a65262003c73f0e9a001c20789f525d205f43c281df0e661d2407785d70b460a8c27891e1242a1b7406c84651cb24d6c3428169153215cc24792bd05e213cc2da80be85471cfc3a68007081e27d4974817d0f0a077c3a480ef0bae13e428186cb0bc215cc43c85cb1052386433381ff06da16147ba92ff0eb2532c55f8a5105460ecca5a466781de175c0ef800702fa140c2b986cb0e7e)) (q (ReplayFast.packedGroup 6 0x38fc03385870b2a12e48e38dbd0a6647c2239c06704de09cc9118e4887cf077404743df9c7609bc72e423b8c3608ec6eb42838d82391211dc64900fe008411d920f228508ee01c803700ce12e48e39311024a36220d0c0dd08ca01fc01087570eaa08946bc8d7d1ada197430c863b1afe06846a7823b240e222444590fb109a11cc6a982831abe09bc6b282c3230a0dc41398d68850701cc45983051aca354408384fe847735e432486451abe360403991128343186c901883121f6224c444866b0bea19243458d5f056201cc4598d6481bb01fc01081a11af235b432180dd1aca0a0c6a7823b24050a0e03f869309f242d450140dd80fe1a4c34280dc84bf09bc71541a180fe1a4c27c81a10c02097c25c80670b324c4424c811f1ca908ee87d823a84bf1a4c34284f90db906860d08041048a0a9c321861b004246ec27a823b9112481a0d0c6850342395c033804108ca0fac1f38595044a12e41ef93110056049406f41a18d2601fc06ec4f906221b7203fc001004237bc03f868503420a0c06e8e911d0235e4312823b097a196c24540dd8cb235c426491f50d76037412f8e94850706846f78001096a3a44141874b1d310a0e0008e670daa0a0c72844b58cb237d40d0c1a1096a37ba26ec063245912d60008deb091713746fe41a19bde19a40d0848b096a2af46f781a1096a122c33082891bbd12d610a848b0c8601fc33b861b004212d4444888721f6153c6ed87470cae17c46b68d7f08da11cc6a7852d1aa5195e8de91e88be31d1c87d807f0c36008413a8e2b1c7e11b42398d911b7a14b6161907a896b01fc30d88ee8917000411d8e510dae3a6212fc0410d2616642c78f06847707446ed41a19bde01fc34282150476010403384b52622048406e81a10d06091211dc215050e09bc87c8d5e842b00046f5407f800201fc74986cb1d3101fe11284650cb201fc74f86370d9e134c72b8e3504da35e40208067096a4c44746824680ff08ec03f41d1896a04ac988407f87d60f8403f8ddb04de375a03fc7df23d101463ab94ce8003122c01087570eaa089410a80010c62000e32b81d10c31000610a805104be0004166861d1b461f8c4158d848003097c10a807f004214b4360883d1d3e395c6d180011b6a0c1471a826d04d635e43f08e6c8003189402d810709fe17c44258849000613d487d914b0f5a000406b85f506261a2a41ec2150a5a1b0412f8051090616642c784ef10570c143c5882b1c420a1c1428d5f0fc2389a415c27504de09cc6b28e490fc3018408c81dd28e51e2e6ca826f1b2114b612f821500a2120c2cc858f0dc614b43f087e3105642d46c8827504e6353c3c58d9890570fac1f08dad1b0a09d413982c31aa236bc8c2812517fa030a3f1c4830b32163c6ce47e1890616642c78da3008e0b0c85384ee84bf085403f8051090600842cc858f0fc214b412f8e9f1c6a189402f846c84bf01fc010825e8fc301fc10a80210d6a3a9412fc6470c3e35da12cc05b0202391a0e8c67513f901fe028848303a23a0403f825f1d0501fe03f8215890601440bf407f84b21a140e88e810c621d5c1f5875507b2089432b8619002e091403f86bd05a901fe0e88e810c6208943aa87570cae186400b8247048a0c14715807f07d6161c8778e4d04da35b408c9473219a085212cc0510906166489e41d18042191c0e88db10a9220f444682591c9a18749038e828c3b1d5c31b82c50d2109660108285050e39946b684550c3a19aa0e8c64700421f847268285050e09bc7328d6d1c560104030845522261874744866b110e452c242882b0a6a372c0e9825903a11f8602884830fc6399413987e08fc70144241878b1ada09d43f0ce2b060a05fa3c5c04103ba21922a4c05b239914b618284ee891701446f7446d806e11c212fc6b302fd076e444888721f6452c00041d585f645f2028c25f03aa014470387331ce60a2413982851b02390426390810256376a0eac0510e763802028c1d50a92194402880210e8e131c245852d1af235fc30f866b1112221c87d914b21a220ac6a98d5503b6441c290846c8a5b152424580510a5a1d34752452d80ae1944010861f0f1623ba245c74d1d1507562a48de50e8e194402880210fc214b40ea848b0c3e1f8c2909107110a35fc4778887229622ba477c0210cd522be3288da6910b187c32885250cd6221c8a58da71aa51f8e245865108db008430f866b111243ec236448b80a21f840ea852d0e8e194422e80210b0e16547518d790c521b943f1882d2296122c29a8885115e14cc24b86010c6e47ac74f8e35043e21ec33b8ea10d7e3a92457cb3f0ae601dc2888ac8910b148429291071b851f8e314802108e6446c6e18521220d1f866fa80210ca2187c3358887229620ac6e3465b8fc2368a2a4c25f0a92014430f865100421f8c144866b110e452c415865b0cc22af23f1ce750c3e008436586d70d7e39bc7248abd1ce21f8413784c71b32389c09390808cb714b46e345499cca3a2c0288e810dae0a14726452d8082131c8d14497809648e212fc0511be908ee3678df8824704ac04840518cea014409186d50da219b431880210eae1d541ec83e1044a186424b88ef279601dc48a83b9089e278c1928e6082470fac11d81230d760f8408e84970cb60c24028825f1bb5125e318875707d61d541ec82250c32) (ReplayFast.packedGroup 6 0x3d5a141c0e50505266621386ab133126f605181328f03127c79d41c58a720712199c3330f0125be20c84408f0310243c04949810e04d249dd30b213105460a88e84891724dc245894e9263100415881f682db28c40b6896e925b16e42dd898087d700041f583d9064e0b42491c5a10bb9241648292e312512456205844c91f719bc85d933a8b3316642328463200e403c24f901691df168c77f45398a7227440c8895a91bb16941fb906c915f168c1fc906c87db0fb42f0445988c611648064853885e214a451c037126122362d285a1128d222e01b88dc910f00dc496484d88ca118c4268f2b093e22162538f1a90a71dec40e40f98eee03e2426c46508c6423c2a7909c81f3174407c45dba42e176a425c67302b2497a07cd2f508ca007c233802501f108ee899843e81f31a9c27b823b0f5203e2187c435061d08ee285823a9093056c719483d832a41ba419c3ab045e0cfc9ca423b88ca119c2e8823a8a574f04950852a90630ce493f482b8cea023a001c3db00051f8e2508ede8fc3411c81f826d1dd91f7e1fc92b08f670ffc86c8e248f5b433c71247aba1b607d23c5c3f927ad1d5e21692d68eab0ce4229445988ca405422c849f20491aee87a85e08cc3109c5d7465b9c0e381486b46599dc6099c7f14657a7f63cfa31dc86f217a3892314c3a7277918962dc92ba8c3b0c9c87945f5885a493a089c3b5022517c619c928a81af228c3d980d68bcf16042214545a3a214a229cc18f032a25d2296c5d11ee1122e2dc85df10da23243d28561129111d62dd84210a8911b60c88f76855b483c02f4283886242fa057c0af006e4ae42d7856d1275049e2e282ac815f1194057403788ca122c01b80af815e0a0c0938de9093a0852141c4651bd6127c24e84591be9049e2968595042902be2318de5201a378c29640378916126c3068465003e118c2f38459006e401480484a71db202bc0ee8ff504e644847eb40af803e005c04740378916179c22c849b003e14e4250849f202e3b7c2f88ffb006e028c093878d23821f2c3e98f8110de231c2f090c506c211b201bc48b0a72127c2f384590936128476f85f11ff600a400f8017004a3d4401b80af238248d40458f811f3606dc09c861d05060c044198474815f122c2f384590a72127c7a884a11dbe409480b812b1fda02bc15885f4815f122c29c849f0bce11642508edf202e04847b2812b1fda3d4401b8029003e005c01280af0f5620c423a861d90de17848bb4475a17a0a0c862862908e917d6365901e8be3007c00b83e68a73122c24d84650bce403c22c9011202a12b476d8465003e005c3a68ff7011a04ac1428fe888b3119422c900f0da2405222cc5f10936116400f801709421d2480e8ee30e6e1d0c3a790352066400c31486e50d761b1c046808f234640bc8158121036e3e847b68059071214e400445f188c6403436890068bcf122c2ca87490b3311942318599200a128c8044599893a12a4808459588ca118c806849d2029153e2568f2287bf0f7ca1544ff8442088c3f544b5880e41f2245c4ff096a153c24589fd03de16542cc8f7f0ae250fa2ccca2b02b215c44914595896a153c27f8a2b281211b428289fc8a9f122c10ac2151bda37bc296901c89ff159c4fe44bd8a0a134a25ac48b0bc212f44fe886f050612d225ec9fd0a06122c2319006891727f420285ab091612f42af856d0ae2159c51b89231456144c27f452d8bd6179c86b44d388ca119c2e984d289ff19cc0ac87cd10a614a2269c0e709dd12f62d584bd10de157c1f644bd8f9612f425a44c9880e114a25ecdd50ae2246a245c9fd091612d62b38a0c891727f42d5828310de15b42af8a1d07db0fb42ee4473883a10fa238c3b3087d11b647d809713790fb62dc85b70b6a13e42328467047628f21efd0e91b1d0a0e3e590bd28561494862425f8dea05349ce423b8d4e13b210ac5ed1c0a17b42f285e91c0e435a0ebd3031b1d068629284748217480c254920e820b01940eb40dd8816201a03fc40b1bed017e312846c8077127402f803a80a3130c41a4021880a43746c740038e0e0dea000c0010006159c9234003906a000610a90f90002085432c800307da09d46eb40038006085432c800100fe00840288e81006618942388831109a13fc10a8659000201fc082810b1b6a42d46d140518002014413a8e2a80a301fc0018001004244a487d888904ea481c32182831c75000e10a86590002014474f800304ea38e2001c051042a037475380731166000a06ec00300a201fc10a80dd1c7247a434984f905f5037602882150cb23a7c13a800080a31874001c003042a196400082251cae396c13a863709a63882001c2150cb211940008755044a0a1c1368e9f1c6a014433292bc800301fc27c8021044a0004318865902fe1d5c3aa8002800300046f580dd034208ec6fc84650eae1d5411286370c3a134c30c865d07bd08ee112823b1d0618dc30e84d304be393211dc0210c8601fc30f866b111243ec90182251bf20b3431b861d09a61e2a0d0c0dd08ca00843ab83eb0eaa0f841128e9f1af218dc30e84d30c32395c71a865d1d420c2417284b91939037606e81a11bea379403f806709f208ec8f4847311660bee17d8a0288e708ec03f868509f21b7435591e88477010423280210eae1d54112823b07be197430c863b08e6))) (q (q (ReplayFast.packedGroup 6 0x1c4b5401782da007c0578a1d002e08544368007083a42e4496811c842b02bc50e8007125a077a0e2c323215d05b60578a1d003e001c0b68465038a13e427d88e30b4613c40649312838b001c0e288e3002e02bc50e8613003d07160578a1d003e005c2f0886d119242e420e8007125a078c10588f72426032c10a85a103890856093856b0ac2256a0e2c1270ac2285400b80af143a007c00381270ac210742f0886d11922344312864b125a144c90c81518cfa1a6440a889a823b07141054017824e001c4c08561147a02bc50e801f083615ac51885a122e206644ee4007800e15ac093400781f224cc0b6846708ca174c27684f9024e44142698561000e22344a7801f156e049c44588a309160c749394007824e02bc50e80f90ac2168c1f6886d10de232485e857102a211643a6873f0e921664003853312b638944db87a51359001e36b80af143a049c00b90cd25ba38bc2c083db217e44c408e9235000d054609380f90ac227fc50287a5138d049e0a88a1d042a054450e816d024d05460a8801f803e27aa0a8c8db02a203e448089290b460c94270859491b7054420e861311b6168c443c3f9109b36cc238c879105211c2309c3250c1b168c9ff459582da119423385948c0b16946d991330a3916562ee85e10b6a13e42764531a41221ba25ec3f3075e10fa231d31323060b9c5d742838b9e0a0a0a8c15108b21d24285859882a324cc00f815113c612f400f80f913ee2584214816d08ca141427885a30192189a0a8c4d308c6258c0a880c90b464c4a231c16d08ca118c282916e88c7168c0b686130c0a1194231850509e214c470f86910cea133408f86dc8a6311940b6850509e20324989888689a7142c269412789f2049a22cc59508b114761fb847282430324090424988560c9c87541c5819205460b6846500510486a5b8f72804b10b41e1401f803e4a34012403781760b3a00fc0250f0a0cd407c816d08ca007c00b8467024214740a8808f038a00dc27685cb0b2a199a01bc01f0c1a00943c28335006e4444798907904da41820e2c50b0241054628786c2824300943c283350126007c00b80890c1a00943c28335006e444430283b7048e510c3a793db120a0a1c8284037804a05b4306842b053a4cd2014c50b09e1009601b878502da184c3028691004a0ce427186da804b1e1405780f9024221340a88017004a0304014896b144628742d184f90b76177c436846508ce140c0e28d968053102c01480170eae061c24441c58b9615ca090c1e7024216c486b8975240205f400b8605049205340578a1d0b4616d4426815109f200a400f886b0b9606c42ef886d10e242e43e38531038a246a4bac5b10816009495b46598852356a29cd3db04ce0a0483144ef8cb23f420e2c4ef0a7207147ce835f1f2122de144827f1ddd185645b861504ee09ec131905c8c2b18541328dc092b728c451287a5139d25563a49034909b21340a883bb0f0a4a2436a8605002e091400f8503011a46224a7c5b90b6e28f24a3c0e90615213628581508d8719d437041518c26181434880af143a253c0a886c302da1e144a34151929e05b4232801f002e118c0a88a99213e425c3c28947011a27f42508f2c89c71d3c049415189c6253c00f801713fa054419c808d1099138e342816d09c61e1436f44e3802e18141228fc7003e253c19c808d09c5253e0b686130c0a1a443c2934289c70cbc369911f1e62099c830415182da184c30293068243253c2718465002e118c4aa81210a064ee40a8412188ca118c090850f02a305444fe495587b20f8436886d508a5253e2c7816d1c31138e0b684e2928f0ce436f4943894612bc78c49378f0617ba0b6c16d126702bc50e49118b4e144c0ad8ee6920b09e4131827b1de9234697187690b7a25d230ad05304d241aa0b6c6ab0d2605b430a85b90b46176443688c90ed2109c211899689df255489c89ac85eb1e1406e416d82da0bd426986150d2625ac21485a3175d0bd647b86150b7205b4349846508ce1aac4d084270ed2234446988d50fee1f74414921312d6174c27780c9120a27ac18e82f4920b185435589a10d2616e4213876911a61f74909896b0ba61b0c0b68037081610b4898928508ca007c00b84630d7a48cc2664037806e250a361c8f709f627f232dd1b90cdd185607c8a2289c30ecc779416d81f213e435f816d0a061164502416d82da168c27c8693112226643e1416d82da1afc2d186c309f203e4349840709c21f0c20a845289c3185427089808c2b101c90644e18b76080c4ee85df10da42e44649139120a0ed4049416d8d861afc27c816d09c21164944857113c514ce4e08e251461138607c8a230b4613e4349889082db05b448d84f901f21a4c2d183f9112227041d78469087e106435589a888d3523c413416d89f203e434985a302da24a42dc91650ed2108c488416d806e168c0b689330a6626c20b6c6bf01f21a4c014801702da11a40c085b109c2196a299c6c30d7e13e407c869328be178443688c90a663bfc4c084230f8514ce4ee92e312b511a62d184f908d2253c3e18423126d11a627c846308d216c429985570dea480499183ff25061d6a0b6c5a30d861afc27c80f90d26181401480170c2a1c240c38a0d128e27bca2f816c941b056c37f8f8e94071aec1f447819e421e0479449d18192) (ReplayFast.packedGroup 6 0x168c9fb4163a4fe058a0d5c1ab070a0e1c7d7438587220e1482941aba0e20e147d841638356058c215842f085a1054303873d0c1e26444c289511306263c1ff833f03c617042d1824d0eb6111c45e88c910260b843b4460f88061cf430381ab02c610ac307899313460cfc11783a321da1132307c73d049a0c4c223c1ab02c6089c82d844720ae089c112860e8e7b06ac0b1842b044e08944c389ab132a0c4c1179049208e111c307c73d0c2911362d189f4835711340b1842b085e10543c2860f03c616ec0d589bf132227644d383ff052a0cfc3f587d7251244e449246178b76316a0d5c60f0f0a058c30b928908562654216801d004e06ac484818f1f41185e226860f0b761e142d18163085a105410d801d004e185c3b392e30dca192c34a87e10dfa4a240d5880d121a235c4238a15293920361ff8227067e203482d83911f6520360f18227044a0b9417090411f5a206c0c788c7120e0abc3ae47e18c1e1e1422685a313564a2477f890a8c2f183c3c288d30fba185c4d5928927da242a30bc9cb11a61f7446681e302c6105419f946125124fb4483460f82c610b44b3444d8c0e058c215842d082a263c4bc89d5134626e437f8a270f0a0a5419f83ff03c6204c3e49461101a11344a58e17123e063c1d2846f849a0e4a226c5ab1c524a2448f44498d261b7a0b1c16307b2114c22482798e9609e2224c16307b2113213cc22708dd058e3078163044e08948a4801d002a20aa0b1c8a502c61124944416382c609e4114822b07de08946e882af1bb1058e4528229003a009c1158617076a101c483898707de07a44a881ab02c5185e45292850892102c00a8027251206044978f868c1f09e430787e10126102c2038a09044e089430b87450b2128265dc9289125e08945044bb98dea00540138225251206045dc918713092ee61128f89055e3e32504cff3055e3f423f0c4530c1f089c114822b044a1f8430783ee8fc3112411382250cad185e3f0861720ae099c784491781ca0c1a13cc225044e452400a801d122e09e47e98a9904ce0eec33a808f1da909e61138015003a098c13b82791da63f541dd882a922f08941139149002a00747e08fcb1f8609b43628ed10cea4a240474709845208ac2048ac725b20fba30bc27904c63bda303c56f0c0e005401386171366158c38481871772245c0ad8a0897732ee47c14d658f0646426b0c227044a164683b85911fb6099c7e44d5f844e08947e88fe304d2098c81286d51fe535661d08793277d143628686c28fab1c543ea4d55883610744be4d53867e4b1a6a8c41d1a9f2ff471241c18762070266ac7eb1ad532761fe940497fb231c41484bc95b30054013822b044a0de41bb8707030524be4c2890702ae24ba54cca9915b12ee64d986ff14112b661138225157b3f147ea82631fc92a66113822529763f4a3eac33f28ad04261d092aa8207358408187d51d7604247a14a3d80d201c48ec4a37822a1eec2ef4a31812e2b2a515c30d248a2402450c8a1285528966c5820893ff006400789fe9447169c40b4a1d88360c749bd8c5a917710c445d4a15832245c2506c0e723c51ab621886ac940b0c5445f49ff8b9224cc070821293fb1eec08a49f781b6001a4f5c40b0b5e495c4f5844293df174c47bd0bf282a23da393c5b712451c9639387250c3127ae7af80451c390ae605682b92639278e1fc92ad088127761fb80ad273e1e9a4e7c5b90f3716843cd8e248f570fdc3d5851c938f053479a49c1a172178a4dbc41d0d5f0fcc2d594048d5b172445d8007226116a620e885e8a5716a40b0852a85971abc3568618857f0afc16583ee870b0e241c29058870f3ec41c38fa69363191c30f849f0cd513f625184fd22ae4732022c09b008a001a1c1d0bf033b0f440ff413d827a0e0c1a487c103390036a15800d0f1926b628985b70a790bf632f82fd04b5001e00390c080ff001c03f49a9800e3c0a4d0c0071de1266600394ca8543001c1504997800e4d2a4c0c007291125d6003934c92d7001ca5c4963800e4d824b0c007297d256e0039380929f001c8224933800e479a496c0072859095600382549253001c72f469b800e1a6a48dc00725d52416003917a9203001c9b144bf800e12fa47bc0071bed139600384e491c7001c95e469f800e1a7a46dc007264d234600391089197001c95948a3800e392a16cc00705b10be600382f8911b001c8b14619800e1862015c007005518b62e6862c86170cc41854501894614042a4402f8b4616e4017488b823607fa40ac3b30c0916662d38ee688cb010c23d417f8b3205fc232827f1bbd199e1d093bc86530ca404645999bea1d24703459587524e3a2a8c03f00c605040d88555030d14ce2018bd689c32ee466a94091a65119ea048c1488b3436c3b9417f88b2119c6ed8e070dae11640bf80011bae09a46e9445988b237d2245c12523590beea30882082ff122c703817f0d82376a0bfc48b1bb605fc17d91e889a716ac151448b88b237d4233c27b08cb00046e944598e96381a1cdc39b0aa213c21f6c41b07ee16940fb87cb09224dc210ad1592176484a0b6c49323a5049e00380b7119504767ca8ed703723dea07cc013232902be96d80af1dbe09b47ed40af850e09bc769401f875a0c7c1df400781f2001a00bc5812199001e0938571024e15840038667002e)) (q (ReplayFast.packedGroup 6 0x4167b58259203503f613d883b00823f3a02dc05321f23f82029c9552046014c7e7804104e6400402d901300ce0f9a02dc0312016014c7e78955204609bc7f881ed2052016c7a9805f105a452c1399001235a476c095864c80b725548118273200209bc2458ff080a72554134902280a3151c816403180623b8402884c520450146028803109863b82018c03100a646bc811405380620a0429792471f9d014601880512002014c7e7828104d23b840828fe080a718f424b405180620134144827f04e63b847e78fe10f5618f491f8177048d00c64aa902300b63fc4018900100a20a2413f82731dc23f3c7f080430c7a0914032832922f90146018900112aa408c26188de809f191c32490128063016c7f8895520463e146ff80511fc2239c77088fd00623f3c027863d21f20c1c877901300d601bc7a984a71ed63e7c17e80fd0372014a47ec0511fc2239c77089550502408a473c043098607748ea405192aa408c86f8955204609d40288ee091cb43e413a8fe08cbf0a0477046498c92190c7f0902d00e622ca326d01b0a923daa02dc955204619347e7804f0cbe016c7b58061098620ee14288e48cbf239c770464d92aa09ec811405b92aa408c02d827b1f9d016e4aa902311ce3b8447e806521f24484809865f00b640b441a849b239a20bc41d8f53113a0b34326902891fb2554811826f1fc1239e4aa82872045014e029902c91cb0f9c80048df85123b82463c25d205a190c800827f1f9e07b481484c30972131c80590132036076e0ed89b083ab07547b5419d842608442c0819c8fa7004c00781b08f5701048ea47939c4a2d9a3b8c1eb11960f5a3abc90707d11cf61fb91348c1f041c3b9450d8f06143215fc001057d06862038756807300e40d0454f8952153a2bdc3a51df5137601f84dc8a93128c2a4451f883e431a129c21f04a512fe20f838a888f107c2bd4445883e4e6a1f5d1b51ff909562e5825485af442c16b4379881e2682150c92905410d961d2836486ab0fcc995430980025062183c001246d0b8e0be851e85bb000481c427787724a1a12fc42113ad08ae115891a84931ddc25f423b8b9a1c943b841c588360712114d1a913ee1efa0ebc23b0bb904861e8898c805b1cf4124825f08120c445638229044a0b3c0eb80bb133e089c188802d085a516413b86b50242269a13bcfe305c63db20ebc3110452089420482cf01462b1c34281d7127d097e124873d04520894188825f158e0b4c85883f10822279c4d980a3062224fc265827708320c1c0f080a3044e08943c687c90fa6231c862835706be204c16e8fc084ef24fc112827684bf092439e89e706221a141148225061200dc49f825f03ae028c167840d04ee26ca12fc2290622089401b825e84ef09dc4ca425f883224fc1fb81e10d0a089c1128d8f004222f4462839f088a097ca1589b306aa0d7440982dd05c2410435a903c86130c6419288e684d70e7c897402d8d0a00b487182271bae381c17286b50f55092613589e70e7a089c124898507d61ad4703426b84d61cf2183c015003a009c01182a30b4a45da13bc3f71ab109ae1148311064a09dc30788fd07f209ac50088de84ef08a41128311006e09dc1fb893e84ef0c441128229006e111c13b892b0c1e35543c988211142255a13bc311044a08a401b86b104d608941888379129a4cec3c98820806f104401b426b844e0894188830706120f441cf826b04ee2b1c30a86c520811cf6113831102c626244b3831911ca260c223860f12a226441fc8309074e261a184c73d26750c1e113822906120c1c34989d093ab089c7f182251fa20b941778ff31eda047c1338ee2938f089c7f182251fa2098c7f949bf893213c24dcc33f28d926ae0908f73134f3da41728f5c8e131c240b149a38332115a4c9c41b28ba3a6a084c70b0211237686f8fe082030fdc20d85bb11ba110408093788c1f089c114860e931f089c1128f491e8d261621583270e1125f61fb8f3892f310749404967864a0c844c4494b883a10644d34925844e08947ef8fcd04d24082307c4330c1d243637e86f90bfd228620288a0920f1f2c47dc86f1b2523a63bb87b091430e9c21f44cb8ab6132a3d5c229045637ec6fe83ee8c0f0cdc099425f881a097a265c6070f560f442b784ca8f571eac3bc93ae89972b6400a8027045608942b1874709950dfe1bf874706ed1eae45086070f560e7c2b78ad9081a24fc11288e907660c7c48348e98b5649843b986f51042271c1be48a18f5615bc1d9892486f30e9c4ec425f845608941bc825f06ed1eae2b78607127e23a420686070f5624944508a3a8f5710743d548a193b20654450822b044a05340ac837f0e0e28b2474c027003a06c449f83f7142223a44a58d5511f624944c8896712f923ee21f881f11921e9448688fb12ad259e18f865a91d3259c20e83f70b5610fc40f88c90f4a261c4ee88e892cf27644c888fd082e451a4a5c5c90c0e24fc9339131156e0f4450f87ab87ee08ac11285ab101a4cf43d5492f8a2247122e3c5c725ed1cf640f90b911921cf248fc3a1122f0fe489f875a92170c7c89a49099a9e0f1c93a48d7867e49d2452c5bb227120ae2d193c2901b4f8c21f47e187ee4a74a26473d84624b7c971460f8d520c22223c227045210c448b43918b721da21c3c73b0f6107c605681f0870b) (q (ReplayFast.packedGroup 6 0x16f4420448b88c21174245453988c2117429c465f8f7e13ac895406580ca0dca326c53d037610fa2cec17f0b39192621a8242859b10443db80b5088602f4166464788b6118471286ff22a918662b1856d0ab61e0c30c448b8916492a31ec18b1419186622d845d202a40342f3c47b08f2003c341457982ca09722a4c3f7075e473c71445478d0a1b6229cc48b10b614f2272c7890785132e2e485af0bdd13162df81e308c2117c511885b0989131e9388842898b118422e81910a79072603b83b10391130e2e8877485bb0af416e44bf883a0a541fa8cd484e3423479d827120c5011e023802a8937126c84d84a12141126e25684a72125125e3c98b5c8917117c230881688ab38942cc88c50af2215449143e79fea3fec24f8ff687b301b444043c982ca049a1dfc5b90b7630921bcc3c905560aa49be81f686e30fe420d83a9097e44021b7c5af125d0dae35d8dd4865328c46694307882207fa181c4f912f10bf617e830315c6058459f430382ae056c5db42fd972a2c940ac8cce823304647a04015802a27ba17cc0150ee108ee00a823a845300541144045802a011217bc01513fd0b2e00a82ca85b3005439242cd802a1ab2160c01511ed0ab600a89ea824f00540934007802a001a03fc01500fd0a8600a89a8850f00541bc4285802a0a82140c015130109fe00a896284f700544b04279802a256a12ec015129d096600a893284ab00544964249802a0952123c0151251090e00a869a844f00544824225802a240210dc015049107b600a84e483b7005447141d5802a1a7a0e8c01511b506e600a88d0835b00544654183802a228a0bbc01505b1058e00a82f88217005430c402b802a00aa016c43304b5005600a8177021600b454c410b802a089c11281770c2a042c0d689e70306058a0d6c3d1002a0f6438489e683071b1456341778216005413c412b83f207ec1e881238b0244c2085c015138d00b618f802c820b1a9c37040fda27242ec854407387e6264a02dd0991276428c2568f30804f40941348fe2802b0054198899f004e005411382251fc63f444ea8269205e1af48124027804e005419b8331044e089436086cd0da603f4092898f124a3d6c4cf805b05de01cc7e040fd8da63582039c2b31315014675a82b31e7900ee29c93db208209d48284027802a047c113822500a1008e34992a4803b16ec50e4015803a1e1400a401d804600561128fd1044e3f8c00a801d09de357c134901d204a487c8bc901500764032011c0271432279c36b86d3044e089499988f30eee168c3698311043613ec07e8a1f083a1dcc93089e3103e188c46480730c4a1a1c00a821b044a008c4e580c111b24f9c7e482b31ea103f647984fb07f21ddc2d186d30622086c153832b1296278c22093f7103e287c039c8c90c4616e43b486250c9619dc8dd86e5111e13d443d888908be11843358df1108101963e38823077d009e01392c90995009e2b788f300ca25744898015003a009c2b6855b011627844f881ad00f250ca032c0650b5e1724283893680cb15bc47989391226005400e80270ada022c4f0856300f2060c7ff89ec80bf02b47aa405b844e08947e58fdd1ece09a4177901f0d7a409a029c5a313c501462c886d309dd013e057874b1fe63b8c1368fe28067016404a8790806300c48058955204600cc24f84a9095a404c80d8ee1009e3fc487c81d111b9013e4aa90230062402c01984ad1dc2127c8098067093603f201cc5e7226100ce01c9029009e00cc770404f80a23f844aa90231bfe3804143828905023fc4800805b1f9d00ce01c902900a23f840198955204600c48058065009e3f3c13d827f1fe2400425c84c703ba404c80d88671ea609640ea404f807240a40288fe100ca00cc027902d12aa408c6ff81ed059a18dc02091e51fe23d4c1239121050a19948009013061220bc8be83031ed501464aa902304ea09a41378ee11f9e07b47f8404f92aa408c0278ff100a23f8413a82691dc207b47e74051809e3fc44aa90231bfe3804029805b04ba197c7e7404f92aa408c143826f1dc2475c7f0403992aa408c01c8ff1050e09bc7708fe10066475c816804f0972404a027c033009e131c80d404f92aa408c321803103b6402a01cc0330062402c4aa90230c3e013c7f0827504d209cc7708fcf2002010422a81dd0972131c43290312026406c7b5854904b220e47a990fb0586461401c83711f09013e019803120162554811861f00a601440278fcf05023b8403281dd10ce131c7a9810b2035014601980530062402c4aa90230c3e37fc02888b3205a190c1838047055a3d4a029c9552046400446388de80a325548118031201637fc700800f00d601940398f6b1dc2404c144900100a60b0c7a982fd00a2017a029c2c1048209141b5860105ee096a019c03120162554811861f1bfe38040298ee1050e0a2413a82811fe240047f08fcf009e00cc80d805b205219ac44490fb00be3d4c02382c3025236fc183405b8c6e0b147098243001e0dbc3d1403380b6404c4aa90230062402c01989b1111243ec8a1405b92aa2394811404f92aa013c811405380b6404c0298fe112aa408c018900b02563f3c13d827f1fe2400448e8f5303ba476c09181048257016c80980531fc201944aa9023008204ac41d8ff082574204020803120162474434812b1ea6) (ReplayFast.packedGroup 6 0x17dc60e85f316aa0f2c17a8ae6879710a42d1832f278a2c2473f8491079517ce17a85f30f0a49ba2f9c5bb0be631cc5e58e7f0f9242e489c8d0a8be7168c19785f28c33439c43745fd885e1dec96b45f796922b3c2fb8785035e3e842fdc18f19f917e61178c7c8bef2be45f580770f0a3b8ca348c048be710a43c2927f1fe612440d78fa1031e2e947148cbe8bb7034c212807706363572237c7d9101e2d4c6849345074a0cfc23745998f0a1b0a2bfd049244a3c322bbd05f1d52413a163c77b058d15d6973911900de47fa2a2c22f0746413a29ec77b251114eea0990cd25ba05c42c180b504b2048c1ed814b04b914e6a3191388a5f0ee49d8452986321dca272c42d09c9149e2838521a31e1a9c38d862b03b60a1433886d889bf0c6422044c585b61a9c8c7902f05ce0b947b685f91fc512c618a911c871f10a40f190b911920e3c40944618856117e3c290fe88bb16ac3e488bd1262363a22dc0050b8210a41f98441103e23243b487670c960e1402986f90dfa22d21f0c78901b90f2e3c28ff2878b049ca3c4005878a0014510412b882e2282002d2550256001433285a503c2118422f83e112e616dc2bf812b000a0f2c4af83f70c5225621f0c12b078a4bec4bf43cb878a49ec510412b800a19942d2812a878b19942dc80050b4a118422f81e124310d8e391871d02150b8e2de92788433173c0e8821885432ff4a324229886a08a2090c12103f9012637f891e8017173c28b85b103ce084c85f838303a20f848df4005800a25040058665142601242b089188137104494740499426168c2dc845b08c2117422f812b013648642ee83c510de42f43ad8de11bce12c417188351b9e48ec0248db706c6254a04dc2a10c8e14842d185b908c2117c90c809b029a0f2c4d7840f08b611746f08de703f212c492443cb8b4616e41d984c4854327a42d1846108be16e490c83c50bba21bc85e875b10f220a41e5885f0bfa17dc2f986c50f16229c380409b88b611842d08545124501262e7845b08ba17d42168489013644c415080490a964012263c41703ad122e217877f0d350e26a09822680170014510861900164bec51a400b80164bec92a897283371e1419a945e8257118422f81e30b76486203fc51b034e05a48fd400b8b761a7a002c94100fe04ac263848b0cca16dc002852f11c223ac26f925511fd001626381b713d216dc005800508c217cc2fd845d07f214bc35d81df098a21b44378859217a522c29e875d0712066c9e687c089bf16f4230845d0a75122e30c8a1b0a4e23d4263848b09f615c44fd448b8b6e118422f84df091625a226fd2010b02122422d845d0c9a10b485f94150316067c04d85390056012473d84df1ced149e0b881730c32149c0b9816f098e116c230845d08be16dc90c8de10e4a379a293c5991451122e0f185da825701fc09592fd0916131e30c85a31435122e30c8a1b0b6e14bc3b8412b80fe1c24095859f0aea15dc2d190cd098d04ae095816502de053422d8461091614a442788590ee205c430c85270b33191c4dd452782e205940b7814d08ba26b40c58599033b1b040ce448b8c3228a44b686c10f7e27345178715091504ae5058619143616dc230845d0ee24b74293885b0a7a062c095864712a5149e22d846110a2149c37f89b48ee302dc058896904b22832384c70900fd1c96258847a8e1316fc30c8709219a167c2978a1a8e1316fc0f1869f098f186451484c713751b0607080db00551666230896d0b32254a34fc1e30d3d1aee2d1846108be0c8c90c83cb22691a7e22f84610b46486232fc431044a0842323c5a70c8d131e22d846108be169c37f84c680ff186403f89210b46186449085b708c2117432f870b29161e7443886190bba248232fc61912421a7c32f848b124d197e30c892108ba118434f948b10b616dc22d845f102e078c74b8e870cbe240a34fc5350d3e249c48786bb11d206ba35dc619124216dc230845d0d8214f40cc86ba8d83118422f885b102e078c35dd1ab12051a7e38a890e8a5f118422f81e32431122e2db846108ba522c245879d07964bc203fc6bb00fe065449a44c587f21b0203fc5350cca16dc35d84c5032a01fc4e2845b08c2117c2d183f924321b0434f8de1037614bc6db46c587e60ebc360c46108be075c1e5921880ff102c0c8818b00fe110c2d8864d12d901fe0c8819512b2062c0ca91ff0d8201fc4e646c180da273422d845d0a5e401232fc4b10cbd1aee332845d08c216dc29e879d10e2077a160c40b085a0b02262c4c50ccb186450d44c5898a199429085350d3d1a0e033868322a11a7e30c845b08ba379c34f8de08ccb1684332886d0e4d1ab63c281a08c9b10b40919200858f068416344c5898a193430c8a3f0b6e118422e872710da216429e819513b5193630c846108ba19344bd85b70e4e21b442c853d032a256234fc4b10ae51a6e19c90fe8c9b19343d8870b0b4e191c34d846108ba522c87b87268c9b1dec2d3864708b61184326852910a221bc393869b8c321a7c4dd464d8b4e191c30c846108ba117c34d89af13760fe42db8923243221b443c83cb10b220a4326469b8d3e16dc34d89228d3f186404b945311f11a6e230845d08be21b443c8859108220a429e83cb078a06540dd843f13890e6612683988a77108c38a853b0f3a4bc2332c46108be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c961f9841d0b720b3c0248b2e859f0ebc0eb42878aae0b3c59d8d2119e61dbc1438cca859f1e543929413198d0a7614e832b059d1c963ca8cc70713173c03f838904aa1e5c39247a1811648d403082128f2f0f74a0a888c844b173c21890bf2262069c11247958b46155c6d9879390de42f47128d148f23168460d47758dfe306a3b8cab315521dbe1d288d6850f01fca098255044e06a40e8888d050d1c9614381d0871301fc1c447238b761e8430b41878036003c0c347178b4234e236dc3110db50c0e1888302832702f401540338066064c38b871d86224a2a38bc193159e0c9468b458d8c46053a01cc431053a104437480390cbe089412c858d217d00e60cf816500711c2621687038f0a207236ad3df119d14e61fe81f68327064c2b78032832734fc0c983f90daa0b6c3818709046614e402983850882207c6a088c90c4618943b486e50c9619dc34c889b113e1164431822112e20e3c38c4709a28a1b52381d1050da91c060fe86a70eee0f449d546d59a7e064c01986d5159e49542d183f91a8225e427d85711a551ba6208947a8dab2b3c1fc81030882207c85c8c1d0c2e32a2362c6970d2a053e0a791ba8d8702d42c1825d04b2052a0c9c0330326345c197928a8d771024332469f8efe4bd2332c3bb26dd044e19381128c8f1ff4286464586d214322ffc7cb14d90a261448ef8832700cc0c98d1688ff16043524193959e0eec2ff847f0c8a34fc6548bbd183a185c8d981928c8b1e145678409066a114c1ed8d3f19522ef460e86170fae41cc6ee830119b111fe3c283bb0816207494483db066a11fc9ae8fd118ca08bc66c45ff8f0a0eec56780251c6e030c3c28f5518ca02b45de40339692000c00e80330b8e350488285fe8c531a6444e85148bff0fe467e8595183917e631185f78e0222a41ca45f38f064daa29cc41d083630a2186c41b0a710b362d782cc829f224c28a403380062b3c00e814f061a064c3e5882122b232a2002c00500650036002800c8a8f00147314253800a094a293c0050f2d002600280088a2b0014422450d800a218222cc00511550f2e00285fe872b00144234371800a21ea1b4c0050f290d660028716861b0074001814f159e1e0c1868ca918ca307418e829501a60dc467e430d8a0e132c5de414f829e2b3c3c185270ac632a46a08d39063a1164a26414f8f064b445de4103883610645f540039692053c68b801d177a000c1978789159e0a6406185c50a0e1aac28686e10dbe024433881030d220f648524299865e10ac3c4829d0a0e1aac370866d2669000e56785ab19520a6460e80d324f6350411887d70f9638a46ea942b0326336469c814d081208141db800285331e24567842d05320f0c18642998f1210b40d083c30ac6030c0c282991e890c360568c648533055c0ac8cde852f1c0c382824683ab056477e418da4921e3c45c414fa592007209fc5ab1c51007600e8d3e81e3001437286fb108e218443187950e32145409f40eb86560a74208843103d234d4757814f03aa0c3451580f101d60634869428789aa50da0c6c587050d00760c68acf003a495468b83250c1a35020c6d27b031908d619f9290831b06346a58235003a063465a829716a62b3c0cd8c71080631c414a83170816109c356878519ca4d7471b839f1a1201dc117833f049a0a2c3f28e1b10250a5e5678b531792025c672828f8b5638a43e687c702ae07220c6c18d046b441400e41939cfe31920c6d27b003a2d241ac8409159e1ab42168785066a066c227839f031a16e40c984f9177a32a421382350cea1b8c37086850d2643946c74235959e024403b831b1e19064e2d185b90bbe21bc3e58bbd07d233620c6c0050b4628e465b8bcb19ce342c0f0840507d2055c03b831b083e093419f87c90f9e1f3493193951026202c3f388050326063411a829705320e5414783690f2e19144864359959e1ab42d1842d0f0a151c205945f26ba17cc2dc8e031fa217dc27c84fb18ca17e4213829506b2248c00a8d3886b3100c436886f0796204c85e867513ea0d6466845f7a03a1b542fb460f884e51fa2fbc07727a6009a2f9ccb718e6339c6858077045e0934768917d1f81151e56786ad0a8e16e45de931b18c90ad600288c9062e109c14a88130ed21d9c15a82230dd21a5c1ac915c8a8f32dc5e58c7319ce0c5c2028e7f015a0a543e787f1045e0ad21e5c86d10de232485e87690eba1a4c2a342058f0a081212fc78528bd081619a84c8803b2b3c1e5801d16a6348c6138097083633942f98205196a12f440f880b224a1c2c12f8d08840b2d4c04b8ce5075e0fe4613841b01a60c7421d881f21724d1410245f39a460fe46a585951a1114861d491f2803b0f2c00e91450a4114e620b8c048a432b3c60e85210466350429c81df0b6b21b443c90b91052183c1184539864a22ba290c3cb1a2d124600284030852168c2ef87c310da21bc46490bd1b9a27d43ae86e50c96188c343887c803b007460e446f89f20fb200ecacf1a2e0fe400e8ca887db1ddc290410187f2007207fc3ed020203fc08694a487972b3c1e58b53184e025c672846f09221aa43bf8da10ede16d438585391a1112466a5849105ea2f22248cc270b8210a45a9809719ca055c9a28efc88df2b3c65a846f24f6352a237cc27084a025c672846f24250f2e2fb92cd159e) (ReplayFast.packedGroup 6 0x34443dd8cc4891b12348f4861f077a21463a4809109cd213e1fc81d68cc3211433084548c3f0cec027c031009e187c937404f80624a3430f8031066a4e24049855f009d211e43785ffa17a17fa3f1c4230fc5086697382188e671ccc0574845948e2a743dd8a929077024405745ffa53217fa10cd43904311f8e2138a948f47172c33191e9266d1e4645b8f3a8e6751cc8a4468d969a308477f8d0084334db410c466ba2d2064a328cd3d19ba1eec5a646418b9644c40d3822689c34f3c16a42898b2e1382132cc9104ca09cc9f942659f9209947ed427184e20a2478b827520bd18fe0de8ebe8c3f1e1401845b5a17216ce436887e828707ac0a145538e721b8a2a0cb25168a273c59f404f8122013a28dc54b23b10286015819301411466399855289c3146437889a5021511de3518247071211dc16b44d99eea234a1b0c92321ea3752023c6e10dbe19b40ed4031808e50942ab85610abe0b5c1c486410cda124c150900d204a405430f849f0cd6469c01842cf882e106454a42a1812203d20b6cdb3184103fe20e8417181103be18e896e8117169407f40558b4a16845d640478aae022c023805501164bec0b680ef06c105b62b0855f0bae022c150804709b216e42d984811c0a381c97d85cb09c213e42ef85a910da21bc38590b90f9605b491e85530b26365c16744d9a5f61364195936a89c3061480e88451f0d0a86045804709c20a842b08d15030a2cdc7c3815902b62e4a270c047011601562b0818500aa3e1a150ce8f09c2158415382a089c34bec66e85610f4513662d184d901fe308226ccb8f02022db2023c557008d129e2d18ab7094e13641fb84e1193a2942270ca4915460ea483a44d994c2290453183af07e641d2253ca5914de32745574485864a1dca1b0cd21199650245d940478ac2011a11bc7e315ad03b68ac9496808f011c2af817f0e9a1cfc3a4873301164bec2e585d70b6603b427c86d70d961afc2f0886d10de42e43e5823702da154c8e9859301920d846cb848486c3168c1b09313169a332c5018bb286c30d84612416d831605b46cd848598160b3e57a82cf17e905b6242836102da2d346ea8bb286c32fec3dd8afc81db06142d180ed09b213ec1b084a689b3168c22a883b157d0d862a5853509f63dfc80c8ff91f320d840dd8cc715de1e4459540ed830a168c32884e105fa16e47bf85dd0f5616d460940478e921ccc2af92fb0116175c747817f0b960a9c2d985410c7e1b5c36584d92262084c2a983d107ba03cc076851b05aa011c16844d983d2172c2a184d509b2074485f83d107ba36a416a463f8c7e1a34253d00f202e129c24f847b200d1a3627d868c894f403c80b849f094e401c0218edc8c7f061432884e105fa0a843d58f7e8a8307a42e5854b0a8218fc109484589f60bf2421c04322a51f8e5379409155d11d62dd85df08ea21b44e08ab08ca3299c5649409154d121e2438651093e1f8a328d011095a3b6a243d0052012129c76c4485984a178c690405d8742354a018c535090a121c328805d0061015602a8a6b14a6055c55547718dae1b4427346b594a21e2c559468d959a1dc4528454d8b76528a045d2fb01150b668648552806300c42a68fa0847710d4346868f05b208ec35a915e85db107443682ed10f120ee1fc841d0b7236cc0eb8879105220e455a89cf154520e63c583a11491022e0458ad30116168c41d85611b6621e4414841d07f220e241dc08b157d20e621f83b3074e292a41acac11c4a2a9222aca5915ae2abc0ad8ad708aa2aba144c28904e120be4fe85e085af390c16b482d8e7e1d341bd472b8e561cd41bd481d9e56153c442908e902f107435cc4270d711f0605a87c08fcb1f9459a83a116551e5e55b8797097a456464047fd89f634ba3cbc797165508f611e82d28fcb0ea41d78cc28f77056c22a47818bc21eec08b449b89361e023e0c0bd03a11eae27d8d0e8de7161405042a185421e52333c5190de518fe8e58552850f0c946b1425787e6199a0c9c0b50325022e2ab82870ac2022c2dd8b4d04ae21b485c91391a010e260ed82850ce218fa0b6c5bb169a05b412bc9231a7905b620d85bb10da21e485c8829227212f466140cfa27233ca045c08b050e10a42dd85350b464c4c2ee885f175e034c43790bd019e3bfc325882b28ca1b9412b40cf8b76177443c882910de42f42148baf10da4c4c06785350d89022e2ab8287294236cc43690b91192185c1188d9b1b9a4b8c064870b0d26022c077d4a11b660e24437408b831615841439413284a157c0b6818f23a612540458ceb00f203bc771416d962605b469a82848f2316ec44885df294a21b44378879019e42f441486c59192373485c85e310565194a6086e50c4625dc0044389a17a0a7668a8e25198d0a1e14e8561050e30842ab8791083a16e457a83f903ae0ea460042cf8f2210742dc83f3059d0a762b08c0b050f0a1c362829d0712504c66e43898712337214ec55708221e8c11280bd03f2012c14e47a3956e1e5c6a78d3c8f2f2c7c5a88b35063a51ba362c2870aae104436280bd282607e40258797220a1e523cbc411054e0a7415046c5850e089436282250aae0e243caccd70b72248c43c882922b231ea392c3f912f11b162ab82a705430fcc20e85b90b461c945038cfb194e2d1c1d0891f054249e437e86f90d89)) (q (ReplayFast.packedGroup 6 0x1f243e786230d0e1fc415a42e5801621ac1728b1717ce168c02442e5801621ac93d82e50b461a32177cb471c4a2c9a172c00b0b461e14213850b06722ebc34980ed89c61b82024ceff190d00c634791f8801700c417292fb001601242d18ab701da14d46d98baf10be21bc43c864b217a20a430693c328ca1e2c31186e50cee1c6445684f508b246ec18a899c81db32b461083f923064c4c18a80c905de31a2024c00b05ca4bec55b85a3162e2d3457a83f908c500462dd85211a01002e2d1801100624bec2af800b00920b9455b8db310f220a425e80ed0d6a01fc3c58cbc8017151c073807f00161942024c03100220b942d1855f167a13ec52880e700fe2cbc0058b2700922d1a21fc1bb0a6100c6172803107660b9497d8ab707f2168c21f882710aa11dc6d98bc088ef0b9497d8ab700621f84302849280630b941fc85a3162e106497d8b4d0062118c57a40318b462b9401892fb05ca2c5c2ab8b4d0b722b942468fe708ee12c45834031962e0b940188a510f3e2c1a2a3c7fd15a5028644680a0878b004c1e2454182de15e2294c3af1211147e208866a894f108c25340ff883603fa28cc04f006512ce25986828a2f101c2fe411980c20462286c4350a3d13de311854685d30e8417444ed87ee2032261c41b1449072e0e58550894f06543ea42b988020ae2246cb4d168e2c9c57284718b72248c0b0853088d3106420b8c868737106420e841b17dd0dae0278a8a86af168c42743518b4a0fdc0eb42e58b460b9459b8c0b061f3bfc67643058b764532172c0110abe1eac59b8abf0736346c2d180e70b72177443787cb217a0b945d5807f00160a72172cdd505bf155c68a42d9884a078c9f6818f067e0e943eb87d9216e1fac407830481ab055c77e40cf8b960b62008c0110a6a4bec06780d50b460b9418785a305bd0c3e2d18bef083a16e41fc84710bbd0b9658f8aed083a16e444894a50bbe21b44378879217242f4414820900b21b1216fc5bb0bbe21e441482e4827b16945c340d59926033e2d180cf01aa0b7c2dc813c85bf033c06a92fb00220b7c61042ef80620b9e19b80bb1e9d033e06785572941033e00892fb212a177c43790bd019e155c14e40cf80224bec84a830f0e462afc06785df10da42e46cd818b084e1f0c2a682ef019220fc385869301aa50948e984950a160b9c72a82490e7e1d3426a84a725262662187c0111815033e00892fb212a177c43690b901aa033c60842e78a1647a483040d5a5f6004459b85a30a6a035457e85b90bbe21e4414852885cb0ecca6042df8b7604f62ef8879105211a206ac41b0b76177c43690b9041221e4414886f217a529406a81e3115e0fe43ad94c105be206c373835702790a8659b913919d9025628293a480230b9417380110b460b940278351012a0a8441388551e02177a150c4b1054100461728011061d0b961a882e50b46514c58b8cad190e16e43d7878a85cb039c1a89453091a168c1fc850b05ca0dac03f87e5077a3fe21b5c0e707f2168c28582e517820dac249c5571a790e6e21a80e707351236a2985a306a2039c1fc850b05ca2d3223bc50b01ce509423b84f1274a124c2464477a84a1a8c23b83890abe11ea1a8c35119250e6e353850b0736130a1a8c351012a2afa1a8c5a301ce514c59b850b094e01fc4c68a0d00163d8c20a81a906a203cc3e182ef1fb1129e2ab8bab06d63452246c2d707110b9e04a8a9a85cb22444bc869305ca0b9c27891e91edd121e20685fe88f30e7c23ac3110bfd11a618c8e6a88ab074489843f187ea28121a8c35119e50f9e26784f286d306b4303400b8b62173c00580b7070501fe2e7807f06d202dc05886c103a2084a1b6c6ff074a0cfc0ad857c86d3173c03f82ff033a0744360826086a334843b78cca860b0bac1c942ff881e05e40fc4095809e2a5c97d82ff009e346c35c8c510b4633b441f87c30abe2cdc2dc85a30bbe21cc3dc886f217a1c3c325853513ca324c6878695080611343ae855700f2188c68a8a37022e143404a80d101560da41a280f085ff013c17f8323063a30ca17fd2fb054a34045a684690f150a962d18724854329143c58a86841f083c8704261a17e0f743798382841f5094382810a81e747a488886a309e100462af82a10abe05fc24685cb009e0db497d80f3271651c4008936727ca10dc28c874d0b06164c2cb85170de221dc20983ef013e0bfc3b884ec81e7187c246836d25f603242e5804f01e60c1427c86d1041e44c42ab85190e9a0f442c187330d4a098430085e110de42f415283e7094d0a961ff918c841f155c1b681a7041e187c24683050da213e407981e925f603240bf804f0e9a1784399886f10f2092c88890bd1052182c300860906a20a941f783f107ce211422a88350fc610fc976883887cf11e42f0887910524bec23a83e7090e01d441784f710c22cda27bd48d0f2a1e5a23ac54110b62adc3cb8795087d0c161b680f30c3e0c1430f804f0e9a1d2436e943510a10c16182874d10a10db6246861f0b96013c43292fb0cc213e435f84f70b16135428c818b1d72465c060836d0b4611d49138a810e4a29e2330c48d25f6219430f85cb09e2432434985191d7203642d185570cc12196246861f23c606a44ef93890e65129e253883490c3324c18b8c530f7630ea41cc839150d1e561d7879490b7) (ReplayFast.packedGroup 6 0x10b40cd869b0a6105ae1b0816b00160b64290837910da23243d28c010d5a33b216cc0331062345a0b5c00b02d6148443688c90f4a32f4290886d11921e941bc8ced1802102c0cd878526ba1d94623416b8066345c66c833907fe05ac3c28ca928be33f416c8c1c86c3168c23b800b07f20d8421f8bc086c30fe41b0852110f220a49eb88151a010d865078d410b7210744db836119fa0ea43c5891724f2008440f86230cee2324312870f0e2617da2bec41d0b7244d46d9802f10de1f2c49844778b4611da2a8c5510f9111de2be852110da232423b858b0d5a172e68d85998f4a33b22c9c4271d66206c38687110729162e2be852110de1f2c43688c90b162f043d28ba08b1738a466e87a5197915f623b800b1a82345c0058bbd0b724c6471486ad19b111de2be85a30a42162c436886f217223243e58e2908ee164c61085978f4a30022c9c52110da42e432c80111a3612d4656447788ee196466e458b97820de45b2457d801608cc6a08bbd1a2e002c60e82010f0a0ce42be8cd9080e0edc2648cfd07b64e1c452457d8852055c2fd8efc8af30ebc1f9843a8aa3216486a454da75e0f448c7850b0d4e174427890a522de07b4338888b0dc1151e18994548a7f0c4c887453990224352299c22f049a3f02298c40b085a16c478586a507d60842296c6ff26090bfe20880bb066e0bfc0fc8e1f02d2160436081b88a4f1f74469941a806f0cd401b45218b6e17720bbc411017605da27bc50b07d913d620a93d889df1cec29644e39d3631120bbd1ab0f7e1f4c0bb81f8897b313c2588c8e891b0fd41f98c4288c30ecc87e445f87c60f541bd43958f7a0e5222ec41d110d04c62d880bb08220cdc098443f883a2132086c19502190e2638a853e8403002c01941b984260f94096417b8d461b820b5c33108c104c60bd820102d6020c0dc888d01bd020e071808302610de62148a1485070f6c6ee4011884a2852005c45f00222d340688011166e002c0278a51160e0c8c15284fb0abe2cf2005c01101a22cdc59783f90b72002c2ab8b4705062bd417689228543107404a83f90cf60e3c1bc8d8e812b207c22e90ae80cb0c7c22d401180164be404a804f05420fe421f800b0022168c6dd91fd03160e242dc8d01075201921c4c389226910fe20e84171a01004604a804f05420fe407f80110b72168c306838983ae0ea4196401181fe0044610436b8b76148208bc3af022d0cb65598323188d01965698c691a5e0c8c032430f882e106c60042df88361482150c2a101a20b7c55f800b061e47f43d5430f81a2002c16f82a119da4be468d85b90b46013c6288abf0bbe21c43e3830f019201dc190882e861f10c49a4818b02190a8606882a118150b7e068800b061e0344150c5bb054242e4436892305bd0c3e1418c0a83cb168c18741c787ee16942dd841b0bba075c21f9170822f0ea465e410d80ee0eac0e340d18016034408b84f9065e0cb452886ab09f6166459e40d181a20bd400540d18b461e1400584b5022e0cbc196804f01863d547f9810d01a20daa08bc00b08561e1419790ff001612d41c485a3022e2d345728b270b7207841fe85df10de1f2c85e85391d7a028c6c790c50d0a0d6c597861d0846445c58341178b4612d41c4848d0506045c1c484b50b461234141804f0b72177c43787cb03ca124c98b8b970f76155c5dd449394d238a4554448d891a30845e08cdd0b764c541f4448d8b72177c436886f21721f2c23b9139197a0fa45d0447796ca38a45fa41e583ca2dda011c7c90b72008a22fd2f900151126355833101d211da1a2d2790d0a112204ac00b066203a4355850b026a04cc04a9309007a023a196c00b08560cb422f8344812b03a404a44778a164a52226c0e90d564a521a2c785068a002a1c4c5cd0d3d0d1693782ef865a10ac07486ab0a164c940998135007a0312172c41f049a4d5216bc33904bd0b5628582470dbd00de34d83dd24fe00da10cc3130ca503c62028efd0f1a0534051837b0ebe0b52068ca69155220cc55940cd83c21f449864037881602ec01b929b0911017e2af942505ae011c351838880930eac1cc400b8b46033458b800b00be172c0248be70582329c35687bb18f5017e005878505ca013c0668c331536030c02f8b86819b168c17280cd14a2002c93d8b4d0f0a16e405f85dd15ea21bc2ab81a1217a0bba066c5cb05ca002c93d80cd01a22b4c05f8c2105821ab432840d1819a0b9400584770f0a102c02785350aae157c068842d1c6e1ab48d6821926ba13ba068c5b90bba21bc85e8427175e1a5c34a80bf1d662f5c4b28c1b0a66304c18b844d0dee00bc27d80790c4613dc1e58781146e22b405380ab01a21c6407883450a4d11de3c2836b080623c421385b90a6a3acc2ee8baf005e21b443786950d2e155c85c90bd159a11343dd86f709ee2aa445683b70e3238dc9f68a7a819b002c93d82e5019a045a15ac0c300bd07967148c3c822f013c5698c6917824c343e5886f0abe1ff42f040cd85ca11dc24682b5127a0c5c2018295084e16e429a8eb30bba2ebc017886d10de21cc34a86970d1242f43dc855f089a2ed46c386e500f204541e58395022e034406688630156149c0f28718856b100c2dc81e1261a4e4435080ad06c20ad2246c5b905ca29a41b08557159911de2dc804f16ee0d842ab8c62856b))) (q (q (ReplayFast.packedGroup 6 0x181c827400f86724d1c0078337244a016c66d86071f89003e19c934700b60cc419b8cdb0c0e003c36b827124b2413a007c05b066e336c3038057048249740078013289e017c8cb811c80af0cc41a391e9209a3ba47e3904b00ae13f202dc05b067207741de405b8e9e0cc402d91e900d60ce419b825b25524464300800f0c16143c36b826908fa126a305c74d0db1016e1988339066e182c2858e0f077a15c4134874d00b5182e3a6803a80d70cc419b86b70d9e1e6430591e9222201ac278460b866e1b3496a803a8c13027c377402da8a60ce40164607845e319a078c22f17b900b630386d3005a19c4078918e8c0f142c01686a70eee1b622fdcbdd045e2fe2134cc1903c617ea016c33704d21e6435b83310d9a00b430381b7077900b601691ec8c0f017c36686cf0d6e1e6431686070d924b542c845fb98c2334c67c8ca305f6344a134c3370f321adc19886c90d9a4b542fd862d2706096c0d793451f523e8c1348fb68bf715ac2fd4607810e020408f89be8bf70cc43cc825b0bf618cc98086908bf74b5436686c90d9e1adc3a88347023e467c278458387ca28320c0c00f030109fe19f876b22d64a420a5c2590b061604898821307b60384360827f029517ce04282588bc30cc435589468a73416c3319082894f16f42538715032a14e20bdc50b02f5175630788cc8b9b32e41268d0c873b06641ce8e9a8b1741ac92d904282bf10f445f841d1971001609c815f000914c62e093f08a570ea422a42e9831e0ba21f0c469010a0f82293c50b05e1028605d86c1033a068c0504521a90631c2015c0e3005513be282894888d3263450683dd033e068c12c81ad01bd115620e90c287c32834073819f034604b60d6812c8253046c09491e086670204015416782ce05d4015429f853e037a110c2210446204a185c78309950bbe50680e7147a47848d291d885331e1401242058d52162438f933483db06bc7d941898b9e1152078c18903d9017e5a5830b05de0a6458b84e515ea49ec1998a51169a484c59787d7217a1f2c2e08425066a10243c4850724fa158c5728b470b564f045938205076e017c1ed83dd00660664078433389ca2bd419a833311822d341cf8b2f24fe156c59389b916910c3e56f871515cd0bbe1858b4b061e0cbc1f082ef01862c1c5288ae5015a0c847a542ef861e0f84177430f861e2c1c58b8a5124fa030c572927b015a4cfc5a687d724262bd43568563030a2c9c9fa8b46861f1e24288833924fe23043a786e10dc64aa496a914886172d2c234830f166e0c2c528832b0be5137e19293ac899f0e9c1d68b20898f149c74d430b8d56141c07492e506150c3e5a5830f08d112fe338868f0dc50d1620c831927590c3e59b8b170a0e0d14528831d07da2d343b9881f11922cbc3d2830e868b141c59b8337253e2b943c183ed0ac62d345a39409164e103402f8b490b7a0d141cf85ff119a1e9459744938dfe14aa1a2c3f9083a0d140104047848e011a234cb4b08d2171c2498b37160e29445a6841d097e2b942d589dc897f1e0c59b85c7169a29441918773103e209441390b911921ee425f8af5099622ec2b684f9019252c459e44bf83c617046e68d9b04624b8c06486930b8a141c2b184f3168e156c26785a7006614dc40c44938ab6171c5a6926715ea2d249fe8b2e88ef049c0ff4469969611a459b8b07162e2944964938515c911a65a58b37160e2c5c18a911d10421f2c85e87830ac646445a38ae50f1a50ac6c790c5056614947e884619c2a403221fc3191d3642e440f93ac87e342e440f83a707e10bfe03f82fe85f710641d0833f05f60fc21b9c31507420cfc25f436ba74e4aea1b0c50901ce04ca187c55b16910c368828af4801b04e400642c7873e53020f2c82109bd071e38a811786323cda086c11706c2175c005801d0b46148443888790f8e20a40e3878b021a2afa0e3cced08c22aca08bc11702d6002c1b081c703ca103c3a984350baa05dc8d594150f7e46d43e9899712d609e404f80c70e56457a0f2c2c70b6e0794187830d06af0ea41ab430d9802168c50a42c799fa345c60e830d07f20daa0e3c1c70b460d84290886d10f242e4414847703ca17f42f1878b1801071e1b0816b00162ef4a2981c6822f002c2e680330b6e05ac163858b022e32f466385a307f2131a08bc0330b6e045c0ca83a506e6095c4138855087d0dce01985a30a622afc29088710f8e0dcc2b38d0e822f33b42d183ff022e075c6c68468858f124c0b582c700161734019816b035e17f42fd877b0bc20e942778fb88bc3300455985a3017e4b3464344938b9a002c2eb801d0b46148443787cb0926168c29088710f8e17840868cbc8bc3168c29088710f8e1d5c0868ba0898f045c26345cd8b16514c0b5458b801606bc0b585cd0bf617f42c581e5061e045c2f045fd832a064460045fb997a23bc5fa45e18b6e0fcc2d181d683cb079460545cd99fa307466c83ff031e0e942dd84c31a2e162e3bd8fa08a63345c66389111a2911de92a816a88bb168ca32443f8b4614821c4c389172e056c5dd438982ae056466b41c79a2e071c60e4361a4f605ae2d1816a85b31e940ca838882d7002c0b582d91a8214841fc887910524f5c68042d988ba05aa0cdc31f0c1905ae0b58d1b03363374356868c8337002c6a089111a7a0d8400587850d1a) (ReplayFast.packedGroup 6 0x11e60dc801d04160c5c6498cad152e106c0298a9a8013106c1fc85bb0b46077c9899171005e16a45d7886f05da016434490bd00121bdc41543c58b76168c01785dd10da21bc1c787cb05561e321c6c5a30b7610a40f18513005e217c31392190d121a1c38687110196191a18bc01d0372082c5f18bcf17de0e6c2dc83f90b46242a105cbe704161ddc2b0841b0b460c5c8b88199190d0c5e18b8c8a86d304ac5c5431787720e9c801420b841615ac64a420b8ac2325c393886d21723a6c64140058b4a106c2dd886d10de42e43e585e3041642ac00294d28573100c2dd81e30b46177498d886f0f9642f46ee81f70eba0cf41558a9508421faa0bac5b924f62fba09ec40d07f2106c2dd85a30bba460c1a8847910dd003602c800d03e903d69da84568047168c3ac401d803a03d401182b902ea04f215cc02301ea007415c8c79251a007407a8023057231e47058c7d152630b418b8b81263a1f244648c770f4a49ec640431781ea007401182b90e1231e215cc6ad192504f64358c788047495407a813d0d5a008a09ec0f5003a05ac58940f581ea21ac15c40f5862e04f407a801d251a331a18bc31701ea00745528785154615d4a104317827a0ae421680f50e061e140618b971eaa0b3e0568c3c857303d400e8cc6827b03d400e813d0503043493d8b22845710b448a413d81ea04f2109c2cb1ae5073e126853881eb49541b480f502eb0ee44c6850b141a05d41ed83d101be073c1c640f58d5a007468d801d06d203d42e983b90572013c20680330ad609745608ab10e2a1e9446688cf217a1e748628e3d0dea062c9cc821304560a041bd42b9803a2afc62884270b720a5498e9317062e0b3c15c87c909f219d434288c9067644ec1c842cf8b721eac98b40f58d5a03d20fec6f5059d03d65d58d1b0ac24c8c20781fd077214ec2b0803302e239641e282cf29424b7414b80f50bb10f1643688c90b310da600e86ad061f043459b43038ea248c487042778f4a2cb212ec4270b4a2ebc75986950d2e1c342dc931b047316e42d285dd10de42f45d781e1080a00bc3ad84ff0b1907962138295080216940f08d93175e3acc017886d10de21e434a87150d12204c3e584ff0b2604ec0fa402382d62c3a00ec02318f60074a2981e48347104c063412781ce174c4c68a0d07a2067c0d18127078a098412e41e58472008c00e81e504ed028604d8e1f0dd205942c280a084ef10e40739483141a142c0cf81a301be0da4093918d173a2e6422c8b9083cb007411c85a507ee106428580df0146534c3e581e481bf26341ee8a0d1aae037c2f942398472514c00e4239804604f60b58b268047008c00e819d0372052c2b59453027a2e2c5c18b89171e1c543d288cf0f3a18f471e413d84720ee447d813d081a0cdc2ff413d91f61f2c855814d029604f41fb81f701460ee44c6850b0c42355a11ccc8b196e16e4095cfe7025506e60868b16833b15840054023803a514c011411787ea0c54887402384ee007408b802282eb10344c6846907b6123a08bc40d131a11a41ed817504720ee41bb4023804604345a6402384ee0074011811700fe026c05d94131c3e168c0b4819d0b021b049f581b907f20c0c097411780160434573830f022d008e13b801d01ce0fdc2d28419066e142c09980a327ba07dc01189aa84ef007424d82770297433496e80b70162052a13bc01d0936039c4c69483141a0f6c1e881a30a42162c5bf8c73077209dc2db8ddd18de21bc491458b8b460fe42c58b7b08b22dca2c5c5b90832142c079858b0d260e4493c88cd073e37722c5c5b9083226ac18891348a43168c4c683d107b612c441388551b662f0425888210772377224dc49b021a2c1a24dc315021a18345a6447d8e2a1e9442e8e3c88b30c64138c3a708a903d66df83b909f247848b7919d1c1247a407a8270859f38bc974822a854b169420e89dc803b126c00e8c7b08b20ee429d840d0a320a9452f85a3059e2a542908aa108fa1e94188858a854b11642908ab7054a32b22c5c5ff1199116654d9255195a1074029832318650a9619280538b72168c9fb80530ee60a94311881f09f623243b486250cee192c37286990ae2226c4cd84588aef211c393449b8aee126a23ac86f08ea44d22bbc4190b460c6423ec3f908fa1462290c21b0a5e05d4324449b893600742b080330b460fe420c8a8308f9143e56b87a5156913f6a6692dc893700741fc831d0832158401985a308fb16dc89a43578b720c7420c83f522690a3646487a519f509a62d2873c803b00740868b2e803b495400e42518b6e105c1ab401d821a0e9c1fc85d7277a207c4648b4d0f4a002c00e415f8836196a063c1e90ea610d406387b10f7e18248d5406b8b56152202dc58b208619a4912925909cd015e0cc921b1c9d00b612882f30c860a32007c33106720cdc0168311001e310462b8c3718ea0ffc1d684190f6631b41d68311189a11542ab8c70801f336c188833706720cc468c802d075a0fec0af88211956106440f880b0fe608bc007805719fe350c126833f08aa183c17283930aee34fc711869303161b5c3d140579a32015c63a83f9073e0ef462684550a41015e1cf8cdb1a320fe40af88210fde08bc655853f014610641cf83bd0f6633fc6a18d3b0c1e4bf40f08bbe801f0cdc007925b0da6016c19c934719b6)) (q (ReplayFast.packedGroup 6 0x17c453181e5157503de1a9800500a60c0c01a800d0ad649ec21281e30b6e189c8b880f70192066462485130ba2142c35383e724310236212808c801b0d4c00280350a6a014c09c800d07f21094a538463189d04e61a9800500a6109401a83030be2023207bc4250b6e02fc2ee917110f206644148eeb09622a1a046c0bf22e2066454340178b96345a002c3030ad644141818005002e168c86685610b02023411985dd10da23246008c1d0f4a3082052c0f719e502363bb92f4802f0c0c00280172586433200bc0050606432c00b80a5006602340a9816c802f00141818059014a00cc04681390eee005c97a416d87ea0cb48c141538836529a09cc0f719de270c5588cf308060e3207bc421294d02360528033011a451420d85a3294e2a1c3098c4e811b02948a2808c814b1584181408d800a00cc8828303011a31649fe8c44811b0ee40b884891b7e03dca27803d0ae20232006c4b718b1001688283030b46029409c800517b22d6453892cb17aa45145ef85b9083a13643b492bb0c9616e45ac84d90ed210142ee802f10de19dc85e84d10dee08e2002c139014a168c181800d000a29745bf92cb16ea0fe46d982ed16e500161a98303036e0b6c2d180a5027200142dd830302a64b2c2da8c451d36158462a4153896a2a22006c139014a168c18181c5001a2de45ba841b0eee4be42c48b7b16e61c2c4d1400d86a60c0c0e282db036e00142dd85b525f2138c62a4005883610142dd81e30bba4c4c8b8886f0f9613fc002800c8273029488283030272054c52d92cb16c245140cd8b6c82a704e42d19105228a054c0b68401220a21bc3e590bd0f4e1d74158860d1841054e0a98303259604e48828c0a82a7100409c80a50b46441425a8a79228a15f454041398b460c0c09c840302a64b2c2478baa82a7029409c84b50936299209cc5a30b76177443790bd0f9621b485c81e306a60c0c20087a723be05344fa875d0dea24c4155918302a64b2c19883b908be08141918d1b0852217c5d78d9b02720e52191c4010b76177443787cb217a1d74498918310da42e41e28e9b0ac23492102c4330eee08120a9c5a3080216ec2ee886f0f9642f43ae893123061e9c15589f50dea477c0a6886d03c602941a98303077212d41be8ac102a614941da832315890ed63bb8460864710a442f8baf078a0e520e2c407076a1312052c5a30646071425a80a516ea0fe41929182814b16ec2ee886f217a1f2c43681e3011610142cd8c5303ea1d6c3ae80a50df6148c42086790d161ffc44741c5864616ec2d185dd10f220a498d81c5096a2eaa191c0fb220a14545ac84b516c20c8c306914516d9145625a83030a2a4c6c2db85218ac200ca28ad10517aa0c0c1dc92530c1a2f7c5e983a70eee400a27ac3232305134686289f516b1130e0cc84c284fb09f43c88f1684fb09f49d4904e84fb09f445b9050898b1dfc9bf41b5a5ba03dc6df81b484eb415c784827520fd11e60d78fa086070d4c0119145021a0c0c1058af48133078c2ee886d217221bc2148baf10be08c46cd84ff0cee192c38685370a2a486404c84d0872b192c85e90c50dca42f42028d8f218a13fc40986230cee0e52135cb6d15024c345ef420b821a002c135820a88eb002c105409f813e25d2239c5a515c90e1e3a6838688a31cd42a943f18e860df21c7c04129510e2e0dd863e86d32c043d28b0c84ef09dc59d4351880216940fa430386a64414011419d84f207e2011c10d004600d406b801d0a2e20c43c283b7080e14d40498451066a06741ed87071b924d6418183178c061804394419d833a1c9c43690b911920c5c57887a515f906760ce8af6862f3a6c30b8a4a8047035c18b8023021a0cce00e8af4862f035c086801d15e600d421285a322e2066459640238632008a041c50501050ae61f88e9a8023168c008426b965e4ff45a6419d96624ff45a84035806a0674418803283e702141994035803a035c0ce8d170066307410583b9006a2ef41358c65081a0cdc2ff882103e509ae2dd8fe7096100d610584191b4a00d48668c6507f21c5c2c0858519fa0a542588315103e41b41c5838f09f203244588d4082531ddc35384c502523fca105c10d1691077e20683f910de21e413585fe82eb0d441cf81de827b0a5418992d282571fe417240f59b56447206bcc7b00a706e400e8053251a30cc02c80d701ea17c420383b9057103d602c8b8681af17c45e7817514e62d6c98b84fb0ae22f9202cc407077205c4381946b0911014e0dc805901ae324c02980f51b4a04f407a8da507f2168c0958b8f05da36ca095c5bb0255014e06b801d03720164649839b17de16e41fc80531b4a2d6c7f3949b08e5014e53994ab00a5035e00e81b900b2082c06b80f51b4a158418b813d827a2e0a18bc41b0b76168ca53836881eb146420d83f90b46460c8b88199064a2a5206bc40d0772035c6d28b850ad6158419b8c950aee325a06bc20b0a32035c2b5877701ea3252105cbe307f215ac2b08be917d61c9c43c882917c2526c9de41df87f210342d1847503bd03d65f184f501e9035e0cc8c8280b306e42b58317037200741058c9308f2158402c8cb3195e4ff4644405981f6106c1fc85bb03c6168c24d8c351872144c989918322e200bc2d48baf2432016433b87110132035c908449b87f2168c247c31f2305) (q (ReplayFast.packedGroup 6 0x8da04cc5bb013108ce004819b00520014119840b0f0a19949ae82390a420eec2d0851304ba1c9c8018fd110de0d7c1ae92a284bb214c2d080d70e4e02fc4368bfb1fde2fc211cc85304720234290423994ea2abc551800d801a1482119c19b0a42066c01480050b6e1c9c436886f21721f2c119931b278229d474d8aa284671c9c43790bd0052001424b808d0e4e21b485c8e9b1721066e2f88008803f119c5b140098012007c6284173a96629e2052c0a51a4905b62dd87230921007e0028009198e00a4605801f0336345c0468d1502e61954676918527fa08bc0b68d1a833733b42ac8cc71a2a0a7437f88c3100a03fe1fd822f033500260028009187a03fc2dd856b0f36318a0ebd2fb006503fe014800917ad01962dc81d6801301942ac80050052019407f81e3001208cc11c92f904b908e620d86ff063e0e12119c065000a00a407f800907ea05745038d3d19f60e849de8821217a117420d81e307ea0cfc30782330fd505762dd879a8013001466b815d0a6a06dc00440ff8ab22fd460d82391186201437f83f5063e08bc1d68367078e1eca032c01f00ca1c0424d80fe84bb329c17d8cfa81ff00a4002825d1839037e464859680cb00a400280ff01be01940f183f51a8233645078cfd04ae0cfc1d0837310421fac31782338552116a032c0df005208cc00285a307ea0a349fe826b197a2724032428d9a02069466e40df8052001406f426b88360fd4231425d97ea023460d40df87ea2fd460e8c2118020c7c06f423990561dd45fa41e58dfe49820ebc41d03ad066e1d1944882db1ddc7e841299a42502466541099c4a2e8a02ac33f079e3a6a00fc56b003e05b42dd8055000a177443787cb0252007c0b685bb00aa177443787cb000a04245d5416d805200140b64129975a0794629410983ca08e200fc19b003e04a412e810908e2318a084d40918de1ddc97d918f18d60424624425d800a30f2094c129003d057697d8cdc82530fdc2d2841b0b7604a4134401f8902007c002815d16e106961d084c2803f16ec0d284810bba21e4414801e84734f0461d41e586a234540b08cc68253177443790bd0f9604a20d2c005172d066e014819b034a0716a048c1a834b00a45b2419b800a2fd20b6cb6117e65024606415d883616ec1f983ad03ad054e09c8ab2805315ac014412992621d7204ac295062a0254409897d06b64fda066c3f301bd00a692a80290e12054c06685210252441469e8ca7003a05746298c4907f20c7406f415d8b460d5c68a4153825203345664129825244144e7801c825304a401487091a3504a60668005091a04a4019931f034a105400e815d20aa054a0aec43902b904a606691050b6e10e42d0801d156e04a40aecaa1113251bc55d4129800a123482a9134819b049c014d2550051014e04680328053014c0b685a5019a382c8828029025216e40ae931b18a505761528c6282530714690402982da441400e80cd1c1607840298029153a2a3456b8ac106e62ad2066c16d00a600a40cd9105003a04a40668d3d006610b42e9913103160794624833f0f4a057418088cc83cb4c7414687c8819b00741fe85a51a4232546298427052a033419f8cee8253441400e816d03c2014c0148a9d02522b3a0cdc029033600ca0e2cc6f0f3e32ca094c1291519066e0b68053000a066c0e282a5187e04e462441c58b4a31bc4ee84171a0d066e0298029000a2b5c5558139156905b65dd805380a64414a04801c80a7014c0b68e0b175505b6882801d139e2f2c046c63b0e4d014e882801d011a0fcc21c802900a62dbc0a9c7ad0881014e04685a114de16e4029408d883210745c7405387e610e489a81d716de0e845314029a8a6014c882802910d6520c0f0801d011a351c6818c6b195e0dcc68e408d83c2054c0468d2082a734f467d81398f4a42b412b4053a20a00740148bc71746014ca418bc280a71e9446a882904ae04e2014d105003a00a49e087cb104221bc02985a1003a095c6d984bc805321ac88285a1290600a45de408da20a3254677808d280d04e64358bac822f0c5406fc3a108a9014e43580532906345a029cd1b141a062c23e8cec8053014c2db80e7131a283420a818b178200a43f6886d0bb213e406f80a308fa2dcc5c18b9f045e045a014c8c910b20e444d68693090600a2094cad7156a175428740f7845e14fa07ac60f280d0236629860f19dd016636a87a480a7441400e400d833211f2002c5a300b20d4c0028053011a003401a85b7003a177443c88290962302a02cc3030be2145c181805906a6001401a85b70bba21bc3e5886d11920234006801d00a609ac3d281e516bd02360068353000a00d400e8053060602345ea80f50ad62f6207ac72710f220a407a408d811a17c4181408d801a0d4c00280350b6e0074029808d17aa489c20c9364811b00341a98005003a29c4046851717bd023600683530606001401a801d00a6016412e8b58801b0c0c07b90cb001a04e40a9400d801a03dc1a9800500a600d4181808d25ba04a486641398606016407bc5a3027203dc0a9c353000a014c21280350b6e45c42ee819910f220a42588cec82730c0c9a98138813300bc344809882730d4c002803500a603dc09c84250b6e45c42ee819910f220a42588cf303ca2e7a09cc0f706a600140298425006a0c0c05f91710332) (ReplayFast.packedGroup 6 0x28c04a8019149a09f40518019012a009400e81391495034670580d0804b004405980a3003a0ffc2d18011006a013c08080330b6e009405f841904420c7489a4221802200d4569402581461e1401240df802234f205fc0111a35028e04a80bf014602fc110856b0012037c28c424b884e16dc18e826881bf092c06f886c84971c9c60d4221817e05460088c20817f08840dc80bf0442054413e85a306f22942110c0090a32088405f824b00121464135d3fd1565092e0088ad28443090c9fe8c86805f0ffc2dd81e310da21bc4648221217a1da43b3802f0eb61c4438686770dfa18a2121c0111959089e0a893fd1495076e9fe8ab0817f168c05f4023809e00cc013802314a602345244173a2e2066455d4151804e04060088b4c81df0fcc07740d7885216ec0f185a10a26217c3138baf24321c440658150802f4f641ed81728023090c080914501ae0fe42d18011000a49ec181801703b505ce8c783b90c561c6c390828481af090c06b8011000a49ec18180170a3215ac125886d217205cc30b8c0a8023090c00881019b1a0072008c095228a090c113824301ae0a041358519020200445244227804e089a140c26b04860a02135c009254e002412180d7051a09aa080c24302010a362d183f903b504060808bf484d70024121927b154a168c5f9846f0e45096e20b825a83b71ddc8c7871b0c561a9c1f681db050a09ac27c86710db641b2121c09524aa090a13ec04f006509ae28c85b7254e1ddc93d93af07da105427c94ab226d09862ab80328487013c12183f30eee00cc2db9145275e463c20a826100120e047d080090b6e009c2d18a55291a44d2130c777231e1c6c9d784150c561a9c1f681db050a168c27c86710db644da121c0950485006600c80088487090c2b5927b061d090e93d82430497013c01987271a29090e93d8792809f002c0278008846b0024581931b15c1089e0028009164d086e28c80088023004453a4025804a0022108c3af1052202496285788033086c0b28541042200640c9421b8dd2090c1ed841103f21b0c22142118ba605bc0b28541044e09820fdc5470f9d07de17581f680ab078c02a41f7867e10841ce41df874608d20e2d18524ba07ea0d6c33f052a08bc1d187fa82eb0c4c126903682db144c24940e58b0207fa052c3310a16178407486ab09e213bc4414095806a49ec04a4035803e082c01a4095803e009c59b801f08ea007c0138035060616ec59383f3034a2cba01ac01f014621ac0729105003e009c59b8035003e009c199800b162e2d24583831528a6029201ac095066e00d204ac09501cb007c051c02715e9025600f802701460cdc1988333166e007c01383f3012a2c5a051c01f0606009c0518b2701ca10c400f8027166e1784108824b03160d5459740a3803e009c0518332812b009c0b6841915ca078404a8b068147514c05140f38eee12fc10d40a387fe007c0b683030016009c0738a0d131a142c2938133082a018c05180f3025226ac349817516762bac3f282a282eb05b40058027072223343e581f715ce2b8409c8ade82532c6c5898b1f02722c42052cb4d166e03345974035803e002c28580e7141a263429383d107ca110c17784b923b1007e2f88017801208dc00f81ad001215ac00b80a50a6a00d427b8128814b06b40ba801f002e169400484f70149005e2b08761003e05d42dd81ad0b66232400b401f838a05d42b5800909ee0cdc20d85bb035a007c1358d3d19ba077c491426b8f3634f200fc56b035a0fdc2d2801f01ae11c4653417580120cdc0ba41c5846e00220bac009046e00241f08c0b0ad606b400483e109ee05d42db85b9077e00d4a048bfa82eb00241f081ad038a035c0ba8bf484bb205c64d841f19e5096e1fe886f280221e20bac41902e906b60048337035a08f60c194948473093402b41ad801213dc11c4057867e0e8c02b419f866e086c3df91ab01c2036c347819f04b206b411e42398be22eac004833707c208dc5e085a3170e0fe400f8b64846f142c19b844c8057026401540598e2a016202bc42100ad08ce3bb854c843b16f416c41318a0a04c20bbc0a102ed04f620f813c840b142417840378f0a00da0cdc5a70a5905b6013847282d716ec298415d81ae31fa086c2a70011008e1a98022806b0d4c01a40b3836e05aa04cc0b3053d009e0db810c803f1064231400d87fe0db2004c56b0012001400f800d187e0eec3c2900307463122006c01f004e066c0048099081616841dd878510a6199400690030b76177405f886d187225dc617400d95220034543409982ba16ec0048005150a2dc42da861701ae10ac332832f07aa248c4369115040a310a013c01f005200145e8800907761e14013840b01ba2f3c5e9935d049a0e8c82f917d04b619b413e4027805200145e8940916b1007e1198009000a007c2058853013208dc3c2866526ba3f4410e85a3047205b427c84fb045e333c9ee8675004d08e61178ce2846f002400f840b077608cc014800517ee1e149ae8545180502661198009003e102c1dd819b000a2aac3c2935d0a8a2ad200fc2330336002401480050132007c2dd8237262e13ec2b88d28846f168c11b927b178d08de4a2816d09f615c45db401f8b462fdc5b3931d0f9649ec4378571077e177c27d801e813329f42b08aab07f6168c019809924f6))))) (q (q (q (ReplayFast.packedGroup 6 0x13e00285fa8073005c2904035800a034c6554017800a005c9798097000a005c9798ad0802f15bc0028017001644145fc8cc127fa451467440178016005c2158702802f00bc0058017220a00a60028c1e802f00141ff85bf034a33fa005c56f000a002c00b815d153e009e0028096802f002c00b8709000a214c0138097000a29fc55c93fd15b5009e0028aad19822fe40698e4f0fb61fdc946813d1881005e00b8027077243342cf8029005e07f41fc8025004650343ad402f800a3462014c3b90a761efc21a861109fa1c141094027800a002c66d4017800a002c0138017012e00145618ab9038e2b6a00bc00b004e0ee40b88535002e4b740da81b2802f1ddc00b4027800a2ab45fc8cc907f24d1c00c400b8ade002a00fd1ef226200761e886a480170014655800b003e007418e8025019a008a012c0051a85002e92a800a8047001467f401d800a007c1ff800b24aa2b6c55c833f07421c5408b8447151e22f4886801c803f001400587091a3100767128ad480174b240028c1f0ade001400e800b153e001421c8c8d288e01ca00ec00b0ade16fc1ff8a1d00230014568400ba59200141ff8353003a102c70b928d25161c0c42983bb062210549ae800b00222fb46118bdd180e03c437f83a31c1a06b2008c1e30022001401186ff19623414069801e8047008c0028c8d186e066419f8715074603fc400839680470014069801f19fd00460028a9f15aa1bfc0084015800a005200ec005181e0074561401f884a078c1ff8199067e1c54727820d0fae1f6c3ec87eb0fee203c1758444803b001464c80d3047233c200cc31d083246e48934015845e3132008c005151e2ae41fd81ac8017001456d8c2b1972173468680d300ad00261e89130800b005488280090606006400f8005002a044c2068011003a0cac011800b21ce233441087a50e621dcc1928a768017008c0058b64804700240028303002a044c005801f0656168c00e8019081a4ff418290e714c6184c5cf401d80120c0c00f8015000a044c206801100460cac87387d7104200740128a80803b00241818019003e001400a811300223a6c55d808b19e5002604a80110166002400e8b268013005400486bb004e0024014801d002a331c0458e8f17e900a600e8aa8804f005400486bb003a002c5308011173a184c5c94023801600445e0401d812a008c2b580270b7200742d285dd10da21bc46487cb07d200bc01a802900221e941b4931d149500be2dc85a50bba21bc3e583e910f220a443688c90016004402783010c0a08d413b8518803b00a401180270b4616e42ee886d119215ac00587a515be0de400e8b5e804f008c2b5802f007215ac0058011004e2baa017c0230ad600bc10080110eae364c59a825b167500be00583ff00222bac5d48bb30b46094428c802e807300d401c8200806b005401a8518809f293412b8a4a807300442db875714b24c6c5864035864e102430c8d92805f002c00a9105002229bc5bf84f516d9008e005804f090200cc017803507e6008a01ac0150016120402780330b6e1774437802f0072002443688c90f4a42f401a8409064e439c0844039809e00cc0138220806b013c019808d1a2900be04680de8053006423a400b802202cc00580150022082c186401da20a0052005c00b003a00a43098015001200e435d8c0a8053007400a800900720542012cc11050e302200ec00b0b46078c00c85b7002a043416d801d08524ff4012802f11223ccca5285df0052192c38680cb10da42e46cd81970a6e210433e869911360d2414d83f9102500be00c801d27fa005416d84fb01ae33d42b48cfa8053006421485b7002a0b6c01785de804b002400a8019003a4ff435d8cec803b006400e80251d3642e440f8286804b0044680401d8012005435d80be8017025400e800b003a0054012801d044d00968828a4280470eb4032401d802a002400c80390d76008c00e80250b4629dc38a85a8804b00641358023802a002435d8019007200445408ac50b46106c0b9401d83b629e2005c00b159d0066004801f0a31005600880b3002a028c00e801910d6146402780291635007600a801d006a06e200ec023002a028c00e8c930272321a011c0150485006600c80150146004401180fb0a3200a40128b1e804702540114019802202cc0518019012a174c00a801d0022014c58c82c1009e04a2029c0a3012a007407780d100a503be2d080150146025400c8a4700222c7c00e8b1301de1464a4681e481df028c046801c804b00a457f8add054a2c4a011c0150436291a00ac011016603bc08080fb00460054012804f0066054c3c280fb039e0ad458341cf8f0a0cd4597831b0e2a073a0a9c0ef002a2b92080c023014621ac52880ef804600d694680088047009401180ef006a005423a824b15c903be59b8035804603ec00a8025084e16e4051801d021a002428c85a3006a0c74077926113c63cdc40f86f90dfa1c44464824b0ed21a548dd888f127a0dc201ac023004a028c00e80fb0012146400885cb19da233c38a880f03bd008e0118011006a2942011c01f0012146401280a3003a054c00f8abe802b008c07d80a302020344019840b085a007400c8015044302345a34101814600640118025003a03ec0278033166e04e459740238202028c04a840b085a006400a80228203) (ReplayFast.packedGroup 6 0x4bea09840d017607e40b4802b025d07362fe818f183906fe1d983ab19d904be097840d0132387c0fc827900ce47620c4c81d031212ac24e8f2483133c74252909083070d440b98425049505be20b84de82cf10741b541638d5e0572025c04b0451051e11a8117061e0a342bd81da824b020404281d303b2049408f816282870bdc2e485af079205bc360838281af142406b41418a260872063c0c702862ddc0a0855b0ac62f6c0b68bd88283158c5bb815706a606dc0c281411892063c7bb855b035d05060ab8141036e156c0d7846d1895050e0638b77039e055ca1587c92172050c08b92fb051a3a6c0ed414382ae50ac3e490b927da076a0a0c6ff067e0e9487840c796ee0504063814318a221ac1478a8a8287158c0ab83af1ef60e1c3a38f830dfe26dc63740c7818e2dda0a0c353036e2ddc0c28563018f031c147886b03bd031e5bb814103720d4c5bb8413136e031c08b41418eee1e1408b89b70371048e3c381a081d31704214941d041103969a093b2817b02b45c340b9823a3b1c0df8f76816b02b45e04007855a001c16b8010800f001c156800d04bd00fe175876f02b90036197819e800f001c2fa842d05b6190400680b500960cd421680070b9e44c43e085f50c8200eca2f82d30d9613a201dc03f007a1222006c00d0f0a102c00380fb05b6382c2e7842d282a38dc9c4941126ba1d3c01d400d834200341db822a801b001c2fa842d0c82112ca63400790d600cc00b9467236a00340a3840b0ba60fac00381f8801b21ac0198017085a102c00687d3017a0394898400d90d600cc00b805f220a0ab4006857528ce46d405c830d271a0c1205cc40b016a050400380b901c902d60a18488801b10b490e840b085a048c05a886b0066005c02f9105055a482c02280692402050c0c9851f0b3e0c3418280e90562107c149800d076e089a0a3c86b0066005c216840b0fa647fc23f9130824707fc09185812829048e0fc81ff039a048a003c42d252e001c898414381f602d421680bd031200cc00b92010c9a1604a0a81b101d20aeca2f822b01f600cc00b874b22324d0405740e9885a102c0f380e9252e44c40a3800707de161c90040e9885a102c2c0858f0286480205cc42d282e064a052c33f02ae50c2046c1b90f16076a000c5f10ac20cdc11e8001046e0152000c50b081a0cdc1f080a50be2023404c8135026e03a407180b902ce0be44cb837b06ee000415e83ef086e1744416872f05961db2052c09903e607ac04284690306020404385610be2023419b850b014a0154206827b132e0ddc99c837b09ee0d3414b82850cda1b7421b82be870305cc12682b8811b15841cf838107c20ee41dd823d00aa0234358824b057209dc10689b902e10e061dc800e800b00141fc92ae8597103429782cb069b0d341dc83d286fb0e9c01143798a164ad202ec2a900ba09421bac6770b1907562df819103a90016002937486e700149d1436d800a1732007c005001d017e002805e865300141944369800a14021b3c00526890d7e002934686bb0014970435b800a4e0a1abc005288d0d56002837486a300149984349800a48a2199c00514650cb60028d08864f00144e94323800a2bea187c00516150c360028ab8860b001454f4303800a30da180c00517d90bee0028b1c85e3001456142ef800a285a176c0051a890bae0028c8c85b300145d342c1800a330215cc00519e10ad60028d0c8563001456a42ab800a34ea154c00518450a9e0028b4e854b0014682429f800a347a14ec00519610a6e0028d48851b00146384287800a309a140c005179109f60028d3e84ef0014691426b800a352a134c0051831096e0028c0684a300145fc424b800a303a121c00514fd08e60028b38846b00146204227800a2ab2110c0051651086e0028ce084270014672420d800a3322105c00519d108060028b5283fb001459941f7800a2d5a0f8c00515d107960028b4283bf001454741db800a31320e7c00517b9071e0028c668373001462b41b5800a2ec20d9c005177d06b60028b9a834b00145e241a3800a295a0cfc0051955065e0028cb482e7001464c4171800a349a0a9c005185505460028ada8253001465c4117800a31d2089c0051a6d04360028d2c821300145654101800a334a07fc005194503d60028c6081e310040f840ef8b82106c1d4818f0b2a44e41e0921a81bf107426940d78b862834073851b0bdd03461d983ab1561032e1fc831907664fba05fc3f7239e5132059c005179a3434674805d1a91028e2d78e5880ab00140468095181e33245d883fd1a46326421280a309ee315c14a805519e1028e002808d176233246918095181e326469383fd19e21c54212805503ee131a04ac005011a348c8828005001e32641f0800519e233245d881e118ae03d404a8d26812f0014626871518e10236002856f012e02343bb80a319ca2fe427b91031882330415c815c8147023404b80050eee15bc5b584f72206319c67f82fb1955025ea29808c812b1ddc0cf81a2811b00142b78cdb000a15bc04a94810ad602342b580050ade502469d4095800a0fe400783e1220a34fc6a18cdb18ce32ac08b8cfe811b00145e283ad0f660c7c18c8b7d046e2e32045c00519b5019682990f920cd007600b80332642007498f4057800a31043d98c6c80a7001462b822f1991)) (q (ReplayFast.packedGroup 6 0x6c0474109810220da080c583040903de013808a80fb01f401040df847207dc06f81f081eb04ec0f58238817f083413b822902e102962668189004102662a886728043008468780a50132053c5da80f51baa34a204cc0f501321e1c07b814f021202fc1db8099024614d407b8bff04f102fe05f810101321e1c07b814f0213158c14280fe820302640918c12817f02fc10181010ab60262080c0f719a20edc67b827881ff06147c340f581ee017a05fc14f176a16ac67a833f01ee017c1d292c724f603dc02f80990f9242e40a78bb5014a34cc9f68c1509ca20cc06340a58ac602663c280f703ca04243eb8099080e07cc11e8cf504d24fb405f409999ea040407b81e5029e2ed409f87c902ae0f7c34287cd100a02642d588328133053c5da83fd01ee07940f080f5066a102467a833f014a08b404c82d1254e0a4c93480fe821303dc0f2814f176a1f2c084813f020104263c2814f176a101c0f98339076e0a0c26440f78ade053c5da85f1021204343c28e7f0f9e1fc4056832908024a2407b800c821b4a3407a40bfa4f6044a010c021021a33d40a78bb507ee05dc02f85630ab600cc12f8d28804304342b1802102de08ec0868c8519ea1de42b7836f176a0fe497d805f04760ea405f843b193e34c440f815f0fe6202c2868c1484c30ecc05f402184760084130831919490986086856f04760dbc2b18bb507f233d41308b15193e097c2ad8ca084c3043467a836f07f22ed413085630ade0c541f68b0518ba097c2ad8c5e84c31424086423b82de171c086416f9a5e00860108bb5029f4b240864141877a3b5a010c02119ea0fe40b785ab004220843e5814e804300840a0823b149e14a45648cf50272098211dc1410042043401c8bb52812158c564414199ea0e9c0108cf5021a2a9c0a092f3176a14740a8c151103d0506010810d149e156c0108aa7006616f411d8bb502fa33d40a08ac884770084476816719e90086010855b0219008608685630f0605dc288823b04f6017c2de810d0a220ecc08685630f0610741fc927920061a4c3a786e10db20c44342802113c62ed42d384cb182909ee20e810d182e2d0469884cb07660a3a11dc27b00be05de2b7810c80970cdc05d81770476012c1694167875210741fc8166851f1f845da414fa61a03ec242882110520a3c46a814e851f04342de80330aaa15846948dd500bd053e85e8d8f218a188c4fc841d25761da432586e50cee053a142c14d24da0bf213dc5c107f20b7c67a427999ea06bc917425f832a0ea48374243859e2aa2118cbbb015a318a05cc11d071602e20d6c3ab197505860d5906920ce419424e8cf482770ecc1d8820c815300d40f8822102c20a9a01ac373015206b200cc019228a009c01a820b004e0fe42ca82c0806b03ec1d783f3064a057c01985570a520aaa00cc43906ae00641d783f301f6106c2bc815f103e00cc85c92fb027604a401a82308277106c2bc881f21720ba490982b4803310e4013813b02ba090c1fc80d3004e106c07d8019087600cc40f92fb217208c41054243804e0ea416041e9a53e00e20a8c8c902a1059e4db84ed0fc249e40b380210dca19dc38985f882a31e9429040fd8b8203f204fc40f02a20bfc03f81e904861d4c8d587bf086a01a46b987d3236a027a121c02302a20bfc129835b0485094e1fc84030371090e0a8807f04fa00bc0d1c4550049054601382f1061a068c1d483f904a6090c0af93ef0066207c85c93ed25f60542129c027061a094c92a815084a70bc40d183a907f211541244069a35601a43df4015802a0b02104c0fb041106d6125820d036a521414f4249811a00ca120c0c31e96082610481c6847f0b6c18c911926d103862e780e127a108f62168754846f073c0038b768457031c11a40e59daa03947bc42298af60ae2113c33f06be4b1a111d25502e107360e685fd19f9087e1209185008204da10ec0f9011d07260ad81c88413004405681b2816b02d456941ff8a0e45bc8c941f5841a0a7c3b782b882ab05540b9842702e1055620e8419025102362b092550aae0554003808d005e022c15580251aa2017a0aac15503a3155c1554099822603d4211809882ab15840aa940903e21dbc16c403f85f600fc14e4155811a022a09dc15d063a0832054c159043502664098409066a225a046d25503e6026404681f30892067a046c1f300fe21ac017835d06a615840ff802503a207d402f83f910d6023440f88211192204c3e590bd0c9e06cc10f942b0f1a363c862813b02aa188c37380a903b61fa434383ca8153087c6b3869506e2094c44780a92375074614a81d103b507d62b0805f03e621ac017856100fe07fc0fa83f9011a208485e8ccd27861d7431181b30dce023441087cb103e1fcc111835d06a6375410486970d2a17da104c31905e507fe0f081b283eb0fe41ae886b1026207c02f808d896202320e8c1f310d600bc1fc80e706ba0d1440f880b0fe60b6c9c4824d06320e9c2e7898d141a0f6c1e8818b284a142c1c983cd05e61a4c279824909aa19c438281d1071e08fc2c841f3804e0042067c495019d06a61fb81f50116058415541a7805e067c9b48022825b09340ae4047897e011a04cc09901ce0cdc4c68a0d07ba069c0d481d1277604b2025c04b013507ae1d6822083bf133c8c08b228313062440e854f1285) (q (ReplayFast.packedGroup 6 0xe6a0c0c12516c902660cc819703020cc408d8339066e00146b281910b7e02642128d1b0efa463c38584571a2902665c28c311936325420080990efa4ed20ccc18b06722eac08d81810852065c19c81d51a29065e2b18004831735940024181818a0ce4605417d8e9e0fc2092c66f07f242e440f93e881af035c60d411f9dc6403410890148237017c2b7800481af0ecc02c40c5818a1e0c00240c5800a05f4002811f023647bc28884cb066e06dc06b91b50fa6031208fc11f000a14446ab411f800a060408f812523de004c2ad93ea830315b40024167a01a40740fa9014822304440b3900903ea40420b3c229043a40120acc16f02e60c4c0dc413d82ae03da091c86b0021044e37587508223403c80381f7202d043e1fc843a8187004410480c304821b5c7aa4107864208da078c31b060103be008831b033d03ae075865f044a0faa05ec1f3058102ae0e487c5033501160558503008902ae055831101e20d6c0778ff9017a043a078c56d008903be07d805102b102f67a6810702323d82022c0bd01e2044402f80791dae011405e813d00be04441928d151756101402c4045817a0ef408980f1024603bc02f831102be01e427480a30ab601140e68ec682bf1d34265413d817a03ec2b1813d02b307cc1de413d817a017c03c811101e23b5a091c507022702f402f8079022203c407d81f30281043e7fc810f1dad044605e81bf00bd03f60ef9181035903c607d80bd012103be18880d881930c6c190830280a31c7402840c784a23a6c16040bd8e3a02aa05ac017006502b61e1840907ba1382055c56f00a315ac07d80510072148407d81f3064a029e0da82b880db3e640838f5880a315bc188928b220a0d5a016c7d72172121c40f82c6801b0ce400580110ada0ce4005801124fa1e2419a80c3001a1b24016809100be01f45348a8b00a200442b18acd02b23b140af8eee805b1af419c800b0022141c3c4919303fe47842ae83d8801b0ce400580110f12141c00686d9066a1e648c981ff23c201b42ad8498801b0ce419783350016004493e8a9b0186141c93d8ad3151629a4213800d0156158c2b7802d159a017c0ac807d015a11ac70a878f014e0acc76040ad802215bc02f80a50ab613ac5678e1d03aa29ea055c3390016004493e8507001a29a435185630ade2b3402f815900fa3b0c2ad878f1e0a03ba006c00d0021029e758923b1d5500b635b86930672002c00885070ac600b410e822903e23c7c793855b0bcd00b619c800b002215bc048805f00fa3cbc35b8f2c801b15bc048400b801a02b4005805f001a0cd419c8311038e0bbc14a807724f6009421380b5000e00a40f180d3242607cc3eb87db01161fbca3087b90fce1fdc1d8822f07f60adc1a08343022200b4148828b22fe186c05580a7049e08f205ac1c7041206cc20080f702ae08bc0fd80f08017003419a80b5004e071c0458295045e0fec0058209036614fc0f087ed24d2008a005c08b066a071c19783390816002c9ae803300464e2429940b5815a0036197800d016a49f45c340b583de02f2056d27d0f1249ec8c985ad019205f419a8339018602b405a8166815b109c19a833901861e242b6855b01fa00cc0568231018e075408981a117ad032693e927b178205f493e80770f12464c2d6833503023d7c0c580c90fea1f1c0e181230711032670e80c924fa0cd409e8b7683032ddc5b280d324261f6c3fb813d827a2e8205ec00d017a05f62b7805e817b0cd419780bd0672030c00681678ada03f60db809100f23ab2077c4990149016603e884a800b0ce4002802e8093052c04f4005866e001419880290672094c0cf802324aa009422c8166801f197434e400581fa05f419c8059001e0c44017837d0806169c14a842505b6078c10188bf000a1f7c1778023103e1a2434386f50dee093485c87f31016204c9aa833d0a164f740c0805f031e03bc33780490c960d620c0c3b91c5e417c0d98777030200920bec331033d03f619b80fd06620c0a07ec337067206e40ed831105b605f497d811701fa1584187417d83720fe4101825c82cf023413e405983a2003c02c817d0555016619b833904a60cc4188819900b2059c2b59453054a0bb4138829a82cf0cc419b83390332016418883370672094c1ad81670eee065c011416786720d6c19b82530622008c0b3818b2356065e0d1827c82cf0c4419b833904a60cc41a4835b087a207c40587f30f52068c1468333032e09ac100828107320b943b1816680b30cc419c82b9053e09dc1c0856b06b608e40ca80590445066612f82b9053e09dc12583810ad606641ad81af1f4201643bb817084bf060c129825f0ad60d6c1b381af1f421d347ca425f85520a74152843f05d909760c181b90606076c146843f039d090e0cc9393068908f634a86448477195c9329188804312b4010407b80f60082116c4ab004108a62548020843b128c0104211894200820fbc49f004107d624e802083e312bc01041eb87e608420cec3b313e50596207819c828705940a140d781ae0232005c2db001500e607d803883cb2adc12e41818b560a8200dc01b0301069612d801903f906260fa823882ef169c2d581a482df0c7c18c830282bf18c49ab414f8ac617a42f2924280f301e401040bd817a30ca05ac0b518d1044e1218b96821b018c10e40138026) (ReplayFast.packedGroup 6 0xec4175818f01d1015e28585070022034c101801706aa140c048805f03e601e427c805704160ec418d81150f72209403f810f066a05c203fc01100eb031402f40578a0e142c008805f09f217042ed40518a16141c008805f00a203dc0d98017004a0704011405185ea142c283801100be07cc00b801f01ea155c00c803302e20ae44dc820c802f451400b40398a16004402880390185005e283807f0a16004428180170132106c03a805700fb15ac02f4075813210e42858011007201d4069807c80eb142c00880390a06142c00884f900be01e408a87b5217201d204cd27b005d01f603e82fa80ff142c008927b06ad01f600c817280eb081c0eb4073846e073c0f786ad045501be175815d02520a640e0830080d3096c18083192361018e1b3847880bb04a41b282ea80af06cc03580f6803f004407b801f00ae07cc02e8063220a01a415a82a51aa207f2034c01104ae00fc40f831d28de232414d87a50491018e02e8057003e0a7c0b882b90472129c124405d802201440f9801f00ba082c10682c102a21dca02ec1f3002200e40d9805d053e089c15c405d83e6004401c81b300a2007c0599409054a0334290405783e6004402b82ab01ee50240d9405780ae083414f86ff07fe007c00880390472056c0b8824b01ea0ae49f6833f1005015e008803900ae094400c822080af007c02b8c1b064635440a940578022006402f401fa4aa00d497d803300c6007c05a801100ae07cc0d98069062245140c1806f00ba10142df807304860572037c2c1054a096c175945b2781015e0f980a6803f01a4188806325f600d4019801103e6015c00f4069a4d6005a031c42f001a1dfc26491c3081614f405480fe802f00d400892fb002e01442b94017a4aa00d40f992fb0066005c02b80b5036605dc031806900e605b41524069a4aa00d40f992fb0066031c3eb87cb0351018e60d816d04a1015e92a803503e64bec019801100be006460d82510b4e1bfc982815b03d6215a00bd2fb006a00cc92a927b041a0a7c12582b90b7e06d400b8849047100d601a84f7000a1ddc8c793af00ae0de41ed83d10e721cb47724035806a018c97d80050eee15c42858233021218ac24c4063806a122c07a925525f606bc1b383bd1f2900d697d925500c6017c1b381af0069018e97d87770be2440c02a4057800a142c0824035830a00d47bb404b853e0ae441e827680930034460401f841a026411c401d844208bc1874009803e01240f485c90b5e00740a188b9088602dc05882590011012600f8039024e004200fc075003e07cc207804b009201a4070910500be4464031806f0f7e015a037c0db02320592031c0051fa63b5403e8267015e140c7e1932d026d007e03a80a300fe01d4051817902d2103c92b805f0136027c00f819304aa018c003806f013a01140688fd504da3b5a04ec0631daa035c05e401f813601d40518179081e495c2d7800703ce040c00f80c107d6376c04e85428137026c04fc50702bd026e03a840f24ae028c0b4800702f203ac19d82c300c608ea03fc00500fe040204cc0ab053d01d602f80750132035c07d8063000e026a04cc00700ea011407d809900be04ec1de8fe500ee3b5c048918b007a4884161867504c901d604c805f000e01d407e8005013e028207ed2c9002102f60088007059a034411d82c31fc901d602f80bd00ea03f40084103952e45cc45d40fd8ada01f203ac0bd00ea0c4404c80bb040a038688280e0817b026405e80bb220a027c070c16f0091027e05d9185220a001c2d7809f077a08ea05ec05f000e0044031809b82820ecc07e4099800e026405e87b7013602f404c80e109f20c2a070c0e10a0e3faa070c7b7000e45b206bc56d00f102f600380990022011402f813b01ae104418381f9005e16c40a69105011a00cc92a8155021e208c3e3819d032a02f448882a481af001c04c916d000e0264008804500be028609d947c8133017c0038005220a0264025813b009205bca3e409f8232085c8f781cb0885026e8828a96803f16bc2e4801e80c7026c03184dd1e8222e204dc5c923de44c403083d12821015e093805f000e001488280690142015c0b78007013d015e0aa816f26ba04ec7e1809b00ad02862d8916908ed026e117808a80d344140b78005000e01a4070815504a6026c090814b26ba0d7c7e180150142115402b822f0425028608b822f0415026e003825300be027c9ae83bd0136045c788820a81373f0c00a805f0a56051c78882128093001c0dc8005220a05cc1898049037205cc189820d00a63f0c92d81c524a2489492c85b104ea1bfc14f404b9c3e02842cf805f05fe4414050809b290e0014003804b030e04ec0f283bd031200fc18c823f0fbe0b0437f82a4819704f40d940c580f23b5204cc361000b00142b180051aca066408d809903020014198856d018a035c5c583b300fa032c41187c727c22e9206bc19902360ecc08140c5800a15b40cc83f90302026408d80c501ae2da2081c199018a060404c833102060c441fc811b087620843e5944d1a71066604c81810672345a0cbced904523b7a0c8cf7f1f0207c475f418b8322062c11682291e2906468428f130042422a0c5cf0f03e2421a0c0c55b000904967df822d1f79026604c83310236031400283110316158c3c18125183606041308415275e)))) (q (q (ReplayFast.packedGroup 6 0x4aa400180110f0a142c002800900260edc00a92a9000e000c00885f1001606bc1b38785000a1acc92d8fad1f66006c00b82631f49006e00180110f0a1a4c00983b70be2002c02f801d0d36105400a8007035e0d9c9548fad06da0e7c039830303b6025c11a816b04fd005e00a800300220014157802302ea067a009c003259e0042005c0170cfe1e140018011000a002ca1383b709921a443cc8637041d002e00180110be2017c00b86b30cfe1a4c3c2850b00264b54348800b0c6a0014049855f0e76007c052803b0035007e002849509d604d401d808e8037157c8d1808f01c6033a009c0030022005c3598015255200140098615278e139a009c003002217c402f8037036610141cf85570abe016400940178d261e1400180110be2142c00286e30ce219b402f80170036007420484e107c60f743408289089e0d8c6b7810a803b496c005401b8f0a000c008850b000a1b8c338869b07b6024c22887450cce0b5200bc00310620042005c1b3002a002c039811703b6070411a400b8366005c0ae82c10256002a00bc007000600440028219045e017418040158006112400840138006004400085f1000e0a9460d82a70536070410d400b800e082c16093ed04a1002637180af23ca4522000c00b001200041ad8013002a157c00980030022112428593dd00160024000835b000a1d343a4906920d618541148e1520c900560038003002200141b381af0e9a3eba009c0030022112428593dd001600240008007000a416c1c0805f002e00a2005c001002606cc00180110a1611249ee835b000a002c7f28fd5157a09bc1b683811ff60c6417d82eb04da001c0018011000a3b5c0208069279200b49f6400b800e000400180110a1611249ee8437000a0ef4005874f2292353416e400b877a000c008850b08924f7400283d7026604dc018800b0e961d0439a914900820c2401586dd069e091a005c0030022001c1de800b284a018a009c00100be000c00880bb0a16112400280130262020c00d8015077a00fc11f80228037000c09780108027000c00880bb0a16001409b84110006004405d80010026006ca07802a8037000c1738010802f005c011401986ce07b200bc2530b2a009200ac0010312155c05f400b800a142c02340098006004422481588003002400180110a160004002844902b24f74a4980030022112428593dd0002002c0ac8003002200140d3400b800a0ee410f400980060044285856100020014224815927ba002400591f523ca1b72005c0030022020404381dd0a16001430a81d903a61cdc43a888100150026001801100021584224850b27ba05640408087010a077400291a5001218540ec81d309821cdc005c17d06be0582004c003002202140ee8005048a074c18b81ab0045001e001801110d6001c00587490e9e0052003c00b000e005c3a680090ace000c008850b220a00141ad8fe51ff23fec137821d1faa47a47fb40178012159c00180110a1600143719025203a07c41148ee31086403200ac35b2005002e001800b0021002600180110012002e002852703a62832004c009011a15ca004c00300220014005927f0a16157c2b8835b001206cc00a80e7137900562d5840503de4954882815501be0a8c025400b8016005c14c800300224414285800501e605541af805f002a00240d985ab080a078400c8173057208340b8944b067e0b8476492c704ee155c14f40198632058a00ac00b0012000c0089105002a000c008800b001206cc2859105000a017c14c835f077a03cc0aa808b02ae01ac7c583810036511200bc00b0012000c0089105002b4a34a418054801700240018011000e002c04680948017000c0089105000e05641af850b000a0ef4834805b003a002c03293b706d24e5a005d10502b200240d985ab00a600541a485490259001e09180038032000c14c80070006441406440078032002c945801e80070064005928b004e001c00c800b01f6017c065802f08121e14403800301e2005a001c027000e017c07b81b3003200bc09f87c92172002c204878508a61054065843901f6356c001803301ca157c03c4033803200bc07d84090f0a201c077402f800e009c02f801f064208aa00fc00700be032c0138019001603ec00bc07701c9001e00c800b251603ec00f8033002e00643c280dd0016001c02f804f1daa00bc078818f004500ce2af8090805f03ec06c93671d8d005e00c878501ba03ec0058007003e4e2401381ef0a06005c01c883a803f006407d800b000e013c1b381af1d8e3e4c01d809101120184281806c803300bc07d801f0066006403e403380ae009407b804507f20144013835f0876208485e87cb01f601d401981391e6e0b8c388870d064e096c00481b31cfe363c1ba90c480eb02340144057a4aa03ec97d8033008a0fe4028802706be10ec40f90b9003e015c74d802880af15ac0d2405186ba106c20c841705d6363412d404f81f6013c05a807700bd013e2af807a802f005c2818323009e041c03c857e80731b1c056401780a200e400b928a8073142c28380510ad6007a00bc0390656142c28380110016005c012819f042a00ba01cc5070072014628585070022014402b807500160cea03ac50b0a0e004402880570192140c048807480af140c28580510a0e004402f81f300f2005c02b812902ba) (ReplayFast.packedGroup 4 0x10c3d0400d8012007c0148009003e448c0058009003e008c021804d0019008e004801f08f5003e0bf88950045003602f863907120642002c01d000a007c00587d308f500160068005001e02942a5869d00561d340bd402b800a0d2a007c00d000a074c8d0803d0056074c086854b0221003689680a50a96003c44180710d3a002c00c86e10db200343cc82c505920d1c6f9908906fe0ef2010c031024a00840f88fba8047004c0388023003606dc017401b8036135c2ce4023802600948cd84d70b3a017c011915a806b000c04840339ff23fec1148ff480633b3476582291d9d00be0a484db036100060248000805b053c000402b86c20002014c18d0001009e8c98000804b179400040238aca000200fc563000100762ad80008037171400040198f06000200bc5ed000100562f58000802717a400040118b5e0002005c56f000100262b68000800f141c00040038a12000600380090006004427b8000800f00240008009002a05640018011000e001401a877725f615ac00c4009a4f61e140018011000a002428580ec8013000c00885f1002a001c349800b00be0d9c009839f076e002401b81b300de0d5400d8017050e084c0e0832c802f001c2de801704b603541604017849a005a00dc00702a6082c0b580d4802f4f54a0d4009802a)) (q (ReplayFast.packedGroup 3 0x5e0c581bd032e3b72007c019004d0016004800d0016003c8cc80048023005c00d80018012007400688810976002c02f8001003e004478281bf0239006e00b8749004d005e006800b00be000c0048023004202e46e2817f0026009400b801d003e135c00d802d028a1bb408940238012002c01a8009001a0074011888300523ed41148fb6805300240148fbf04e63eaa014c2291f35008e0018f96801b000c004800d0046005c08f40238016002401a400d80060024088874902cd000e004801d0016007c91d8003001a017c23280b8801b03e423d4003801600240068003004a00a491d801d00461f4c05c805e8053) (q (ReplayFast.packedGroup 1 0x3b8a001c00700021d343a78009203a409410e90148003000c004800b00be00340028011001e004c00a8001002e019c8e3803303763df481282292039) (ReplayFast.packedGroup 0 0x700021d343a78009003a007c001901d204a08a40f8900d0966)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31211 : (runProg 6 (evenMask 217) (s31211,get4 s31211 0) p31211).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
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
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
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
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h16 h20 h38 h56 h62 h64 h80 h84 h91 h102 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s31211 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3563,(R (R Z7442 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z722,Z4571,Z722,Z722⟩,⟨(R u29 Z1508 29),(R (R (R Z5249 u38 38) u91 91) u102 102),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2506 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z172,Z3771,Z7676,Z172⟩,⟨(R u20 Z1005 20),Z4783,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1763 u102 102),Z5520,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2720 113),Z6548,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z357,Z4048,Z357,Z357⟩,⟨Z1190,(R Z4954 u91 91),Z1190,Z1190⟩,⟨(R (R Z2055 u39 39) u56 56),(R (R (R Z5679 u38 38) u91 91) u102 102),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R Z2970 u60 60),Z6821,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z506,Z4252,Z506,Z506⟩,⟨Z1359,Z5102,Z1359,Z1359⟩,⟨(R u109 Z2313 109),Z6024,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3300,(R (R Z7196 u16 16) u80 80),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3615,(R (R Z7475 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4619 u38 38) u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1565 29),(R (R Z5284 u38 38) u102 102),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2526 49),Z6404,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z244,Z3823,(R Z7786 u64 64),Z244⟩,⟨(R u93 Z1077 93),Z4825,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1822,Z5545,Z1822,Z1822⟩,⟨(R u120 Z2818 120),Z6660,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z386,Z4103,Z386,Z386⟩,⟨(R u20 Z1213 20),(R Z4979 u91 91),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2136,Z5737,Z2136,Z2136⟩,⟨(R u124 Z3031 124),(R Z6847 u64 64),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z542,(R (R Z4388 u38 38) u102 102),Z542,Z542⟩,⟨Z1414,(R (R (R Z5129 u38 38) u91 91) u102 102),Z1414,Z1414⟩,⟨(R u45 Z2330 45),Z6078,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3339,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3661,(R Z7500 u64 64),(R u65 Z64 65)⟩,⟨(R Z930 u84 84),Z4733,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5438,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2575,Z6444,Z2575,Z2575⟩⟩,⟨⟨(R Z296 u102 102),Z3875,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1132,Z4852,Z1132,Z1132⟩,⟨(R u108 Z1858 108),(R Z5593 u91 91),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u120 Z2875 120),Z6750,(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4155 u38 38) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1260 29),Z5015,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u108 Z2217 108),(R (R Z5806 u38 38) u102 102),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u124 Z3091 124),Z6889,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R Z586 u16 16),Z4468,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1469 29),(R (R Z5164 u38 38) u102 102),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2398 45),Z6210,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3424,(R (R Z7398 u16 16) u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3733,(R Z7611 u64 64),(R u65 Z115 65)⟩,⟨(R Z988 u91 91),Z4755,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5468,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2615 113),(R Z6492 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z331,Z3983,Z331,Z331⟩,⟨Z1152,Z4910,Z1152,Z1152⟩,⟨(R u103 Z2011 103),Z5633,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u120 Z2891 120),(R (R Z6791 u16 16) u80 80),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z478,Z4212,Z478,Z478⟩,⟨Z1323,Z5062,Z1323,Z1323⟩,⟨(R u124 (R u108 Z2278 108) 124),Z5981,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨Z3211,(R (R Z7071 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4514,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1492 93),(R Z5223 u91 91),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z6309 u16 16) u80 80),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3496,(R (R Z7421 u16 16) u80 80),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3570,(R (R Z7447 u16 16) u80 80),(R u1 Z15 1)⟩,⟨(R Z747 u16 16),(R (R Z4594 u38 38) u102 102),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1528 93),(R Z5257 u91 91),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2511 113),Z6350,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3794,Z7699,(R Z188 u84 84)⟩,⟨(R u20 Z1009 20),Z4802,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R Z1788 u39 39),(R Z5525 u91 91),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u62 Z2752 62),Z6564,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z365,Z4066,Z365,Z365⟩,⟨Z1196,Z4960,Z1196,Z1196⟩,⟨(R u103 Z2065 103),(R Z5693 u91 91),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R Z2997 u126 126),Z6826,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z511,Z4326,Z511,Z511⟩,⟨Z1370,Z5108,Z1370,Z1370⟩,⟨(R u109 Z2317 109),Z6036,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u120 Z3310 120),(R Z7214 u64 64),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3619,(R (R Z7481 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4655,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1569 29),Z5302,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2530 49),Z6410,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z255,Z3847,Z255,Z255⟩,⟨Z1099,(R (R Z4829 u38 38) u102 102),Z1099,Z1099⟩,⟨Z1830,(R (R Z5553 u38 38) u102 102),Z1830,Z1830⟩,⟨(R u120 Z2822 120),Z6713,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z395,Z4120,Z395,Z395⟩,⟨Z1230,Z4986,Z1230,Z1230⟩,⟨(R Z2158 u44 44),(R (R Z5754 u38 38) u102 102),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z3051 u91 91),(R Z6855 u64 64),(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨Z556,Z4420,Z556,Z556⟩,⟨Z1419,(R Z5137 u91 91),Z1419,Z1419⟩,⟨(R u45 Z2336 45),(R Z6098 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3359,Z7321,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3689,(R Z7511 u64 64),(R u65 Z68 65)⟩,⟨Z934,Z4738,Z934,Z934⟩,⟨Z1645,(R Z5447 u91 91),Z1645,Z1645⟩,⟨(R u49 Z2579 49),Z6452,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z300,Z3880,Z300,Z300⟩,⟨Z1136,Z4861,Z1136,Z1136⟩,⟨Z1863,Z5603,Z1863,Z1863⟩,⟨(R u120 Z2879 120),Z6767,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4168,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1278,(R (R Z5023 u38 38) u102 102),Z1278,Z1278⟩,⟨(R u108 Z2223 108),Z5846,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u124 (R u108 Z3095 108) 124),(R (R Z6933 u16 16) u80 80),(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R (R Z4477 u38 38) u91 91) u102 102),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u29 Z1474 29),Z5178,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2412 109),Z6246,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3451,(R (R Z7405 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3741,Z7635,(R u65 Z125 65)⟩,⟨(R u20 Z993 20),(R (R Z4759 u38 38) u102 102),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5480 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2628,Z6504,Z2628,Z2628⟩⟩,⟨⟨(R u103 Z336 103),(R Z4002 u91 91),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1160,Z4916,Z1160,Z1160⟩,⟨(R u103 Z2021 103),Z5646,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u49 Z2908 49),Z6795,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z491,(R (R Z4219 u38 38) u102 102),Z491,Z491⟩,⟨Z1330,Z5067,Z1330,Z1330⟩,⟨(R u108 Z2283 108),Z5988,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7078 u16 16) u80 80),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4519 u38 38) u102 102),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1496 93),Z5228,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u108 Z2472 108),(R (R Z6314 u16 16) u80 80),(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3519,(R (R Z7425 u16 16) u80 80),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3578,(R (R Z7455 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z771 u80 80),(R (R Z4598 u38 38) u102 102),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1534 93),Z5267,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2515 113),Z6362,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3811,Z7735,(R Z192 u84 84)⟩,⟨(R u20 Z1015 20),Z4812,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R u103 Z1798 103),Z5532,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R (R Z2785 u102 102) u126 126),Z6580,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4076 u91 91),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1201,(R Z4967 u91 91),Z1201,Z1201⟩,⟨(R u120 Z2076 120),Z5710,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3016,Z6830,Z3016,Z3016⟩⟩,⟨⟨Z519,Z4366,Z519,Z519⟩,⟨Z1380,(R Z5115 u91 91),Z1380,Z1380⟩,⟨(R u109 Z2321 109),Z6052,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3321,(R (R Z7293 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3635,(R (R Z7486 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R u20 Z895 20),Z4672,(R u20 Z895 20),(R u20 Z895 20)⟩,⟨(R u93 Z1593 93),Z5420,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2552 113),Z6420,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z275,Z3854,Z275,Z275⟩,⟨Z1111,(R Z4838 u91 91),Z1111,Z1111⟩,⟨(R u108 Z1846 108),Z5567,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u103 Z2833 103),Z6721,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z402,Z4136,Z402,Z402⟩,⟨(R u120 Z1237 120),(R Z4995 u91 91),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨(R u108 Z2178 108),Z5768,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u124 Z3083 124),(R Z6862 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z562 u91 91),Z4428,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u20 Z1427 20),Z5143,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2362 109),Z6132,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3385,Z7341,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z88,Z3708,(R Z7556 u64 64),Z88⟩,⟨(R u20 Z943 20),(R (R Z4742 u38 38) u102 102),(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R Z1655 u80 80),(R (R Z5455 u38 38) u102 102),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2589 49),Z6460,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z306,Z3884,Z306,Z306⟩,⟨Z1143,(R (R Z4871 u38 38) u102 102),Z1143,Z1143⟩,⟨(R (R Z1894 u38 38) u39 39),Z5611,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u120 Z2883 120),(R (R Z6779 u16 16) u80 80),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z465,Z4194,Z465,Z465⟩,⟨(R Z1304 u91 91),Z5041,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2235,Z5960,Z2235,Z2235⟩,⟨(R u124 Z3100 124),(R (R Z6940 u16 16) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z599,(R Z4492 u91 91),Z599,Z599⟩,⟨(R u93 Z1484 93),Z5209,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z6294 u16 16) u80 80),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3456,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3760,Z7641,(R u65 Z129 65)⟩,⟨(R u20 Z997 20),Z4769,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1735 u38 38),Z5494,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6520,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z343,(R (R Z4013 u38 38) u102 102),Z343,Z343⟩,⟨Z1169,(R Z4925 u91 91),Z1169,Z1169⟩,⟨(R u103 Z2026 103),(R Z5658 u91 91),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u113 Z2939 113),Z6806,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z497,Z4229,Z497,Z497⟩,⟨Z1347,Z5089,Z1347,Z1347⟩,⟨(R u124 (R u108 Z2288 108) 124),Z5996,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨Z3260,Z7107,Z3260,Z3260⟩⟩,⟨⟨(R Z692 u16 16),Z4530,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1500,(R Z5235 u91 91),Z1500,Z1500⟩,⟨(R u49 Z2490 49),(R (R Z6325 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3531,(R (R Z7432 u16 16) u80 80),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3595,(R (R Z7465 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z776,(R (R Z4602 u38 38) u102 102),Z776,Z776⟩,⟨(R u29 Z1555 29),Z5272,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2521 113),Z6382,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3818,(R Z7747 u64 64),(R u1 Z207 1)⟩,⟨(R u29 Z1057 29),Z4816,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1815,Z5537,Z1815,Z1815⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z6600 u64 64),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z380,(R (R Z4087 u38 38) u102 102),Z380,Z380⟩,⟨(R u20 Z1206 20),Z4972,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u109 Z2121 109),(R (R Z5720 u38 38) u102 102),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3023 u60 60),Z6839,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z531,Z4380,Z531,Z531⟩,⟨Z1384,Z5121,Z1384,Z1384⟩,⟨(R u109 Z2325 109),Z6060,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3328,(R (R Z7299 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3644,Z7490,(R u1 Z44 1)⟩,⟨Z926,Z4689,Z926,Z926⟩,⟨Z1606,Z5430,Z1606,Z1606⟩,⟨(R u113 Z2556 113),Z6432,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z285,Z3866,Z285,Z285⟩,⟨Z1119,(R Z4844 u91 91),Z1119,Z1119⟩,⟨(R u108 Z1853 108),Z5580,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u120 Z2871 120),Z6736,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4146,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u120 Z1247 120),Z5007,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨Z2209,(R (R Z5796 u38 38) u102 102),Z2209,Z2209⟩,⟨(R u124 Z3087 124),Z6872,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z567,Z4450,Z567,Z567⟩,⟨(R u124 Z1455 124),Z5156,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2385 45),Z6178,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3395,(R Z7352 u64 64),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3716,Z7576,(R u1 Z99 1)⟩,⟨(R (R Z983 u84 84) u91 91),Z4750,(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨Z1659,Z5463,Z1659,Z1659⟩,⟨(R u113 Z2604 113),Z6474,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z326 u39 39),(R (R Z3939 u38 38) u102 102),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1147,Z4893,Z1147,Z1147⟩,⟨(R u103 Z2007 103),(R (R Z5619 u38 38) u102 102),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u120 Z2887 120),(R (R Z6783 u16 16) u80 80),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z472,(R Z4207 u91 91),Z472,Z472⟩,⟨Z1316,Z5058,Z1316,Z1316⟩,⟨(R u108 Z2272 108),(R (R Z5972 u16 16) u80 80),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u62 Z3176 62),(R (R Z7053 u16 16) u80 80),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4510 u91 91),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u93 Z1488 93),Z5215,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z6302 u16 16) u80 80),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3463,(R (R Z7415 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z159,Z3764,(R Z7666 u64 64),Z159⟩,⟨(R u20 Z1001 20),Z4773,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1759 u102 102),Z5510,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2687 49),Z6536,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z347,Z4031,Z347,Z347⟩,⟨Z1179,Z4931,Z1179,Z1179⟩,⟨Z2030,(R Z5667 u91 91),Z2030,Z2030⟩,⟨(R u62 Z2953 62),(R Z6817 u64 64),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z502,Z4234,Z502,Z502⟩,⟨Z1355,Z5095,Z1355,Z1355⟩,⟨(R u45 Z2302 45),Z6008,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z3296 124),(R (R Z7190 u16 16) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4553 u38 38) u102 102),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5242,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2498 49),(R (R Z6332 u16 16) u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3542,(R (R Z7436 u16 16) u80 80),Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3564,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u1 Z4 1)⟩,⟨Z724,Z4585,Z724,Z724⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5251 u91 91),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2508 113),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z174,Z3773,(R Z7687 u64 64),Z174⟩,⟨(R u20 Z1006 20),Z4799,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1765,(R Z5521 u91 91),Z1765,Z1765⟩,⟨Z2731,Z6552,Z2731,Z2731⟩⟩,⟨⟨Z359,Z4055,Z359,Z359⟩,⟨Z1191,Z4955,Z1191,Z1191⟩,⟨(R u120 (R u103 Z2062 103) 120),(R Z5687 u91 91),(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u124 Z2976 124),Z6823,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z507,Z4314,Z507,Z507⟩,⟨Z1363,(R Z5103 u91 91),Z1363,Z1363⟩,⟨(R u109 Z2314 109),(R Z6028 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 (R u120 Z3307 120) 124),(R (R Z7199 u16 16) u80 80),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3616,(R (R Z7477 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4620 u38 38) u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1566 29),Z5293,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2527 49),Z6405,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z247,Z3825,(R Z7807 u64 64),Z247⟩,⟨(R u93 Z1082 93),(R Z4826 u91 91),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1824,Z5546,Z1824,Z1824⟩,⟨(R u120 (R u103 Z2819 103) 120),Z6664,(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨Z389,Z4104,Z389,Z389⟩,⟨Z1215,Z4980,Z1215,Z1215⟩,⟨Z2146,Z5738,Z2146,Z2146⟩,⟨(R u124 Z3033 124),Z6848,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z543,Z4402,Z543,Z543⟩,⟨(R u20 Z1415 20),(R Z5131 u91 91),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6080,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3351,Z7309,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3663,Z7501,(R u65 Z65 65)⟩,⟨(R Z931 u84 84),Z4734,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5442,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2576 49),(R Z6446 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z297 u102 102),Z3876,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1133,Z4854,Z1133,Z1133⟩,⟨(R u108 Z1859 108),(R Z5597 u91 91),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u120 Z2876 120),Z6758,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4156 u38 38) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1261 29),Z5016,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u108 Z2219 108),(R (R Z5810 u38 38) u102 102),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z6893,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z4469 u91 91),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u29 Z1470 29),Z5172,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2409 109),Z6212,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3430,(R (R Z7399 u16 16) u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3735,(R Z7622 u64 64),(R u65 Z116 65)⟩,⟨(R u20 Z990 20),(R Z4756 u91 91),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5474 u38 38) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2616 113),Z6494,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3984,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1154,Z4911,Z1154,Z1154⟩,⟨(R u103 Z2012 103),Z5637,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u120 Z2892 120),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z483,Z4216,Z483,Z483⟩,⟨Z1327,Z5063,Z1327,Z1327⟩,⟨(R u124 (R u108 Z2280 108) 124),Z5982,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3228,(R (R Z7074 u16 16) u80 80),Z3228,Z3228⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4516,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1493 93),Z5224,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z6310 u16 16) u80 80),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3506,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3572,(R (R Z7451 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R Z748 u16 16),(R (R Z4595 u38 38) u102 102),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1529 93),(R (R Z5259 u38 38) u102 102),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2512 113),Z6354,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z189,Z3795,Z7706,Z189⟩,⟨(R u20 Z1010 20),(R (R Z4804 u38 38) u102 102),(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1789,(R Z5526 u91 91),Z1789,Z1789⟩,⟨(R (R Z2757 u38 38) u56 56),(R Z6568 u64 64),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨Z366,Z4070,Z366,Z366⟩,⟨Z1197,Z4961,Z1197,Z1197⟩,⟨(R u120 (R u103 Z2066 103) 120),(R Z5697 u91 91),(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨Z2999,Z6827,Z2999,Z2999⟩⟩,⟨⟨Z512,(R (R Z4334 u38 38) u102 102),Z512,Z512⟩,⟨Z1374,Z5109,Z1374,Z1374⟩,⟨(R u109 Z2318 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3318,Z7227,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4656,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1581 93),Z5306,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2532 49),Z6412,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z259,Z3850,Z259,Z259⟩,⟨Z1105,Z4831,Z1105,Z1105⟩,⟨Z1831,(R (R Z5554 u38 38) u102 102),Z1831,Z1831⟩,⟨(R u120 (R u103 Z2823 103) 120),Z6714,(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨Z398,Z4122,Z398,Z398⟩,⟨(R u120 Z1231 120),Z4990,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R Z2159 u44 44),(R (R Z5755 u38 38) u102 102),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 Z3079 124),Z6857,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z559 u91 91),(R Z4422 u91 91),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u20 Z1421 20),(R (R Z5139 u38 38) u102 102),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z6110 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3375,Z7324,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3690,Z7513,(R u65 Z69 65)⟩,⟨Z936,(R Z4739 u91 91),Z936,Z936⟩,⟨Z1650,(R Z5448 u91 91),Z1650,Z1650⟩,⟨(R u49 Z2586 49),Z6454,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z302,Z3881,Z302,Z302⟩,⟨Z1139,Z4863,Z1139,Z1139⟩,⟨(R u108 Z1864 108),Z5607,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u120 Z2880 120),Z6769,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z455,Z4170,Z455,Z455⟩,⟨(R u93 Z1286 93),(R (R Z5024 u38 38) u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 Z2224 108),Z5856,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u124 Z3096 124),(R (R Z6934 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z593,(R (R (R Z4478 u38 38) u91 91) u102 102),Z593,Z593⟩,⟨(R u29 Z1475 29),Z5182,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6256,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3452,(R (R Z7406 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,Z7637,(R u65 Z126 65)⟩,⟨(R u20 Z994 20),Z4761,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1712,Z5488,Z1712,Z1712⟩,⟨(R (R Z2649 u56 56) u60 60),Z6510,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z340,(R Z4003 u91 91),Z340,Z340⟩,⟨Z1161,Z4920,Z1161,Z1161⟩,⟨(R u103 Z2022 103),(R Z5653 u91 91),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2927 113),Z6800,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z492,(R (R Z4220 u38 38) u102 102),Z492,Z492⟩,⟨Z1335,Z5068,Z1335,Z1335⟩,⟨(R u124 (R u108 Z2284 108) 124),Z5990,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨(R Z3237 u61 61),(R (R Z7080 u16 16) u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4520 u38 38) u102 102),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1497 93),Z5229,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u108 Z2473 108),(R (R Z6316 u16 16) u80 80),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3525,(R (R Z7426 u16 16) u80 80),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R (R Z7459 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z772 u80 80),(R (R Z4599 u38 38) u102 102),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1552 u126 126),(R (R Z5268 u38 38) u102 102),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2516 113),Z6366,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3813,(R Z7740 u64 64),(R Z193 u84 84)⟩,⟨Z1042,Z4813,Z1042,Z1042⟩,⟨(R u103 Z1808 103),(R (R Z5533 u38 38) u102 102),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2787,Z6584,Z2787,Z2787⟩⟩,⟨⟨(R Z377 u16 16),Z4078,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u20 Z1202 20),Z4968,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u45 Z2084 45),Z5712,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3017,Z6831,Z3017,Z3017⟩⟩,⟨⟨Z520,Z4370,Z520,Z520⟩,⟨Z1381,Z5116,Z1381,Z1381⟩,⟨(R u109 Z2322 109),Z6054,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3323,(R (R Z7295 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3637,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u1 Z39 1)⟩,⟨(R u20 Z896 20),Z4673,(R u20 Z896 20),(R u20 Z896 20)⟩,⟨(R u93 Z1594 93),(R (R Z5422 u38 38) u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2553 113),Z6426,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z276,Z3855,Z276,Z276⟩,⟨Z1114,(R (R (R Z4840 u38 38) u91 91) u102 102),Z1114,Z1114⟩,⟨Z1848,Z5571,Z1848,Z1848⟩,⟨(R u120 Z2867 120),Z6723,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z403 u80 80),Z4140,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1241,(R Z4997 u91 91),Z1241,Z1241⟩,⟨Z2187,Z5773,Z2187,Z2187⟩,⟨(R u124 (R u108 Z3084 108) 124),Z6869,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨(R Z563 u91 91),(R (R Z4434 u38 38) u102 102),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u20 Z1430 20),Z5147,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R (R Z2381 u102 102) u126 126),Z6146,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3390,(R Z7342 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3710,Z7567,(R u1 Z89 1)⟩,⟨Z953,Z4744,Z953,Z953⟩,⟨(R Z1656 u80 80),Z5457,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2590 49),Z6464,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z308,Z3885,Z308,Z308⟩,⟨Z1144,(R (R Z4875 u38 38) u102 102),Z1144,Z1144⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5612,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u120 Z2884 120),(R (R Z6780 u16 16) u80 80),(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨Z466,Z4203,Z466,Z466⟩,⟨Z1307,Z5042,Z1307,Z1307⟩,⟨Z2241,Z5964,Z2241,Z2241⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6944 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4493 u91 91),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u93 Z1485 93),(R Z5210 u91 91),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6296 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3458,(R (R Z7411 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3761,(R Z7642 u64 64),(R u65 Z130 65)⟩,⟨(R u20 Z998 20),Z4770,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1736,Z5498,Z1736,Z1736⟩,⟨(R u120 Z2666 120),Z6528,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4014 u38 38) u102 102),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1170,Z4926,Z1170,Z1170⟩,⟨(R u103 Z2027 103),(R Z5662 u91 91),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2942,Z6807,Z2942,Z2942⟩⟩,⟨⟨Z498,Z4231,Z498,Z498⟩,⟨Z1348,(R Z5090 u91 91),Z1348,Z1348⟩,⟨(R u108 Z2290 108),Z5998,(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨Z3261,Z7110,Z3261,Z3261⟩⟩,⟨⟨(R Z693 u16 16),Z4534,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1501 29),Z5236,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2493 49),(R (R Z6326 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3536,(R (R (R Z7433 u16 16) u64 64) u80 80),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3596,(R (R Z7466 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z830,(R (R Z4603 u38 38) u102 102),Z830,Z830⟩,⟨(R u29 Z1556 29),(R (R Z5278 u38 38) u102 102),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2523 49),(R Z6397 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3820,(R Z7758 u64 64),(R u65 Z221 65)⟩,⟨Z1065,(R (R Z4817 u38 38) u102 102),Z1065,Z1065⟩,⟨Z1818,Z5541,Z1818,Z1818⟩,⟨(R u120 Z2815 120),Z6606,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z382,(R (R Z4088 u38 38) u102 102),Z382,Z382⟩,⟨(R u20 Z1207 20),Z4973,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u109 Z2122 109),(R (R Z5724 u38 38) u102 102),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3026 124),Z6840,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z533,Z4381,Z533,Z533⟩,⟨Z1385,Z5122,Z1385,Z1385⟩,⟨(R u109 Z2326 109),Z6062,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3331,(R (R Z7301 u16 16) u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3645,Z7495,(R u1 Z45 1)⟩,⟨Z927,Z4690,Z927,Z927⟩,⟨(R Z1627 u16 16),Z5432,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2557 113),Z6436,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z287,Z3868,Z287,Z287⟩,⟨Z1124,(R Z4848 u91 91),Z1124,Z1124⟩,⟨Z1854,(R Z5587 u91 91),Z1854,Z1854⟩,⟨(R u120 Z2872 120),Z6740,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u1 Z414 1),Z4152,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1248 u84 84),Z5011,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R Z2210 u44 44),(R (R Z5797 u38 38) u102 102),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 (R u108 Z3088 108) 124),(R Z6873 u64 64),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨Z568,Z4451,Z568,Z568⟩,⟨(R u124 Z1458 124),(R (R Z5158 u38 38) u102 102),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2386 45),Z6182,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3399,Z7354,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3718,(R Z7577 u64 64),(R u1 Z101 1)⟩,⟨(R (R Z984 u84 84) u91 91),Z4751,(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5464 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2605 113),Z6476,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z328,Z3976,Z328,Z328⟩,⟨Z1148,Z4897,Z1148,Z1148⟩,⟨(R u103 Z2008 103),(R (R Z5620 u38 38) u102 102),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u120 Z2888 120),(R (R Z6784 u16 16) u80 80),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨Z475,(R Z4208 u91 91),Z475,Z475⟩,⟨Z1317,Z5059,Z1317,Z1317⟩,⟨(R u124 (R u108 Z2274 108) 124),Z5974,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z7068 u16 16) u80 80),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4511 u91 91),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u93 Z1489 93),Z5216,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z6304 u16 16) u80 80),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3464,(R (R Z7417 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3765,Z7673,(R u20 Z160 20)⟩,⟨(R u20 Z1002 20),(R (R Z4775 u38 38) u102 102),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1760 u102 102),(R (R Z5512 u38 38) u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2688 49),Z6537,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z353,Z4032,Z353,Z353⟩,⟨Z1180,Z4932,Z1180,Z1180⟩,⟨Z2048,(R (R (R Z5673 u38 38) u91 91) u102 102),Z2048,Z2048⟩,⟨(R u62 Z2963 62),Z6818,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z503,Z4235,Z503,Z503⟩,⟨Z1356,Z5096,Z1356,Z1356⟩,⟨(R u45 Z2305 45),Z6012,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z3297 124),(R (R Z7191 u16 16) u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4555 u38 38) u102 102),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1505 29),Z5246,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2500 49),(R (R Z6334 u16 16) u80 80),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3555,(R (R Z7438 u16 16) u80 80),Z3555,Z3555⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3566,(R (R Z7444 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R Z745 u16 16),Z4588,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5252 u91 91),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2509 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z178,Z3774,Z7689,Z178⟩,⟨(R u20 Z1007 20),Z4800,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1786 u39 39),(R Z5522 u91 91),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2734,Z6560,Z2734,Z2734⟩⟩,⟨⟨Z360,Z4056,Z360,Z360⟩,⟨Z1193,Z4956,Z1193,Z1193⟩,⟨(R u103 Z2063 103),(R Z5688 u91 91),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u124 Z2987 124),Z6824,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z508,Z4318,Z508,Z508⟩,⟨Z1368,Z5104,Z1368,Z1368⟩,⟨(R u109 Z2315 109),Z6032,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 (R u120 Z3308 120) 124),(R (R Z7200 u16 16) u80 80),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3617,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4652,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1567 29),Z5297,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2528 49),Z6406,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z249,Z3830,Z249,Z249⟩,⟨Z1091,Z4827,Z1091,Z1091⟩,⟨Z1825,Z5550,Z1825,Z1825⟩,⟨(R u120 Z2820 120),(R Z6672 u64 64),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z391,Z4118,Z391,Z391⟩,⟨(R u20 Z1218 20),Z4981,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2156,Z5742,Z2156,Z2156⟩,⟨Z3037,Z6850,Z3037,Z3037⟩⟩,⟨⟨Z545,Z4404,Z545,Z545⟩,⟨Z1416,(R Z5132 u91 91),Z1416,Z1416⟩,⟨(R u45 Z2333 45),Z6082,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3352,Z7315,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3665,Z7506,(R u65 Z66 65)⟩,⟨(R Z932 u84 84),Z4736,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5443 u91 91),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2577 49),(R Z6448 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z298 u102 102),Z3878,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1134,Z4858,Z1134,Z1134⟩,⟨Z1860,Z5598,Z1860,Z1860⟩,⟨(R u120 Z2877 120),(R Z6763 u64 64),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4161,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1266 29),Z5020,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u108 Z2220 108),Z5838,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u124 Z3093 124),(R (R Z6902 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4471 u91 91),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u29 Z1471 29),Z5173,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6234 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3433,(R (R Z7400 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3737,Z7633,(R u65 Z117 65)⟩,⟨(R u20 Z991 20),Z4757,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5475 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2617 113),Z6496,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z334,Z3990,Z334,Z334⟩,⟨Z1155,(R (R Z4912 u38 38) u102 102),Z1155,Z1155⟩,⟨(R u103 Z2013 103),Z5638,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u49 Z2895 49),Z6793,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z486,(R (R Z4217 u38 38) u102 102),Z486,Z486⟩,⟨Z1328,(R (R Z5064 u38 38) u102 102),Z1328,Z1328⟩,⟨(R u108 Z2281 108),Z5984,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7076 u16 16) u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4517 u38 38) u102 102),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1494 93),Z5225,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u108 Z2466 108),(R (R Z6312 u16 16) u80 80),(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3508,(R (R Z7423 u16 16) u80 80),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3574,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u1 Z18 1)⟩,⟨Z750,(R (R Z4596 u38 38) u102 102),Z750,Z750⟩,⟨(R u93 Z1531 93),Z5261,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2513 113),Z6357,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3799,(R Z7722 u64 64),(R Z190 u84 84)⟩,⟨(R u20 Z1011 20),Z4806,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨(R u103 Z1796 103),(R Z5527 u91 91),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u120 Z2764 120),Z6572,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z369,(R Z4074 u91 91),Z369,Z369⟩,⟨Z1198,Z4965,Z1198,Z1198⟩,⟨(R u120 Z2073 120),(R Z5701 u91 91),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3011,(R Z6828 u64 64),Z3011,Z3011⟩⟩,⟨⟨Z515,(R (R Z4336 u38 38) u102 102),Z515,Z515⟩,⟨Z1375,Z5110,Z1375,Z1375⟩,⟨(R u109 Z2319 109),Z6046,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3319,(R Z7237 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z35,Z3632,(R (R Z7484 u16 16) u80 80),Z35⟩,⟨Z883,Z4670,Z883,Z883⟩,⟨(R u93 Z1582 93),Z5418,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2549 113),Z6416,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z261,Z3852,Z261,Z261⟩,⟨Z1107,Z4833,Z1107,Z1107⟩,⟨Z1834,(R (R Z5558 u38 38) u102 102),Z1834,Z1834⟩,⟨(R u103 Z2827 103),(R (R Z6716 u16 16) u80 80),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z400 u80 80),Z4124,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1235,(R Z4991 u91 91),Z1235,Z1235⟩,⟨(R u108 Z2176 108),(R (R Z5756 u38 38) u102 102),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u124 Z3080 124),Z6858,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z560,(R Z4424 u91 91),Z560,Z560⟩,⟨(R u20 Z1424 20),Z5141,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2356 109),Z6120,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3382,(R Z7331 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3691,Z7516,(R u65 Z70 65)⟩,⟨(R u20 Z941 20),Z4740,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1653 u80 80),(R Z5449 u91 91),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2587 49),Z6456,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z303,Z3882,Z303,Z303⟩,⟨Z1140,(R (R Z4869 u38 38) u102 102),Z1140,Z1140⟩,⟨Z1867,(R (R Z5608 u38 38) u102 102),Z1867,Z1867⟩,⟨(R u120 Z2881 120),Z6771,(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨Z459,Z4186,Z459,Z459⟩,⟨(R u93 Z1287 93),(R (R Z5028 u38 38) u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 Z2225 108),Z5954,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u124 (R u108 Z3097 108) 124),(R (R Z6935 u16 16) u80 80),(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩,⟨⟨Z594,(R Z4487 u91 91),Z594,Z594⟩,⟨(R u29 Z1477 29),Z5186,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2420 109),Z6270,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3454,(R (R Z7407 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,Z7638,(R u65 Z127 65)⟩,⟨(R u20 Z995 20),Z4762,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1733 u38 38),Z5489,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6512,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨(R u103 Z341 103),Z4009,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1164,Z4923,Z1164,Z1164⟩,⟨(R u103 Z2024 103),(R (R (R Z5654 u38 38) u91 91) u102 102),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u113 Z2933 113),Z6803,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z495,Z4227,Z495,Z495⟩,⟨Z1341,Z5072,Z1341,Z1341⟩,⟨(R u124 (R u108 Z2285 108) 124),Z5992,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨Z3258,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3258,Z3258⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4526,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1498 93),Z5230,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u108 Z2478 108),(R (R Z6318 u16 16) u80 80),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3527,(R (R Z7428 u16 16) u80 80),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z22 65)⟩,⟨(R Z773 u80 80),(R (R Z4600 u38 38) u102 102),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1553,Z5270,Z1553,Z1553⟩,⟨(R u113 Z2518 113),Z6368,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3816,Z7742,(R u1 Z195 1)⟩,⟨(R u29 Z1044 29),(R Z4814 u91 91),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1809 103),Z5535,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2802,Z6588,Z2802,Z2802⟩⟩,⟨⟨(R Z378 u16 16),Z4084,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1203,Z4969,Z1203,Z1203⟩,⟨(R u45 Z2090 45),(R (R Z5718 u38 38) u102 102),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z3018,Z6833,Z3018,Z3018⟩⟩,⟨⟨Z522,(R Z4374 u91 91),Z522,Z522⟩,⟨Z1382,Z5117,Z1382,Z1382⟩,⟨(R u109 Z2323 109),Z6056,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3325,(R (R Z7296 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3639,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u1 Z40 1)⟩,⟨(R u20 Z897 20),Z4675,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨(R u93 Z1595 93),Z5425,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2554 113),Z6428,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z281,Z3857,Z281,Z281⟩,⟨Z1116,(R Z4842 u91 91),Z1116,Z1116⟩,⟨Z1851,Z5572,Z1851,Z1851⟩,⟨(R u120 Z2868 120),(R Z6730 u64 64),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4143 u91 91),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u120 Z1242 120),(R Z5001 u91 91),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2189,Z5774,Z2189,Z2189⟩,⟨(R u124 Z3085 124),Z6870,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z564 u91 91),(R (R Z4435 u38 38) u102 102),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨Z1451,(R (R Z5148 u38 38) u102 102),Z1451,Z1451⟩,⟨Z2382,Z6148,Z2382,Z2382⟩,⟨Z3392,Z7345,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3713,Z7572,(R u1 Z91 1)⟩,⟨Z954,Z4745,Z954,Z954⟩,⟨(R Z1657 u80 80),Z5458,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2591 49),Z6470,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z317,Z3886,Z317,Z317⟩,⟨Z1145,Z4884,Z1145,Z1145⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5616,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u120 Z2885 120),(R (R Z6781 u16 16) u80 80),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z470,Z4204,Z470,Z470⟩,⟨Z1310,Z5046,Z1310,Z1310⟩,⟨(R u108 Z2269 108),Z5968,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4494 u91 91),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u93 Z1486 93),Z5211,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2424 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3460,(R (R Z7412 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z141,Z3762,Z7646,Z141⟩,⟨(R u20 Z999 20),Z4771,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1737 u38 38),Z5502,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u124 (R u120 Z2671 120) 124),(R Z6532 u64 64),(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4015 u38 38) u102 102),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1172,(R (R Z4928 u38 38) u102 102),Z1172,Z1172⟩,⟨(R u103 Z2028 103),(R (R (R Z5663 u38 38) u91 91) u102 102),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2946,Z6812,Z2946,Z2946⟩⟩,⟨⟨Z499,Z4232,Z499,Z499⟩,⟨Z1353,Z5091,Z1353,Z1353⟩,⟨(R u45 Z2297 45),Z6000,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3263,Z7112,Z3263,Z3263⟩⟩,⟨⟨(R Z694 u16 16),Z4536,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1502 29),(R (R Z5238 u38 38) u102 102),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2495 49),(R (R Z6328 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3539,(R (R Z7434 u16 16) u80 80),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4604 u38 38) u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1557 29),(R (R Z5279 u38 38) u102 102),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2524 49),(R Z6398 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3821,Z7770,(R u65 Z227 65)⟩,⟨(R u93 Z1070 93),Z4819,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1819,(R (R Z5542 u38 38) u102 102),Z1819,Z1819⟩,⟨(R u120 (R u103 Z2816 103) 120),Z6608,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨Z383,Z4101,Z383,Z383⟩,⟨Z1209,Z4974,Z1209,Z1209⟩,⟨(R u109 Z2128 109),Z5732,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3028 124),Z6842,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z536,(R (R Z4385 u38 38) u102 102),Z536,Z536⟩,⟨Z1386,Z5126,Z1386,Z1386⟩,⟨(R u109 Z2328 109),Z6066,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3333,(R (R Z7304 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3649,Z7497,(R u65 Z62 65)⟩,⟨Z928,Z4692,Z928,Z928⟩,⟨(R Z1628 u64 64),(R (R Z5434 u38 38) u102 102),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2558 113),Z6438,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z290,Z3873,Z290,Z290⟩,⟨Z1127,Z4849,Z1127,Z1127⟩,⟨(R u108 Z1855 108),(R (R (R Z5589 u38 38) u91 91) u102 102),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u120 Z2873 120),Z6742,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4153 u38 38) u102 102),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1254,(R (R Z5012 u38 38) u102 102),Z1254,Z1254⟩,⟨(R Z2211 u44 44),(R (R Z5801 u38 38) u102 102),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 Z3089 124),(R Z6877 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z573,Z4452,Z573,Z573⟩,⟨(R (R Z1460 u84 84) u91 91),(R (R Z5159 u38 38) u102 102),(R (R Z1460 u84 84) u91 91),(R (R Z1460 u84 84) u91 91)⟩,⟨(R u45 Z2394 45),Z6184,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3403,Z7356,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3719,Z7582,(R u1 Z103 1)⟩,⟨(R Z985 u84 84),Z4753,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5466,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2613 113),Z6480,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z329,Z3980,Z329,Z329⟩,⟨Z1149,Z4907,Z1149,Z1149⟩,⟨(R u103 Z2009 103),(R (R Z5624 u38 38) u102 102),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u120 Z2889 120),(R (R Z6785 u16 16) u80 80),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z476,Z4210,Z476,Z476⟩,⟨Z1321,Z5060,Z1321,Z1321⟩,⟨(R u108 Z2275 108),Z5978,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z7069 u16 16) u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4512 u91 91),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u93 Z1490 93),Z5217,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z6306 u16 16) u80 80),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3465,(R (R Z7418 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3767,Z7674,(R u20 Z161 20)⟩,⟨(R u20 Z1003 20),Z4777,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1761 u102 102),Z5515,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2693 49),Z6540,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z354,Z4046,Z354,Z354⟩,⟨Z1181,Z4936,Z1181,Z1181⟩,⟨(R (R (R Z2051 u38 38) u39 39) u56 56),(R (R (R Z5674 u38 38) u91 91) u102 102),(R (R (R Z2051 u38 38) u39 39) u56 56),(R (R (R Z2051 u38 38) u39 39) u56 56)⟩,⟨(R u62 Z2964 62),Z6819,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z504,Z4250,Z504,Z504⟩,⟨Z1357,Z5097,Z1357,Z1357⟩,⟨(R u45 Z2308 45),Z6016,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u120 Z3298 120),(R (R Z7192 u16 16) u80 80),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4556 u38 38) u102 102),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1506 29),(R Z5247 u91 91),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2502 49),(R (R Z6336 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3559,(R (R Z7439 u16 16) u80 80),Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3569,(R (R Z7445 u16 16) u80 80),(R u1 Z13 1)⟩,⟨(R Z746 u16 16),(R (R Z4593 u38 38) u102 102),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1527 93),(R Z5253 u91 91),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2510 113),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z185,Z3793,Z7691,Z185⟩,⟨(R u20 Z1008 20),(R Z4801 u91 91),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R Z1787 u39 39),(R (R (R Z5523 u38 38) u91 91) u102 102),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u62 Z2743 62),Z6561,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z363,Z4062,Z363,Z363⟩,⟨Z1195,(R (R Z4957 u38 38) u102 102),Z1195,Z1195⟩,⟨(R u120 (R u103 Z2064 103) 120),(R Z5692 u91 91),(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨(R u124 Z2988 124),Z6825,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z509,(R Z4322 u91 91),Z509,Z509⟩,⟨Z1369,(R (R Z5106 u38 38) u102 102),Z1369,Z1369⟩,⟨(R u109 Z2316 109),Z6034,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3309 124),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3618,(R (R Z7479 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4654,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1568 29),Z5298,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2529 49),Z6408,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z250,Z3842,Z250,Z250⟩,⟨Z1095,Z4828,Z1095,Z1095⟩,⟨Z1828,(R (R Z5552 u38 38) u102 102),Z1828,Z1828⟩,⟨(R u120 (R u103 Z2821 103) 120),Z6676,(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩,⟨⟨Z392,Z4119,Z392,Z392⟩,⟨Z1229,(R (R Z4982 u38 38) u102 102),Z1229,Z1229⟩,⟨(R Z2157 u44 44),Z5746,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3042,Z6851,Z3042,Z3042⟩⟩,⟨⟨Z551,Z4418,Z551,Z551⟩,⟨(R u20 Z1418 20),(R Z5133 u91 91),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6090,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3353,Z7320,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3668,Z7509,(R u65 Z67 65)⟩,⟨(R Z933 u84 84),Z4737,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1639,(R (R (R Z5445 u38 38) u91 91) u102 102),Z1639,Z1639⟩,⟨(R u49 Z2578 49),Z6450,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z299 u102 102),Z3879,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1135,(R (R Z4859 u38 38) u102 102),Z1135,Z1135⟩,⟨(R u108 Z1862 108),(R (R Z5599 u38 38) u102 102),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u120 Z2878 120),(R (R Z6764 u16 16) u80 80),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4164,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1267 29),(R (R Z5022 u38 38) u102 102),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u108 Z2222 108),Z5842,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u124 (R u108 Z3094 108) 124),(R (R Z6932 u16 16) u80 80),(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4476 u91 91),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u29 Z1473 29),Z5177,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2411 109),(R (R Z6236 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3434,(R (R Z7403 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3739,Z7634,(R u65 Z118 65)⟩,⟨(R u20 Z992 20),Z4758,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5476 u38 38) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2626,Z6500,Z2626,Z2626⟩⟩,⟨⟨(R u103 Z335 103),Z3994,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1158,Z4915,Z1158,Z1158⟩,⟨(R u103 Z2016 103),Z5642,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u49 Z2902 49),Z6794,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z488,(R (R Z4218 u38 38) u102 102),Z488,Z488⟩,⟨Z1329,Z5066,Z1329,Z1329⟩,⟨(R u124 (R u108 Z2282 108) 124),Z5986,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7077 u16 16) u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4518 u38 38) u102 102),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1495 93),(R (R Z5226 u38 38) u102 102),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u108 Z2467 108),(R (R Z6313 u16 16) u80 80),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3512,(R (R Z7424 u16 16) u80 80),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3575,(R (R Z7453 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z767,(R (R Z4597 u38 38) u102 102),Z767,Z767⟩,⟨(R u93 Z1532 93),Z5263,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2514 113),Z6358,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3810,Z7733,(R Z191 u84 84)⟩,⟨(R u20 Z1014 20),Z4808,(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨(R u103 Z1797 103),(R Z5531 u91 91),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u120 Z2773 120),Z6578,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z372,(R Z4075 u91 91),Z372,Z372⟩,⟨Z1199,Z4966,Z1199,Z1199⟩,⟨(R u120 Z2075 120),(R (R Z5708 u38 38) u102 102),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3012,Z6829,Z3012,Z3012⟩⟩,⟨⟨Z518,Z4350,Z518,Z518⟩,⟨Z1376,Z5114,Z1376,Z1376⟩,⟨(R u109 Z2320 109),Z6050,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3320,(R Z7291 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3633,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u1 Z36 1)⟩,⟨(R u20 Z894 20),Z4671,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1583 93),(R Z5419 u91 91),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2551 113),Z6418,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3853,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1108,Z4837,Z1108,Z1108⟩,⟨Z1837,Z5566,Z1837,Z1837⟩,⟨(R u103 Z2830 103),Z6719,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z401 u80 80),Z4130,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u120 Z1236 120),(R (R (R Z4993 u38 38) u91 91) u102 102),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u108 Z2177 108),(R (R Z5760 u38 38) u102 102),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z6859,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨(R Z561 u91 91),Z4427,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨Z1425,Z5142,Z1425,Z1425⟩,⟨(R u109 Z2359 109),Z6128,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3384,Z7332,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3707,(R Z7521 u64 64),(R u65 Z71 65)⟩,⟨(R u20 Z942 20),Z4741,(R u20 Z942 20),(R u20 Z942 20)⟩,⟨Z1654,(R Z5453 u91 91),Z1654,Z1654⟩,⟨(R u49 Z2588 49),Z6458,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z305,Z3883,Z305,Z305⟩,⟨Z1142,(R (R Z4870 u38 38) u102 102),Z1142,Z1142⟩,⟨Z1871,Z5610,Z1871,Z1871⟩,⟨(R u120 Z2882 120),Z6773,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z463,Z4188,Z463,Z463⟩,⟨(R u93 Z1299 93),Z5037,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2230,Z5956,Z2230,Z2230⟩,⟨(R u124 (R u108 Z3098 108) 124),(R (R Z6938 u16 16) u80 80),(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4488 u91 91),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5208,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2421 109),(R (R Z6293 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3455,(R (R Z7409 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,Z7639,(R u65 Z128 65)⟩,⟨(R u20 Z996 20),Z4767,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1734 u38 38),Z5493,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u120 Z2660 120),Z6516,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u103 Z342 103),Z4012,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1167,Z4924,Z1167,Z1167⟩,⟨(R u103 Z2025 103),(R Z5656 u91 91),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u113 Z2934 113),(R Z6805 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z496,Z4228,Z496,Z496⟩,⟨Z1344,Z5088,Z1344,Z1344⟩,⟨(R u124 (R u108 Z2287 108) 124),Z5994,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨Z3259,Z7099,Z3259,Z3259⟩⟩,⟨⟨Z671,Z4528,Z671,Z671⟩,⟨(R u93 Z1499 93),Z5234,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2485 u80 80),(R (R Z6320 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3528,(R (R Z7430 u16 16) u80 80),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3593,(R (R Z7462 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R Z774 u80 80),(R (R Z4601 u38 38) u102 102),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1554 29),Z5271,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2519 113),Z6378,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3817,Z7743,(R u1 Z200 1)⟩,⟨(R u29 Z1056 29),Z4815,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u103 Z1810 103),Z5536,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2805,Z6593,Z2805,Z2805⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4086 u38 38) u102 102),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1204,(R (R Z4970 u38 38) u102 102),Z1204,Z1204⟩,⟨(R u109 Z2110 109),(R (R Z5719 u38 38) u102 102),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z3020 u60 60),(R Z6838 u64 64),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z525,(R Z4376 u91 91),Z525,Z525⟩,⟨Z1383,(R (R Z5118 u38 38) u102 102),Z1383,Z1383⟩,⟨(R u109 Z2324 109),Z6058,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3327,(R (R Z7297 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3642,Z7489,(R u1 Z42 1)⟩,⟨Z908,Z4676,Z908,Z908⟩,⟨(R Z1604 u91 91),Z5426,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u113 Z2555 113),Z6430,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z284,Z3861,Z284,Z284⟩,⟨Z1117,(R Z4843 u91 91),Z1117,Z1117⟩,⟨(R u108 Z1852 108),Z5576,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u120 Z2870 120),(R (R Z6733 u16 16) u80 80),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R Z405 u80 80),(R Z4144 u91 91),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u120 Z1243 120),(R (R Z5003 u38 38) u102 102),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z2205,Z5782,Z2205,Z2205⟩,⟨(R u124 (R u108 Z3086 108) 124),Z6871,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨Z565,Z4448,Z565,Z565⟩,⟨(R u124 Z1452 124),Z5150,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2383 45),(R (R Z6173 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3393,Z7347,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3715,Z7575,(R u1 Z92 1)⟩,⟨Z962,Z4746,Z962,Z962⟩,⟨(R Z1658 u80 80),Z5459,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2602 113),Z6472,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z323 u39 39),(R Z3927 u91 91),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1146,Z4888,Z1146,Z1146⟩,⟨(R u103 Z2004 103),(R (R Z5618 u38 38) u102 102),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u120 Z2886 120),(R (R Z6782 u16 16) u80 80),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z471,(R Z4206 u91 91),Z471,Z471⟩,⟨Z1311,Z5050,Z1311,Z1311⟩,⟨(R u124 (R u108 Z2271 108) 124),(R (R Z5970 u16 16) u80 80),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6974,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z605,(R Z4496 u91 91),Z605,Z605⟩,⟨(R u93 Z1487 93),(R (R Z5213 u38 38) u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2435,(R (R Z6300 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3462,(R (R Z7413 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3763,Z7654,(R u20 Z158 20)⟩,⟨(R u20 Z1000 20),(R Z4772 u91 91),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1754,(R Z5509 u91 91),Z1754,Z1754⟩,⟨(R u49 Z2682 49),Z6533,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4016 u38 38) u102 102),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1175,Z4930,Z1175,Z1175⟩,⟨(R u103 Z2029 103),(R Z5666 u91 91),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u62 Z2952 62),Z6815,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z501,Z4233,Z501,Z501⟩,⟨Z1354,(R (R Z5093 u38 38) u102 102),Z1354,Z1354⟩,⟨(R u45 Z2301 45),Z6006,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 (R u120 Z3295 120) 124),(R (R Z7173 u16 16) u80 80),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨(R Z695 u16 16),Z4552,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1503 29),Z5240,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2497 49),(R (R Z6330 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3540,(R (R Z7435 u16 16) u80 80),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3614,(R (R Z7474 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4618 u38 38) u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1564 29),(R (R Z5280 u38 38) u102 102),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2525 49),Z6402,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3822,Z7771,(R u65 Z232 65)⟩,⟨(R u93 Z1076 93),Z4821,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1821,Z5544,Z1821,Z1821⟩,⟨(R u120 Z2817 120),Z6656,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z385,Z4102,Z385,Z385⟩,⟨(R u20 Z1212 20),Z4978,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2133,Z5733,Z2133,Z2133⟩,⟨(R u124 Z3030 124),Z6843,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z539,(R (R Z4386 u38 38) u102 102),Z539,Z539⟩,⟨Z1413,(R Z5127 u91 91),Z1413,Z1413⟩,⟨Z2329,Z6070,Z2329,Z2329⟩,⟨Z3337,(R (R Z7305 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3651,Z7498,(R u65 Z63 65)⟩,⟨Z929,Z4707,Z929,Z929⟩,⟨(R (R Z1629 u16 16) u64 64),Z5436,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2574,Z6440,Z2574,Z2574⟩⟩,⟨⟨(R Z295 u102 102),Z3874,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1128,(R (R Z4850 u38 38) u102 102),Z1128,Z1128⟩,⟨Z1857,(R Z5592 u91 91),Z1857,Z1857⟩,⟨(R u120 Z2874 120),(R (R Z6749 u16 16) u80 80),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z429,(R (R Z4154 u38 38) u102 102),Z429,Z429⟩,⟨(R u29 Z1255 29),Z5014,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2212 u44 44),(R (R Z5802 u38 38) u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 (R u108 Z3090 108) 124),(R (R Z6886 u16 16) u80 80),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨Z579,Z4466,Z579,Z579⟩,⟨(R u29 Z1468 29),(R (R Z5160 u38 38) u102 102),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2395 45),Z6186,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3417,Z7371,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3722,(R Z7587 u64 64),(R u1 Z104 1)⟩,⟨(R (R Z986 u84 84) u91 91),Z4754,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5467,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2614 113),(R Z6490 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3982,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1151,(R Z4909 u91 91),Z1151,Z1151⟩,⟨(R u103 Z2010 103),Z5632,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u120 Z2890 120),(R (R Z6787 u16 16) u80 80),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z477,Z4211,Z477,Z477⟩,⟨Z1322,(R Z5061 u91 91),Z1322,Z1322⟩,⟨(R u124 (R u108 Z2276 108) 124),Z5980,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7070 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R Z612 u80 80),Z4513,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1491 93),Z5221,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6308 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3467,(R (R Z7419 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z163,Z3769,Z7675,Z163⟩,⟨(R u20 Z1004 20),Z4779,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1762,Z5516,Z1762,Z1762⟩,⟨(R u113 Z2708 113),Z6546,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z356,Z4047,Z356,Z356⟩,⟨Z1186,Z4952,Z1186,Z1186⟩,⟨(R (R (R Z2053 u38 38) u39 39) u56 56),(R (R (R Z5675 u38 38) u91 91) u102 102),(R (R (R Z2053 u38 38) u39 39) u56 56),(R (R (R Z2053 u38 38) u39 39) u56 56)⟩,⟨(R u62 Z2965 62),Z6820,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z505,Z4251,Z505,Z505⟩,⟨Z1358,Z5101,Z1358,Z1358⟩,⟨(R (R u45 Z2312 45) u61 61),Z6020,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u120 Z3299 120),(R (R Z7194 u16 16) u80 80),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R Z721 u80 80),Z4568,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5248 u91 91),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2505 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3561,(R (R Z7440 u16 16) u80 80),Z3561,Z3561⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31211 ok31211)
