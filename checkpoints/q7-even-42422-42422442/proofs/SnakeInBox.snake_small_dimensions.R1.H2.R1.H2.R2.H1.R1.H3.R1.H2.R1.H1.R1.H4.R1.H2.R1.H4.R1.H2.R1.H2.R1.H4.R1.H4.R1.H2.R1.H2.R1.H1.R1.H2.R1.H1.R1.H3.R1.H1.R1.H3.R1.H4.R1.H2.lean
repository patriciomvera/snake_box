import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s36630 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3252619) (lf 140751984590896) (lf 155653)) (node (lf 1400995) (lf 7896017195049270280216) (lf 1400995) (lf 1400995)) (node (lf 12953575599) (lf 85221546655756) (lf 12953575599) (lf 12953575599)) (node (lf 15369543845) (lf 127552744325132) (lf 15369543845) (lf 15369543845))) (node (node (lf 684626317392527492) (lf 12215148598) (lf 9076897093423981297774) (lf 684626317392527492)) (node (lf 1062952877763674252) (lf 112162400469046) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 13758980235) (lf 138004682096672) (lf 13758980235) (lf 13758980235)) (node (lf 16443662547) (lf 1099005861957632014) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731956877) (lf 1008901984982138926) (lf 9731956877) (lf 9731956877)) (node (lf 101716973740197) (lf 963857187447881758) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215151126) (lf 1062957274601717828) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 210014640652350) (lf 828752495148040224) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 48929945346069) (lf 7527046280379342618640) (lf 48929945346069) (lf 48929945346069)) (node (lf 3825639449) (lf 9298167918430513791028) (lf 3825639449) (lf 3825639449)) (node (lf 15101305045) (lf 738665108095631368) (lf 15101305045) (lf 15101305045)) (node (lf 3408183) (lf 1098968476816900132) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597587) (lf 3359103) (lf 1044942878038065208) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 954846689524039704) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 141300197728441) (lf 882790748645785614) (lf 141300197728441) (lf 141300197728441)) (node (lf 15503777959) (lf 1098955282677366796) (lf 15503777959) (lf 15503777959))) (node (node (lf 112709673787531) (lf 14228676692) (lf 112709673787531) (lf 112709673787531)) (node (lf 131403384971431) (lf 138552156323916) (lf 131403384971431) (lf 131403384971431)) (node (lf 61028197556295) (lf 1130533259848810532) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104664461525) (lf 8781397857995132813332) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10182981059645284720658) (lf 918839882200670272) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 9002857885867424759956) (lf 7084369473998944649260) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348821) (lf 1062968269717995608) (lf 53332287348821) (lf 53332287348821)) (node (lf 3482023) (lf 129749620228128) (lf 3482023) (lf 3482023))) (node (node (lf 84628054252200188107210760) (lf 819734302253563920) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 499763) (lf 7896125303430559924288) (lf 499763) (lf 499763)) (node (lf 15101321431) (lf 8707601867903835865096) (lf 15101321431) (lf 15101321431)) (node (lf 3260741) (lf 1108013062688784420) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11074117765) (lf 864780748316999696) (lf 8781713129760258621496) (lf 11074117765)) (node (lf 3288637449) (lf 116558836432926) (lf 3288637449) (lf 3288637449)) (node (lf 11953868503918561476612) (lf 1130537656821645332) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 139104127639725) (lf 9076473702282449567758) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 43433863667727) (lf 878301993499017246) (lf 43433863667727) (lf 43433863667727)) (node (lf 401455) (lf 7895981169550786134046) (lf 401455) (lf 401455)) (node (lf 16309199059) (lf 1071947981182058534) (lf 16309199059) (lf 16309199059)) (node (lf 135805928259766) (lf 891795194289324054) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1237015) (lf 1135023667417153620) (lf 1237015) (lf 1237015)) (node (lf 135802102669491) (lf 7527091332868290822190) (lf 135802102669491) (lf 135802102669491)) (node (lf 14564384921) (lf 1130537662727225452) (lf 14564384921) (lf 14564384921)) (node (lf 3457297) (lf 127556636950560) (lf 3457297) (lf 3457297))) (node (node (lf 972878684850651272) (lf 10201186328) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1466539) (lf 698134917183275016) (lf 1466539) (lf 1466539)) (node (lf 17248821465) (lf 1062924286098276360) (lf 17248821465) (lf 17248821465)) (node (lf 3539279) (lf 1044936279760240678) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13355786375) (lf 878301993096364056) (lf 1108013066178445400) (lf 13355786375)) (node (lf 8633859947400709554314) (lf 105564793733166) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1777863) (lf 140754333909014) (lf 1777863) (lf 1777863)) (node (lf 7449731119) (lf 1071934784022118414) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187857) (lf 810742501865848876) (lf 1187857) (lf 1187857)) (node (lf 12282405043) (lf 7084369466302363254814) (lf 12282405043) (lf 12282405043)) (node (lf 121510330671253) (lf 138005219033136) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056427) (lf 140747555078166) (lf 2056427) (lf 2056427))) (node (node (lf 118208171532435) (lf 100065222246416) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651826838) (lf 7896161322331974303790) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827027) (lf 7969633025762309292040) (lf 1827027) (lf 1827027)) (node (lf 3162407) (lf 140753863868448) (lf 3162407) (lf 3162407))) (node (node (lf 8191210140077751713934) (lf 7527046284777389129752) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980123837) (lf 1130512367248523272) (lf 16980123837) (lf 16980123837)) (node (lf 1990819) (lf 8781713103371979554824) (lf 1990819) (lf 1990819)) (node (lf 3408225) (lf 1153052357631524902) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 135255500439600) (lf 1138821)) (node (lf 88255274414894044026257412) (lf 7822239225953552613400) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819226783) (lf 85221546786828) (lf 12819226783) (lf 12819226783)) (node (lf 7449927719) (lf 140746883858444) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624254603) (lf 12886237248) (lf 13624254603) (lf 13624254603)) (node (lf 26941189316623) (lf 123157516910646) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928551661581) (lf 747687708499165220) (lf 59928551661581) (lf 59928551661581)) (node (lf 16309182643) (lf 9076897040647423164430) (lf 16309182643) (lf 16309182643))) (node (node (lf 1543675923) (lf 98966985883700) (lf 1543675923) (lf 1543675923)) (node (lf 134702322573461) (lf 9298113863140357341214) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116164807) (lf 140750642962500) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304224555201) (lf 140748494503968) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 48929945346057) (lf 9297933711458680799248) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362543129) (lf 7896071254737473241142) (lf 4362543129) (lf 4362543129)) (node (lf 16980353237) (lf 972852292208558088) (lf 16980353237) (lf 16980353237)) (node (lf 3391803) (lf 8707691955289546227748) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409359877) (lf 3473791) (lf 9002902921859335503928) (lf 1409359877)) (node (lf 819750800901554310) (lf 7896161310237346398232) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 140750441922748) (lf 1130534357884059662) (lf 140750441922748) (lf 140750441922748)) (node (lf 16040960235) (lf 1044953870201716748) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552868493) (lf 15033172003) (lf 112711552868493) (lf 112711552868493)) (node (lf 855780147877691534) (lf 16912449614) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12322920480632667160590) (lf 1130538757407031332) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1135041812513980596) (lf 8707691946493453205524) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 117108257235091) (lf 107215269249088) (lf 117108257235091) (lf 117108257235091)) (node (lf 1499191) (lf 864785691690139692) (lf 1499191) (lf 1499191)) (node (lf 53332287348761) (lf 140754334449752) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178761) (lf 17180262432) (lf 3178761) (lf 3178761))) (node (node (lf 119307280507029) (lf 918813494055895056) (lf 119307280507029) (lf 119307280507029)) (node (lf 516123) (lf 1135012667535769664) (lf 516123) (lf 516123)) (node (lf 1843297) (lf 747672308155727880) (lf 1843297) (lf 1843297)) (node (lf 3211591) (lf 9076861023945032040484) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221798021) (lf 107212048023568) (lf 1153052358839484472) (lf 13221798021)) (node (lf 1333096279248781320) (lf 95669054717996) (lf 1333096279248781320) (lf 1333096279248781320)) (node (lf 14295867589) (lf 738675561106538518) (lf 14295867589) (lf 14295867589)) (node (lf 130307497500845) (lf 1062927584633028622) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 96216999387275) (lf 918841536971112478) (lf 96216999387275) (lf 96216999387275)) (node (lf 4362477613) (lf 7084333437505344225310) (lf 4362477613) (lf 4362477613)) (node (lf 8929188018558074372242) (lf 101165472088112) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1112522164304265398) (lf 1107967979624333334) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 47832447049751) (lf 6346364587667236257808) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107859607) (lf 7527136368864564609070) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272217) (lf 140753998102555) (lf 15101272217) (lf 15101272217)) (node (lf 3195157) (lf 1062968266563715104) (lf 3195157) (lf 3195157))) (node (node (lf 1269899) (lf 138548666662936) (lf 1269899) (lf 1269899)) (node (lf 2056363) (lf 698140414741495816) (lf 2056363) (lf 2056363)) (node (lf 1925349) (lf 140746615554056) (lf 1925349) (lf 1925349)) (node (lf 3359063) (lf 1153022670817132582) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11208417415) (lf 963853888912908312) (lf 1153052360986968152) (lf 11208417415)) (node (lf 59926672416805) (lf 117659421818926) (lf 59926672416805) (lf 59926672416805)) (node (lf 1777861) (lf 137999849668640) (lf 1777861) (lf 1777861)) (node (lf 16040935598) (lf 7969822180245194080270) (lf 16040935598) (lf 16040935598))) (node (node (lf 18143082831881) (lf 918841537910636588) (lf 18143082831881) (lf 18143082831881)) (node (lf 16308953267) (lf 9297978755151535980574) (lf 16308953267) (lf 16308953267)) (node (lf 9003002018649834406036) (lf 127555698122808) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1711436585662906428) (lf 9076626829067826954262) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 118209782210711) (lf 116557896908816) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825655861) (lf 7084369478396991160372) (lf 3825655861) (lf 3825655861)) (node (lf 1728715) (lf 9002650693891923230728) (lf 1728715) (lf 1728715)) (node (lf 3457321) (lf 8707610890496253411364) (lf 3457321) (lf 3457321))) (node (node (lf 35736342749201) (lf 8264916047727113371672) (lf 35736342749201) (lf 35736342749201)) (node (lf 1564735) (lf 138004279656456) (lf 1564735) (lf 1564735)) (node (lf 7852564549) (lf 9076870015751124008968) (lf 7852564549) (lf 7852564549)) (node (lf 3514795) (lf 1062950674377408560) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 1108015258624950320) (lf 1138823)) (node (lf 1026919682631049378) (lf 864774696573861912) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 35737953509409) (lf 1130533258238197772) (lf 35737953509409) (lf 35737953509409)) (node (lf 16577798375) (lf 7969732107153134878732) (lf 16577798375) (lf 16577798375))) (node (node (lf 7453250302387237781643) (lf 13690830915) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026049777679) (lf 116561118134336) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758980293) (lf 828752501791981604) (lf 13758980293) (lf 13758980293)) (node (lf 8389566549) (lf 81367081943060) (lf 8389566549) (lf 8389566549))) (node (node (lf 14161191059) (lf 1008905283517022260) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 783720898397323308) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116066455) (lf 1062958374113345606) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304157438144) (lf 127554489204768) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 48930482233365) (lf 7527055287578597376016) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115288719513) (lf 7896125297933001785398) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510338127) (lf 1098953083653980168) (lf 6510338127) (lf 6510338127)) (node (lf 3408193) (lf 7969885242734605287460) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630618117) (lf 9664225296) (lf 9002983986652628320312) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 9298122867041077215256) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 581699) (lf 747682760227078164) (lf 581699) (lf 581699)) (node (lf 15772246187) (lf 1099005861823414284) (lf 15772246187) (lf 15772246187))) (node (node (lf 7527046280383705464964) (lf 16912769148) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1071961176664227982) (lf 123159664394326) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1843405) (lf 828753601303609382) (lf 1843405) (lf 1843405)) (node (lf 2023543) (lf 1099005862360285204) (lf 2023543) (lf 2023543))) (node (node (lf 117110136316053) (lf 112163272900684) (lf 117110136316053) (lf 117110136316053)) (node (lf 65424633159703) (lf 1008900880974069804) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973385241) (lf 134155989114996) (lf 5973385241) (lf 5973385241)) (node (lf 3178765) (lf 1098979471933243424) (lf 3178765) (lf 3178765))) (node (node (lf 119307280490633) (lf 9298113855443775946768) (lf 119307280490633) (lf 119307280490633)) (node (lf 1548467) (lf 1135019264605536332) (lf 1548467) (lf 1548467)) (node (lf 12986944728738600517664) (lf 8707610875103090622472) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3375437) (lf 1153056755543883812) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4764803079) (lf 10939990040) (lf 1099005865581510724) (lf 4764803079)) (node (lf 3154468875) (lf 112161729380396) (lf 3154468875) (lf 3154468875)) (node (lf 1630279) (lf 828747553654112278) (lf 1630279) (lf 1630279)) (node (lf 1067481769849749676) (lf 6125057700878335901710) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 96217938911371) (lf 954870333990141982) (lf 96217938911371) (lf 96217938911371)) (node (lf 4362477613) (lf 8264925058224903012382) (lf 4362477613) (lf 4362477613)) (node (lf 48933972254741) (lf 118757658394672) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852466233) (lf 7969732112650693017622) (lf 7852466233) (lf 7852466233))) (node (node (lf 118207768879251) (lf 7526956208386795044880) (lf 118207768879251) (lf 118207768879251)) (node (lf 135801968418983) (lf 8265006131814288850990) (lf 135801968418983) (lf 135801968418983)) (node (lf 761931) (lf 7969624018563054534664) (lf 761931) (lf 761931)) (node (lf 3359007) (lf 130857453862944) (lf 3359007) (lf 3359007))) (node (node (lf 86441664369572614550798350) (lf 7084261376612771282968) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4362575925) (lf 1130493675550572552) (lf 4362575925) (lf 4362575925)) (node (lf 1925351) (lf 1153022668803866632) (lf 1925351) (lf 1925351)) (node (lf 3211609) (lf 9076770953051996094502) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1677860873) (lf 13087522846) (lf 140753327947884) (lf 1677860873)) (node (lf 90673421238059478307651596) (lf 105565196386356) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1908953) (lf 138001057775648) (lf 1908953) (lf 1908953)) (node (lf 24696963180) (lf 9076626824669780443150) (lf 24696963180) (lf 24696963180))) (node (node (lf 26939175837705) (lf 963864889196724268) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339638464533) (lf 8265006123018195828766) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 1130537659237564472) (lf 1761367) (lf 1761367)) (node (lf 141304224719037) (lf 8781623039076013375510) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 7896026205551489900690) (lf 6346391609265000529936) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 35737953558553) (lf 8265006135112823734324) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956932425629850) (lf 6789068426640514777096) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3359023) (lf 1153012775078117412) (lf 3359023) (lf 3359023))) (node (node (lf 53328528744465) (lf 783709903281045528) (lf 53328528744465) (lf 53328528744465)) (node (lf 532543) (lf 1130534357481406472) (lf 532543) (lf 532543)) (node (lf 16443580645) (lf 6051171644292049518604) (lf 16443580645) (lf 16443580645)) (node (lf 3342691) (lf 140750642249776) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1204363) (lf 3441021) (lf 140753461166128) (lf 1204363)) (node (lf 1368103) (lf 9298023787849274884120) (lf 1368103) (lf 1368103)) (node (lf 11806208975238779502624) (lf 85221680873486) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 16040911047) (lf 972854491231944716) (lf 16040911047) (lf 16040911047))) (node (node (lf 9887797105876965343236) (lf 1597518) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 91277957943850287122169870) (lf 13690847308) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13758931085) (lf 1130522264732368932) (lf 13758931085) (lf 13758931085)) (node (lf 68727329169461) (lf 1107966880112705556) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7748434236364146507923) (lf 963870386754863158) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702859460757) (lf 7527082324569524437036) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076770979996205891734) (lf 1130538759688732742) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3187075) (lf 101158828245024) (lf 3187075) (lf 3187075))) (node (node (lf 31338296188937) (lf 810727102998806544) (lf 31338296188937) (lf 31338296188937)) (node (lf 101717040857240) (lf 8265105215404137693238) (lf 101717040857240) (lf 101717040857240)) (node (lf 6376054815) (lf 738665108900970504) (lf 6376054815) (lf 6376054815)) (node (lf 3547567) (lf 8707836070477622345764) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 878296495001272336) (lf 1071984267011932216) (lf 10000343173)) (node (lf 3825606695) (lf 100066161770526) (lf 3825606695) (lf 3825606695)) (node (lf 1630403) (lf 127553751908372) (lf 1630403) (lf 1630403)) (node (lf 8389500973) (lf 1153055654421626892) (lf 8389500973) (lf 8389500973))) (node (node (lf 1171471) (lf 878296495940796446) (lf 1171471) (lf 1171471)) (node (lf 26941189365777) (lf 6715389548831227346974) (lf 26941189365777) (lf 26941189365777)) (node (lf 15034056848) (lf 972868789379727398) (lf 15034056848) (lf 15034056848)) (node (lf 7986667575) (lf 1153055654958497812) (lf 7986667575) (lf 7986667575))) (node (node (lf 954862087250813074) (lf 117660831105102) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 93696104730989123407757334) (lf 6715425586424339398702) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564384981) (lf 17181925608) (lf 14564384981) (lf 14564384981)) (node (lf 3293453) (lf 1071964470836232224) (lf 3293453) (lf 3293453))) (node (node (lf 972861642219094152) (lf 98966247473176) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564851) (lf 1008923970718318670) (lf 1564851) (lf 1564851)) (node (lf 15101321433) (lf 1153012773199069192) (lf 15101321433) (lf 15101321433)) (node (lf 3359055) (lf 1071947978161651750) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4765048839) (lf 878296495538143256) (lf 1108013064970485830) (lf 4765048839)) (node (lf 15772000427) (lf 123156845821996) (lf 15772000427) (lf 15772000427)) (node (lf 14430036103) (lf 127553751924758) (lf 14430036103) (lf 14430036103)) (node (lf 909419) (lf 1044926382544830478) (lf 909419) (lf 909419))) (node (node (lf 783705509597364358) (lf 1134993975838007326) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 401425) (lf 7822230222052832739358) (lf 401425) (lf 401425)) (node (lf 134704470319301) (lf 129752774836272) (lf 134704470319301) (lf 134704470319301)) (node (lf 206716105588792) (lf 1153012774138593302) (lf 206716105588792) (lf 206716105588792))) (node (node (lf 100615582834823) (lf 86871082516496) (lf 100615582834823) (lf 100615582834823)) (node (lf 7010591510958326464662) (lf 954858784151945262) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827037) (lf 639585916024897544) (lf 1827037) (lf 1827037)) (node (lf 3522847) (lf 1071986461069115424) (lf 3522847) (lf 3522847))) (node (node (lf 855771350710796430) (lf 7895918115857467949080) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8389107765) (lf 137997836484616) (lf 8389107765) (lf 8389107765)) (node (lf 1990891) (lf 1062977064535949320) (lf 1990891) (lf 1990891)) (node (lf 3473755) (lf 140753058971686) (lf 3473755) (lf 3473755)))) (node (node (node (lf 84122371432581) (lf 11677491246) (lf 140753864818804) (lf 84122371432581)) (node (lf 130303739076749) (lf 117659824472116) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044953874094915720) (lf 15570526240) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 24696946736) (lf 8781623034677966864398) (lf 24696946736) (lf 24696946736))) (node (node (lf 10035244966473436872716) (lf 810743601377476654) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 93089501971846011145191444) (lf 7896125284738862252062) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426781003847) (lf 1130512371275055172) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445872513900345000124) (lf 140753058840598) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1253401) (lf 9297870661063897497616) (lf 1253401) (lf 1253401)) (node (lf 3825655833) (lf 9298077846437966217268) (lf 3825655833) (lf 3825655833)) (node (lf 8389402717) (lf 7969669054559328321544) (lf 8389402717) (lf 8389402717)) (node (lf 3375413) (lf 972867685371478052) (lf 3375413) (lf 3375413))) (node (node (lf 303139) (lf 6715425574329711493144) (lf 303139) (lf 303139)) (node (lf 4228243487) (lf 1130538755527983112) (lf 4228243487) (lf 4228243487)) (node (lf 15906676933) (lf 666609713886167052) (lf 15906676933) (lf 15906676933)) (node (lf 3441009) (lf 140750776483888) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 90119) (lf 3375481) (lf 129757942218800) (lf 90119)) (node (lf 1466531) (lf 8264952076524132401176) (lf 1466531) (lf 1466531)) (node (lf 12953575583) (lf 137998104789004) (lf 12953575583) (lf 12953575583)) (node (lf 9003074085041038983332) (lf 1062926485121400844) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1006739467) (lf 12214362166) (lf 1153056760509939822) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 12214452278) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772246155) (lf 135250333057056) (lf 15772246155) (lf 15772246155)) (node (lf 16443662515) (lf 9003083042754686468110) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956873) (lf 1135002774548742190) (lf 9731956873) (lf 9731956873)) (node (lf 101716973740181) (lf 1008893184392675358) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441748119) (lf 1130533261996294212) (lf 119311441748119) (lf 119311441748119)) (node (lf 210014640521278) (lf 127554354970656) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 18143619768329) (lf 774698305979777040) (lf 18143619768329) (lf 18143619768329)) (node (lf 466997) (lf 7527136373262611120182) (lf 466997) (lf 466997)) (node (lf 15101305037) (lf 747672307484590088) (lf 15101305037) (lf 15101305037)) (node (lf 3424567) (lf 1107975676205858852) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 8781532985775163473976) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 963853888912998424) (lf 100617059360903) (lf 100617059360903)) (node (lf 106115624304824) (lf 127553751859214) (lf 106115624304824) (lf 106115624304824)) (node (lf 9076870068535266164902) (lf 1107962482066325516) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112711552835723) (lf 14362632278) (lf 112711552835723) (lf 112711552835723)) (node (lf 131403384971407) (lf 14227767374) (lf 131403384971407) (lf 131403384971407)) (node (lf 61028197523471) (lf 1071946881670430756) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104664461493) (lf 127553281327124) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 83418980840614172431630340) (lf 918841539252813888) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002839869819446395028) (lf 819749695416352812) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973401685) (lf 1130533263338471512) (lf 5973401685) (lf 5973401685)) (node (lf 3514795) (lf 130849266073632) (lf 3514795) (lf 3514795))) (node (node (lf 84628054252200188107194376) (lf 864770298527350800) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 499755) (lf 954868679756595264) (lf 499755) (lf 499755)) (node (lf 15101321375) (lf 9002749773083725561864) (lf 15101321375) (lf 15101321375)) (node (lf 3293509) (lf 140753058955300) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221601413) (lf 878307490117713936) (lf 9003074058645175894072) (lf 13221601413)) (node (lf 3825508361) (lf 117658348077086) (lf 3825508361) (lf 3825508361)) (node (lf 11953940561512599404548) (lf 140747891441684) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 130307900154029) (lf 747675606019473422) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 81604190059559036492267526) (lf 864780749256523806) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 35737416622097) (lf 8264916051025648255006) (lf 35737416622097) (lf 35737416622097)) (node (lf 14295916691) (lf 1130538757541249062) (lf 14295916691) (lf 14295916691)) (node (lf 135805928128694) (lf 972859988789952534) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 30238650343447) (lf 1135024766928781398) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015777091751) (lf 819750794927980590) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272277) (lf 1108015261108060268) (lf 15101272277) (lf 15101272277)) (node (lf 3490065) (lf 1107994367903711264) (lf 3490065) (lf 3490065))) (node (node (lf 253979) (lf 116558433779736) (lf 253979) (lf 253979)) (node (lf 1466523) (lf 698136016694919176) (lf 1466523) (lf 1466523)) (node (lf 1153045214564942040) (lf 1071931485487235080) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3375445) (lf 8707691956389057855526) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10134610055) (lf 918841536568459288) (lf 140753059381336) (lf 10134610055)) (node (lf 1417261) (lf 112161863598126) (lf 1417261) (lf 1417261)) (node (lf 1908935) (lf 90170355646496) (lf 1908935) (lf 1908935)) (node (lf 7449731119) (lf 1098956382188994574) (lf 7449731119) (lf 7449731119))) (node (node (lf 9346855575561) (lf 819749701120606252) (lf 9346855575561) (lf 9346855575561)) (node (lf 12148170899) (lf 7527091324072197799966) (lf 12148170899) (lf 12148170899)) (node (lf 134704470204565) (lf 17181138992) (lf 134704470204565) (lf 134704470204565)) (node (lf 2072701) (lf 7305739397988488773654) (lf 2072701) (lf 2072701))) (node (node (lf 118209782145171) (lf 105562780467216) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653868811560468630) (lf 8265096203806836424750) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827019) (lf 1044913188002447368) (lf 1827019) (lf 1827019)) (node (lf 3211559) (lf 6789149506826970382372) (lf 3211559) (lf 3211559))) (node (node (lf 18144022437905) (lf 774702704026288152) (lf 18144022437905) (lf 18144022437905)) (node (lf 12685058221) (lf 972862740790706184) (lf 12685058221) (lf 12685058221)) (node (lf 8929278100447367282850) (lf 9076861008551869251592) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440993) (lf 9076897053841562697766) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 17181769776) (lf 1204357)) (node (lf 99517413499013) (lf 8264961083723387158552) (lf 99517413499013) (lf 99517413499013)) (node (lf 864796144030826654) (lf 127553751842828) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7986798663) (lf 6125057699778824273932) (lf 7986798663) (lf 7986798663))) (node (node (lf 11476787339) (lf 12885450816) (lf 11476787339) (lf 11476787339)) (node (lf 61026184060967) (lf 138550679928886) (lf 61026184060967) (lf 61026184060967)) (node (lf 12249124504285601153092) (lf 1130494776941264932) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 9224480056519836713138) (lf 675621310113693716) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570224147) (lf 954870335466537012) (lf 5570224147) (lf 5570224147)) (node (lf 103916265447589) (lf 9298167906335885885470) (lf 103916265447589) (lf 103916265447589)) (node (lf 118211661586583) (lf 140754334285892) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249042656) (lf 91262686642208) (lf 17249042656) (lf 17249042656))) (node (node (lf 48932092846103) (lf 6641611572038928285712) (lf 48932092846103) (lf 48932092846103)) (node (lf 466969) (lf 8265006136212335362102) (lf 466969) (lf 466969)) (node (lf 16980353229) (lf 127552475889672) (lf 16980353229) (lf 16980353229)) (node (lf 3522875) (lf 9002839860469435924516) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630585349) (lf 3506559) (lf 9076689898154307928120) (lf 4630585349)) (node (lf 1035927981531652258) (lf 8265096191712208519192) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 140750441922744) (lf 140747891392526) (lf 140750441922744) (lf 140750441922744)) (node (lf 15906726091) (lf 8707836057283482812428) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552835717) (lf 15033720928) (lf 112711552835717) (lf 112711552835717)) (node (lf 1071961176664260774) (lf 117661971955796) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12322920488879339945998) (lf 140754334023716) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1135041812513849524) (lf 9076626827968315326484) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 117110136283283) (lf 1008913531800387648) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424767508503) (lf 8265006130714777223212) (lf 65424767508503) (lf 65424767508503)) (node (lf 5973401625) (lf 129757942603884) (lf 5973401625) (lf 5973401625)) (node (lf 3211529) (lf 891813885987192864) (lf 3211529) (lf 3211529))) (node (node (lf 101715094462601) (lf 8265060158517142978576) (lf 101715094462601) (lf 101715094462601)) (node (lf 417835) (lf 9298113881832055013440) (lf 417835) (lf 417835)) (node (lf 53332555800609) (lf 6789149491433807593480) (lf 53332555800609) (lf 53332555800609)) (node (lf 3227975) (lf 1153051257985663012) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1006706695) (lf 954870333050617872) (lf 9076897063737167347768) (lf 1006706695)) (node (lf 1333096279248764936) (lf 98967589650476) (lf 1333096279248764936) (lf 1333096279248764936)) (node (lf 14295801989) (lf 1130493676490096662) (lf 14295801989) (lf 14295801989)) (node (lf 139104127393965) (lf 1071934784021987342) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 87420906365063) (lf 89620801503262) (lf 87420906365063) (lf 87420906365063)) (node (lf 3288702993) (lf 7527055295275178770462) (lf 3288702993) (lf 3288702993)) (node (lf 1744981) (lf 107762541953072) (lf 1744981) (lf 1744981)) (node (lf 7986913369) (lf 140747554947094) (lf 7986913369) (lf 7986913369))) (node (node (lf 84022336846697872777953286) (lf 6420151563962208682000) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135802102669479) (lf 864786791201767470) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008925627905638552) (lf 140754334695542) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3277077) (lf 1071975465952673824) (lf 3277077) (lf 3277077))) (node (node (lf 1302559) (lf 6346391613663047041048) (lf 1302559) (lf 1302559)) (node (lf 2056347) (lf 85221278220296) (lf 2056347) (lf 2056347)) (node (lf 1990885) (lf 7969822176946659196936) (lf 1990885) (lf 1990885)) (node (lf 3408215) (lf 9076689888258703278118) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13355901063) (lf 963877532842246168) (lf 1153056759033544792) (lf 13355901063)) (node (lf 59926672416781) (lf 123156980039726) (lf 59926672416781) (lf 59926672416781)) (node (lf 1908933) (lf 10402267168) (lf 1908933) (lf 1908933)) (node (lf 16040902830) (lf 1044936278149627918) (lf 16040902830) (lf 16040902830))) (node (node (lf 26939175854089) (lf 94568939372588) (lf 26939175854089) (lf 26939175854089)) (node (lf 8929043885775664726162) (lf 7527136360068471586846) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9002984002601856041108) (lf 138004280049720) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1711436585126035516) (lf 1153022669743390742) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 118209782145159) (lf 117657408552976) (lf 118209782145159) (lf 118209782145159)) (node (lf 31339772813337) (lf 8264961099116549947444) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056403) (lf 5534689829625983565832) (lf 2056403) (lf 2056403)) (node (lf 3391789) (lf 8781397866791225835556) (lf 3391789) (lf 3391789))) (node (node (lf 53328528793617) (lf 9297933715856727310360) (lf 53328528793617) (lf 53328528793617)) (node (lf 4362592311) (lf 1062934733338279944) (lf 4362592311) (lf 4362592311)) (node (lf 7852564517) (lf 1153052355618258952) (lf 7852564517) (lf 7852564517)) (node (lf 3539297) (lf 1107986671322202160) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 140753326932016) (lf 1204359)) (node (lf 1026915284114751620) (lf 7822284261949826400280) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 96716463925156082222497824) (lf 1071941932861472780) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15638257863) (lf 1044925282898968588) (lf 15638257863) (lf 15638257863))) (node (node (lf 1155085) (lf 13691805772) (lf 1155085) (lf 1155085)) (node (lf 91276186993368266130636814) (lf 117660629778496) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15906480331) (lf 882795697320525860) (lf 15906480331) (lf 15906480331)) (node (lf 8389566517) (lf 828743699054985236) (lf 8389566517) (lf 8389566517))) (node (node (lf 12013723795) (lf 1135006073083625524) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025317) (lf 7822203208151649861676) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571270) (lf 1130533262130511942) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17248813248) (lf 1071947978161569824) (lf 17248813248) (lf 17248813248))) (node (node (lf 31337759285257) (lf 783705505234534416) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288703129) (lf 8265060179407863906358) (lf 106115288703129) (lf 106115288703129)) (node (lf 794719) (lf 1107960283042938888) (lf 794719) (lf 794719)) (node (lf 3473729) (lf 1044943976207532068) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630683653) (lf 13087408144) (lf 9076770962947600744504) (lf 4630683653)) (node (lf 3288653861) (lf 94568603549726) (lf 3288653861) (lf 3288653861)) (node (lf 614467) (lf 85222083657748) (lf 614467) (lf 614467)) (node (lf 9224444023324234301610) (lf 1108013061078171660) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918828891648401546) (lf 16912449603) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8781505959233624260750) (lf 138552827412566) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1679505) (lf 882796796832153638) (lf 1679505) (lf 1679505)) (node (lf 974935) (lf 1108013061615042580) (lf 974935) (lf 974935))) (node (node (lf 117110136283269) (lf 954875284275494988) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104730989123407855654) (lf 1135001672419491884) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510288921) (lf 138005085749364) (lf 6510288921) (lf 6510288921)) (node (lf 3195149) (lf 1107986671322202144) (lf 3195149) (lf 3195149))) (node (node (lf 119309428007061) (lf 86871619387416) (lf 119309428007061) (lf 119309428007061)) (node (lf 1548459) (lf 8265105227498765598796) (lf 1548459) (lf 1548459)) (node (lf 1585320401457348640) (lf 8781397851398063046664) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3391821) (lf 828753594659766310) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1543626759) (lf 10201096216) (lf 1108013064836268100) (lf 1543626759)) (node (lf 7181033515) (lf 11543363628) (lf 7181033515) (lf 7181033515)) (node (lf 12027736546106338197510) (lf 882790749182656534) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1135037413930401964) (lf 738668407435853838) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 96217938911367) (lf 963877533244899358) (lf 96217938911367) (lf 96217938911367)) (node (lf 3288702993) (lf 9297942726354516951070) (lf 3288702993) (lf 3288702993)) (node (lf 64327403610133) (lf 138003205521456) (lf 64327403610133) (lf 64327403610133)) (node (lf 206716105818200) (lf 9076536757075279380502) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 87421443301511) (lf 684626313432203280) (lf 87421443301511) (lf 87421443301511)) (node (lf 135801968418967) (lf 918829986730311726) (lf 135801968418967) (lf 135801968418967)) (node (lf 761883) (lf 1044912088490803208) (lf 761883) (lf 761883)) (node (lf 3440927) (lf 134155988795424) (lf 3440927) (lf 3440927))) (node (node (lf 86441664369572064459407374) (lf 7526983234382605828120) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362575917) (lf 747682759421771784) (lf 4362575917) (lf 4362575917)) (node (lf 1990887) (lf 8781623031379431981064) (lf 1990887) (lf 1990887)) (node (lf 3277145) (lf 1062977066549215270) (lf 3277145) (lf 3277145)))) (node (node (node (lf 9739988966106397196292) (lf 11544059948) (lf 1108016365787070574) (lf 9739988966106397196292)) (node (lf 130303739125925) (lf 112162266251316) (lf 130303739125925) (lf 130303739125925)) (node (lf 1777801) (lf 107762541953056) (lf 1777801) (lf 1777801)) (node (lf 202317522370608) (lf 7969885230639977381902) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 26940249612301) (lf 1008900885470511148) (lf 26940249612301) (lf 26940249612301)) (node (lf 64325255864357) (lf 9298023791147809767454) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254343) (lf 1107986671322202139) (lf 65426915254343) (lf 65426915254343)) (node (lf 141304224653533) (lf 9076770944255903072278) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 7896026202252887867526) (lf 6420178585559972954128) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362543159) (lf 9298023803242437673012) (lf 4362543159) (lf 4362543159)) (node (lf 1810525) (lf 7969660047360073564168) (lf 1810525) (lf 1810525)) (node (lf 3457327) (lf 828752495148138532) (lf 3457327) (lf 3457327))) (node (node (lf 53330676293657) (lf 7822203197156533583896) (lf 53330676293657) (lf 53330676293657)) (node (lf 4228309039) (lf 1098963530357309448) (lf 4228309039) (lf 4228309039)) (node (lf 15638241477) (lf 639588116121894924) (lf 15638241477) (lf 15638241477)) (node (lf 3285391) (lf 972886377069330480) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335435) (lf 3473789) (lf 1108019656671526960) (lf 1335435)) (node (lf 3691372583) (lf 918817892102406168) (lf 3691372583) (lf 3691372583)) (node (lf 11806208975238511067168) (lf 747682759824424974) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16040911015) (lf 127552744456204) (lf 16040911015) (lf 16040911015))) (node (node (lf 81000834017446539126980612) (lf 14227767331) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91277957943850287122137102) (lf 116561923440716) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15906480269) (lf 127554355945508) (lf 15906480269) (lf 15906480269)) (node (lf 139104664576213) (lf 140747420729364) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1220629) (lf 963877534855512118) (lf 1220629) (lf 1220629)) (node (lf 134702322458773) (lf 7896017206044386557996) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061472918) (lf 140754334302278) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293443) (lf 107756703318048) (lf 3293443) (lf 3293443))) (node (node (lf 48930482233353) (lf 7822230214356251344912) (lf 48930482233353) (lf 48930482233353)) (node (lf 105565532897432) (lf 9298122883533751631926) (lf 105565532897432) (lf 105565532897432)) (node (lf 778319) (lf 6789140484234552836104) (lf 778319) (lf 778319)) (node (lf 3178821) (lf 9076770951952484466724) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074084997) (lf 783715955024183312) (lf 1099005864776204344) (lf 11074084997)) (node (lf 3288653833) (lf 105563719991326) (lf 3288653833) (lf 3288653833)) (node (lf 1663171) (lf 138004279754772) (lf 1663171) (lf 1663171)) (node (lf 7315497005) (lf 1153056753933271052) (lf 7315497005) (lf 7315497005))) (node (node (lf 25840603766799) (lf 783715955963707422) (lf 25840603766799) (lf 25840603766799)) (node (lf 3288719405) (lf 7084324430306089467934) (lf 3288719405) (lf 3288719405)) (node (lf 1728595) (lf 127554490163238) (lf 1728595) (lf 1728595)) (node (lf 135805995245751) (lf 1153056754470141972) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7822230218758660702340) (lf 138551552344142) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93696104730988573316399126) (lf 7822230230848925761582) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441764505) (lf 1071986464089030764) (lf 119311441764505) (lf 119311441764505)) (node (lf 3162383) (lf 1107993268392067104) (lf 3162383) (lf 3162383))) (node (node (lf 972878684850667668) (lf 100065759117336) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564843) (lf 1135030259721961550) (lf 1564843) (lf 1564843)) (node (lf 17248821471) (lf 828737101985349640) (lf 17248821471) (lf 17248821471)) (node (lf 3408207) (lf 1098969576328527910) (lf 3408207) (lf 3408207)))) (node (node (node (lf 9597689991) (lf 783715955561054232) (lf 1062977069904658520) (lf 9597689991)) (node (lf 11745452171) (lf 138550008840236) (lf 11745452171) (lf 11745452171)) (node (lf 1035945575395639430) (lf 138004279771158) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 909415) (lf 1153012773601722382) (lf 909415) (lf 909415))) (node (node (lf 783713206245908618) (lf 1135014319085289502) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 4362477585) (lf 7896017198347805163550) (lf 4362477585) (lf 4362477585)) (node (lf 117112149942421) (lf 130849266073627) (lf 117112149942421) (lf 117112149942421)) (node (lf 206715971371064) (lf 891795194289455126) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 118207768879239) (lf 94567664025616) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076653869361651925158) (lf 963865983540903982) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810643) (lf 6051171642093026263048) (lf 1810643) (lf 1810643)) (node (lf 3277089) (lf 140753326932000) (lf 3277089) (lf 3277089))) (node (node (lf 999886538786652302) (lf 8264852997332330070040) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8389107757) (lf 828747552714588168) (lf 8389107757) (lf 8389107757)) (node (lf 1925315) (lf 1071984263790706696) (lf 1925315) (lf 1925315)) (node (lf 3490139) (lf 9076861025044543668262) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9731907717) (lf 13087653934) (lf 140753999036534) (lf 9731907717)) (node (lf 846771849111306380) (lf 123157382692916) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1663051) (lf 16846225440) (lf 1663051) (lf 1663051)) (node (lf 7986913395) (lf 9002983963562884136974) (lf 7986913395) (lf 7986913395))) (node (node (lf 10035244966473436872712) (lf 819750800632234030) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 93091568025198314593337380) (lf 8265060166213724373022) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426780905495) (lf 1130522266879852612) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445872513899808129212) (lf 9076897045045469675542) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 18143619768341) (lf 6420241635954756255760) (lf 18143619768341) (lf 18143619768341)) (node (lf 4362543157) (lf 963869282075787316) (lf 4362543157) (lf 4362543157)) (node (lf 6241820749) (lf 8781325793804024987656) (lf 6241820749) (lf 6241820749)) (node (lf 3391797) (lf 127554355068964) (lf 3391797) (lf 3391797))) (node (node (lf 319523) (lf 7084360455804573614104) (lf 319523) (lf 319523)) (node (lf 516143) (lf 140747891343368) (lf 516143) (lf 516143)) (node (lf 15906676901) (lf 738667307118886924) (lf 15906676901) (lf 15906676901)) (node (lf 3457393) (lf 127557845057584) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 130857453862960) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 7084369463003828371480) (lf 1351717) (lf 1351717)) (node (lf 12819292335) (lf 738675560435449868) (lf 12819292335) (lf 12819292335)) (node (lf 1892455) (lf 1071933684510359564) (lf 1892455) (lf 1892455))) (node (node (lf 9597722763) (lf 13087719478) (lf 9597722763) (lf 9597722763)) (node (lf 1062952877763625100) (lf 116560447045686) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1053954476615417994) (lf 17181138976) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577880275) (lf 9076870019049658892302) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731940489) (lf 1135014320159031342) (lf 9731940489) (lf 9731940489)) (node (lf 134702591025331) (lf 1134993975838097438) (lf 134702591025331) (lf 134702591025331)) (node (lf 122610110881943) (lf 1071964473856475204) (lf 122610110881943) (lf 122610110881943)) (node (lf 210014103650366) (lf 1062939679260966944) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 48930482233367) (lf 7822194185559232315408) (lf 48930482233367) (lf 48930482233367)) (node (lf 3825639449) (lf 864791189248278582) (lf 3825639449) (lf 3825639449)) (node (lf 16980386013) (lf 74770012176392) (lf 16980386013) (lf 16980386013)) (node (lf 3522871) (lf 140748494602276) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1089541) (lf 3408255) (lf 7969885253729721565240) (lf 1089541)) (node (lf 127005875364007) (lf 1008889885857792024) (lf 127005875364007) (lf 127005875364007)) (node (lf 1153027620231151800) (lf 1062934733740933134) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638249700) (lf 1044936278015410188) (lf 15638249700) (lf 15638249700))) (node (node (lf 95117487743109) (lf 14362001475) (lf 95117487743109) (lf 95117487743109)) (node (lf 131404458746023) (lf 14362001486) (lf 131404458746023) (lf 131404458746023)) (node (lf 12322920488879339946054) (lf 1098968479434702884) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 139104664330421) (lf 140747420860436) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10182981059645284720644) (lf 105564055650368) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9002857884217955877012) (lf 7896026213243641315372) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106603545) (lf 1130537661385048152) (lf 48934106603545) (lf 48934106603545)) (node (lf 3547567) (lf 134148203610144) (lf 3547567) (lf 3547567))) (node (node (lf 84122774184073) (lf 7822284257551779889168) (lf 84122774184073) (lf 84122774184073)) (node (lf 516147) (lf 963875879145553984) (lf 516147) (lf 516147)) (node (lf 14967038111) (lf 9076536749378697986056) (lf 14967038111) (lf 14967038111)) (node (lf 3342661) (lf 8781713118765142343716) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074183301) (lf 918841536031588368) (lf 1153051259327840312) (lf 11074183301)) (node (lf 3825606665) (lf 123155906297886) (lf 3825606665) (lf 3825606665)) (node (lf 11953940565910645915652) (lf 140754333892628) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104127590605) (lf 78068547059726) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 81605370723237347941498886) (lf 878307491057238046) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 4362477615) (lf 9297933719155262193694) (lf 4362477615) (lf 4362477615)) (node (lf 16309215443) (lf 140748629696550) (lf 16309215443) (lf 16309215443)) (node (lf 1112522164304265398) (lf 127553415413782) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 47830836387863) (lf 83572547584016) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015777091735) (lf 7896026214343152943150) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709622493337) (lf 140753864188020) (lf 123709622493337) (lf 123709622493337)) (node (lf 3522833) (lf 140750776483872) (lf 3522833) (lf 3522833))) (node (node (lf 1302683) (lf 117657945423896) (lf 1302683) (lf 1302683)) (node (lf 2056371) (lf 698139315229851656) (lf 2056371) (lf 2056371)) (node (lf 106994141370981130044981282) (lf 1098953083654111240) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391829) (lf 9002839861568947552294) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11208351879) (lf 107212584894488) (lf 9003074076237361938520) (lf 11208351879)) (node (lf 26941055131685) (lf 11677581358) (lf 26941055131685) (lf 26941055131685)) (node (lf 1630345) (lf 137999715434528) (lf 1630345) (lf 1630345)) (node (lf 16040935654) (lf 1107963581577953294) (lf 16040935654) (lf 16040935654))) (node (node (lf 18143082831885) (lf 864785697394393132) (lf 18143082831885) (lf 18143082831885)) (node (lf 16308936883) (lf 7822239229252087496734) (lf 16308936883) (lf 16308936883)) (node (lf 9003002018649834406084) (lf 1130512370469748792) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1711436585663037532) (lf 7969822184643240591382) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 100615985488007) (lf 112159850332176) (lf 100615985488007) (lf 100615985488007)) (node (lf 1515577) (lf 8265105211006091182126) (lf 1515577) (lf 1515577)) (node (lf 2056415) (lf 8707502788712033533960) (lf 2056415) (lf 2056415)) (node (lf 3326247) (lf 7969741127546529169444) (lf 3326247) (lf 3326247))) (node (node (lf 35736342749209) (lf 7822194189957278826520) (lf 35736342749209) (lf 35736342749209)) (node (lf 16980091061) (lf 1130522262853320712) (lf 16980091061) (lf 16980091061)) (node (lf 1876069) (lf 1153051256106614792) (lf 1876069) (lf 1876069)) (node (lf 3473761) (lf 1153055656166457382) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 1071986461069115440) (lf 1335429)) (node (lf 125906229502117) (lf 9297978751853001097240) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581121) (lf 138004279689228) (lf 1581121) (lf 1581121)) (node (lf 6912794663) (lf 738667307924226060) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624270987) (lf 13087801408) (lf 13624270987) (lf 13624270987)) (node (lf 61026184060943) (lf 112163071557696) (lf 61026184060943) (lf 61026184060943)) (node (lf 12249052438445024641036) (lf 90170355744804) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 2007157) (lf 6789077440436839301140) (lf 2007157) (lf 2007157))) (node (node (lf 10134659219) (lf 963869287243235380) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447573) (lf 6641611587432091074604) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116164759) (lf 127556637646918) (lf 135804116164759) (lf 135804116164759)) (node (lf 17249042624) (lf 828753594659684384) (lf 17249042624) (lf 17249042624))) (node (node (lf 18143619751945) (lf 6715398548333900709904) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115288719541) (lf 9298023804341949300790) (lf 106115288719541) (lf 106115288719541)) (node (lf 1826911) (lf 1062924286098145288) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 9076626836764408348708) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3539327) (lf 1044953873154506808) (lf 1409392645)) (node (lf 1035923583015338118) (lf 9298113859841822457880) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 140750441906360) (lf 698140415546802196) (lf 140750441906360) (lf 140750441906360)) (node (lf 15906726059) (lf 1153040261258608652) (lf 15906726059) (lf 15906726059))) (node (node (lf 774698310208405636) (lf 15033172035) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1071952929991475342) (lf 123159530176596) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12322920488879339913230) (lf 91269867372582) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1103514964915290292) (lf 1044943975133790228) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 99516071190661) (lf 1135012667535679552) (lf 99516071190661) (lf 99516071190661)) (node (lf 30239992635415) (lf 918828887218683948) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510288981) (lf 138004548878444) (lf 6510288981) (lf 6510288981)) (node (lf 3227913) (lf 972878680487821344) (lf 3227913) (lf 3227913))) (node (node (lf 119309428007063) (lf 9298077826646756917264) (lf 119309428007063) (lf 119309428007063)) (node (lf 11584834534455200006170) (lf 8265105220901695832128) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1585320401457348696) (lf 7969741112153366380552) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3260743) (lf 9076870031144286797860) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1543577607) (lf 963877532305375248) (lf 1153056756886061112) (lf 1543577607)) (node (lf 1400875) (lf 100067101294636) (lf 1400875) (lf 1400875)) (node (lf 117111747289221) (lf 747682760361295894) (lf 117111747289221) (lf 117111747289221)) (node (lf 1135037413930598604) (lf 1098956382188863502) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 96216999387271) (lf 86866653634590) (lf 96216999387271) (lf 96216999387271)) (node (lf 401453) (lf 783713201815928862) (lf 401453) (lf 401453)) (node (lf 48933972369477) (lf 108862053597232) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986913337) (lf 738672805482364950) (lf 7986913337) (lf 7986913337))) (node (node (lf 87421443301523) (lf 6715299469142098378768) (lf 87421443301523) (lf 87421443301523)) (node (lf 135802102669463) (lf 7822284274044454305838) (lf 135802102669463) (lf 135802102669463)) (node (lf 778333) (lf 630578716770140168) (lf 778333) (lf 778333)) (node (lf 3162391) (lf 1098997064119549984) (lf 3162391) (lf 3162391))) (node (node (lf 18144022421519) (lf 6420178589958019465240) (lf 18144022421519) (lf 18144022421519)) (node (lf 9224227824150015983770) (lf 137997836353544) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1876163) (lf 1044936277746974728) (lf 1876163) (lf 1876163)) (node (lf 3424599) (lf 1044953871946547238) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13356032135) (lf 10940039198) (lf 1099008067020685420) (lf 13356032135)) (node (lf 59926403915789) (lf 138550143057966) (lf 59926403915789) (lf 59926403915789)) (node (lf 1613961) (lf 16844718112) (lf 1613961) (lf 1613961)) (node (lf 131407344877742) (lf 8781478919489890746382) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 26940249612303) (lf 107213927071788) (lf 26940249612303) (lf 26940249612303)) (node (lf 1482805) (lf 864777995108745246) (lf 1482805) (lf 1482805)) (node (lf 9003002017000365523092) (lf 1062950677531951160) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14020088509751603462204) (lf 1044943975268007958) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 6715326495144419672198) (lf 123154966773776) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825655861) (lf 7527136372163099492404) (lf 3825655861) (lf 3825655861)) (node (lf 1728667) (lf 666607513789169672) (lf 1728667) (lf 1728667)) (node (lf 3440941) (lf 9002758795676143108132) (lf 3440941) (lf 3440941))) (node (node (lf 53330676293663) (lf 7084333434206809341976) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362592303) (lf 1130533257969762312) (lf 4362592303) (lf 4362592303)) (node (lf 6778560549) (lf 1153055654153191432) (lf 6778560549) (lf 6778560549)) (node (lf 3162467) (lf 140749836845104) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1335431) (lf 3391869) (lf 1099009158747635760) (lf 1335431)) (node (lf 1026919682161262724) (lf 7896071238244798824472) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 11806208975238779568176) (lf 140747891376140) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638257831) (lf 747674507178983436) (lf 15638257831) (lf 15638257831))) (node (node (lf 42334217707533) (lf 1335374) (lf 42334217707533) (lf 42334217707533)) (node (lf 91277957943850287122169894) (lf 123158187999296) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130305886871693) (lf 1130512369127571492) (lf 130305886871693) (lf 130305886871693)) (node (lf 7852564533) (lf 972858889278324756) (lf 7852564533) (lf 7852564533))) (node (node (lf 14161207443) (lf 1135014320561684532) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025301) (lf 8264925065921484406828) (lf 134702591025301) (lf 134702591025301)) (node (lf 8191327264458147414166) (lf 1130534361642156102) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141304157438144) (lf 1107976775717404704) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 48929945329673) (lf 7822203192758487072784) (lf 48929945329673) (lf 48929945329673)) (node (lf 105565532897460) (lf 954863182198456374) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510338079) (lf 140746615422984) (lf 6510338079) (lf 6510338079)) (node (lf 3506497) (lf 9076689887159191650340) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630814725) (lf 878288798419763216) (lf 1153040264211398712) (lf 4630814725)) (node (lf 3825524773) (lf 95668115193886) (lf 3825524773) (lf 3825524773)) (node (lf 680003) (lf 1130512368053829652) (lf 680003) (lf 680003)) (node (lf 1941613) (lf 9003074034455920082956) (lf 1941613) (lf 1941613))) (node (node (lf 918828891447050372) (lf 16913031292) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3288719405) (lf 138553498501216) (lf 3288719405) (lf 3288719405)) (node (lf 15101173905) (lf 891803996086911014) (lf 15101173905) (lf 15101173905)) (node (lf 974903) (lf 140753058824212) (lf 974903) (lf 974903))) (node (node (lf 810731505810817156) (lf 963882483530252364) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104730989123407855638) (lf 8265105209906579554348) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691792317210438565912) (lf 135255500742774) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3244301) (lf 140749836845088) (lf 3244301) (lf 3244301))) (node (node (lf 119309428007049) (lf 94568200896536) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548443) (lf 9298167931624653324364) (lf 1548443) (lf 1548443)) (node (lf 1585320401457315872) (lf 9002758780282980319240) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3457357) (lf 972868784883105830) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4764852231) (lf 13087473688) (lf 1044953874094030918) (lf 4764852231)) (node (lf 11745468587) (lf 116559775957036) (lf 11745468587) (lf 11745468587)) (node (lf 12027736550504384708614) (lf 891797948437413910) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1135037413527748780) (lf 9076536752677232869390) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 6420178585566483398790) (lf 1008895937332641822) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 4362477585) (lf 6715425577628246376478) (lf 4362477585) (lf 4362477585)) (node (lf 64327135043605) (lf 15570526256) (lf 64327135043605) (lf 64327135043605)) (node (lf 206716105818168) (lf 1153011674626949142) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 100615985504407) (lf 7822104113566684741648) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802505322663) (lf 7822338317239982850094) (lf 135802505322663) (lf 135802505322663)) (node (lf 778267) (lf 8707493781512778776584) (lf 778267) (lf 778267)) (node (lf 3473695) (lf 135255500439584) (lf 3473695) (lf 3473695))) (node (node (lf 105014031999119) (lf 711652309242986520) (lf 105014031999119) (lf 105014031999119)) (node (lf 8389140541) (lf 1130494775062216712) (lf 8389140541) (lf 8389140541)) (node (lf 1892547) (lf 9076770936559321677832) (lf 1892547) (lf 1892547)) (node (lf 3359067) (lf 1071984265803972646) (lf 3359067) (lf 3359067)))) (node (node (node (lf 84122371432583) (lf 13087637548) (lf 140753462165614) (lf 84122371432583)) (node (lf 130303739125901) (lf 12080234548) (lf 130303739125901) (lf 130303739125901)) (node (lf 1908873) (lf 118757658394656) (lf 1908873) (lf 1908873)) (node (lf 202317522370608) (lf 9076689875064563744782) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 26940249612297) (lf 1135001675037114412) (lf 26940249612297) (lf 26940249612297)) (node (lf 64325255864341) (lf 918821190637289502) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106488855) (lf 1130538758749208632) (lf 48934106488855) (lf 48934106488855)) (node (lf 141304224653501) (lf 1099005862494502934) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 7896026205551489900678) (lf 6715326490739862650896) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3825655833) (lf 7896125296833490157620) (lf 3825655833) (lf 3825655833)) (node (lf 6510321749) (lf 675614713043927048) (lf 6510321749) (lf 6510321749)) (node (lf 3506479) (lf 882795691481890852) (lf 3506479) (lf 3506479))) (node (node (lf 53330676293649) (lf 7895990173451506008088) (lf 53330676293649) (lf 53330676293649)) (node (lf 4228309023) (lf 1130537656016338952) (lf 4228309023) (lf 4228309023)) (node (lf 15638241445) (lf 8707502790911056789516) (lf 15638241445) (lf 15638241445)) (node (lf 3375473) (lf 127556636950576) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1597579) (lf 3506557) (lf 140753863868464) (lf 1597579)) (node (lf 3154436103) (lf 7822338305145354944536) (lf 3154436103) (lf 3154436103)) (node (lf 11806208974138999439392) (lf 85221681004558) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 16577781959) (lf 1062926485121531916) (lf 16577781959) (lf 16577781959))) (node (node (lf 9887797121270329483268) (lf 14228414548) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 91277957943849737030778894) (lf 117661435084876) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130305886822541) (lf 138004279885860) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104664576181) (lf 738671705970737172) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 29138736029715) (lf 1008906383028650038) (lf 29138736029715) (lf 29138736029715)) (node (lf 6936804533563976614036) (lf 8264952087519248678956) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798001593970114710) (lf 127557845606488) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3416479) (lf 118753161773088) (lf 3416479) (lf 3416479))) (node (node (lf 48932092911641) (lf 9297969740255699828752) (lf 48932092911641) (lf 48932092911641)) (node (lf 105565532881048) (lf 9298167919530025418806) (lf 105565532881048) (lf 105565532881048)) (node (lf 6375989279) (lf 7969732104954111623176) (lf 6375989279) (lf 6375989279)) (node (lf 3195205) (lf 1062977066414997540) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221568645) (lf 878297594512916496) (lf 1108013064030961720) (lf 13221568645)) (node (lf 3825524745) (lf 112160789856286) (lf 3825524745) (lf 3825524745)) (node (lf 1728707) (lf 1062934734143586324) (lf 1728707) (lf 1728707)) (node (lf 68726792233005) (lf 7305586271203111387150) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 43432789811215) (lf 878297595452440606) (lf 43432789811215) (lf 43432789811215)) (node (lf 4362477615) (lf 7527046288075924013086) (lf 4362477615) (lf 4362477615)) (node (lf 5839167571) (lf 138004279902246) (lf 5839167571) (lf 5839167571)) (node (lf 135805189939383) (lf 82466593570838) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 954862087049461892) (lf 963886881576763476) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101717107957927) (lf 8264952088618760306734) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272279) (lf 1130534364192292972) (lf 15101272279) (lf 15101272279)) (node (lf 3211535) (lf 140750642249760) (lf 3211535) (lf 3211535))) (node (node (lf 7969822186296669536392) (lf 105563317338136) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1564827) (lf 8265105231896812109908) (lf 1564827) (lf 1564827)) (node (lf 15101305049) (lf 972852292208689160) (lf 15101305049) (lf 15101305049)) (node (lf 3457359) (lf 1107976775717486630) (lf 3457359) (lf 3457359)))) (node (node (node (lf 10134560903) (lf 810737553325326360) (lf 1071984269159415896) (lf 10134560903)) (node (lf 15772016811) (lf 98967723868206) (lf 15772016811) (lf 15772016811)) (node (lf 1630405) (lf 1071941933532561430) (lf 1630405) (lf 1630405)) (node (lf 909391) (lf 972855590743572494) (lf 909391) (lf 909391))) (node (node (lf 783713206245908614) (lf 783720904101576748) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1466419) (lf 8264952079822667284510) (lf 1466419) (lf 1466419)) (node (lf 134704470319253) (lf 130852286480432) (lf 134704470319253) (lf 134704470319253)) (node (lf 2072827) (lf 972859988790083606) (lf 2072827) (lf 2072827))) (node (node (lf 118209782161559) (lf 95667175669776) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651925142) (lf 1008901980485697582) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056413) (lf 6124958618387998687240) (lf 2056413) (lf 2056413)) (node (lf 3195173) (lf 140753461166112) (lf 3195173) (lf 3195173))) (node (node (lf 999903581552459926) (lf 6420241640352802766872) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953559221) (lf 882790748243132424) (lf 12953559221) (lf 12953559221)) (node (lf 1925283) (lf 1099005861554978824) (lf 1925283) (lf 1925283)) (node (lf 3318163) (lf 9003083055948826001446) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10268778629) (lf 12080930868) (lf 1153052362329145452) (lf 10268778629)) (node (lf 1062952877763674276) (lf 138550545711156) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5302231115) (lf 138004547862560) (lf 5302231115) (lf 5302231115)) (node (lf 7852679251) (lf 9076770939857856561166) (lf 7852679251) (lf 7852679251))) (node (node (lf 10035244966473436856328) (lf 107214061289518) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 93091568025198314593337364) (lf 9298077834343338311710) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215151174) (lf 127556503429188) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9335178535360133824700) (lf 747687700647411744) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 13745439023113) (lf 6715389541134645952528) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953542169) (lf 1008905279020580916) (lf 35737953542169) (lf 35737953542169)) (node (lf 8389369941) (lf 9076473698983914684424) (lf 8389369941) (lf 8389369941)) (node (lf 3424565) (lf 1062939679261065252) (lf 3424565) (lf 3424565))) (node (node (lf 1351843) (lf 810731501045317656) (lf 1351843) (lf 1351843)) (node (lf 516127) (lf 140754333794312) (lf 516127) (lf 516127)) (node (lf 16443547845) (lf 76969035431948) (lf 16443547845) (lf 16443547845)) (node (lf 3482023) (lf 1062968266563715120) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 1106053) (lf 3424633) (lf 134155988795440) (lf 1106053)) (node (lf 3557138469) (lf 819738700300075032) (lf 3557138469) (lf 3557138469)) (node (lf 12819292319) (lf 747682759690207244) (lf 12819292319) (lf 12819292319)) (node (lf 7449927751) (lf 1107962482066194444) (lf 7449927751) (lf 7449927751))) (node (node (lf 11476770955) (lf 12885426211) (lf 11476770955) (lf 11476770955)) (node (lf 1433647) (lf 117659958689846) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 17181925408) (lf 1679437) (lf 1679437)) (node (lf 16577880243) (lf 1153052356020912142) (lf 16577880243) (lf 16577880243))) (node (node (lf 79724123619464) (lf 819754099167117364) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702322573477) (lf 7896161313535881281566) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804250415255) (lf 1130537660042870852) (lf 135804250415255) (lf 135804250415255)) (node (lf 1720439936224313406) (lf 1107975676205760544) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 31337759301641) (lf 8264916043329066860560) (lf 31337759301641) (lf 31337759301641)) (node (lf 532537) (lf 7822284278442500816950) (lf 532537) (lf 532537)) (node (lf 14832804045) (lf 828737101985218568) (lf 14832804045) (lf 14832804045)) (node (lf 3359035) (lf 1044936279626022948) (lf 3359035) (lf 3359035)))) (node (node (node (lf 872488965) (lf 3441023) (lf 1044943977549709368) (lf 872488965)) (node (lf 127005338427527) (lf 1134990677303214104) (lf 127005338427527) (lf 127005338427527)) (node (lf 1153027620231151800) (lf 1071941932995690510) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449976939) (lf 8707691942095406694412) (lf 7449976939) (lf 7449976939))) (node (node (lf 112709673787525) (lf 14362894422) (lf 112709673787525) (lf 112709673787525)) (node (lf 131403384938639) (lf 15033172046) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322848423038629232654) (lf 1107975678689460260) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1135041812513980628) (lf 7969822183543728963604) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 99516071190675) (lf 105558351306816) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424645268) (lf 8264961094718503436332) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510288983) (lf 140751985139800) (lf 6510288983) (lf 6510288983)) (node (lf 3383707) (lf 135247849455648) (lf 3383707) (lf 3383707))) (node (node (lf 101715094462613) (lf 9298023783451228373008) (lf 101715094462613) (lf 101715094462613)) (node (lf 516139) (lf 1008911876090347584) (lf 516139) (lf 516139)) (node (lf 123160269340830) (lf 1153011673687425032) (lf 123160269340830) (lf 123160269340830)) (node (lf 3162439) (lf 9003074047650059616292) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221666949) (lf 79170072240144) (lf 9076870042139403075640) (lf 13221666949)) (node (lf 1333096279248781348) (lf 138549069316126) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 97926681115943859833552900) (lf 137998775877654) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 139104127590573) (lf 972855590743441422) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 87420906365067) (lf 918821190502998046) (lf 87420906365067) (lf 87420906365067)) (node (lf 3288719377) (lf 6715398556030482104350) (lf 3288719377) (lf 3288719377)) (node (lf 14430134419) (lf 140754334040102) (lf 14430134419) (lf 14430134419)) (node (lf 135805122822326) (lf 1071939182068498454) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 47832447000599) (lf 5829855753602429288464) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802505339063) (lf 8264961095818015064110) (lf 135802505339063) (lf 135802505339063)) (node (lf 14564368537) (lf 140754334679156) (lf 14564368537) (lf 14564368537)) (node (lf 3178773) (lf 127557845057568) (lf 3178773) (lf 3178773))) (node (node (lf 1269907) (lf 123155503644696) (lf 1269907) (lf 1269907)) (node (lf 1400987) (lf 1130484879457419272) (lf 1400987) (lf 1400987)) (node (lf 1892581) (lf 1107960283043069960) (lf 1892581) (lf 1892581)) (node (lf 3424597) (lf 9076626837863919976486) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13355835527) (lf 954870333587488792) (lf 9076870059731589120088) (lf 13355835527)) (node (lf 26941055082509) (lf 116559910174766) (lf 26941055082509) (lf 26941055082509)) (node (lf 15637995657) (lf 91269867290656) (lf 15637995657) (lf 15637995657)) (node (lf 131407344877742) (lf 140747018207246) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 26939175854093) (lf 918828892922937388) (lf 26939175854093) (lf 26939175854093)) (node (lf 12282388627) (lf 8264961087021922041886) (lf 12282388627) (lf 12282388627)) (node (lf 8117540287063797563540) (lf 1130522266074546232) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1711436585663037500) (lf 1044936278686498838) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 118208171532423) (lf 9664315408) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953558581) (lf 9298167915131978907694) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826971) (lf 8781289765007005958152) (lf 1826971) (lf 1826971)) (node (lf 3424553) (lf 1044926384021225508) (lf 3424553) (lf 3424553))) (node (node (lf 53328528793625) (lf 7895981166252251250712) (lf 53328528793625) (lf 53328528793625)) (node (lf 16980091053) (lf 127553751810056) (lf 16980091053) (lf 16980091053)) (node (lf 7315693637) (lf 9003083039456151584776) (lf 7315693637) (lf 7315693637)) (node (lf 3490145) (lf 127555697311792) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1099008059235991600) (lf 1597573)) (node (lf 810742502000967812) (lf 7527136356769936703512) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 35738356228129) (lf 1062934733606715404) (lf 35738356228129) (lf 35738356228129)) (node (lf 16040927463) (lf 6789140486433576091660) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624500363) (lf 13691543628) (lf 13624500363) (lf 13624500363)) (node (lf 61026049810471) (lf 12885540928) (lf 61026049810471) (lf 61026049810471)) (node (lf 12249124504285601153036) (lf 137999715532836) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7852679221) (lf 7969669061156398088212) (lf 7852679221) (lf 7852679221))) (node (node (lf 12013707411) (lf 963877534721294388) (lf 12013707411) (lf 12013707411)) (node (lf 134702859493557) (lf 7527055302971760164908) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804653068487) (lf 138004280164422) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304157438144) (lf 972868784883023904) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 31338296188949) (lf 7084333429808762830864) (lf 31338296188949) (lf 31338296188949)) (node (lf 101717107974297) (lf 7822338321638029361206) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510338135) (lf 1071931485487104008) (lf 6510338135) (lf 6510338135)) (node (lf 3375425) (lf 1153022670682914852) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483134469) (lf 10939924496) (lf 8707836081472738623544) (lf 2483134469)) (node (lf 1035927981061849222) (lf 8265105198911463276568) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 565315) (lf 137998641659924) (lf 565315) (lf 565315)) (node (lf 16040943819) (lf 1062977064804384780) (lf 16040943819) (lf 16040943819))) (node (node (lf 918813498284261508) (lf 15033983072) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1071961176664260750) (lf 138552693194836) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100949364644899552838074382) (lf 137999849750566) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1135041811574325428) (lf 9002983966861419020308) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 117108257235077) (lf 1135014321366990912) (lf 117108257235077) (lf 117108257235077)) (node (lf 65424633258023) (lf 8265060173910305767468) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332287332377) (lf 130857454231662) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326217) (lf 127555697311776) (lf 3326217) (lf 3326217))) (node (node (lf 101715094446217) (lf 1134986279256702992) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564861) (lf 1008918473160114252) (lf 1564861) (lf 1564861)) (node (lf 12986944728738600517664) (lf 1044926382142177288) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3293511) (lf 1153055656032239652) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2617319431) (lf 1135014318145765392) (lf 1044943978355015748) (lf 2617319431)) (node (lf 3154485291) (lf 105564659515436) (lf 3154485291) (lf 3154485291)) (node (lf 8412670172895966150788) (lf 85222217875478) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1135037413930598572) (lf 1107963581577822222) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 96217938927759) (lf 107212987547678) (lf 96217938927759) (lf 96217938927759)) (node (lf 35737416605713) (lf 7895990176750040891422) (lf 35737416605713) (lf 35737416605713)) (node (lf 64327403610181) (lf 138001997414448) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986683961) (lf 7305649325995941199894) (lf 7986683961) (lf 7986683961))) (node (node (lf 100615582834835) (lf 7084234350616960499728) (lf 100615582834835) (lf 100615582834835)) (node (lf 100617327796375) (lf 7896071250339426730030) (lf 100617327796375) (lf 100617327796375)) (node (lf 761939) (lf 630578717843881992) (lf 761939) (lf 761939)) (node (lf 3424537) (lf 140751984590880) (lf 3424537) (lf 3424537))) (node (node (lf 86441664369572614550798358) (lf 6715326495137909162008) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1548349) (lf 738675560167014408) (lf 1548349) (lf 1548349)) (node (lf 1876131) (lf 8707691939896383438856) (lf 1876131) (lf 1876131)) (node (lf 3490135) (lf 8781623047872106397734) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1122313) (lf 10603749406) (lf 1108015266275442796) (lf 1122313)) (node (lf 90673421238059478307651620) (lf 100067638165556) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15637979273) (lf 101165472088096) (lf 15637979273) (lf 15637979273)) (node (lf 7449976881) (lf 9002839848374808018958) (lf 7449976881) (lf 7449976881))) (node (node (lf 18143082815497) (lf 954870334929666092) (lf 18143082815497) (lf 18143082815497)) (node (lf 64324987412517) (lf 7822284265248361283614) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002018649834291348) (lf 1071957876786708536) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 141304224719085) (lf 1044953870872805398) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 7895918115861830975622) (lf 138548129792016) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543159) (lf 864790089736650804) (lf 4362543159) (lf 4362543159)) (node (lf 1663131) (lf 666607514862911496) (lf 1663131) (lf 1663131)) (node (lf 3457325) (lf 9076545771971115532324) (lf 3457325) (lf 3457325))) (node (node (lf 35736342700049) (lf 7527055291976643887128) (lf 35736342700049) (lf 35736342700049)) (node (lf 4362592287) (lf 1071941932593037320) (lf 4362592287) (lf 4362592287)) (node (lf 15906709733) (lf 639588115048153100) (lf 15906709733) (lf 15906709733)) (node (lf 3309923) (lf 127556502716464) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 1108016358136594480) (lf 1597575)) (node (lf 8412526040113556504708) (lf 8265006119719660945432) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11806208975238779568160) (lf 698140415144149006) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16577847527) (lf 828739301008605196) (lf 16577847527) (lf 16577847527))) (node (node (lf 9887652990688889487364) (lf 639043) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 91277957880799342247591950) (lf 138551351017536) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 15906480325) (lf 972867689868099620) (lf 15906480325) (lf 15906480325)) (node (lf 7852433461) (lf 1062930883167911956) (lf 7852433461) (lf 7852433461))) (node (node (lf 14161436819) (lf 100066497511478) (lf 14161436819) (lf 14161436819)) (node (lf 134702859460773) (lf 7084360466799689891884) (lf 134702859460773) (lf 134702859460773)) (node (lf 9076798002144061571222) (lf 1130537660177088582) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162371) (lf 140748628738080) (lf 3162371) (lf 3162371))) (node (node (lf 48932092846101) (lf 9297942718657935556624) (lf 48932092846101) (lf 48932092846101)) (node (lf 864792845495992472) (lf 1008906378532208694) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 778327) (lf 6125057697579801018376) (lf 778327) (lf 778327)) (node (lf 3522881) (lf 1044953871812329508) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9463472261) (lf 774708755769425936) (lf 1062977067757174840) (lf 9463472261)) (node (lf 2617548809) (lf 98966650126366) (lf 2617548809) (lf 2617548809)) (node (lf 1614019) (lf 1130522263658627092) (lf 1614019) (lf 1614019)) (node (lf 8389501005) (lf 1153052355886694412) (lf 8389501005) (lf 8389501005))) (node (node (lf 918828891648401540) (lf 774708756708950046) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 35737416622125) (lf 6420241643651337650206) (lf 35737416622125) (lf 35737416622125)) (node (lf 1843345) (lf 1130512369261789222) (lf 1843345) (lf 1843345)) (node (lf 7986667575) (lf 9003074038853966594068) (lf 7986667575) (lf 7986667575))) (node (node (lf 954846693886673028) (lf 1135019269370642508) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93696104703966975552176150) (lf 9298167914032467279916) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123709622509781) (lf 138005219967094) (lf 123709622509781) (lf 123709622509781)) (node (lf 3260685) (lf 1062957271447273504) (lf 3260685) (lf 3260685))) (node (node (lf 828746454143238280) (lf 95667712540696) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2056381) (lf 1135023662652096590) (lf 2056381) (lf 2056381)) (node (lf 1585320401323098144) (lf 9076545756577952743432) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3490125) (lf 127554489286694) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4764917767) (lf 774708756306296856) (lf 1099005865715728454) (lf 4764917767)) (node (lf 11611234443) (lf 117659287601196) (lf 11611234443) (lf 11611234443)) (node (lf 15503909063) (lf 1130522263792844822) (lf 15503909063) (lf 15503909063)) (node (lf 1957999) (lf 747675606690611214) (lf 1957999) (lf 1957999))) (node (node (lf 711647915559436422) (lf 1134996726899245086) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 532529) (lf 810734799580200990) (lf 532529) (lf 532529)) (node (lf 102762974726248130400632852) (lf 16846225456) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1693418338862694456) (lf 9076545764274534137878) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 118208171548823) (lf 7895891089861657165840) (lf 118208171548823) (lf 118208171548823)) (node (lf 135801968320663) (lf 8265060175009817395246) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765570287955020955674) (lf 8781280757807751200776) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3490079) (lf 17181769760) (lf 3490079) (lf 3490079))) (node (node (lf 122606218043535) (lf 7822131139562495524888) (lf 122606218043535) (lf 122606218043535)) (node (lf 4094074925) (lf 85221278351368) (lf 4094074925) (lf 4094074925)) (node (lf 1892515) (lf 1153040260990173192) (lf 1892515) (lf 1892515)) (node (lf 3391835) (lf 1099005863568244774) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10268778631) (lf 11678277678) (lf 1108019664321953908) (lf 10268778631)) (node (lf 130304812884133) (lf 116560312827956) (lf 130304812884133) (lf 130304812884133)) (node (lf 15638143113) (lf 138003205521440) (lf 15638143113) (lf 15638143113)) (node (lf 24696963120) (lf 1044953870335934478) (lf 24696963120) (lf 24696963120))) (node (node (lf 10035172900632860393480) (lf 1135014320024813612) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 64324987297813) (lf 7822338308443889827870) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426915254295) (lf 140754334187576) (lf 65426915254295) (lf 65426915254295)) (node (lf 9445872513900345131196) (lf 1108013061749260310) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 7896026205551422750854) (lf 7084261372214724771856) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 466999) (lf 8265060178308352278580) (lf 466999) (lf 466999)) (node (lf 6510321741) (lf 6789077433839769534472) (lf 6510321741) (lf 6510321741)) (node (lf 3522863) (lf 891802890870849572) (lf 3522863) (lf 3522863))) (node (node (lf 10625612834976808763408) (lf 8264925054926368129048) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 516151) (lf 1107970729612066824) (lf 516151) (lf 516151)) (node (lf 16443613413) (lf 8781289767206029213708) (lf 16443613413) (lf 16443613413)) (node (lf 3408241) (lf 1107994367903711280) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1335443) (lf 3539325) (lf 140753998102576) (lf 1335443)) (node (lf 6912598055) (lf 9298077831044803428376) (lf 6912598055) (lf 6912598055)) (node (lf 141300197744825) (lf 828747553117241358) (lf 141300197744825) (lf 141300197744825)) (node (lf 16577781927) (lf 1071933684510490636) (lf 16577781927) (lf 16577781927))) (node (node (lf 95117487743115) (lf 14227767363) (lf 95117487743115) (lf 95117487743115)) (node (lf 96218744414351) (lf 123158993305676) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854107422429315212) (lf 1062939682415673380) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 134706483601589) (lf 8707601874500905631764) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 46732801155093) (lf 1135007172595253302) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759972) (lf 9297969755648862617644) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777753) (lf 138004280311896) (lf 1777753) (lf 1777753)) (node (lf 3449251) (lf 15569649696) (lf 3449251) (lf 3449251))) (node (node (lf 48932092846089) (lf 7084369458605781860368) (lf 48932092846089) (lf 48932092846089)) (node (lf 516157) (lf 918839882334961728) (lf 516157) (lf 516157)) (node (lf 778271) (lf 1044925282630533128) (lf 778271) (lf 778271)) (node (lf 3227973) (lf 1099005863434027044) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10000375941) (lf 810737552788455440) (lf 140753059119160) (lf 10000375941)) (node (lf 3825606693) (lf 10603839518) (lf 3825606693) (lf 3825606693)) (node (lf 1613893) (lf 1130533258775068692) (lf 1613893) (lf 1613893)) (node (lf 139104127639757) (lf 7969669057857863204878) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 43433863553039) (lf 819744752982736926) (lf 43433863553039) (lf 43433863553039)) (node (lf 3288719377) (lf 7822194193255813709854) (lf 3288719377) (lf 3288719377)) (node (lf 14430150867) (lf 1062940781927301158) (lf 14430150867) (lf 14430150867)) (node (lf 135805928259798) (lf 828744798566613014) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 954862087250813060) (lf 1008922877850550356) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 101717107957911) (lf 7084369475098456277038) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709622509721) (lf 1099008061853302892) (lf 123709622509721) (lf 123709622509721)) (node (lf 3244303) (lf 972886377069330464) (lf 3244303) (lf 3244303))) (node (node (lf 972878684850667656) (lf 112160387203096) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 2056383) (lf 9298122900026426048596) (lf 2056383) (lf 2056383)) (node (lf 17248821469) (lf 127552476020744) (lf 17248821469) (lf 17248821469)) (node (lf 3490127) (lf 140748628820006) (lf 3490127) (lf 3490127)))) (node (node (node (lf 11208302727) (lf 819744752580083736) (lf 1099005866923688024) (lf 11208302727)) (node (lf 15771984011) (lf 100067235512366) (lf 15771984011) (lf 15771984011)) (node (lf 13356277897) (lf 1098963531296833558) (lf 13356277897) (lf 13356277897)) (node (lf 909359) (lf 127552878673934) (lf 909359) (lf 909359))) (node (node (lf 783713206178758790) (lf 878297596391964716) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3691421747) (lf 9297969747952281223198) (lf 3691421747) (lf 3691421747)) (node (lf 134705007206597) (lf 135250333057072) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056435) (lf 1107967979624464406) (lf 2056435) (lf 2056435))) (node (node (lf 100615985488019) (lf 98965710602256) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076626847213796245654) (lf 1135002771931119662) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810587) (lf 639585917098639368) (lf 1810587) (lf 1810587)) (node (lf 3309861) (lf 1108019656671526944) (lf 3309861) (lf 3309861))) (node (node (lf 999903581552459918) (lf 7084324427007554584600) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953559213) (lf 891797947497889800) (lf 12953559213) (lf 12953559213)) (node (lf 1990851) (lf 140753058725896) (lf 1990851) (lf 1990851)) (node (lf 3375457) (lf 9076870032243798425638) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10268844169) (lf 13087703092) (lf 1153055660864077932) (lf 10268844169)) (node (lf 1062944631225090188) (lf 105565330604086) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15772262603) (lf 130852286480416) (lf 15772262603) (lf 15772262603)) (node (lf 16577896691) (lf 1071984264193359886) (lf 16577896691) (lf 16577896691))) (node (node (lf 79724190736521) (lf 954870335063883822) (lf 79724190736521) (lf 79724190736521)) (node (lf 93091568025198314593222676) (lf 954849988058923038) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103366625961301253300994070) (lf 138004280148036) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 210014640652382) (lf 90163174998048) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 31337759301653) (lf 7084324422609508073488) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362543157) (lf 8265105214304626065460) (lf 4362543157) (lf 4362543157)) (node (lf 8389369933) (lf 1153003977105915912) (lf 8389369933) (lf 8389369933)) (node (lf 3359031) (lf 1071946878650023972) (lf 3359031) (lf 3359031))) (node (node (lf 1368227) (lf 7822230218754297856024) (lf 1368227) (lf 1368227)) (node (lf 12953575607) (lf 698136016963354636) (lf 12953575607) (lf 12953575607)) (node (lf 16443547813) (lf 972854491231813644) (lf 16443547813) (lf 16443547813)) (node (lf 3506545) (lf 1108004263508508720) (lf 3506545) (lf 3506545)))))))
set_option maxRecDepth 524288 in
private def p36630 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x481e1ea83d107a62c7a058c03701020044058520582ea3a4c0ca8f2c82eb064c0cf8e9482e305d40098170a407362c78182431e5d48060fe8041041d47fe1f7859523151abe1c5838713f51aae08681348cab1abc2e586aa8ca719542e48652a3fb11cc2e1476f8ffa1dba10bc601042d47ee26d8570a19b197416990cca3f318a433351f78cfe1aa28fac67f0bfa1aa20efc3b5075e168c0ef51f3868e0d041e64e81880a0d62735ce811cd538a6086816e9c4b38a471251f18b8e47be2e486669d0339dc3688e80a3db1ecc40b87baa3d714b44e14e31861204d2714ce290da238c28f4c08501b11b1e36e870e8d871b0c2e986c6a3cf192c38550e1838a43842b842318c3e08c28f2c401229d478e3309186a3c310a420191dba306476a3c5c82d075a1e643c551df866a4776413878390121e0a8edc9c723b3078c52251d78b8e199a8eac6c10d7e0d5c28a51d3869a14528e8c4010ccd46068c081f503e226f28e7d1cf03de07a44d951cf937a078c51d51cd810a02ba8e5c1c9015d4726260868aa38f021406b51c5855219a28e1c20104ae008a8e0c401084546fe00a85e288a710c422951bd8c3219928ddc43100b211528dcc2e1079946de36686cb205946d60ff861b0bc5266e30d805f04592086410899d0d22266a410c6930d2e26c23e1c82110461f0a8d9c0130032035a8d8c25505511f1e40487c6a35f183c31251ad83f21e8c104481587da105238ec8150e3a1f842d8480790321b5c38fc71f100d46ae2bc86e4888710bc22147a7901e1e9a8d4cf1f1e2208cc78151a7831a060c0cc8e8ca34b07fc30d85e3002e08ba8d0c6df2341468e18283cca3431a042b8519f84aa022c06a519d8d4a1be28cdc10d026d46660ee84090cd1123623e8577091902de0ab85a503c102ce0598009016d431620390c4a317462c2d8519783860fd40a181cea32b070c1fc80c103a145ae1f6916aa3271a8434d85e2a3231acc37f518f87b618f4375518d8b66462e20c91898fce1fa43ca41dd838a07728c3c57f0c6e429a8c2c5010f9a1d4a8c1c1f103d626ca8c0c9c703de2a5237dc58b0df504fe36e86f90df619fc2fb85e2827304e4005813e885b07f401d85ff06260852215c42d075e10aa22dc06b08b545fe2d9917d8e0a45ee84a87de8e9f20243a7445b8872144430e845aa2f33fec7f386cf201145de0ff8349045d137e1ae851705c212fc09e44d989b2137c2b851758c2a08ba8b9c08b053e03528b8c5f10c4945be17483cca2db0b841ad516b87aa10628b4c10d02e5459e73b86cf1cd5459621b81fd0092008a614c4bf0ae11d264088748984f30a461385708ebb20443ae4091839202423e9c7f30fa544d604680d68ea344d43a851638c3218841555155a2aa1d428b0c657055d42e639087548f7b42e43de515f8c5219928aec61f045d456e0ff8230a2b3044c0b65157821a05b28aac8230fbd454e094812f004545462ec86a8a29f0954157514d8b0e139a8a5c43908b5452689c85b2a28f10e4310845aa28b07fc3108230a2871e7c39ac8010e6945061f084288f73208c3dc474b8fe61d2a89fc67f0d4d44f636e86fa8f3b20443ce513b8c4208ba3e4c8230f911c8639087bc8ed7205c3b55139a1461f8289bc7c9226b208c40947cf8fd21f3a3e6c71f0f991e8e3d187dd0ebd44ce2c5849ea2630f7c879512f838a072406b512d8d260f64374512b840e3dea894c0711b7d449e35a910ea24b442c33a51238c2e446436051219042208c3bc511f84aa0aaa88ec5c70d81446e79786d11e8d44662e985d90cc9445e2e385c90cc944562cd90b0a227185c3605111902a18e438e87f70cf1443e32e9105221b19dc885c82110461fd2884c0711b091fee39087faa20f425440951058b36440e32e86fea2030f7c21150ff8726423a87ec37f082943ee1b190f987820aca87bc20104060f3287ad0f1082d43ce12a8280a1e3421c382508b8cba422a877c6cd0d963cb2876c4810ae143ae36e83e70c961bf2393c7270efe0cd2874c3eb2191439e8678416a1cb1c843a080f88e87433c20a47238e461d0a871c0d303bd438608a81dc8ef7205c3bd50df887610f42b850dd897a140286dc3771e59436618090d2a1af429433c50d187aa0fbc168863921a1435617090d384aa0f8c1e650d186fe1a4c20a86e7219f428c3c850cd87b618e433a87f50fee1c9c38e87b9102a1bac2a69090a197086c78550c985be0cd2863c131038143160e2815503b91d864078760a183030486050c38e06421c20d466b8cbe392a334c6690ba219aa860c6611c95037605e909881b7036c00880dca17f20b43cbc4150e4b1c943cb47778e4a1dda85ec65f0d6a1c0285dc65d0b361ad437f47ed8b361c1238cc7190fda171285cc7fd105142de3828299216b20a43b9c7fd0ee542ce2cf8704a163197438250af85321fd43b8c8230ee142b60868022a15707140ef50a9897e13a2853c6750dd642963fb90a3902e2052850c05b01ad427e0e182db07de10640e8909d8f1e426e4118750a13316740e1865d07fa1c140e8909790561d5e3f48756a12b208c410509387620d6a848c5510955423e1ee8422a11b0f8c13e508b87e2166c38290898832421e41088230f1d10762c885b2883710741cf841a8b6f070c2ca83ef039d16d62db854d0b69421631983c70ae1) (ReplayFast.packedGroup 6 0x1c12977c82525db428c89652eb8e0a1ef425552e9811e4b9e3188484a5cb15f434886e8a5c7441c37452e18dae4b7e38f88268f1b1e3441547898f1220aa96ec78b0e0d4b6e2008428a5b3100415752d78d721c0a96ac6b5028e0cd2969c3f70d6a1c0a967c5a1259d4b460678822a59f14dc2e152cd819e0aba965c61504554b263bb87c0a58f1c7c40c47cf8f9e20aa962c78d10394b0e2ff82109cef39dc7a381cd1ddd4b062428570a57f17e495ec27b2577096432652b98bee1aa495bc5d90c994ad61ff908f871a423a959c045041d4ac60a086b106b94abe2fa8210a55b084410785c7000e08b2955c3ff0722109a954c7410ea94a9e0d28e28a54b00ec10952a38ab6137440750ad80c642b2950c5a503b9467626a919ca53f0104109528d808a4a3294ec5a521554a6e2fa91ae8d071a0c175517780d245da94cc0450bfe0c6c10a52978c020124227529587fe43fa949c5d90b921ab2948c49923994a3e2fa8624a51b17d493cc311042941be2f68442a02311fc3194fdb85c20d727d4c6210459378e93c8de31fb63ea412090109fb749e46f1906f1fb608ec808506fa0de4a2e2fa92898c2a1892943c5ff04294a16170840506b94a0e2ac8516a503171c109527f87c643ca3adc13121511cee0a8811883ef17d4109402f839a020c133802f00a6025c39887370e761d6c06182bd03ed49f62688444a4f71e8c222527988ea41ba93bc1cd12b149d630a85f5243e08b410a82a5042549ce3008214a4e30f7c211926f87760a02936c601042549ae02e81ab0101446e01d820e9da33b4427a911aa4d30e44211526787fe109291bc4f90b621c5c3f047ab80aa48dc14687aaa4cb0b8418e52638c3e08b2930c25d0bc5497e3598a22a4bb1bc432a44e389c6113a7cac5d10c993b3e7ca8ecea3f3100c21451438c1e47e204dc5e7010600c4135809b2286110a92dc56109cd496688b91aea4af17bc312524d867e05ca8ffc31509c947662c084e692af14cc2938956a3ab04ac08c51a18cfe49328cec5e90889464620181d8a23713ec7cd4ed19da213cc76950fb811202ba408c8111f0d3e5627a84f71f2943a6168908aa1c7168c0ed509f89020242842c40521f51cf60f289c08e670264399873c9c63446492648238b4642aa40bc60f22bd20467bd82391ecd203e86f91a09013187c8ea480183da47fa3fec1e9213d1fce37090848fe3446c7a947ef886e20021b0c43106c11fa60878e308fcf07c48ec4175833205d23eec6dd23391f6e2cb919083a3070c0e8420983f20822220c42f0881111e21784468fb30d9c87441d38386074a0e7c1c3039d08860fd822088ab10c422a47998812438a3c2c7990f091d663cc87588e8b1e643a247898fd21e223dfc7e90fcd1ede3f487be8f1b1fa43db472f8f1a1cba38dc7dd0e351ebe3ee87ae8e731f7439c47b58ffa1ed23b4c7fd0ed11d063fe87408efb20243be476790121d9a38bc8170e2d0eb640b83ac8f67205c3d947d590461f523bfc8230efd1d6e3f9875a8e6720443994005901e00122e2c7f10b891f5e3f785c48aaf1f642ab47d58faa155a3c4c7db0aad1c5e3eb8556875b1e241d640058e2e001238dc71b000948de02a9236842f07f410b51c98dbe472205bc1c5016d1bee36e86faa32b16748ca5101880244028b9c06522e504660e381188d171b7c345426184020982116c1ff045908ae0ff822a890b10ec24245b783da16da10ac1fd042908460fe8210842707f4109422983fe08a2227c437089d18ce37086328df31b7437c46f78dba1bda175c20305d5132621e84c8841f07f410741db838a076a0f0c1c503c107660e281d88dfb1b7437e515d80d2457290bc069242d45160369144a1d7162c87552558d6a258286ac4bf0a250a160a6802284ff09fc1d98284933718a432642a5880a4352117c05f03fe266c30d82a1054a08ba929c05f24391d963c68764a4a3156c289422f845e493e19e83cca49b185c35f517f8b2645fa925c081001203628aec1ff06ae4572924c1ff0696187c115521d83fe4872923c7e10f8b205c3e251a1a34215c408a84c8a28f01b48a351fb822215c2270c4e123f511162178444846301a40ff8357046144ee0ff834922754916033914aa43b187c90e52438c3e1afa920c62b0ae1143e377864c8a13143c284523f8b0e13a239dc80f0e751e1e4118787075948f6084818109a200cc091523b87c60c9291cc4a30f5648de30384a308a548d633f86c0a46707fc89d517583fe45d2277c039010113ae275855b09dd48c62f891ae8f57031439f87aaa45f17c4916c6110c4948ae2b485630a251d361ff83590762108a186c80f0e990c0e1868303079948a62ea85d70045489e19f83cc8a1314242b8521580a24852912c6830799488e377870ca4430d441aa83cca43f07fc117521d869608ba8b4c1a722d1484e909864ca43709741e6451b8056146a90cc67f0d7d485e30a9176a42b10c430584f308a9141630b91130bb219b2281c5050a0615c2909c5d90d4d146e21785e9099e111228cc5190ac2146a908c53b241f12fc28b48018cfe17f42f143618c1613ec22a435f86be0ee41b0473f90021cfa906c00b000e05b2193c00702dd0c8e19383b10645482e0e1859307fa1c0c84b81cea27701b489d520982ae481e2d28516962f481c5b983db162d)) (q (ReplayFast.packedGroup 6 0x19bc6518d2f19de17d430a921d0bc6304ea01868a91bf304c46f8c9388d62f9a46fcc13178209ac1da83c7050215bc2af849f11be2f72609c3c7077a2c3c1578103039207141e383bd161e035c1574b0f98262c3c6498d049a7716549ec4d05979e08b430a8c9a99272c3c6098bcf048208b430a8be6961f0ed41e3828118263414a028b0f19122ffc1468a48991307240e2940a961f157c2b788b9007a127c1da83c70502304c6829405007a2c3ca088c92961f00f41198b0f09123222682cca304665072609c3b5078e0a042b781c70abe07248b2849f1a7634144738c12a83f09ac528541d998234bca0dc615045934ee2af856f0392071c8b2849f117200ec1da83c7050234ec5e0823b180e08b430a8c0a9a7709ac69d941189122c3e5878663165934ee5ee823b191332cc116861519f9239e13588df8912294245cc3b5078e0a04a048c89076a0f1c14081c7077a0724473941111720aac0ff8023280a21d245cd405038e072446f88b91a760a2c65f81ff0046175411648b991be07240e280df038e0724a0c81ff004610dc45c5405a8365014607541191ce32241da83c7050215bc0e383bd0abe072424f8437004607fc15594152832237ca0d9411181d506e133826b193d5066a0c828d05123302a0cc56f0ace157c2b68c1b0516309aa0ac1c9038a037a473cc89076a0f1c140856f038e0ef42af81c9038a33646048cdd191a239c136849f086e008c0ff82ab195a237c14880df183932261da83c7050215bc0e3855f0392322466c8c09282a32344739419093d239e646826d038e072447384891996506621b802303fe32b42369417846e2f5aa0acc0919b215bc0e3855f039207f48b28023093e332ca09c489112550466038bff180a0a2413488dea813071c0e49410991350241da83c70502071c0e48c8904d209ac6029411842607f42e6802299130ed41e38281191130861f7841691cf071c0e488e711d2008a45cc1c511da23a445c80c1184212245ff4c89838e0724439887500452f3e5e7823304822f4a5e7cc8904762f3aa07cc9b046632eaa06c103225d50260e381c9181e502401181fd193e099c1da83c7050221caa04c3b5078e0a04a048cbf281a08cc64f540d8b9a084aa05c10301a950260e381c903fe186c01194078bb6199246fc1c70392237c46e8022a80b09a460247dd8b120f943ee53d583ea4f52a01c313042150062fc85f709c94ffe2bc90e70dd54ff6370862f0ae14fee0f9894482cf05840b38022a7f312fc29c84e6a7ef096c15753f58aee123a9f9c69d0d46178a9f8c59327df4d748bd85b0a7db0b2c03880fca7c3093c05f93e0a7d7101c2d2816903b94fa62e985c70d594f9e203815503b14f962d2815703b54f8e2d2815703b94f8615c83fb0cc642da9efc40702ca07629eec1eb017a07449edd1550b691d163a287eaa7b307449ebd1550b614f560f58a3aa7a7100c38953d18c5612129c7c4bd0a4a135a158c3fd271d0ab615883bb0559463e2bb930d231d4f3e31a913ca79b073428053578b324d5a98fc70325be0dfc98f53cb8c6a4dda9e4c6b326f94f1e31c93c585a24dda9e1c66305314f0634983db0c721b9c40c881b0efa1dbc17d53bfa10e1c0a9cec58527394ef620082aaa77716842e153b98c3e08aa9dbc57922594ed62638118a7670f8438492aaa7630f8489e53af87c21c2421453918b3e0ff435c9390a75b0f741c98426a757019411453a9859a19e29d3d373103142ce1fe90b2a74b1c2c21542ff87ae081c1c182fea74717ec10953a181824b2614c92c909554e7e20090fea73b1c2489e539b8afe1baa895c2cd22554e6635a82df0f161c0a9cbc68509914e5615d930ea7270f7496d539182921c1c9c7d09703a5458605c91608eeb1dd414c538d80d208a29c5c5fb04211dd63ab8774a59f160496742fb859a081c13783ab05f54e262ba852d0b594e1e10885ff0bf61bf29c2d09522294e0e2bf918ea70310548439114a6ff0e9417e448f88fa123a9bec4bd0a4614029bdc2d126f318ec9bbc3f126eb19742cd9300a6e71f1c26b537184463a029b7c3f108294db61f8932d8b2e4cb29b5c6b326d30fc4381526987fe49a29b3c3ff08514d963e78500a6c71efc40553618fbe4d7e84a935d8b264b4a9adc6b50dad1f0e25e85230d66135c3e18702a6b3166484a935787fa4cb29a7c0a5269d4d5684a90b18b3a0ff4858535386f60b5c20a53518cbe1c129a7c09f00454d363a186e8a697167c96953498afa1b5c96386e8a68f18dc20a9345a19e1baa9a1c65d260147768ee8702a68311f4245533fa21619c299ec65d09554cee10c8332a673186c115533780ca0aba99ac6b50e064b7c36a533389860462998c2371f6d4cbe0828280a65b1acc381532b84f617ec10a532990321ba2993c2d90cf14c961ef92daa64712fc28a5321a3ba0cca98fc6970dad4c7610d8332a6370b7c35a821b06661e0c41392d2a633168429f85c2a62f1ad428f86d6a62b11f4255531382620c82988c06500454c3e32f9300a56f172c95b530d903a1efc2d6530b8d6a4b84969530981520a02983c57d22594c1618a8654a60701ac8ab5301a24a1c1297fc5a321894b7635c82df25b94bf61f092daa5a3102496852fb8a4e16d297cc3fd0e06425c0e852f78f7a129297ac59b25e711f497552f18cc6) (q (ReplayFast.packedGroup 6 0x34445f18d0108e234842fa8d3f0a361e6c3d3921517ef48b46a14be388d634aa5efc0430932472a5eec3c7076a072405780b3008209f2398c1c703921cc239ec1c5151e1cf451f4bdb8b3e07425ebcce3047633125e9ccdd047633025e4d09d082d2f16444885103e622aa5b0c06d1f511dbe3b7879291ff32ec11d8cd491bf167c9a59097232d1eae1228cb08e7300140038bd70e722f0c0328be7076a0f1c3d5828103ee2f3a3d5cbe7000a1ce45e1806700ca2f4c0318bd7078e0ef42f788df17de0aac145922d0f55237e40b8be68f572f245e98bdf0ace0ef41e1856d17ee0d8c28e84fb06622d1239cc0050e7201a45e480b901360714083927717951ce605c8bd7078e0ef45e982a90512026c083895c8137026c0028739181203bc0728bd700b6307239cc0f501e603b45e0805b17fd026e0028c6b1802039c0788c1900b62f2a017c5db0b9a12cc32840058136001439c802e800b1eac00281fd03fe503a017c7ab1816026c0028003078e071c1da81c911be50346118c7911fe09ec64d802f04ce30e443a8039004523fe1e381c7077a07242fd803b042a015401182c105ae21ec44682a9256a487a017c0e7281e326c30d823f005e33a48bb8c5891bf1eac04d80050006237c5b087ab1a5e00141e383bd055e308c14688fe96c3503404d48ff8f5634bc605809b000a0f1c1da8c891f5208b46118d0d00aa128c01d827b1936099c58848df9a5e33f41e381c7077a157c2b681c919760aac145940f047217ec01d821519d2008c21683111a6213b461c84d511fd1eae23a809a8f3f00eca04475f98c608fc6374739838e072421b803d00451cc60fe803b00451ca6276860789aa228204dc6070ebe2f9c00285670ada118411d82450f5632ec67486212276026a303c75f17ce0014605879f078e071c1de81c91a1a1ce4155860722ca304a303cd2f1a1a181c5f380f1004e11e463c8051038e071412082450f56326c6748d3511be30e40c680730e521e9c398836109e231641a4817691bf071c0228311036604d23d2c24519d11ce63af879f1a5e001460581c9038a1ce406f8c228ebf1e7c0028003078e0ed42f7875f04f61e943128bef0392071c8b283c7077a1854309861100aa2f4c1558045051611c45e28bf717be2f742b3855f0ada2f8c28984e709a213cc5b047a5800a1e943cf8bdb0c2a184c46f4bf38cba309a5edc0050f4a0f1c3cf83bd055e118c11688df8476301c6608cb50e72306a3d2c0030bde1e7c0e483c7077a071406f928905551d7e3cf846b0f4a1d7c46f48b9876a0ef4211475f896622e43af48e791ce0b1415d897e91cf239c4bd475f800a1d7c1e383bd055e2574a0d9418961f45443274995883a4d543ef48e785a2263a46fc0030fe717bc32885d10c491e963cf8bc1000617bc00281c703921e9432786530bb617742e880230fe6237c5e98239179e500c5ed48df800a1e7c00185ef0f4a194c32785d1078e0ef446f47f3878e0ef43f988df91720abc11648b9896644ba3f9cbef078e0ef45e982ab051650545e180e7179e2fcc5ee855f0ada01145e284ed09aa12cc4ca47a597ba2fbc2f783c7077a157c2b687a525122f4c155828b0fe6500c9468bf3178a13b426a82cd16251fce5fd86ef076a0f0c9579409008a0c823d2c5ef0c4a18545e7479f8f4a000c3cf800517ce18a411d8241048a32ec64d8ce903fe186c2fd940911be003c2f1479f800600143cf87a522be186c64847ab8476091465d921d19d11e9640b80028f3f000c1da83c704f62f9c30785fb0c491d7e07580f117fd1ce604180e709461eaa39ac0470d551cc602884548e5f18a48da4005800a3352221c4d1114107e621b843908f104760e3855f0ada04dc8ff81348137145c8a540998ba2194204bc20b04f501560e381c9245100160018c0908ea2f5c2f780050c49013e1488cac800b0f1c1de860f0c2a184c66e8cad055633340278005282a30740418291247100160e481c501c2038c06a8c1c80070ed41e382811172001466c8c090006332c234803d17ae33440248c8d04da159c2b68243046e33546648cad243a485c66f8517189e13dc52b4003800a302466c88b90bce122402a826d191a00ec5eb802508861e7c3d287350e5e025c00180ef18d5000e03980030131025e0228c3300762f5c0c68c6a80ab157c2b7843f093e00146048cd909120ed41e3828114a1001645c83b5078e0a0404d8c0f0fe634044738beb007650146028b0f1a2200ec64f85ed03f200e461e842f004a020c073805512b6025c03c87310e7226d4002875f023a0822602c09b11ce11945f54b0fa81a3092017c17b005d239e04d8d2b0482327c2fa823b251232fa3f9c03d17d601241208c9e813722e41da83c7050215bc2af809b0fe62c3c01e849f11ce11d467e4b0f81361fcc2b7855f180a10fc244849f161d30166498bdc961f026c1da83c70502507c3f9cbc108ea302a04dc09b0fe6302c3078c0b04824a3c602409b8fe622e4587809b184650541538c91847632ea04dc09b19fa0124609c2411935026e078809a961f0904587806f179e4a6c3f94b0f848a1fcc307928f161d026e244809a961f324490e8ca708e248c464b86cb1949237e1e1856d243a304a3f9c8b9001a003c1da83c7050215bc2b383bd0abe0f0c2b687f3161e0aac46f8241048a) (ReplayFast.packedGroup 6 0xf1c6a150d781a2008a837c1dd21c205ca7d4c2e50d15396618f83211caf01141094e538c722cba71fc469093d358e17180228eeb46541fc87749abf04c467447238e461e526aec2ab1a6a0aba6adc25b0565350e87b9261079934fe032921c9a6b019490f4d3184360afc7854d2f85ca0f32695c0bb03a134862e585c70d89337e1f18cde9a3b391468e8b5d017a2b4268ec0bb017e2c0a688c1dd2156018c06c4d0d8086113a682c01902e5340602f822899fb09541f1804f21b209ea677c3ab05290986045826099db02f42ce81d099d311242a384ea99c732141524cdf84fa337618083cc99b302542474cd589821392668c25920213336392841699971c9420c4cc9880e0f32662c149198316640e74cbf8c6e435c65dc637273532e604a93ec996b0fec9ca4cb38ad24a8a658c3f7266932b61ea93fe994f16449ee4ca587f64d4260bc58f182d2f2e0f18bca9947166c9f04c9f83ea4fea64dc3832781325e2cf92f8992700cc93e4c9182264932626c59f189930f61fb8c3c991b00d48374c8980664672637c05d254d318e2fa821486c3015c1b04c5f8806208a3ccc1c50f31043e184810e89c717f42714c5d809249b262cc3e12739085e024821698ab100c9f14c538aee16ca628c5a30a8a170a627c593268531361fe870298930f9409886a5064130f62cb92d68657167c84d9095039e0cac3814c398b2616c2619c5950a4e052428085b70a9e4f5a618c389083530b68c281ce865f425438287010aaa0cbc3c34c2786de106a612c1d1255203ea611c599028a073a60fc2c5102930762ca85b322fe1f7c32b909b23ca02e40e84c1b8b6230668bd8702982f148486e4c138a9e15341f886b326ca1c0a605c155080e0d62604c2ab055e02149884c0587aa4b925ffc4f31c7d0ce632586fa866f0ce41d28336821f043c34144e3808e138a5fbc05d021a06940b94beb9ac6397c11d8e5897c735741198d5a97af394c72b82371abd0f0e0e381c907852f4e2fb92129797079c4b6446f88de30040718c189783018c0bb492b808611e23d5c92b10651e9600b91be8e7f07b44d9472d92be047c4a243c383fa010401140c5800e44ba02ad1490dd5013e0018027809e015447f80c5179e0014036804f00aa03145e780050f4a23fc0328069078e159c1de856d0f56343462c8c230786009c5e082af1a5e147469a828d18090f0e68684a31a5e186c8af40c59826335202ac04f00aa2f9a013c629009e0f0c2b688ff0c361e948bb87ab048234346118c591936014407585fb179e00146058017000e009c04191b5042a0c441898c390d1605f49248287018a1cfc39680728f57013c66a47a58f4a3352027c04f0e6317bc916404f8e6201545e58bcf0e720014034806b00c6205c5e987ab009e333411d8cb48f57307411d8c1a809f001403183bd00d20f1c154809b09461eaca0c804e8f57041c4c9473180aa2f2c5e787390f56313c11d873118991eae238925707860ef430a83630ace2f2c2f78bcf000a001c10a80550e721eac189928d0ada184c28e85d103ee157c2748bd717fe0e4c5fb90eb252e2fac11d8ccd18662f8c6684bff83720e6a5fbc70b096219325ebcbcb00aa2f3c39c92570c2a2f5a3d5cbf70f5632b25fbc23b047a33225e7c04117ed2f2e02a87310f3d2f061e383bd24924cdc90e479f979e32b4a0b8c8c8ebf2f040728bca8e7b079c553446f81d203bc5ff442d82ba06ea08ec1a5010101562378055078e0ef40e2875f0f3e016c02f82a9023a01d42168c511992307c65880ed039a0a244b9442d8f3e047403a805507860ef43af805f06b2016c003846f076a108c2168c25038a073439e8c0901351cf64bb836f12e904763cf806100be016c23783bd00aa0ed42118c170e7a11d46118ce9023a128c6974c25983608e460e4c17877a1e7c02d83c700be47125fbc5fb04f2084a3cfc005006e1e7c0e381c9182e008c0ff847517ed305e002846f077a01541da8423125604144194c0f911a07b4457492b838a303a3afc46f077a01541da8423038e072402e8005006e1e7c23a8bf703fe4574011875f00fe30223afc43900ba071c2b3856d038a05bc42a85130a7a1d7c0f381e512551d7e0e2887088df11bc633805f00aa31ac002879f0ebd11be02a8c6f047231aa216cc4d0472313a08eccb50472333202ac11d085a11bc39881ff038e07240e2807f00fa0154011921f072231e44198c0f90e207a44464c098936472a398c5ef251111be2378467085a11bc21c873117ed11be216940d085a0474237807d00aa495a237c11d035606d40d78c7908da15b42af84e70ace14546118d1d038a343461c8cfd18b213440e684f5160d10b603b811d878e0ef42af856d023a302402d805f00c201741548c4d189e305c62a8233051231646248817251a10b462e846f185a317c27684a318a613545ac4c09800a00dc08280808f3f09e43cf411d823a001c01b8004980f473c4a24c0589f62d6a5fbd40f19a92f8e27a818113890476236847308ea119408e856d0abe139c2b381410a2a30e467e8d0d17c634725f5c56d0abe139c2b381410a2a32e465a8cb318622f8e27a84d1030228a2001c00317d611d469540038006327c1208cd880072f8c003804100052f8e69584711a422f8c2fa8215062633b43678bf697c734ac23a8beb08c6)))) (q (q (ReplayFast.packedGroup 6 0x8aa4bc54f0a01513e05c944e96570b541658b2aa33f167405e919ea1430aac156825b214152562ec85d10d89524e29c9491897e523e224914c901b1e14406548d840207fc155548b9fd23dcc1368e16a9130c74a338212a90f1ae4383521b8dc2486aa42c4bf0a72161c22484e482cb05940af8022a90751fc03482a8a9030fd46764d2f8dbe34baa3fc2af0552186c90f4c298b0e30a2a3ec00701b12ef62988bbca8f719fc88e86a6a8f312fc29c84e8a8ef1f3c27e547587a61062a39c6b10da54a7ea33929f06394ac62cf83fd256151c635a9238a563426c84a92b0a8cf0c742ff832099930b846644775849e1dd2292c5990a4a519a376c57f0c6e1bb272cc31f0bf63962a37c3fd19d951b601c8136a8d720ac3ab8c229e333c6418f432f87f61dc419753dd94d62e2c9ee546987e210623bfc06302d90a3e1f990950efe0a3c3c3545f80b60202a27c5a503c14f0e1fd80bf278550ee1fd82998cbe0a62a1bc403215550ce2d2816903c150ae30e86c08eeb19843ba54298c3e1b02a0ec40321fd502ea1d835ca7ff15ac2ae84e6a7b350dc79740f9817e03e29b8c6b5066d4ce638987dc985b166461653318e2644f2975d449006e5072925cf7b266236fa8d2c59b25d5467e1fa8c2497172e2c884d3d91529434e0ac93709b070f04183827c97172e2c6c191090802095489486410c8e18d41c686dd009e434c18082e5233e46bc8d291a8a33f2e2c6c191090802095489486350dba33f41c6839301c20aac8f28d5d2866019430f94491b1601c450586b505b23c9a894c6dd07c6337c13e855f06261bf285ec3f3217944266c1838d0726442499c9128a2130b646c1942918d6517c1c6839317161b741f191092496467c377830100724ffca15512985b208ac6808615281644a2925cd8305b2517c1c683932212467c105803704fd44266c2910900e227da8cfcd8307260384935924b233d50a6a2f9428a2530b6489489f686030f8c180944ea8bf360c20f944d85b23ca26c1d1011b05501e2ea9406a867095430a94331ab950ae1f1820b285550ce1f191af102e083413e54258806109aa05c65f2009360e1f194251b0548c61f186a30c8e1bda78cc3b9084d360e78c92b51b053c6616c83771e31347630894330d812e2ea05944d1a3a10042048af1080a2e2c35a9231192d5166122823b1f8134c635a904c9a3b5164a2683ff08064e941c9945f057e34c49d58d1c9a6351341ff8403274a0e4ca2f8d312211517ea358b469a634e941c9944d08060ffc20f83bb01c2517c02d94691a6251ae56888df13ed51a65a38ae7057e02ec7335467897a30b25d3c65d174d519632e8f5ca8c702f407d545f87c65124a2f54618d662e629c2c3f7270950661fe9418a8bf025c040545d85c20d62a2dc2d91fcd5136a269459a8162a52a27c2730799467e8cf838d0726513ca3082bf2212016c72280bb1a622b9aa27c05d289d467e1f1838d07260384a2d945928ba09ec13f919f28be51865a389f715a2050c16c8ebca8bf0afca28881723515176070944922122d1c4fb8ad100e2050c6ba545987260e34070820b28b1516e070920d28b30204a27d44f221334c415f91091415515e0ee8063215551564099453a12a30f2a28cf0b1c8a0a44791544f93ee01c416c8d84a89b0f8ca25c70b085147a68f481d8a89300dc04047518ea21b92a23c6b71fd55116353831ea887197c6e1544180ba05b2a1fc6b5192d50f61e0827a98571c3c7a74bfb98562fec0718c14a877187c032822ca87318443604d839b062d1a97cd20d00ba020277ec59907fa30f40a492f89b07506c5734d819b02090c11e8efc9b03360c11a8d80a86f3c4411e8d8aa86b1c2c21354338b961892925c1d91ee3016c9254db99f9236e41218f70a8370fe4a0d54318a563d3aa17c05d02e550b63c18336a85700dc13d542987c610a2a13c063233d506612a82a9223e02e432b941917b550962018422a847017c9315421855e0aa430d941f80be487aa0ec011015d506e32f8d2b2833425c859540b881a502aa0bc2dd064950562cb8ca4a8231024869540f82860cd2a06c59f232d4ee69dc9145045201a428c540b85b64a3a1b8c3eb06e2105aa04d08b144950169f58a2ea807051c35c8336a7ff0f0419253fb87aa1ba2363c6c7190d15562aa8702a7c30f4c52c53dd94b2328c55353d985b64e6a9e0d377154d4e763348f22a7371c4c794428f851e1c029cac38f08591d5667680bd0ea94d4686f813ea6931c4c79a534381c212e299bc6a519d14cd62ad8514a5e3166c97853118086139a092c3ef19d904860ad84590a310006092800102414be684b81cea563313495881cea5af156c2b4849ea54f102405b5161a16645845ed52a3990a321c152529b8c6a49fa947c7111e5134ae2cf8d2a865f0cbc14a527d8e4603ea666c32b19990a160a98284a1cb02ec5354755a1ca1d5293bc14d266548a63bf877104360dbc914428f87560a3c199526d87f20742930c1c705c6434a926c541037d435e06990d6a4731a44298934899b34e0c9628cd8a46302f45d35229a63a0eac149521d86e62a22909c21b14d547fe10591cca38b1a3437451bfa1560214688519d8d4e0c828c2d09d083145961918c5d09d533662bf863d19b1457e00e80d6a2a3059c0ee50dd8902344286cc3c10766) (q (ReplayFast.packedGroup 6 0x3e1c7b3823d1b3d56662d48c9f2302258aacbcfb71b7e08f47f3559582ae150428a559380c60194a2e5591a7aa258c0f689589ac743dc6b183ccab1f0a341448f12ab1b1efc2d9558b8ba6171c353544583fa080ca2249d78a6614b44eb54458bc2173ca2250e7980a0f5487355899c3209b47bc55878b2a0fbcac2c5b322aa0742ac1cabb059625daabdc5332af556061fc8d3aaaff0ddc570557d87e64c72abdc52d14254676a33919caaf31efc2da557787a60f544c4527da4fa106a682c0111a0955d60098007027955ce2cc814903a555c61f890bf265955be2ef85cd0d590a5615a8294a92f525c896556da16618ec8924295849e0a52ab5c2c1059a2c5298dc369263555a610382cd1f0947be8d7860f23dd551688386eaaa871a34aa1553985be552219ec3cd067a0aa29a1c5ff0d511e96a9c87a50bc52f06aa28bc08eff55143bf4a1786a64d0a2aaca170aaa2dc2ab3cdfd1b0a038c7225565806e4732a3ec00928f9558e004800701ad55869cd942eaabf00ec04055458032004c06a47a58f4a007406a54e385d60f329a1c1130d0f1a1c17551e18b3602fcaa24b819702478419c9342a3c3478416d83f1170229649f08aa726ea4454a71882d07ca1c9487e8a7aa9c3162489e51e1952a2e041f091e12556557c99294e1264a0b641f092ab14d62a2432f86b5217a209c41487830ee633be10d837719de4c72aafcb8107c2478496d83e114b2538c9558a8914d60b1c32f955ea3c351345c083e123c1557e89290bcaabb1624272555b81724f9a5c0cab517020f5416d83f1154e44543cbc82d070e1e5a5c0cb811529556654a81e9148953b685f8c3ca5e7166c32e92f2a94b14aca0a8fb18d664eb25c0c42b289a2e0499294a529da29ac544865f057e086c7d88a44a9db0e448ed54a5a9fe2e029d6d2df0db141163498cb09f6302ec8598b9da16a0a5a5c0d045170210ac1b2839107262ad45ce8ac3163a167ca524b9d993629ea5c0d045080631549d6955908561b0ca768b3717022e7435a82071f624abc83d54ed86ca53b458e8b350b2e529634994a4a9db0b6431c8c9b16d60fdca765559a08a555e1c8842aa08b513482291daaaab0524a6d55538d66443a822c2d9156a296431c90452aaa29ec1c69552aaab2ad464d8a58aaa72a241fb9375154d411652c86390806109c1ee8a7b040e41141c089c6aaa30da41fd931aa2a316948a854f5a9ea0baaa43c3f7290d553e30791a89a570fec69550b9a1724c52aa6c5a5241d0a6e202829aa93f4b0c9c59201042e4acca4f5045a08a4e2c7c746f7a5864e2c37b5541840e3bfa373c6390dcd3efe1488fbe8aab1034aa0428fa12a1554147554b87aa1baa86ec56321b94e3e08f938ea81b50343a995478f06551aaa4c24f07ae0eb2aa3c6b5281d1b9e34986e6a81f0b7c1b5940eaa8b198c98a554382360bf2a35c3fd28d64cb2a79d0a31975394e05c94f285df1dac1d682ef04dd266e88b899a976b394c5da863b166d394e31b8e5286730f9c19c5541942e0e24501553f87ce0f32a9ec5870892127aa9dc5fb0c9954e600d801501a954de35b85230dad54d600c801301b154ce2a692ecaa4718d4a91553186d60cd2a97c5c90d5154b601f8134aa5702ac13d55298d12131c175552787ce5496325910921d5548e88486f6aa43421c9a550f587e243d2a8fc4090bae1774332948caa3b0b6c845551b8bae177433255198032002c0575517803202ba8b0d09b212a4582890d12105f154562cb859b1771544e3859324aa230f44a7e550f8cd23982a43c597290d54361618f28aa1714ec2745509823e2ab2a83c3d91975541632f865d16b9540e0a394daaa030b9c1ae54ff88060f7c21454fd87e2537aa7dc78f29f3425499654f18d6a53c2a7bc397269153d688c82b2942f0dfc1c28a16a9e705043588657210953c61fb836d05be070c2cf8c4d192e4e6441380b9049a1e0c99d82a8a9df18d434686fca9db4dd45be54eb8c26178aa74c3b106b9539e84a8ca4a867101ca1954e58cfe4fa436054e38c6a18ec37d8a9ea9c30fec1fb8b46a9bf0dfc20b54dd8986130417554db87ee1ae48ef8c3c961f17dc587540ba7ce0554a058c0aa9b309eca6bc5fb2991535611182a8869f0d3c15454d385ce0f32a68c6570fb5533e12a90f3299b09f4a65c04118c5532601d82148537426c84a92b10782458214bc29b074e0a5aa63d107265953162f886250ba61aa2a61c6151a6953061f58416a2c30ff48b054bf85be2094413877b0f061c7c17e833503021b5aa5ec039026933161fa8cc4a973171c354527382260baa024c04924e51df63be8752a81317c4354539b8016004c0405109850209f402092869717119428a4b2ba9722e2c595838d27352cae5c594b9256a2a549f08b2b22124d241c49408a977010401f831ca9730b6454486b5221e2a9a9cdcb2b273552de2048422a8c31ad4a3054b58cba166c35990950dfd52ce1f89114a9630f4c13750c387d61ad42cd90c2a95f001c09b54ad87ca396437e54ab855e0aac03291c6a953007400780aca94f167c1fe81cea94b32c459354a387ca1a942c486fc86570ff41954bdb87fa2f6aa50c44d02664532a4fc587093e15a4276549da91200ec18e549b8d4e52662e98624a7bb0f748e05109a21243fc9ee84012211356e2ea86171ab6) (ReplayFast.packedGroup 6 0x1d2c39b5649a3b62f2c4b64765a30256644b645c587920edc10782150bf60a02198c1fb0cf60cc42e28765044153ae0fe85f529d517e637086df087217e21abc6df0c3e0d5c36456478dbe490ab22c6df28554d0e36f86dd06264d0ab21c6b31a950ac62cf82b0a9d71b8436f843929d5590608681a902e558fe3598b4492371acc48d563d877e1b74b1dc4230e1958e628a86c2ac6f5644aac896cac6b1cfc4e38a4503ca2a52b19c5c70d7d584e1f09612ac331604b0c56318ae200442424e1184d23842b17c63700a958b631d863913590d3e1e0834eac1f0fc42bc960eac5714b42ba8c38ac53197c8bf562787de16548c6477581821dd2b12c3db0c720152b11c5950af25612b10c0bd2b0d587e1b994c0ac3b168c20181dc9b7300ac2f38444888f17b42234da79b7208f411a8da6a37718348dd4f0d830a35da780cf011e1a08dc6c34209806a0822ac6c587093d3da6ac693689b9f16542d9917b189936c62d093229b433da46d08dcf046a36c27b4d61d048608f47b4561d9f1208dc7e14c198b2630628d6c58709c9111e8d68446a95f004ca57561b815209fa78cc3dd1e31586627285610b85585e29985b4a2a3100c8a8561582860fd49eb56138e121be2854c5810a6e42a2920d4010c9a1b84920550385be540ab08c2d128e94e961c993a4ac1f0f5461c8c1b0fc21fac851872527f61b3420b531385c20e3c989560d900e4feab05c3df24d157f61ea82d10c724d14a3a55cb8cba1074ae0c67524171fec3f245678ace258c1f895cb2b82482c31a864b12b60b446278966a417159c4b1857512d2572cae085a92946257c1e8837f12ce258c1f891150e2620b419c872512b6481e16884149ab7105c3bcd1890b69159e2ba89692c1612fc2b386b10d6a258429c877912b205a49034779ab9615d44b495c10892582c25f85730a721394352895f12ce19742b386b512c21ac42a68551216220a439084a508a257f428c45678ace44144b3456790561efc3ab88290e42209c38f857512d2582c25f95cb2b8215cc1f094df0dba20bc419854d0aa2259c32e84a50956112429c948f08a202e4272868d0d361b4c2d58533128a3154097812912b21de490591950282257428c85150802159c6a186110c3e356c03b8478ac17153c2a6855112d6149c35989670cba440c413882910561f3439087bf0a0212ac2da8141017207348c88958ac130d9c20a56078b521c4ab02c96127d625aab01d17b0b6940461bf95708c7f18fc80855d3aba64beaa6fc6450d421bf29aac3d129bd1de62ba8969097e57044b385b50a3e523c29989452b964cdc2b9844909ca1a3408d83c126aa1de44af82ff2a4e256ab00c5a92bff1c4c19c55fd90561d5c413871f07fa072c2c98141039e2f2c0ae896b07061accafdc5270db11e2e127878b194957e62c785270b614e9e9838699274d57de1fe81d2abeb0fec60d55f3841e084400385c7243d4cde098933698470794611557387ea55caa8ac5932a2949de0949276a5e30fec9784c518b023142af8c5f1251157be1e3804f0c6a0ed41404c1d87fa3072604d48d18111f0e2cb87c2a5bb0fdc96e539987ee4e6217dc3d705f530ce35b8c3280ab15e402a531f87e24c7aaf6c44b23aa008a7b2c3f7167d36766ce8f64abd721c40f38854a2fb164c8be85b0abd30f6c37455e7a706293aad1d5a3111157960a78118abc7004400380b4abc31afc1af55df8a5a290239dc1270e75560604383cc981f303c438556791421a4445a526d81765602611c3ef184537be05d926c9ab3004400380ac8bf318842f140e7aace039c6ac80f11bdd127624e85f88c674574289425f84be18caaeec3e50df95636ac6882a983330642d955db8b264da2aecc3b9075e0c7aaebc59307e24632aeac5b52ba7462420d55d1822204daac1c1fd2b0547fe1f1827d23fe0a02ae7c3f122fd56feadf8cd6ab6f0194adb55cd81160f32ae5c57912dd57261e082e11ab9571e00582e302565222ae2d3f112e92f2e2d48bcaa3ab130c8ea55c3898605daae0c57712c91a7e172869e9993071466455bf97d209146755597887a177c2ea86c10a2537366e69596ab7b10f42ef85d50d821472ac1c20104f92d562bb857516a94726ac182d5239156ee1ea94688e77131c39d55b9ab72293c1618a48ab730b3c15c8a60ab6f4eac9318fdaab6b16dc6a6841aab670574a2e51dd8be217d418f4bab8af215d45d5433b87ee477419d55b18aee15d454d4bcba3b62f2c2d491db12b12f2e5e58944ab5f1ad45434b078a4e14b458354598e3e1b626c1c3e31b054b7e9f889609f6b0f949f986fc9837164c60d4f659ef23ed411b8dbc9b9b51646d782391b9936b696f86da9b3b3d946d682331b393d96120823b1ec908c61188512814f029c01151d585c6475239dc2e30e7556b6ad681ed0a4e2a4aad6c527148556ae1f78418ab5315e42bb8aa0a39325c416495828d3f1a7c8e455a7826204cc04055a58012001c06a55a383da21b2ad0c5790aea2aba686ca8d03da28f239fc73f1a1a28ec39fc1f30e7d34360f389bc8bf317e4686557f80720c926a6c3872afd039e07580e71a99567e1e983d514b528a62998a28a7af16549eb81ceab3b025451e4a298a4e14b45144cdd86163372acdc1b9062206fa7c3cf872b3608d41218daeab373f0411b8dcc9f0f))) (q (ReplayFast.packedGroup 6 0x176c2ea866511b6248e4918d5701d237da491c0ef01ca359a482c4890dba12c446480171a2a24148978bfa920b176c2ea86650dba161400b843b087a00742b885a301ae236c6c78e0501c6392a46dc65d1131232600b800f199e472c237484b8baa17343124849909203bc07a8e1c909337040798d54908b03940748d548ebf35940778df488df44bc237875f17851d7604a8e028913176c2ea86650f5612c4244893b126e11d425b859b0cba213c42288490eba300463f484997de2fc466748459eba37ac3aec0f501d219dc98a87b70ffd12262ed85cd096219342ea86650f561224422893108ea12dc31b884900061d746678de501ea404a3aec637087210dc0158bed1a7a344c6818ca101ea014432d84530bda32fc3d483d907b61d741044845803a1eac2ed85d50cca12c42e6864d0912236c4258017096e035c23a865d120a16ec67f88c9108a000c86f4905a0fa37ac74380e92ca1236e007801d0b7e197483e8475096e37acb2880af01de38da425c5a3038a176c2e684b10c9a1754332843b087a170c2b88cff108b00ac1e4865d1a7a09f447448438b42144a3d5c4b71096176c2e684b10f5619344218923125e18dc00189290bb61754332865d20fa34f466748438962210c16d83f1108a24dc49d847d0cba4ddc8d288db017202fc41184091209211644c83d505b619748c388929087210c422884f10920f5465d8813118b4254a5947ab913219742ed85d50cca161436e84b71096005c21d843d003a31fc3d58571199e168c06b8e871a0e210c49480bd118931fe7ae8c7f199d212e4258d6108552fce1fe937491b724dc25b88db2ca123a631b863911d1232600e801701ae10ec21e965111b6232449880bd17e5236e31b893b11b636e623e865d07fa02f48d24d61909633fc21183bd077e333a67fc3b5076e333a425c439002e003c21b8479096e12c4425808092831804761484d85be5552425c393072206ac0d78cff2ade02744a086c32ade005c2ea921f0b9a003c10a843910962134291893517c23b447c84be184663f3249acbe11fe521362ed85cd0c9a243c42689350d2e403a4a0c439087a24ce2d085149097176c2e6864d1266212c4a082d90c6e400a6a0c403253934b61dd84229a4b19941564d19880246c268bc01722bd3456007801d015d343eb05915a9a0f20cc0f4887099ff10dc21e91d899f710249f14cf9abd622ba223c2671c5500d601a844699c310dc21e955c9287135417b890a926b24d431b894299a7164444c4c818dc61c2a431c9330a5e218a639c409215530062ed85d518011226258848911253006332865d1901122637184890962176c2e6864d0c6e3d6c63e8cce8913176c2e6800f086e007463984b7096202bc449864d180212240014ccf887610f42dd85bf0ae1330e1c795b2996f0b148b54c938812077262dc2c10ced30ee1ee8428986b16442c78938927b149c49e48678a66219a606c5c1190a17042dc85bd190e437a5fcc18f00012f867ff84fb1db90d0e1a1924e8c5318a431682ae8133171c04c4bbf835650ba38cc719177e36240758e46977f03d40768d608e3339746de80e91e3919ee35293128c1f0f6c31c85790dd518063008ec109ee3d0a300c4f509e63b222fcc42b08460f8438544d38c52475c326449985824c3a234c035088902762c29612805700ac024809d062611ac1db83bf0dba58ec69c409d8056012462e826308d217e43008bf50aba15ac274846d08d64a5c243849905da30ec6998d1f17d230342698029013917e6015846b19d600ac23584690bf1182e5fc8be509e62f822fcc5f91a6518160cf8c768bf31b4468f446988d200aa2e2cd1309e6378a0fdcccf19c213cc669406d8d9e34da015c02b00da07ec3058d0e83f753ac23a8be080db1714015806d19f2343c21785e70bea17e49469343186a345c644879b0c4a181430786110c2a345468c8cb70c4e19ec0fd87188bf300ac672802b048a333a036d4eb19ae01bcadf823b00da32f208ec05d023901b62b2856b0c4248cc036913b0696452c23085168b8b00ac2fc8d130dba1714258870b1a3517e60fe94eb1a5a17ec2fc8cd7197a08ec305c46517d1171637086dd2a7500ae015860b0a3e114423c860b0a3e330c305851f005615742b584e519fe34cc2e286d119d5171626785e90a3e11442b286dd0ad633ec61d8c930f361e843d3874b0b8a145462d84f5247a1a4c5df45c580760f242b283bf1a0e06ac9358cbd020604148dd84b72156171463d84f102e20e34b1a4cfb97ea0c4467d85fb265e4aca683c05f24d60d24081947f1a01128625087d499f700ec18881af19e34e6c09d4cc38bfe593a5fac04524f1182e0158d1f2c9634e222ac65d127100ae2388bf50bea330cb27802b19f6349422a8c37251a1b3467344558c160144644879b0f4e1acc22a402b99861b2c5fa8cc308e21ac42fa964f0d9e48543d4879d1a0e33c4015928d09a23102015c02b1b7211046a084872c99213616c884c998717d491685f517ea338431286150476330a6a0cd411a461b2c6f1564f8dbe1b7494c964eaca3213c31b884497eb11d45fa532f87920edc9974bf58bea59445fa862508e218445f286cb17f159462fa86df0dba4a64238964fa7fe1a9ab26c6e10dba1932b25c5c10e6f1b74385409d98f603bc0c6809d0002) (q (ReplayFast.packedGroup 6 0x572a477c7bf2c2d218e01781f9027622bc43188859ac22152431c13b115e00bca54859310ea22d42bc83db0b661f84851915f27061ba431a88931bee559a221c5330b5900be0fc813b115e00bcaf58cd310ea46c443d8cb5096624da017c44310ea07e442a813b115e00840078437005e22642c89625116a1624a5181352c2e4fe43ef94b5114d216632e87da888712cc0fc813b115e2214431800f0bb617343288021026e10dc42c8e9708863cda46dc65d1261216642c852f0c7623ba42cc63b10b1221609d88850806003c00e80b50bb6173432881f9122a236ca0384371c0a504c79c4915a80e3d647a4854b0b4a39747b14885827622bc69488850fbe425443890b1113120e61c68fda8e531ca441c48d1ab2e333a442c5b32c561654468484b9bbe08dc7ec48358d66419a408c13b115e15e407081f9087610dca54885519fe21d445a913305a614cc31a88db1be91ca605e88ec8d932044364823f04663f02364cfe7046a3eda0fcc5d50bbe07e462a86c90d7e20d2364c1f918aa17542ef86c90d7e0d7a364c1f918aa246c2ea85df0d92003c2e68213027622bc394884b0a8e229c44285272065212e457884b08e611c47c348e9a2f64e22425c83d123617542ef86c920663e6c11a8fd08e53003c2e682130baa177c0fc8c550d92246c4258729027622bc61a8d290b5a1f7c84a8bc28e530e4c2a38f9b1fa21ca40d782371ba9212e1c98c55027622bc2ea85cd087210dc28f883d0e5218940d784788e5317342ef84370e5120f6296893c86bf0e440aa835e906b100c2ea8017243e0e440aa916a83f307e409d88af106a20f46b2840107c2212c21385d50b9a18940078213115e35949018473107a52a421d84370fe21bbc89984b8910b0ddc442484b8baa1734312800f0426005c1c8921f235120f66b288710b2a351a3c5c3fb0f1520d66b288e9109620d41fc883c91d33594474884b2c5220f247bd12d0a4e4c32474c567109721eca0d887085ef18e465a41f98baa005c17b83e124d2487c2e68625001e084c09d88af096601fc67f893903f2147c2a085ad12361f7c84a8361220a23b21b0c2cd24950bde259807f127223a409d88af1a12176c2e6864f001e084c2ef884b03f2147c2a385ad0d4e1f841b090a305ee0b343078f7d040e245217bc2f711ed46ee2bc930d0c1d24e609d88af0b22163c6838c5512710d861ee886b06c146c620194070baa033c1579191055a0ecc8bb8422a3572264978887aa2d753a4934515fa14622d437583db10e9456e38e86eaa19f14cc2d8507d8c7632d27f9c53310a93f361fd8663017e469209dc4890b8204ea6f2c3c91bc904ee24485bd02753db61ff93ae827704ec62c86350dba12242dc804f21bd04ee24485cd0bbe16e409d85430d4d22f67b6883d017a22f27b6c0c1017e20d27b1c65f0cba23f2600d107270504ee09d8c009b5f09041198dae9b373d8c7b9823b1b353c0629085ac845f0f7c1174ec187224402695c1eb1a5521ae1dc90fe90c30f7463f451d887210f4430886b0b4a05a428e4c73819e31ca72ec0cf215538deaa290b29c570ecc1a482a89c3b0fbcb0849378c76224a474c8e911ee18ec49b4df7887610dcac642f785ee46aa6fad5c10b6937ae169867492371ad448d4de5805609f2117cd19045e44026d1c39f1975360631281f89acf00ac1e483b704f9359641981eb10e135860f888329aaf149c7a74d5583263a3a6a5c3d51975351e43a9625116935162bc83d52c4d34f617094889a5315d44504d2786fe1a4c358960c9a37462420b4d1583e62152689d2ed0fc1342e3ef85b49a1315e42bb89369a0f16442ca88ce9a070e342134cff8aee224a67bd3630db5333e299852710d5331e35a8de2997f10e42d2815727d656f2622c131188932ae201944a9943433c6104c4387e2310a63fc38d24cd181e1ee860698c30f941904c45886e10f4352858909d9310e1e894fb29f92ff63898b8092873e047b6823b1b4524fe1dc85f8925f10ec21b864b015244ca487c3b90845242e1ea934c8e870f643a1930690cf1694aca472989d61aa421b843d0b12139a17bc69105ed181e170838d06411356abc881c88d30b841c683ff06b106ce1fd917c827704ec86f8469036632140e28cf90a8610dc6848021001e04dc3038c4288d310dc684843d09ca349c26788a0836704ec86f83b5077a071423481b3084e32142a48c0e88d310dc684843d0e52310a17bc693121504ee1e283b70056219c09d836105ee00ac65584371a1610f462284ed12850bde0158cab036633dc179854105ed0d8619281b3063d04ee09d84cb0042003c21b8d0b09aa04dc622413b90ce00ac1db83c50042003c1b0813b121604dc1924361886e342c0158cab0bd210e468d83b7078a175401080170bbe10f4276890f063e14e423486bf0f36352c3d3836118c234e40b9834908ee331c11b8bfc921f0084007813485ef17542ef86bf2c86243a09dc02b1956008400782ed05ee04ec6224867886e342c21e848909ca34a4267893f10ce34a4244893f087210f4497893c980310ec21e8d451a8e15c25fdc1410d6214625f7cd811e012f0e4428c3d114d24be28a815d2b2d24163f085ac9193425488247aba2f616b2244c4b710661eac23a84890dba12c44648585001e007448285c30b4602bc00e801701ae) (ReplayFast.packedGroup 6 0x3c09f45e3801e178a011c00f00452f563858b80978715e42c9915a977f15f49d3435da4c60d741144b1f805631921abc02b09e213cc27a8ca906ae312a58cc72506ce530249dc5650ad65914b1c492f8dbe157436e856b0d5219542fe84e6925319548fa84e691b7236c31c86371631236e5bc863b163d193637086dd0bde1932017c02f14b1234e0158c8e918308cc65e48b791760ad445b48af97e219bc5f648a7846609045ea4899805632bc647823717b121ee32e865f16b521c636f86110d7d218e25f853709c9213e007840504aa0b841529261039257bca5d80232b26535221cc3c107660c72053c43914b1028600780a1014d1f0e3e18ebf1b0e05f474947c3a34e35c40bd8d768e53003c2fd872e8787003c1e18004864f002c19345cd9a1a2a7a22ac63b14b110f678f8d8b04763c4221cca3303da293a017ca3303ce26d200ed2f1212e465200bc38f2509003e3e183f110f622bc21e8d07113200742bc8577001e426c3ab87df1056576c3828017005e4bec22a400f90f622bc00e884f0f8616dc3948579001e1c4c1f8843d1a0e226421c80170b9a1e3c3ca909510c61efcaed87050b6a13dc22a4017803a21ec45780170a8e34a2427c43d10e11ca643d8cff115d173644c8bdb0f860fc4259884f06725844394402f801e21ec38987c307e222bc21e8d071132005c21c86b10a3205040ae802f0b6e218c3ab878f10561c1446d8e1d0cba173419c893a805f10f435a88c0803b21ec45787c3087a341c44c85b30fbe426c84a8929005e1f0c43d88af087a341c44c85b30fbe4254aed909b11a616dc00e84f7114d007643d88991252003c00e49298f8621ec457843d1a0e22642d987df212a573c00b85411251234e21e86b311a524a643d88af0f8610f4683936b08a923f616b8c26909f2264427946f127522d627d8f3e907b0f449a94489859e51d221ec017107a10f44578545091121fe61c87df212a4daa21ec43d107a071444c87c3002e583c45a86dd0b12437c2d288a71886311443f443d802e10e421e852710ce229a476c40702aa0e3c7ed483d90f622bc6948899002e32fc41e8c390fbe425461a87c326d6229a467c2d12ae12286359931e9133005c0078439087a21ec6078867114e21ec45787c30b26226400b94b30cba20ac3df88a10a8e22bc00794070e26149c83448a190f622bc6948f01114121ee43d80169127033c9f3488d85c24ac243dc5490911215635984a18b2e12f42ba85ad0fbe42543e487030dfe13f41d484a08f87003c44640218d2215f43e14017802e22bc244800f0042303444681ef10a9005e7f9800f111a005c0108855071216d43f5872510eb0b5420d483387de329a010c021106521960678409229d19ae1e8866a90c7426c84a85b717f64da2335c37d082d177e1fd866322f9175620492cc8b9b52cc476435f87aa20020fcc7ab194904ee2d28c72805f0fc421c93690d6214640a085b7222a233a010c4b7001e1c4c45785d50b9a18947ab85d50b9a1894a03802f03e6008483a402fa80e219432e90748043003c32e8928803b1c4c7a74017801e3454446400f802e04ec4578593001d005e47e835f005e04eca0391e51272033c3358cf8801f003c43d85df280e005c00e80df0cbe0b04730400f83f200bc1af8893027622bca7f8c5500421c2c43187df0b5a147c41e8ce10dde04040074863a9ce21ea0fcc893027622bc8d5882b0f7e16b447e813b115e57ac66785a527d607e22efc8fd027602e42ef866b125e33e22efc87b10c621ec05c85df10ea24be449813b115e35048d5882b0f7e333c2d6487591fa04ec67c45df817200bc1ef92690042197c46094070baa177c36086b510e9008601783df24d217542e68021080635048c88423177e06b46c0481181722042007c02f0b9a003c938827f0726085247ec893027622bc47e8d070b661f7c84a802f10e2329460e887a91270d7c017813b115e15e42bb8893125e22d247ec35f005e04ec4578593178624bc67f85b30fbe425465294070baa173431291b111fa19747a84bc3827600bc498c70b29fd221629385ac86bf0d7c4194839858e0fec987451d85b201c407d435f8a3a0d7c44c813b115e164c44288552c2e45ec881451d8a3a24c22edc3ff107114761af85db0d6a14722edc35f027622bc44285db1785334e1c6916c978704ec45796170fbe425443d891b8b26329228ec6b10d6614722edc02f07be04eca0385d5002e100412a89390bb6071490f842908461c2c36e83428bb7501c0178d1723c90d7e017940706be19ac49c435f8bb6175400b822d12621ac462a835f123524c609d88af1aca17542e68625117b0b6478f47a587f658a22edc5db0cd700bca0385d50cd6100412a8ec11ab919ae01785d5002e343a2edc13b115e24c43358d65126219aca03802f1272176c43d466b8baa177c62a86be8bb7501c01789390bb617542e685df0f4a22f4a03866a917b22f405d88ce927b399c7df90189273100488f493785223992498c5d50b9a189416c9008922b42047f1828b20350a467de8291202d234629693f090eb405c1448fde90c7030444c4811ab1e514221dc5930b6510de3d5935c83f310e428f88d0805f04ec45781f9005e22144198811027622bc0fc802f106621d4169888510c652a421d8437097222642c5849f0c6a))))) (q (q (q (ReplayFast.packedGroup 6 0x3e32132c18f07fe220206fc18f08020ffc2e785e103fa099406f86e30d52193c471890711f60ad41038f808c9f037c3718265031e10041ff85dd0bae173c2f086670d821aa42ee85cf0dc6193c33688dd0c72331a336c1ff0d6a245214cc5792bd1037e0c7840310da063c1ff8881031e070c06f829907d219b441f88370d6a0db416f95490f024c72336c5e1031e0ffc2eb86c101be0a6420080150036100c06a80bb058e1ad47324299831e100400a801b0806035446e88f910760ffc20088fb0bae17840fe86c10d6a081c72a8f8301da3c1a06fc18f01be100443b40df831e0ffc06f8707053219b400e89168cdb007c1ff8015080605b42f085d70d820fa4336885d0d6a050c764466d83860b7caa4940d10ad0a6606f859f031e0ffc14c8907117e235214cc5e1031e0ffc2eb86c107d20a6447086b5056a3c9a14cc59f2635037e38381c3031e10041ff840307d20a64479885f0bc2175c36085dd0b9e005400d809d0e121ab4967866d01be23ac48b89190cc603043598e8491d7070c16f954911d6235c47848f38b9e17844898907013a1c2435692cf1212243446bc66301824e4214cc87d0b3e063c1ff83e9053222fc98d88d583fa238c10382b51f0922fe0c783ff07d2107c98d88e307060ad4821485f91ea54e448f429983860a64a9c885e8e0f167c0c783ff07d2209445f89070d6a1c1c3318908917f063c1ff84b7104a167c0e188bf26ba220245fc8f31206247242fc8f303ce215a14cc91d03ce217a148c657127a0a341458e5a84cb1a340c7840107fe0fa446b809d04ca238447188dd11e6164c98d42658d1a235c0c783af04ca0a4437e426591ae17840c783ff0bae1b0431a868d075e099437c82918b1221f434b889c84cb100c1ff84010d1a027446a83e90bba175c20f91d10b26099448388bf11f60aec65283d70386093c177882484cb164c0fe86b526ba20a43b9829106da33cc132429183fe23e412782bb05220a62132c6b507ae0db49cc8feb04ca3e3246ac8d5123a24046da89109207093c1eb939891af063c7f9840307fe100446b869310f9235e48988d7123e240c6dac3d70386167c1279398831f36d40c788c199ae07fc0fe88c11939063e0c7800d00360054100820307c20f3400280b50966437a0c7c18f10e618e44584e0d88da11cc2754db58bae173c3124da19c2a353c11b8e0c85e7175c2e781ff03fa1894364418f809e43dc0c782f3084217742e781ff03fa193c6d04943928636d47dd82371b890bd606782a885e70f742e785e10d5221f489985dd0b9e193c83f426783fa3e8a0c7c04f21ee0f748818e9f031e1084417887d0b9e1784354887304ce44cc0fe8fae84cf44cc2e785e10d521774133864f201d099e2e785e10d52099c0828e38831f063c41742f19f123fa41338e26831f063c2ee85cf03fe07f43278f891f8608cc7f4418f83fe07f436485dd0b9e1784327940900fe003400f81fd026a063c179887c831f07f40c7885d05e20bd47d34dbb9b3636ec11b8fb29d3f175c2e781ff03fa18948d442f39d523adc1798e9ea207440c006801b01c202b48a781fd1c063c144395103809e43dc1ee9102a29f17742e7864ea207173c2f086a9001a006c07080ad0bba193c881900f10fa44ce34988b0a20717742e7864f0bc21aa407982d31fe638d286fc00d002a006c0568004804f080410183df2b06009c1e650d98c960f9cac150d788060f8487b4db5848208cc6da419d831e35aa0bac1750322066c0ce8d7082eb05d46e5818f1ae505d60ba818d1d4d3a3e86b90d90306063474750d9a1ae35cc0bd8d78a1af06440cd81851ad543260cc81831dc942b62d180150036438c0ee840901b1230e46180dd124941960f78888908b0384817886c8ebf21143af504383fe07f47b98fb3046e01fc6dd4f9190e602544474ed185ae422a767ced11d9e3e42817c88903d220ba80dc2691bf940462eb81ff0bc257826a3cd4708353fce470869311e93f8e621887c9e0b3f6c78282671e413f6e136826b1dfd3f4643680bd11293f0620282b29f7f0b7ca98475b8d4a1d6a309c613248926264c4902f0d96410a4c4c6cd0d9e41924c0d62d130218dc4c44fb5855e1cbc1544f6381f61d142d94f39855e52346474f378022001c0574f0188064eba749c14906da1adc1fa90c897932f240e74e67826242a272ec2e1071e0c826f7c3ef058646146f74e058812208a31fc25d0c7d37de0a2852927ad37d620480cf03b1362e1e890109b030adc40a4d65a8de455420e4d638a5216c242ac52110a935862c78cf89a8f46242d84d09ac3a342462f4d4387aa4d1420c4d298b2615d438e93068e5309543944d1784aa453c394c2a921e61ca413d473589d21cd427247998b461e6268ac66325e91c8e39180fc801f168c411800f03b91496349837f2c1909de0a2852484e709cc13b83cc9a1f01f403b80229a13021401f800e9a0f1a94a3c4cff87aa0b5cad54cf98aea16c22fec5a121a91276021849d089e17f437e4ce18c560224242400f801e42b2667c00f22a132fe00795ec997b003c7da4caf801e358a0b2c00f02c90a160078284991f003c86b4c65801e350a625c00f21b130260078c088e5f003c3974167801e059a622c00f22a530d600793f2981f003c9a74c0d801e470a5fdc00f23692fc60079192827f) (ReplayFast.packedGroup 6 0x12222eec4c309cd11be1f6854d0aa212ac96487c10746332a148cd1b0b610a3e173814f1d010a361f3864b2611099e1488e8705123f82101c6dd2a7d08065ed828d216507fe35a828e815f204405741fd858a198480c41df8c4a07fc133818fa01608cc7ec40279b3608cc1208daa802b009c06f400d905e077c00a80e10dba0804101818f001a17740fe81c508120f341e78889211622520fec5e108de21b42ca866703fa1c1c7e887fc83fb024c10081fd0d8a3e42383c5e107a64364439466781c2077c00a818f001a178443683ef0eaa22522f0c1df1111177600a81df031e17742eb86670e0e1c4c7ae446f802a22aa0c7c8ab03ea2222057ce431c960a2c722401b8b2620e2006c00d00362144057818e8817421c61841df90fa211200ac1df10fa038436e800d04020054101840b0bc20ffc1f093b3079a020423745e1802a006c07080d72a3617840ff82011f81214610081fd108a063c362c3e704f5102ea8d8015003603840ef80d710fa1b740ff820104061b1400282ad108a102ca9f818e908b08040fe83e104f6037a362d51b002a006c07081df01ae07fc10086c505661004422886d112a3f4484c46c583be1b144288c590c6a21dc5f9889490ef22ec46583fb26e9214642288c28d8b546c00a801b01c2035c20685e1908a1b120efc1df038a1b7486b41df83be1784832854910a11786a8d81df0b821784a3289248bc30b6c0ef85c11e51077e43e80e1215a16142d185c30e1217842ee85cf040200540fe801b2a3e03640ef86fd04f612c432845e1aa36071407086dd0bae07fc10085e1040607f437786f105060f340c78409080e0754360888110ee1ad449b487d81c2003400d80ad015f43640574841835a0e6a383c65f10ed1b1643b886d21822252327d12521651496ac1925711810d6e9af878e85eb4254aed401f82d25532000c40d11620f5400088510712007c1f882f511464cb4ab8882b105a1d5c3928c23082e21b4832882f25a20af443b42f5881a007c17a870d259d0bd61f888b1000221441c483d5113a1c1c91c81e50d6a21b49f58880803f22c40008851081a2f1432788aa80030d6c440801f0d6a000200fc35b0bae17843604001803e0bd41ad888106e622c41f58179081a080c0fe8f8d0a4a0bb436284cb0a7612fc098903306460c74755868d07c6000443987490fa2210490485792b4632b4134890a9083132c27885348d8b22c42e785e1113a1a9c45b401f86b622041b982f50bae178436288a30d6e413445f840d0e1e007c79945258b9e1784354887d2266412a17ac8b106b622041ea82f511461494b0f94530f1d1496458835b11020dcc17a88a30d6e210444e83d5040607f400f88ab0af2149c292960d10fa1a34098832507c6233c43948418afa1a44291960c803f0d6c44088a30d6e175c2f086c5081a173c00a801f0a8a223c0bb886d0292210409886a910fa44cc77d488f881a1c346284841802a007c0e5902f02ee206603f81b885eb0d6c440837311620fac1ea840d05ea05040ab886d103222ac420854d111e2f22420c8b107aa0d6c44083eb06e60bd40a0815710da206445581a7081a2104447c4b7205d21061b988b107d60f54b0f87070f2242a485191c490331034ad1859517910bd6458835b111e22ac40c888105ea1a34348889d026214ec42084eb08be06e217ac57906e60fac1ea840d10ba242c40f82bd05aa1c9443b882f2c3e0bd4ad1488f9162173c2f0853f11ba15f42bf88e1113a223c3548131292123762d0835b11020dcc45883eb0bae173c2f0881911ba1a9c360921091bb07fc10181fd1cce2274348890b0592250c43981af247520661ad840d07290d6e45885cf0bc20d6c451815d103221b41f788dd0d5221f41bf913311aa22ac47082d71215238629f85a10ae615f444e932308ba218a46ec1ff040607f41c7945d075e0c74098944491ab15e40f683d506fe3284896481986b64fac451435b916207fc101835b10da302c97f8155080e0e3c455836310fa15e42938d2686b722c41ea840d07de0d6c1c7887d2266206445588d5205e2374a6386e891bb22c42bf84b5111d23561ad838f1fc520660f6857910ba1d0e89c95f886b70fbc27888b1202205041ad88ab03da15e429393d686b713c41f788b10bae173c0ff80150bc207f41ad86a910fa0dfc8998fc51f161d0c44e85452062452c81484f30d7e412a3a1c37f04661d0a1adc4f11162173c2f081fd06b62274353857d097a301434885230646206408d937286b7175c0ff85e1040607f4098831d075e1afc1ad48bf9102228c44e88b10bae173c2f086a70d8a0dcc35b88b78d22412a42fcf051c063f6c80d8dfa90bb15e49fd485b8a664fc242bc52b0d6e1b5a420c5d70bc21b0428c483f8a5a33e241dd0a3276d20de2bc85b08e0f227487388b085eb07fc100840905e919b62c98704865f093c32f832e8a5f14bc67c464f8a66583a132c3f121e253f20c7c18f05b60b4441b418f90820b4c47240df8bc2063c1ff85d70d82099406f84010806005400f864f072605b433688b703fe07f435a870710b6050c76982331dad1c1e0ff82b50436215c0a18ed68cdb1ad40ff8fbd1dbe086c45d814310b5193e2f0818f07fe175c36082650c9e1ad41bb8fea8c9f063c2f083ff0bae1b0413281ff03fa1ad41bb8fc70466)) (q (ReplayFast.packedGroup 6 0x364c38288290e42129444b442f885e22b42c98431086607cc09d885310f24f9405c88970cc64bc43de84ae9107372c43793eb0d6a220a6e5c42f115a164c3818c4d07ee21bc9f588829b6b10c42198dab8b22129a6d3d35d110524163d989049b37032c06380229b2f10243f781d89a4f032c9ef44fd886213f466987cd104e349a3a1c5790e8644b2611c6b31845349e3599105112d13fe21788ac866f086c19b44fd89fe0ea427e4c23870a1b5a496c827189913fe21a84310866165c27f48c7918e222a493c5850e12170a489c5a1122524862eb8023089a139a46cc6a521d5233619487ca918f0fc4254889691670b141ea91e2913f0cd419b83a105121052217c897085e0fc4254489188964fe23e5c6c3184513f621a84310d664cb42cb9476895344543de848b8b361f2a217c4fd096212a42c2888b0e12316431a8f01118e23342cd842f086210cc448865d0af6122a448c4fd10de227c2d188478a86170a254c42f086210cc254892d1242211c49344a9912e2244254842f086210cc46c88478afe18dc32e859b0917122c8f684a48953197421784310866317c45980b90afe18dc25491ed0915155e32e91a489fb13f425b88470b3e10c421990b10cba4bda27ec59f0aae161427e84310866365c44b84a70f821d645ed81e303d2222c38493bb1a4d365e05e88969b27197444b4cd185b615fc31b8d4290d3426c3ab878f1056308436793688aaf155c45941bd80fe06f22abc59f0962155c2bf88908aaf070c21a84330aae1c8444b87cb886210cc32e84a489ff1c5c3e544fd8a3e14f42a484ff10d2166421a84310d66334427e44ff8a7a229428f859909fe33463e6882726ad13fe21a8431028a13fa3e5c7cb19a1349e1f088a510a655cc95588829a37169499141a380e20e040d14d1787ba46e25f0cbe11f2d07863f781e09a1f14cc5084d098a665752683c2d7083533ce81f8ddf047a3f62100d09b212a0802630c2e118c133be8aa92fa99c332f42a88fcc85270fcc10d82bf0525337621984350e2d334e2a7854d19a31acc27e49fb8cc64692313c677221642ca2f5c37306f20db44fd43318b0a1bf2124c03f2a2e04da0d0c3d3240d03ee2bc92ef26b9014e038838b05b24c9c33b81a101f6092c12486db0db2189c32d80530bd60cc2667c2d30ff61da43a0807127da0e2c993826d0495332e1f883d52c1e15e420b86cf0da24b8caed4cbf82aa4f9c0db80c70196175a65ec3fb0cc645fa659c577087532b61e995d6995308ec1208f6e994313dc2798ee2993b0b5c7f64c99808a318a64ac3b921f1323e3ca87bf0b2615e42d94c8b819e0ab2644d10d2229320e7718ee909e63b92082c1052ac9311607f9448844717dc31581de8003000411148fb800223ea61ac0011a1d003e000800e981f0004684484f8002213a050c00101412fc60008cce911f000465f4889800232f20b2c00102c90a1600082848fdf000464745e38002223a0b3c00102cd175e0008c448b9f000461a45258002303a179c0010fdd09ce0008bf0827f000409f41df8002178a011c0010045037e0f39614802b09cc109400da44a1be2000c2f30002175c06f83df0a4a0032000c001111100360ef841f00290006000800d081a077c25b871283bf175c2e781de97c72f8c11d82411ca108e611c823f1b2d312e1fd90b6986715842764c238d6e01425f9c63917e511be33080c108de21b25f9c579214d2f46127943a978b13a4227493d9b4e3f247c782371ba1212e4258fa2926f046c27449258af2107248fc6b500a124762bc930d260d24663598050922f1fdc33a49158e2a3d6a489c4bf0a6e145a488c4090405243662e804509d518ce91986329217162c37e490987e2445416b90be920f1acc996852b2759010602091cc91c7024c083405180a23d52395c6ef17a507562ec865080a3241c0288f1504763c9a039c06303aa1dfa028cf2700a23c1c23a82411b25014602884751b26320c79380f101d6381c727804100ca238a028c90d08ea364c4848f3b12163a6401984631e860144039872b0f3a3224af88f5e921b11d46c9890b1d32064c0be8f33242e3b22485c90d251a3c1c4858906921b11d46c98f33048a3c9a485c2411e4d075606c81d52b9924262358f54920f11d46c948078af21a4c403912c92070e4436149018016001c0b948fb838e303caf74223880a095415482230dba0f9c47d8c0f038e534a47dc3e70dba101412a95ef22de345a47cc07f037d23d6753817d1b9521f61f9887c84e700ac139475b8a761d6a479c5891a0d23c62c9936a91d70714a08434f87720d3a3bac2bb0ee923961b59502905f158441748e3805649d208ec039023917f629b85fc91c30ffc66948638b02218a33dc3e50cf523762c594de841317b410448cb8b3e57da345c3bb0d15125624a8ce0918717d4a6448c18c86334245fc02b191522ee0158c94916f00ac5e848b180563272455c02b1931228e0158ca885df0f5c177489d86da52fa44ad45720dd223e36e9350867b101419e488187e633ba43ec2bd245121de2cb92dc90e70ee4ae4486d83da561a373c3d70dcd21461bc92d4908b0dcc861430180560c0241cc1ed186520be2b68cb2902300ac66e47fda7aa55623aac3f5281d1a2e1e48c4a85d30ba43454707a53209fa362d2fb0ccf4d643ef45e187de) (q (ReplayFast.packedGroup 6 0x295c4e28ccfac2e333c3f24fc388161c743848ab11f860954205871d0e12406c818d39f205140be0f889c4a037406c205871d0e123f0c95a82552053549c25c501ba03625aa7e1c71d08161c244b58ab12052582c5438a692b5e4d7432f82c71f8540a653489c5123607c4807501b8d862714ad781f100a1403e8bd961683ab172c0ea4fd18b3e55427e6d36707313e268bd891a9ebf124c25c4cf1807233c25ded2b10fbd1fb65148bbd145d102e4b5840b0fda3f445494e3b8d8656bc71d4b7f81d2370a3f6cb7f081625ac3f692ff1f122a1c55283eb09622a7423e87550aae3d7c5344f89974a12c497f8b89174211f41fb85571f9a02e47028b4e8fdb2a4c0f789c488172a4c4b5840b07e22a9432e87ec88172a4c4b58b7f05b62a942058845201d102e2058f88a01f2a1c97f89c49fd302f42ce946f0cba42e27e3c3772021369e6d382a89c2b28a470a4e09a31230e25d6c0b31f1e38225bfc96b201e2eb47e3896b201e2eb416d8b2b16fe0f447f4500f92d6403c0fa8a92a01f1c744b58a9305b6406c8078a56a03757fc7f68c2b1549404699394ef0da9403e1e9908b15493fcea0086509fdb15dc54e4fe9a1162ee27f1c6470c82077a58cc7eb07a22c627f0c6b517111c7638e82d912d53f6e88c82ea9fa307a45214fc983d6290a21bc593086d3f1e0fa8ab09f8b086c1bb8ed3a85a209a38ec71d15653a6602e817697eb09541ef913104f617ec5fa804909d5399e79b91c6959f2b3c43d8e608e3b3a6438e8ed312d63f147e38a4307fa2a9405e8e6721613f1e62f92ff01722a9454390bb07ee399e2ab88250aa2428c9cf8e669f8b3a6438e896b1f8a29a452180bb01b629a455286632a1d3f1697f8a69150e197cad790bd1f87209c41487830ee62202771cee314d13b4e549871d1d3225ac7e183f1154a290c2cd80bd03d23b4c0e84fc387aa4bfc1f88a87154a0dcc7aad0bf21753b8e7aa8a9c9da74274add4e9995623b4c2068ee308023a6438e896b0af207ac521859321fe29e473380fb103a2a1c3df8155072249a49f385ad27120ec406980d10a3e2aac93b8023025e06ea7ddc7bf08393b4e5588a9312d607d4add81f51da53b8e74c8a93156225ac0f58a691f76290c201871d07be43fc9348a7901f62a1a74ccee3251e2ac438e8579080243fc21d8e990fc11c6e38d87d69a27344c20e4fc1883a4554a404fbb94ae328c5524b5b8d6a2c92580c3830db52b3e5ad8acf017e2c027d9ca6904362a1a7d3c3db1b953e5e35a963e9f230f6c2c98dca9f1f2a7404a8a569dc71c2c7714f8d95621e945344f5f8172381238ecab3138a25ac7c6871c8fdb3d7c84b87ec9f1b0f540f78ed115491fb63f68aa49f1742547c4d4b315493dbe36f916e9ebf290c6768aa4885f4bc45524053885e014a3ebc42f0fad1c6e217871a9eab1d545524f4381720504871471d938a1c745494f3b88020f7c12a922722011d7616c919e8e3b1c743ae84b10e391d764b58a9d0c6e3cec52181e31e862a744b58a570ca602cc3ae4f43a83629a4200863704aa45843fa93269e77317c05c8aa51e6719742cd847d262a155c3dd839f29e53c9e32f8f158c6e0b1c8c3867507460e7c8574da388d613925edc1891d951ed631b857f091e1ec43da90951036368c88a4b5b817602f45ad40f797b64aa407b471d8e3a2ac2496c92d12493c1e16d88309e0b15dc6564efba4c20a940b94ee98b222a92771c66910f63d7238ecab30e3a25ac8c08ee29da715e47694ee38af22a4c1ea82d52bad3b4e3ca87bf083a2a92656c2cf19593b2616f957c8e3b1c7455847558eaa4782754c5911445372603882d91b911c7638e89c497e70f6c5f9471d9d522acc4b581f10af2164c299871d27e2122c5434eb7870a201a754cab312d63aa44e2471d8af2399c299871c9d5329a42bc81f11d513aae1ec962e9d5332f45524ea78802512a74fca290a963c7274cd0a31ccf44b453c4c2581760fe403882bf1849396e29985791159395605c814123213946170940a9c9f4eac11480692321390e2048e0503ba05343f74e39a5ca441c9ae4e278b3a198406090b9232938562a58f4e9c0f0fc41629089194934261c48d089b4f044c6d34dfb87120a426e8c3f107a64bc415b9088912f15e444b4c8f991e32da6e5d2e5227220fa6dac2c507da46326d3c06902e5364e33195ce99bb19bcae74c2b8cba573a496d1891995231e3f588a58e4a5442237c2c508dd20de1fc80c12c45105e3c787df1026105c41b86d110b9225e8a493829117083c961890c90f345843c7486f8fbe314a429c709264920c664795ba89ff02e49f241bd8a8e06f2257c3132119122e1c693dc886b18ac89e443384e65212218c6cb0dd110be27f88c7085e122c29388a50a9a214c62a886f07fa12ba217c8970916149c4528591085e16cc3ef87b91b6a02e484a8853086a10cc97887d510f2070c953886e885f122c218888b03ea07b4418886f085e24b2218c48b0b22214c2188cdd038630aa218c853104a1eec9788db5086221e405c865708020abc1d992691b4d30ae4378c55125b149c4524853891614cc42948ad9a2616c2441d60321611ef629d8c2a8eab1c8441492f089fb1d543c1892c895316448c74431886210cc2c884a48917225c27e88a50952122c39083fd1052220a257c4310866) (ReplayFast.packedGroup 6 0x42546b290b8a38f581c86188c723a20bd40b385a50812471cabd93eb190207747a7847308e2082c4209202a38f09541f1873b238e082ca9551d1ac0e231c0b390c3067247428ebc52d15214746ad087a514c1471e2d2815703c11d6e2c4875aa38b159c96f51c38b621f7c84d91c282c705ac0b180a2a387259c4ae919512b146d60989492a36348348cd51ab857a2572035c4bf0a2601ac90748c7918e0bd486188d9006b121c25f84cb05ea0bb40b382630b521c54a4284491e7a00d429c948f06363c22886d10d0b692e569ae8b94a33f338453348c7a186231c0b385a90e260ce4ad08c2aa2df1ad452f515f8a5a2aba463d0c3118e1f8485185a915463014aff8aa89a5714b45208d2b14cd44e69f58a82a18716a425c50a794ce234452f508ba7d6297a68dc575154524b62c58888918f059cb158aa2886b14b455142f585ea10d44b144a78b2211f42534435886a24b417a8167118e16442b385b2925b0bd44b348d586fe22961f8829090cf14b44b4443592be0bd60b382f5086a2a3c51d91391aca207e2d485772bfe2a3221ac8670b2216940e2881f0a7212fc17a81670b5244e436e85890ae211ecaff8a8d0aee16cc3ef90950f724d7421a8a7e90cf0bd4547481f85ea059c40f8a8f152228ec2ba8d64903f0bd4547859115224e243ef909522bd10d6a198169017246c468d42f582ce0bd421a83d12a3a0f441bf85a9147e165446a8c2115521e543df91ab0b65178e2968290886b16a453a8a372c4215e42bb8a7d2bfe29ca17ac5a5038a059c2d4881f125a422c25f853905ea1b741f385890ae2229443392090c3a1c4c21a85e2914b4fac86142f58a7212fc2c885a90e1e45bc433920908a2187435890a7286602e417a8551094e22943e050a78d6248d4a4295a905eb0bd420e508b82ce207c496908b0b521c4c8b790a706721504ad89209083a1ac417ac2f50fbd422ead0919e925b207c2d281c502ce16a44968a7d0dba422c53b84bf0b1215c423d83f119c2297420487130aae45bc05c80b6a36311446d5508b82ce15d429693f127d629ba40fc1670b5229d440f8aa9211646ae2bb95ff1531422e0b3908b14e9207e2bc912d114a207a89cca71152e44e4547519f918e107289cd3b7227224928c9d35514e946362bc8a96a30f15d4548518581ba2a8a8c0c0ab0145429e1f3855b098a1be4853913c92230954488517f880a45b28b7d3eb22db0e5c2f58f34a2bf4d749f58a7ea2b704e43968e9a9ed3164c7b451558d2e257a8a9c3d512dd430e1cb85eb2691028e86180a3004545468a88e468e5b1cb44b4515181c637fa8a7c3ef26a945261cb85eb1e5944ce140827f008a30325b4c5952b092d6605d80bd16b127e604684848bd727e42f58b68a21b10742d985950a5a2bfa4fcc5eb13f1440e0b58163004527e61c4837f13f12da6502838516d143e61c382bd083525462998950a1ef0bac2e9921ea1e3197498a4ccd87e21f7c66687eaa1cf156c94150df8a5a26924aac52d0a662552324c2e106c5190e324864303bd0bce1798478a187430c01150d98af215d44d8466b87e219aa86bc04908f1135e34884d6967f1c1485c866326ba2cfa7b2c3fb1ec9078620481e08e8b012494384e481fb16d43a280fca187303484f50c18032131c96050b9a6ba2e12613c2d5184d42de0ae8016a15f1fac3929354a087056c82150ad8a5a2e8a853c6470d592886299852d144142761738202a12f114428c508b918e10ea844c4850bb21744360504b8776515c6064c818b4a102485581dd02c21fba577c52d15dd2bde2ba857715ed059e8258595190216a40b396372c920ff4844825522024e7c760836512be25849ae86b505be03ec413882910fa25bc3c18721039a549c1998965043224e432b931512cd42268258c8112ba41fe32f906f8582189a832c6b51101413607d8960a097059c4ac8c8183d616a40b3963707be5924825932522024e7c7608365146e28e46408a470b264d7435a8cb1104e20a434b871f0ff629042c49010a097059c0f58a35058e246c32f910c8cef15e42c886610b5a482c33b4c818b523202821c151004540fe29987aaa05f1a5c7e2d35d0d6a0db49704b9d87f2268e0608d14933f30341e6490584f609fc2f792ba8f63019c011429384360eaa0b3d3eb0b4a0714149840927c642ac0ee80d102ce16a43b2910107be095448281f1137627041cc8811211a18d413d8093015626fc2bb87b1091d24162d4876522020f7c12a8567128a259c299859107322044846863504f6024c0558965120a4fd23d8d35f0f6121f635a91df26b90eae3318b9d25e10a4e7e2959927ca02e49f5887d03ea29fc53086b526ba0ddc41388290f061dccabe83ab052521f69f58fc52b324f9405c899f12ba25841c382bd0d6a4d7443e88270f1e1e0c40a83a12af9267e9f280b927c60fa49f5899f131e1ad49ae83770436209c41487830ee655f41d5829d0cc6268a7e2d3eb0b4a315420181dd02820f7c7e2842306ca25744b086b51da64d727e2c1f1136e26ec35a8fc526b93b4e10d8ed29f8f0b0432f8b9d12353e367e1840b264a16a47e1871d06723fb47c64fc388161c743848ab10e3a102c1f0896b1f8649a42c983e1150e56bc9ae8827105220ac38f87fb0f7e4e2455585891f8d406e1f092689f8725ac817896b1f86)))) (q (q (ReplayFast.packedGroup 6 0x1fac39287df2b9e198c58b8267147d2c5e1008c3095d7099c1188b170aee2bac00e8b9e962f08c458b85930b661f7c84d9195151d2c5e11882670b2616cc3ef909525e22bb24a8c95104ce08c458b8b3f0aee007450d4b3f846225441338b1710da03044e04b1793a615dc6c989d495931644566425984ae09642424a1d8aee15d450e49a994da4e0c52449938a660e246ad42b987da0ae2133c23104ce298c4b9c9bf1532177e80792f085730adca3a42678aee08c413387a514c9099e2bb826704620ae44db85af8a6610dc84545058aee30aa15cc5771b2503e604a82b901f1120e330850484cf2a342bb89510462120c5a585330b2216bc3ef909527d6099a241c95104624fac29985770bbe120a282c63b0a09254650889ed141e08c42bb8cbc913f0dcc9ae9087113d252e01c8106913f0f4c6c04231846207cc2d49635138226fc4db85a527d626ec1b983ed0d6a345497880b9104e20b40ed87830e4a050444f48c18e4a307a118c23127d623040f38aed15922bac2c885330aee231e1fd86630f561c12460ca0f13da28445ce89d08a0b0aec33a4231951a08c42c98577207e099e2c98f65167d08c62c98f650b52283c4f68a05142215dc331935d086e11f48d28b9d1052147cabd80b913a21c8425f85a5094a42ac0ed8451075e08c428985050e26099c62786350c6e538450c48bd8a6610da397d3610b6918f632f899289072e1468793f084bf26a431e89828457120c12f41678d4a13b2051d59f118e2c5a01ac03501464c9401a80a302ce3b040b380a3006a16a493180350146059c9cf8c55244a10041ef91e51a32445c88c872f0e522f741154167806a028c2d488bd27ba0e340b39229218522f605182550b5240a438547078a72483a115c40104aa0f7c8988d672a32538a090c04f024257ba0b3c035014610041ef88bd218502be680843c814700d40578c550146059c2b38972815f08ac05780a302ce14e47a785670a661c1a115c0af014600d41ef81671182456c63f822b0c2a3d5a460c95523023d3a425cb6124920d2428c47078f4a252a179d0d7109502be051803507be059c2d480af0e160bcc7b8923d1a8200dc01d856704fe470c325895085e702bc2d480350e1619a40b380a316c2478429c93b90e0e0ffc9f589510bf243ac460834905e547862d480af0e16028c4aa870721861b74051803502ce162c2b391c323c235028e1c59323851c1e0b390c321d657c47a340af81464a9c05781670a7216a4385803507be10f486188dd23ce524c31294a30e0e00fc355924e92a325442bb8972a54f028c4aa92a7015f3dc42b380aea54f059c94ed181251f3c74787823b1b114a16726919f010145162bb87a4815f028c01a81671a8202ba4cfc65f03651a1e343899e8463451411849738f4a25ca057c669015e25ce4b99283932a264a7ecc23b1fb1190e12a82250c860d0a051c0a302ce513293cd1f527f148169028518a4ef493c31252758b224c52935c5f70649499e9ae8a069edf0ffc7b75263a73e0954a93870a8147430c01a80a30b52479c89880ab22023204914d1e72262095420094ab01560f7c13e870b222e44a410a5225aac647348ef5159801643da020c25507be0102379c6f30c824b0245ec255038a3204055816307311aee031915886c7013c04d81218c6a2f7207bc6971611028e01a80f718aa036c2a083df02ce16a425c870b21d6048493493b9235210f401d928700ee1cec05140f7806a0f7c07b80db2a6a51f40e285a5080646fc912904b0846058e408827a81ef16a425c803502ce03dc1ff92b50cd21c2c460864b21d6549c1e0816306c657c445e436386c61aec35e922f03be17fc8d4416382d6058c05580e72abe09fa680d55f235103de01a8d410b5212e40b386690e1603dc9dc8d010a3e039c2da80930fbe48a484a82d9123601c47918d2b8cba27c207bd0eb0c960f7c8c09263084649c41dd80932a4e528c695806f01ee48a2931d18107320c4ca5191a908ea1c6451080dd13ad4606239847108790bce28c861f245e0bca090c58b21d6192c2a0846308d648bc090922b0a32127c0a89180a49f115c3088518a47b017c6809269010148ee2ad85590a2948a616c80fc8e0f192c38390eaa44f02349e85225880631549f592098732108a88ec5cb2239481e9f88b42a40b131436051ed8c3a48d2899c589097e4fe4272810d0dde44ca8cfc03d0072139a726c05d00c24c8a6c8c6bb03bd0ba626286bb05d103ae7268f2501d63642494c92909d13c469068f371e2103de4eb8a21017a03da695c7191a5628842ba919e9a571c644eb85950b661f7c84d8d2aa3c714642629112808344c4020827c97c32f847fd4b5f81762d7a85cd4cd0501145e1e690b90d0e145a788d51702d9190e36f86431acd3c0e7978f03046a3c428f0d47d080616940e281dd17e2023428151df84aa0f7c9959130a3a348146b68d87032e36228e3cf2d1b1208f47874f958b8e3e522b6c56d21712d7e05e8b5ea35b4af413f4a1f8af215dc50f4fdb88020f7c8f28d191fb6446488b921b17f53f6e200825528fe47940098fdaa21b0a042fd827aa17315aca9483cc918f0f6454b42f5a35a0c6c8a64035ac0e0bd446387dd006a430a463c8c712c64744b0388c705ea059c2d490c3067256848e3910d14761b1c64287df054a) (q (ReplayFast.packedGroup 6 0x110e22185290b1e1f542bb84f90b5a4aee3ef87e1212a1ee41d48a8e89f314a42c7857709f216b43ef87e1212a1ee461e90f187522a0a45ec7ab187913e62c781c50aee16b43ef87e10fca42543dc87fb12360ea45328c731bea159479d90f114a50ea623e865d220a445425284f907521c5a33ac34d1231110e0b08a930faa15dc0b08443117a2a1a221c161154a164c0e28577257631cc6fa85651e76295c31d84430cba1f943fd82cd0ce93516201825525b91f562c9857725da14a46a285ad0fbe42543dc8a3f220a445432e847d0fa948de2c985290aee35142d687df0f72425451f847d220a445432e83a9246e1292976c16125da290c2bb899515494bb60f38a429d6f1acc75b52e38d721282563cc3d158d4b7606794831be94b563d592cd987a505452f52bd8f56505295dc57714d214cc2c987ab085d1f5625283a909f21f52959c6c3123135161fe8d44958f505456352a7a82a2982665c6b32be910c61fc8d44882f0f541f885932c1e332c20b8791212a428c21895da999f15e4afe499386b6587a21dc1f3132505869538ccf0536058421d85ae999f333c953c29b137d333e0b092a705364acc09d8035199e2942959c29b02c24a9c09d8964a54f0a6c95352a9859a5502953ca3d0a6616d43ef909521622a6221dc13b08751bde37b8f849c730f6c71c526788fa0fdc2ab429b8536430a931c1c5286605a491ecd17053e11a2914c8bd12c10a6e14d85a518e6058258ccb1918a544a62d4951285370a6c4d991290e7e44a45e592292252058414d85a9247a00bc31d83fd1382493e1668c4ea47b27041fe83e123820d9423e90b10cba209c8d287830172073468c800104324dc44dd5229a2521cfc0b09129053648a27bec2cd040e3df2914c9c90b521c2c96d932507ba00bc64d89b8a2530a6c89487df212a42c44e0520b87e2584214dc29b218546e68588966a32f10148dc513392c20254526432b8c6e291a14dc32b05361cfc2d487131e520b5c1668a4e86570a6c899832b0b521cfc38990cf8736353479a432b8b521cfc38990cf07360cac79a513382c20a6c39f85a90e2616a43638c85054a1aba195c7df06560e2453f51298b2a314a7adc3d314651abe1ce8f3507021aba17dc7fb27510a6e7ad81610536291c29985770b2622f42d68a390fbe1f943dc87fb05f6000451990f18c764ea217dc0b921e228fa177c7b926290a6e0f3859502c210042bb9133219e1f7c3f0909b232e0a6c4ca8a828537425462686b103ce426ca53814104aa09342bb829b0bb60d944ca82fb14ea18ec1fe81c30ef61dac17742fb8aee265452942ef859a0bbc17d4cfda4c244a431a8647009e33f46978525019a3ed2867c1e70b2a433a903d35d15d1433e2bb90cea26716548b0886e9eb71b8c0b085a90e164c942998f5b005e164c8c74f5b8dc6194c31b8f5a97e7198415d8bf28b5f16bc4df4295a416316a100c3f3052905860b0820114c510ee0f88964840305844df82010876350405c93eb07f605845408a990cbe46942a888bc852b086c14a443b887605844df443b82c210ec2d7c1e7147905860b085ae8f1b42c43c693f4a0fb079c51a503f8576093c1fc847d0cc24e820b0d207245240fc2c982011a8202e42bb8be302c200d483e89b482c3164c1008d410172100c2d281dd02c2515c1f08d9b123620a441587730f7e2f442d689e30a3e53fc2928a21089644ca903d03f240d48a681f85931392126631b8498a07f15dc48d8593207d48960f8895c8b5f10ec4db857703ce16bc51a520793662e744e051318b22231a37fc5930f561bfa865d13110250dd61ba8336856b0ad486551e187f654e226ac4d50c1d2d0635887d782d2176a3d7c7af0fad25ce2c88fa68cef0b0433b443b887625cc4f78b532c2e1f7c84a90b126ba2b2c9f58b40a3a3031c5f851c38a6614b44f251818a6626d28adc0951465456629989c0a26342549788a3ea05340a424250d79b0a3a440be8ebca117578c08349eb8c6e18ec4f54ac58c6e18ec5624f718fbe42546fdca352162299221dc43b1bf614cc33485771ee21e947c6c65d14c910ee1008d4127d602e421d85331f1940a631883cc9f1b19a42bb8f8d1ee122462c488909f1b197432f92069ee33d2c2388f50887715dc7b887df08753dc684a87b924ce16448784dfb8aee37ea7b2c59118a53ce61ff85a90bf12b3632e8acc9bf71e944e6899513e127ce29689f29acb001c8ac4c2583d635925f1c3fb1a2921f61fb887c8bf7078c612446f83da11ba00ac5fb00292f5e5f18bd69097212c9dc417582ea47425e8c2bb17a135862908d609bef1644b124d0983e6342268bc3ff1a2d37be1e990e89b270e1c68348cd89e22332335c1f30cd504960f481249b0300d47c64c4580b63112417c56b105d0d8e070836282c7440412a84012bde0f7c0b141ff87e607fa5e4c3ef1791128629084a089330fec24c4d5b83da589a66fcd6719bd215e1bc88569a8b079c6fb4d0188123ce265ec1e91bdd213e1f1884e98ff07b4b104bdd83da35125cfc0b918952d862bc83d5162f14cc6fd4aeb8a6645f24a8c6372a95141616b8c30846315dc5314201846208044a88a630a0a29924a8c20114c1099e4ca8b4a84032544133823115d62c5c1008b3f8aee28f2100cd090a6608046854b1784622bac4a885930b66) (ReplayFast.packedGroup 6 0x168429e89269c4f0f6c4da4d2b8d8634ac9af9082944719a469590830d664d449a789d9207e288a26bc4bd09ad387e1058022940b02e48d249dd9026253e84a91e4929b0b241c384149197093c15b859f26c9208ea2a93828c8f26fc4e3800d0c8e208c9b3894f119628443aa865d0b3627b470280b925ea4c541fb8721140a20a49f587db0815208e00689c70c8e277441141ff83fe1e3a411c8cb129a208c20489b690470fc44118a078cba27024a6c8cb058a0fb432f89df1046101c4a68755140d208e93588229a2b1b0c80b49df86e642f4416872510521dcc41387830d6a307c1d183a128763d0c19a49dd8c8e271c00688cb25a227744db82c51382449c4dd49dda5a2101c41180b9136e27041f68d149197301c4de88cb137e0f5465d8813212a254ea5989c0919726f44e489bf119626dc4d989c107de11f4a59865d234a209c05c81cd0f0600044dd83730d6a0cd41d0890891970fb432f89b326c22702323c9c7119626fc25b89bd0c8e381405c83f125e62702323c647129245fc4ee46478c8e18ec33493490166389c32f8e1e919726fc00693671196277c4e8894f05a618ec1fe93751421232e32388cb0c8e07a44a4863b26ee254a9b3c4b7138d4d8623e9360a6cb198c0608c4a91830f441bf88c0919727444e5937913a90cb619688caa6c70b64887536181824692832c8290ee6209c3c19064a07f167481f48c1918220b29afc9bb0d7227129a9c6c3269a01429a8c6b313cd4d3e35989f4a69b1acc4e252fd86f626e2977c58109d10dbe1b78a0ca38f53eca3a517f8eaa278a88fc78f05714426a909510923f331432f92ee8b9f369c101449d9bde2892006c9c7123e003424e87090b9d127638492fc801b003424e89bca1f7446488980509ccf0b444da449d893a2702323c2d105b6252224ecdef136900364df800d096e26dc4e087551289003648f800d096e16142e0849d08ea191c3129289235e1844028825507ce1b7409082ad223e42742048e67238e43cc36586cf0dde3cc224ec5c10b7612dc2c2825507ce1b74090909d21f61b741f3825502421bf424e90f322123cdc975919708f248cc05750fb8dde1fc226cc3e70dfa528c884449d87ce1bf426c849d252e0a0a26cc6dd0896528c26c928721f609fa6c1cd832211191e1f386470be21bf284ec39d232e0e6a3f4c255080a4272320ce9109a23c72006c00d0b9f19a46958f5c801b247c25b800d08d63d5a006c585001a095464283e7227a190437c86dd0b9e4fa48cb87e90a7a16e4230840b0d863d1402884fb1d963414242880e8fd33d3c2e185a30b42102c361817100a213dc76545cf8b0a00342e98255190a0f9c89e86f90bee1f742a1916d0b8610142b085a304063ed427395630fd1003612a8c8507ce44f432086f90dba3f8c2e7917f00194d264f6937713e14d16334865f2031350e1bb8a04923f271c4df8d431392247c32986371e2a26d28f2d2f113813c561668f209c4f251404a89b4923f26fc4e48e2723ca247c4db865f128a3c544d980b918bd479648f8e2723c934ae32f8d2aa3cb26dca0d894491030b04440491f9392247c4d98f3398be02e479989c0923f247c4e44e27937e27248f28e27136e26cc1fd865f18be49ae4e080b925e9389e4e491e5136e389c4e051e5a5a226cc48fc255080218dc02783df2832458440995071372122c69789bb2852247a117c22f23c946b68d683c124d5350e4e489bd137e0fc42bf863705ae350a403c6b7100d2b8e0a3814515c54d0e2bc954aa65f29cc08f8a9a9a8f14cc1c48d46a61314a42c983f70d722eb42a78c1a8b5f110c2d7932f03e62a322d7c5af08864c2429484030b261acc54c865d220a1bfc41388290aa2153c3e687210a0212ac0a080b903b14cbe98484430a522a64995c6b32c06441298fc65d263b1acc37f4c2d87ea1adc6164bad987a051c5d64eb78a523ada98dc5331159340e1ee8d02a61f096c01145afa612110c2d7946b14794c260b0844315394bde3c18336884b0ecc21252ef8eae20aca434d638b1e358a473d5b911cd2ade1688ab6a46f152c7164f6f871a499270ac5a91c293aaeaf38a969973096c8cb4443888607cc65c81f30a0932e62c987950f7e314a3eacc2b14e9110e0b084430faa102c29485a90eca1c4c4b18f4f08e601c46ca4bc387fe0cf42fc4bad8d724d923eac4430faa2f0c3ea8bad1d5615dc2c985290b621f943a08cb90aee164c29485b10fbe1ee484a8f6f0fc13aae2bb85930a523aac2d84f6f8752294a5d6c7d5175a2f0e0f89236975b1f542c985290aee16b43ef9095187a1ee43f08bc3175a071497790f104aa0f7c7b794d123ca24e402082251fc54bbe3ea85930a5215dc2d687df0f7242543f087a525db0ea453252378b2614a42bb85ad1d571f7c3dc90951d561f825e1c7d50a52164c2bb85ad0fbe1f8484a87b9178607c4755c3a912cd2f0e3ea85930a5215dc2d687df212a30f45d68eab246e2a2c2c985770b5a1f7c84a8403178548de2bb87a514bd3aae3ea8eab0b2614a42bb85ad0fc61c7c3a787e50ff61da43a087df212a50540294eab8b2648dc245896f1d56257a91bc5770f4a25725e1c255265a1f6c1cf865717860abc31a80408fab05844b581f10fa92eb60b08bcb246e1f564b58fc31b022eb227cc1470d6e140217dc2fb0fc9))) (q (ReplayFast.packedGroup 6 0x2cd41fb89068907496490b8c8a843b12cc10e95050cd255ac32787f309064032327d56b2009120e241863b162a1d64593448396ae1d645c9421d8b3a091c1f0838d06d654143348483138d0756123859d043a4ad4259802f153e2a2431d82cd0d6a07543f98d1d1bc507568019009013207543604483871640e21b5c38d05c2477431292890c222382123c4b3048d0d3e3ac8b6a85df0dac3cb426faa0a09ba123c59d069e091c1f091c106ca271c177813b166a2cc41b0c52b0d664eb488242ef843a00bc123c59d069e0f848e08399069e091c63985591bea033c0e2859d07c2470436e8d271786057c1a4938704b6008c6459117235e01ec1b04247843a271c1238a7b05de09be52283fd21662a24aa38826848f08742ce834f138e0f8436e82cd153e18ec53d8247017209bc177c65d0e7a2c0a137c64f0ce62c0c3fa859b05dd091e0278bc3049a0b348e0836507ae081c2418657055a09bc10c876d0ece091a241c04f178609343b8434f938e1c6c2418b1d162a2cc41fd859b069e554459344838e36271c241859d0e36100c1f0920889074fac2418b5d16ca0b34aa94483aa2a0fec65288290ff6120c4fb8bb28907120c55349178576336c54490bd104a20a48f087fb16ee120c5be471b8e362b0c56e8ad115f60f5c15d824f0c76197c103877184de1dac48b471b8e362cbc58a83f913462cc238dca6b05761dc2129c2cd04a5087610e8a58869f4fac4fb8b34843b08741a78a0302761c6a506d2131511282e10d8b5c869f0d3c95a859c93ef0e2c483477585763c8a1a7c21d0b3a100c1f081c50e36470409d8c73019e37d42ac8a03069e0d2490d8c8b270e553c33247278a56327210eca590eea27dc393821d15e24e7c568865f05764e7c9ce477593ee1c9c3ba82cd273e08740bc81d30b16127431a8ba694071b0ca30805093ef29ec16692a9255e3c7a4edcfe7255e3dca393ca59148a1c9c46789c6929b0b3478f48cf91be2a223cbc38516d51c9e2ce92b50e4d1dc65358a9f0cbe55b2393c59d14f6271c1f087270b124e1c9544727827254241668e908e3719a4a8282cd1e45167610e8a94881f0e84393432f8a561fb210ec21d14b1087e3529484843b087416893e1154e0fc488a882d0e4a0e249b7421d85a24f8410e821f027631cc2c6832f07e21e5c207449d87ca4cc2207d4b30b390cbe6fa814118e6163409d80cf081a4f849f38a2f144a0fc488a8827105a1f343928415093a033c9f38a02843b08749f0921d05a24dbc3c7909522fe4254168832f29662e5a10ec21d27c2271c10f8407081e19461c78e50881f43142c693e701724fac328840f0ee21c6c6528b648ee320a441687730e4a28345e88b3c8e370dfc4fb465185a24dbc3c78771119e2f445b2421f8e364f8410f878f07e2253224ec7130fba4f24515421d8e364f8410e86510812276c9f1849c93b7033c4ed83f105a231cc2c694750f1e4254874870317721ae45cb49dba7ce1272465c6b1216d087638d82d127c2194446583f113b651d43c78771043a0fc416894750f1e282c1f882d1238d08769f2821d01722f42505cb65065e2e624fbd4151679276e16889f714160cbc88f48cba7c2232c862858d1c0e0872465d1a513b6165ca02471b881a0b449f081cb07de232c842963523ca1c6c4168725082a48c41f78bb5243948c61f78a0d14f5479616893e115620e1cab85085a7c243a4553463f8c7e421411284329197232c53551a59c0e27da3baca6b0eea2a9a501c37f140524b6322892c8edf093c15c876f296119466f78b028c5317dc3148650a2ff52cc5ae4f3380fe493264ec6b325c250525ddc3c105ca3ed25dad0b70d623134843894c973f008c2eb8890966f4bc45cb48778cc621da465c8cb154d2c2e16287112689134e86293e70b1a2e7a0e9ca9f152a074c388800d193a134c59b8b67161615fc4a8821f10252d9e12a8f32966f194c5da8b370afe254440990952966404c1688b30966f2cdc16893771775134e0e9871116ce15fc31b895110264254a598b5d058a042c269901296cf0a5c5b34c9d83a62ad42bf863707aa38dc32e8aa680eb027c292904300ea06fa5d3cba70c9d094e1038f7e83a72a5400681d304a60e1c64e5137aaaa0e8433e4c9d8e260fc416b8c9d2016435454483950d6a48c4916901ea1ab000405c92f3154d1c6ea598aa684a71c4c16b81d307ce094c38d87c194d62a243bbc65f0eb3419485e471b85ae29148628559227a18d49e0467d87e253b22cecbb9172e1ae49b4445581724bca14bc6690215094e1f88a6b04a3268c553421fa12a52cc581421d9bde2d720e9c45514b24f14553410b8cbe0b1480c40318582198423e86370afe070c2ce83f9262a4b243dd87c10746094412987b321461c5c3ac8777091e4d0437681d3052e00c42f4867d0216087410f871a9e874fa48b84f339126102496e4a238e4a28361bf81a08f6b049c09680228c8f14ec86a400d801a271c3239367137e288c3da8f431e66317c05c93eb144e499c50647b5937e288c7a189c9128a26cc31b83fd13824dd407987b4a07f165c359937d226e4b92511c9bf1446272438e8f331366251431b935710523db63fd93269a57197c8324a23937e1c2451193250cd23db46954a23813a31642fb8f010e120f8404c86510bb21afc96d8a229e87) (q (ReplayFast.packedGroup 6 0x19ec3ad840b2ba64bec1b987e515062a04526874101f11c161b086f7266e1c060fa87010aea33845514701858607d41f687010b26462c1e98ce114a51c060fa8ce108691bde1b0840d0b524ce416181f50e021bdc3f587250572106c1c489b48e0315d468489c28def07d420e8a2118711abeafc861ba9f21f7a1b0c3610c361abc4ad80350e3a1b5e29389670ace198c98e46af92ce1034acc8673849e0adc2c88663113e312caad89608c3725bc2b384168bab15e420b4361881a16a438781f52a190cbe35c8c1886071efc6b04301a61a254217ec6ab007e252a171c6930dae200c40287c92146525a13ace93101a54da137c5871241095e1c282fc829f053ca804251880a4ac2114c00b000e05da0f0d0371f3a08d47e941d5a06e3f4c11e8dd882173d246c681951d2d027e74a8e8b031235b203dc4b303aa0f9c36e825104de071403d82550baa033c20489111a5e1ca41549261014a149430d80691fc607846c185592bb901ee13781c504a2027c0ea83e70216100c2118669256a0d9433995050452393c03d86a529460c0419283c105c609ec05288f31b361b0c35a8361202e3f7c1448e8480f7393ca8286690dee05e47508f13031a06446d98fcf0a9601ec8e88d40845307541f3810b04de100c211836504a24ad404f81c50dba0c0c18882570452528c095813304ea366c5f8810717ee4642114d5050cd205e4a5782290d5e1bdc7b582411faa36cc01c84771f9e2fc419746f7aa0a19cc50583f70b361c14413871f04362d8c35a85310db11abea828669141a3ee2339cb47166e197c398410b8e2629ac334810b152909be12881d507ce1b74339826f04aa4f742008cfc84df09bc53582c10f8119ce522809f04de05e4b1a88ce84df09440ea84fd256a09ba27ec6dd00020a9406688fa85df0b5c1608b5084df027c0bc96350ce62912128c1d504a209bc14bc255038a175406789111bea4464000927284df29ec137829704a2075404f82ef15122a7c16f83f70d6a13f4581911525e6209c05c878326763462137c251153e075452283fd21a9094653d8251052e027c357826f1a8202e45448a9f14d62a9c1f992f28d5f027c1288a8911ca2ac2197c179065d0d865b2836116b9094604f81d5052e09449f583e707fe108c1b28a6b294a2ac2128ca6b153e0fec12845558c6a1362128c25114890e760038134852f0a5c04f81790aaa0e741cb871315121abcb1a916c8d5f075412a85d52232444c698439d83aa027c0bc8001019e1c4cb1a86ae84b309642b84297813e05e42aa8713052e2d4432f8669073a412214bc713052e29aa13cc07f036d027e259809e83a70c4c2fc409f83aa074c1f3936724d2027ca7f9325085210ac1dd83932a461dda04fc1d507ce074c9b39269013e4e7c1c990ff07720eec1f48403189219a437b908d252e09e435a95050e02209c38f86b506ee193c36a90230db2133c5b146f78c6a1c6c3b68ad08c9f20a43b988270f06220213ccae720fe2d1a04fc1d507ce074c9b392690dee029413c809f04aa100413e821501ff171c88b8d5c813f09e40ea80a5013e0f9c934877127a60a148c881dd01fe4eac2ac86fd250e193a3b8c8770ee229ac2cf83f72aa21e5a43bcb9315ce2d1c5ce8b968f2f2ddc4d18b7c84f307541f392690c6a09e4027879702023f6a3cbc0a5013e1ddc142919101fe4eac327cc550d86518433495050c9e32a46f447778eda2b9c3b8cb0315ba2b442cd95508edb541499f90b28ecf01a40df4759a17a1cf61608d2a89b3162426c46f783aa0f9c0e9936724d257bc37b81d507ce074c9b392690e7a07541f381d326ce49a4535871baa0a1c6a39ecc5528c2193c1608a6a8e371c6ca82906e8e6320a43fd8c5a8e372b9c85e82c120c9074e0ea95ff03a51bde12a840123be080c0058d6505d6446449c432da7ca1cec6cd429d87fa093c33180c1075a0cb414e467394d60074553459da93a06da13bc3fd0d6609da1a7c62f17f50b9e85a8200849b0f5c1278876816b578c05a85d72621087617381292665075652c82cd0b3a08741f081d524d24e7c126865d16fa2e5c10386b5069e19cc9578d1d1f0519ce5be82cd2256400c961863b12162eba1a7c207059a4e2c89587311f050936166859d043a0f840ea9269273e09341a792af24b201fc1298f7f201a370c31d823716ee3ee4af8890a869f0b34802911722320844889912b20121ad45b5424d859a18d4126867316d62df49c287f485f3480488d8106849b4e2c1298817225508760ea859d07c208741c9929508460ee417c824d168e55ac1bb86b51fce3fac8ee922c849b16740ea821d252a0aec3e0421d83aa167410e839105f216740ea821d07220d941f0834f167a2d1c1eb82072ad61ad43278ad1049a107c37b464f98aa19a4a828d14849b2d1c35a824d16790d3e2ce81d5043a0e4415d834f0eee2daa1a7c59d03aa08741c883e10cd2541412992c32716242c48b421d83aa16741f09269043a0be658a82c105f108761a78b3d043a081cab589da869f0aec32f834f0706081c4ed42f9962a1ddc593424d85be070c2cf8cb1189a55549cc868d0d2e20945b2824d16c61dec2b6853b0b1224dc17c424780fe151c0e0421d967a0db45a341d58b3a0f8412381d5043a470409d8df5256a0d94361848328c2402416689e9164e) (ReplayFast.packedGroup 6 0x57466195b70a8239da4f9c3930b5227cc49fc93f189127ce26a843693df0b840ae859c84cf022c13389ed946a07b453045d58baa27b226ac57514cd099e13384d513db149c53444d58116099c51a8a6d01f229842ca84d5046216c43ef909511e229a226ac4d5139b16a437b4797a312364a26aca69139a29a433d84d50f2e299a4e6c4d50f1e426c6628a5e8faf05246164267811628d453680f90eb6273413345d58eb62732133c0f904ce1d6c5aa808b0b2a3dc42d842678b5203e43ad86f704ce16543eb85d484cf461c13349cd8a5a299a07cc0f914b9110e3d5935681f3022c07c89b720fa28d4299844307fe0b841c692b11a1525465de85b08887237c52f435d86ba11a207cc08b0b5203e4b1a8a61136e110c2ca83ef16c229b2221cad315920e2e2bc838a81f303e40b084430b5e27d44e689ef03da0fbc1afc5770d5d03e62d4963506be2364875868d01f226dc51a859514ce15d41c5c2d71a8d03e607c89ed169a164c67c838b19ed0d7e2d4933906bd24861688a488faf1fac39284d486bf03e42da87eb0e4a29841af84d59c3a29221afc9cd156e3422196c57906bd03e629989f281170cb407c808b14ba507453041d39f1a1bfa045c32d01f2022c52e895114c20f7420185a92896100c2d481d314922994166910f224e1ac43598a5f0fae29a2045c32d14ba2bc41968951136e022c4ae892109aa48943f1871f0e9e1f943fd87690e82014a26ac1f10b69022e0e284d50dba1694201808b10b74374614408b838a135436e92250806299c2ba885b14be0e3468b94330116564c06c44d5806a48942998a6d09aa2922221c9ed08862d22578c32d01f22982561c5d329710cb61968ac314e92bae2c78a4b14fa149c8dd46898d120baa50dca7d2c4a292a4b9c9b903e2257a406c80d12c124de49b8a968ca315a43284937951e293c4b98a90901b1adc1bb8337101a1b62470c9c909aa26d2328c587089213b22efc1f717dd0cb607c85df143650742d487130ca219a419686c3126e2382196c651065924de3598fe0865b0cb449b851f230e164c46384371709233e15d88ce9437177c07c941d14351ede3df87b7212216b2573d389154528be3ad8a909437164c2d48a1b006a2a4ca0a882b0f7e28bc99c9389152128be549941510561efc2938593152e15e42d64a1b92c6293c4aacca3151d177e07c85df12aa2b0c4e049558b5e255420185a91436074c5178ac38cc61cc49784a2f87f6294c1c5865f12360aec832890715064fac5524a1b87ba16a465549e394364e0c4f14955937a16bc2c985a912aa162c24e86f70c6a32d452749558b262a5c2bc853303f1177e07c85df12aa25142c9801b123618d441594a30f7e4e244e145df8a66164c7c485de9457149c95e4a258aea231a506c37926b5255650689bd141a258c4aa8a8e941b28345128035136a251465189c0944b1c741fd859313924cb447d85790f5528362c98a0d0b261c742948a2525e220ac3df85de944b28940f88966944b1c7429486b3141657d2506ca0d25e220ac3df85330bbd28364b3853303e22aa42bc885b2bea2d045414a0b8af22aa24aac1f119c119ce4b7860f12b5177e2da85ad03e2159a0e9d0eb0c96074cb0d40f98ce6297433985df01f229d44aa8a730aee27a453c40f9896603e24f4c5270eef1acc3bb49a38a4e4c722efc67314ea26e40f985de9317149c6654955a7ca29cc05c8be2919f164c32f863b260119ce07c867309662554118865114be233c4abc6fb14d1255625989518b5e26da2eac40d0b52175441f933914cd252e3618f9700a124de29d832c924314cc29389f4922f47540958115247d19ce33980f891f714cc29389c491cb14cc8f544a98a4e12a2339c40d0b521c4c3398651119e1b0c33488e511e719a436195af10f6420a472c6b311c3197c84148cf8a820cb244fc5270a5a2aaa43bc5770df7149c21b4651880e1942339c40d0b5219cc38987dd0df605842d78a292b624d343bbc65f0dfd1bee339840d0b521c4c3ee83e507da0ce437d8635058a21dc3bb488182c227144df85270aee16b243bc59303e621dc2ba8a5510ff3744551487783e60fb458b8aeb07a6198c52946738ce627241ea8593194a20b43928387183d211620e8aa88f83163c754479786061e523bbcc4f13810b0e2c983ed058a381c62782c28ee32a7454c8a8125c62a6a36bd2cd085d186e2178c0115390cb6196812d065a055c03c81b881f303e430d898b03ea0fc436b8489161a1dc46c046d781f2186c4c581f5081a1e3c3ca90950f7e23c4aed935d2c56102c3588b39167605a4aa6851f0b69186e07c895d01f207d430d86d71b0207d43b8c76d25f51b5e36b8a4903ea0b3c5328845195a297c2ba867b14cd1b5e20686d68c3703e430d46d7ab7234244db461b83ea17562ea8a6c81f303e430d895e8ce70b14684461b81f207d46708a7486c315e453e40f981f20d8430d840d006a1b5c205461b8c36259c339895a8c371034acc861b006a255c206840b0b1e159c43f461b881a56641f6840d0ace1dc416285930c351dc62d4933912a91db63ef909511e11c6e20687008e0b159c8c583d312b51c06293840a8c37462c6a383d3129103e60fa80f91b020fb430d92fa8def162c325849c81f30d8437b870501f21c02161c3d314a503e616181f5081a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa1c281838d2322391c38595611b121c6402582550c96337a025c04b09e23414480919b015a3a546ff802901061ccc061450385da10c41ee94b689570f046d3446190ca0bb4218846127ba04ec6fa92b509061b0c6a28051129a2d6a230c5a91b0211840b0896b0e3a3f0c0598f8f0fba1fb491b446188c22cbc38e446188c236041768431095602e406880d30a0623942da87e12146238433988898b6a1f943a0851c8a0714e4a498b510a05141e1ee84090851140e095802288c31184255cd4110c9118610f886508c20bb421888e50b4a10240ee93dd1e8e11d490b928e8927481428a446185da10c410f86dd24c6147c23084710b6a1f7c3dc891f0b2202e42c586dd0b4a0f7420481c503ba140c283847b08fe124c25595dd1112195c311829f23464f7248fc7df212a2e542ba8b1c90cb247c5098a21133e21942d783ed082e28c2432c4b3123d18661549119222e18643454729819e10240e2825507c621940548d2f0e512886176813b0861025e12a83e3012d284e48f82ed086204ec4d24a0984b6427a4f2c51f16a2239248fc91f05da10c420585a902c232042d2840903ba4fac01a81c514421c545a6851f0a5a2d4450989e507d62822510c5a90d8e058401a858b093a1c4c99c8f5f0a063d3cabd91c31bde288248fc40b0b52247c38a853316992d4625f94a0969b3d3c5a4c4711ead247e2d282ed086210242d4816103ba071436e858b093a14cc2d487131e9e3d7c281473f8536073c0458431123e1cfc5a492b51376235c4e04b49923e26ca5a3c5790df5247e39f92b503ce28e41fd932d0d66051c1bc8ed2886310c495a891e966f15e44e4491f966e0a6c0e7808b123e26ca5a0c5272c06505259eccef19892cee6aa8d78966f0a6c218808b166d2ce69848ae8966f51ac95a930914712b1e3ef9095158d28b62d4933893a315dc4df48378aea262a218c29b039e022c59b8431106e26cc1628527065a272241bc9d1143220dc5084431945a2ce4218857908de2aa259ccac91ac61fac3928cb7148d28b68c68431147527965168ccf13c9247e48f89ba95c34c245704b3785362cd627889a58b521c4c4d24b319f9225aa3abca4303ce271214dc29b048e073c0458a43256a3ecc3ab8fc6965f3f0c4d2c7dd1c290a6e12381cf05362692593d5df16251cc632f873112350a6e243829b07260f7421183e90cbe1cc43364b1d950610d49f848d1949a234452a4b179466291c5208e3914712c5654d88d1150128964b789691f4e256a4d2c9a520fe073a4a4c94901be25f24d2c1cf0116269451284b314790b9e1fd82e70cd92976888860e944b00d452e8a25146526960e7808b134a2b2451f89b30a6644c2512ca4717e628fa4d2ca2502c2269446c8a32944b164c4d294a30c6a32d24d2c9d70b2628fc5128a4092ff25fc7d389a4962710dc51c4a5d8eb629723abc0c115490a760e192f1104a20a441587730eae0a72588c1310a764e52586c0c1017626ba584c0c114a52bee8c683f91a7603045474af78a6626f2578cba917463e9c5944ac98af2291a55bc52d157d297652085930aea14b44638a3e945f3d6c8c54a158aea29024e5c7bf2711267e2bc8ab292f701e401146778af215d458442c3803a2a3a123c1cf0116091c16181ed14860b0c0f685a912f61cfc52386770a5a29048da85cd116628fa33bc1ed148e19dc51f497b858607b439f875b148214b42ba81ed129744c451f42c3952616a4161873f129628ec54b88870a5a2a448da85cd151e00c6060803092972a5c33b8a8e85871cfc3ad91d71476165439f875b230e07e2123c1cf048e0b0c549846f15490fb62d78a148587073c12382c307da0b142378bdd15511d461968aa887db073c54b8837151d0b0e12382c3039e0fb4237873b886a1d6c8ac43ed88de0b141f68aa30eb634244e043ed8aea267a161c1cf0586091a1b5cd0f0eb642b2161c2c30a6614b451789bc85872a3c9ed9194848f022c521808b039e091c51d8a3f148e16442bc829587aa36d2123c08b039e0a54123875b2bbe091c3ad82c315ee267a161c9cd048e1d6c1618af7148214b44cf42c38b1616a424e863505850a5604581cf048e1d6c8c38aef133d091e0b0824711b2275c14a82c51a1226ca14ad1870b262bb42d882678cc20a52123c16104ce28ec12387950f7e087c4eb85b4864315e42ba8bb684cf0b1415d8aba848f0fb4a3a841b0712272a0e7c07514b903e666685b280eb03e4045826706d601d41c983dd0baa28d49348a5f2696209c38f8377039e299c105c131048d073e296869126b501d607c836b07260f741338579011628d42ca897b156e04c4564926921fe0ee41f4831d0642252c105868d0e7614ec03a81bb24e2050431a8751039d2b261c9813107ba4a5487f894b077214eca4e90c6956f0f742bc9269214d27ce2d493a492f7022c1338a350af225ec6c086678cce57e24bdc08b01f2099c1b58a49146a25ec51a85950af21b8c4ae889714c627ccafc91b50e3927ce1ee85790fbe1f8484d90a32bd21a349898a5f290229924bdc59513e62c4c4bd852d1b960e7c6538b1093e716541ed8dcb14cd27b6293871c86d7022c4f682670af2105c530426781f2022c133836b14d9175651a81eb12b90dae51a85d50b2a0f744f98a5f0cf60dac26a8ab7088629a255bc3ff0726) (ReplayFast.packedGroup 6 0x4b7218bc317060e4a7c08344319e6a1b347b0436f881200941b782e102aa23b41c790d31d0208949f190c527ce158406887b5036e04646cb803b24320c8a1c5d01d1bda08ec7f2436f815e102401293e301bf4acc20540af881243fc012c0af05da10c406f85a9004a13f4245870f09161b1c6714025892e0e2c2d48715004a0e6c59b8f351a86105c1b74497815e0bb421880df004a09541468496871702bc06f82ed086244a49ee840107c6095436e8cfc81bf0bb421880af0b52037c339848b0d8e048415240df815e00d417684310b520e2c3638673054a321405785a90e2a037c46c8a2918e919ce05784af8a0636021c5c0af1b020bb4218848b0a05037e38a88d90a9500962d780af07c60bb421882550b5212bc3859325004a36043638503190a465a012c0250b520bb421880af0b5e12bc385932507c6095405495ef04f600ac8cb909d1e6a0e24299918d01be29fa012c5a905da10c401280af0b5e12bc385932507c609543398d810b1e1b1c642919715c20e2c59c467385da10c401280af264a0f8c12a80a92bde09ec0159197219d12be12a86f721d6192c25793dc8c8b45f460d8d3b1ca64f5a24dc4371375089e1138a46815f02bc32285af0ca616a44df89eb09362452322c0af02c2126c4d246218f2a1efcafc449ba56a02bc2d7849782c24d4a224c49709c90bd65598cc515150a8e919941f0543187c28c40af896602ba113cdf7147d063e2e385c9125902be057818f0fba089c28f85270e3a12fca42844929260bd418a8f091e6a08fc7944227831e3d3c01280af031e14e43ee871d1e520bb421893930d8a47220c7c5a9015e0a8c95a8213015e16a410f870a815f16a40578713031d02be95a80af145216a42a58f4f015e084e2818fc2831f23945a6416d8bbe4f62057c2ed086210041ee8429015e0bb42188401004a4f7495a818f22e60a9c69f923300ca23942d4870b0b1602e48d994ab226a16d40b687df0fca247c28c90950ff638fc31a8227264e084a113c5b50fbe458450a88890e95063e01280af11ca558ca2f929c815f0bb4218840107ba02bc2144137831e3e8a057d2b5015e009447285b50fbe247c84a821305b204dc7224213a162251a09bc0bd2176273a057c5a90e161cdc176843108020f74057890b0c6a19145dd8e59009e0e341e682ed0862096c2d4870b1216191401288e5044e084c0568325026e4e6c07385930ace16c43a5891e844f23942d4870b1216009430985b5123e126c0738760815f4ad42d4870b0d3a1a8c377873705da10c420083dd004a19cc18a83050626239439993b5015e118411391af23520a8463c83cc815f2394399800728fe1a2c00385b5015e0ab4a1486210a32247c23990d705b21d862b3874b932a5712057d1af054202ba399d20d29064be412d80ad01ce217c2b3894912e119ce2d482ed086210042fc4227a5b20ab4113868a891f18dc247465182c2271230cd1632489184e01d957e8c13377c7ec900a8a0f01a48ba450389e24aca230d30f28fd0abe12e82ae88830f0494f430b80be0202151d3390e1d059e4668a8a818733cc0fb893c8097451c30c82ac804b030c025846109e20bb42188409038a16a40b380cf01a2034c7948e1509960a8c0ee8ecb111e47542b085591e7a1fbc01281331d3613b4084830b1e6a05fc091874b09721e8424384408617321c187909d06260a7c30442a38096118427880c305da10c40b380cf1c2a3ca44d28c8701a603442c78409038a3bec339848708923cf4151850702ca140c79a830b0692182678482331e2d140e11f8f090076140a151c1c5190e034c2048efb0996034406782870ca20ca4664816505460a7c0128f5d1e2e1104304879b0ec2088402c80af0c263d12328c39b2b8e05ca0b3c65102ce030c02584610b1e0bb42188409038a321c259867304aa0a9496e46738b5e1ccc71386728e6716bc50f85b30fc2428c33989e3197637dc4f046738b5e287c5138c2b14311946061804b08c213c4176843108123ca48558e1503b215842ac85070ca2096c0b2813308962d242734651855e49647ab45078736558479a8503848a36520b3c0c3166a1182061c04b05da141c218404b8b52012c17684310186033c25c40c38b521c4c1ee870b00961cdc23084f105da10c420481c502ce0e348c884ab243623ac06194a3013245dc69240c38b521c4c8c8804b018612e20b3c5a90a061c4a025c5a900961c4a041cffb20ba19bc82d404b85da10c40e285a90e6e012c041923d081219442c391d50fde04cc22681dd0ac2059c385465188c213c451485a90a96020c02586c31d86014427d8f3f0c263d1a041d19100970bb4218804b019e020a025c3dd08c213c41768431081216a40258729256a1c2c48084ab01861a94a5193a3064a2fdc0ebc49b020d030e176843108c213c49ee84830b52152c5148f4681070bb4218804b01a6075c1ee846109e210242d48423256a45a4ab0817301061c2c2c386dd0d4a1944870408388c213c495a890105da10c406980d107ba10240e285a90a9628a474f8d8918ee32bc14f823b1e1d012e1ee846109e20bb421884090b52012c281838d286e46442b0870b0d862404ab086a52946236446e93a31f523ed41e0832522d201a415692590879012e23084f1145216a42a5848705da10c420481cb038a)) (q (ReplayFast.packedGroup 6 0x16540b68dcb152105b61ed816c849700949cf8a9704270f4c0b6c2c9100104264ca8aa881fb5684012915f273e105c8eb40df948e3e445204029804a00a406f86dd07ca042407e875b04261f7207ec0fd10ce03f401480df004a159c36e83e502124b7a091ce1d12c503f6012802901be1b741f2810901fa048c44f806f0a5a1cec3ae8a84829714b452a412381fa02bcaef40fd81fa009406f83e50b6a1f943a087df212a00a436e810900de4d7409140fd804a00a406f86dd07ca042403780af142a052c2c985b10fca28e43b487fb05960ddc9d4824b04da03f20a5c0af02d9048e16c946315050426170838f0245037e06f814b0522042406f8303024e0094098851f13da4e5421c43038606009414881310212147c06f80af14760e4c8b2868d1592291caf4881d1f7628fa181c025052204c408480df0606049c18643218af2296a186c51f004a4634293871d272a0dba181c0af14650a4609382912b42037c2ca8c2515e10a4608480df015e00949cf8aee8297049c4b141098212037c0578127029506c66538aa882db4fc455c414b804a04c48c68a3b0b2a2a5c2d887e12146293c44b95e9151a1a346744127a73e0092084c0df02122a5c200802507260f742d485df084d048e24b949c821304242ca95a10b621f8485180df0052048c093802507260f740a5949d0362436a0a5c3c1065256841fa8d3b01721004a104127880200941c983dd0b2a56842d887e121461f7c09395e90d1a052c1708607063e00ac24b414b8d222a12093c88d1499048e52795e90d222a42084c02901be02bc0128a3b07ba04241c98b1705c2527463b8496821300940da93dc81bf009406f812302121c6c09391b507de567c0a584190f22428c4b7895b270625920a5c2c912b5049e2ca8a248247567c08483ef05aa10643c7909b024a282cacf8d5a8213037c28f840d015e00948e487012bbe04c49ca8d4d08361e543df812281bf037c2b38109070e049a084c40d015e47241c38e090835037e084859301bd04261f78ca705aa1d4206fc40d005202bc8e48ac90b621f843f590a30e4a106c1b28d4d148e4d0c42e86350d1a009417090d300de02bc07e8f63012602e40618a090f6a0c8c01d8c5d00464b5caf240c3a2b6567455e4029804a030c1c9802901be1d6c0a5829121be042401280c307260e3c01480df0eb6052c148816d07ea461c190836a8523009406183930052037c3ad814b230e04241c7859527de29fa0a5c109004a00a406f875b01860e3c1b2814b10ce009401480df0eb6030c1c78365052215d4542835b10e90a460618365004a0e3c01480df0212052c63f873a82970fbc2ca814b12b60b24382414b8b2a0fbc012875b194e346c2d882910fd60f4c3928c2714990426012802901be1d6c061839306ca02bcaef810881bf037c28f802501860e3c1c983650296165418181310372050418689630873463453f83f506422a3a1b7cb211f822ca2186d59f17910c0e0a5859501be0094061838f07265684181816d07ea0dbc1908af0860756842ca8a2518fe10d20a5c02501860e4c0578a3b01be147c01280af01860e4caef8131037205048e4838f093a048e5238925147d037e014802501860e4c2d487bd02460094061838f07260d9406f4123805200940618393024600942d487bc824700940618393015e0d94084c5930ce500a601280c3072602bc2058527004a0e4c205838f06ca0c0c01481090c5229fa084c04d0872574a026ccc50ea61f3441c40298262132c1c9840b071e05e417691c91e3a3a446c2884100523af4084804d02461d1c18687cb02950c0e2c786730606461c2d887df2136331453f430388c210e420d879506062a12339d1c9142a16c43f58725083628ea314c3f502921f5c2a793d688c30fbc2c78cc50292426c9eb8bc90f1e15d41e98875130910e616a82c912f90c8605e8b6882db14b45c340df81be16542d887df0fc2426c851812715e20dbc6539481073e2e1c9728b8c824f16542d887eb0e4a0fbc14888752aed037e5d590d910660c82061c0af004a16a406f81bf0382049c09680c30bbe1b741f284970872056c0b6921f0b8e185472b92028187009406f81c1025a06fc7a780c308c210140ae8d030e01177e9ee870e854348cc150921e893b1fac39287df213656d224bc2e121a611043da443982ee10e403485de81bf009424e849707ca037c20084270a82084a06fc54101bd141e3ad813129461a940db832304524e8a24bc5a9092e0f742009434893b009420282e121a6127436e83e508821ed4630869d21fe0b8401290d308821ed4a339265080a16a41e18c65044a1c4c6ca8f35047a3c5a24ec4050b52125c1ee9434892f16a438a8d951e6a091479444618a0e3d5a220c1c9197110e690193d900d205dc90f800b25010dbe4bf89a6815f00941b780af00f337d40a9814d1126033c204807908c102be012836f1bea054c0a6889308124f8c0578431835a37d40678409020e1184241804b12550c5e1f28713093a18a437c40af804a0dbc6fa8153029a224c0678409015e07040968460815f02bc1f2836f004a37d44498409019e06a4a418441020d02be012836f015e16a43878f35112610249f186c300a20c5c3678f4e862f00941b780af0b521c3c067889308124f8c36180511bea06a421883170872) (q (ReplayFast.packedGroup 6 0x164c05742a783ea2a42136c12d00fa0702112d13b242e11e208cc01705da087cac8808b08124f8c13690c505c24f9c476838f21a605542b080d118161ed4112829f054e0462136c21f05ce005c1769591011610249f1826d08150b9e00b82ed2b22022c20493e30e0109b600b821f0b1e22f40dbca7f03ea258208cc119036e4864680803b0645087e176826d0e7e0b9c95a8401043e4b7412e813b1bea1b0c63985590ac2033c1ee92db238207142d484830e160bd417d83030d8656bc83043038d66418217dca29294612cc7f942f5895624042a586a5294600541928bf72c8212cc84542e7802e09b417a92b505ce23ec24d42f5802e0bb4136873f043e4fac640816105ce279424d42e783e248a210fc2ed04da1cfc00b83dd238216a496d870b06ca4ad40268a39043e1d5c61e86b9104e1c7cafd421f82c20a6410f89d685334d74413871f0d6a1b62136c3dd05da0e4c14c826c859330f454242b986ee511a136c04d04da0ae4176939f0536163c03a860f29ce204a15cc2ed273e0a6c2c7807507ba16a4371870b2556329432f86b30c9e2ae214cd1c1011509b6a0e826c84f31acc21b84a1150509b6026839304da0bb49cf829b04f213c428f8b0700fe431a148c5a90e164aac32f82e715d109e6176939f00ea1ddc14d426d809a291c00b804d04da09e42938b310eb6290213cca410cf62c4a136c04d256a14b45894247a31e343207ecc0125a5013607e859505da013403a8a2b053501362d481cb002e029c0f6804d152e0f6cb1a8247104a428c75592e505323434548868d1abd091e9a59357189a29fc4658a9281fb013400b81e70b2a072c2d480fd13922f2c01792b513764b4c41290a3270612cc4df40fd93e60136026801703da072c2d4963501fa19ec3ad8a7f2b5a10da07ec04d002e07b42ca91d7088607b40e585a92c6a0bb41238a9301fa084e1f286dd071e125c4f740fd886e29fa026c017009a03f4102c1e7059a037c4e040fd81fa049e2938595088503f61c982ed27ba0a6a06fc65d0c4d02be31d82fb0b59013600b81e7136a0f941768393238201d44f4829a802f0bb400b808b01be013456480ae81bf03f42bb80df009a0bb400b808b004a4cdc51e40fd85da005c14d852705da005c045804d004a037c33d829b0b1e2b1c2d8404d85da005c14d8527024e15e402680fd05da005c03a918d06420ae43c7909b232a2aa2093c2ed002e0a6c2c785b10fd61c9403a83f91a76030402680fd14a60ae457d404d85da005c14d852705da009407e8017053613c40938579252a0132093c2ed004a0e4c1ee80df002e01d41fc813127ae0504487859c81fb0bb401280df01fa528c31a867b0d4a0f9400b807507f2070c098829b09e2049c109824f05720adc1e9876f0f1e1e1c102941684272cf452640fd804a037c2d48393127d037e176801701160a6c2c7821301be19dc2788b0701fa16c206fc21305da005c14d95a10a4e037c176801700ea084c14d858f0b621f843f590a30e4a09b415c893684db296c52a8c05149d037e17680170536149c13682ed004a084cad0801700ea0fe414d858f0b624f5c3f0814102921f1406f811b252a2a2c26b8a8484db0bb410995a1002e0a6c13684f113d909b6176801700ea084c14d858f24da2892109c2ed002e0a6c045821300ea20dc520421385da005c03a821304da15d48c38a5505721e3c84d9195154509b61768017053613c444f821300ea0fe42c78d3b0b6203043f5872504da0ae4547426d85da005c14d84f1113e01d41fc8b091a75084e176801700ea0fe414d84f1004a0e4c44f821305c20ffc1368573295a1a3435992b110061b4a136c2ed053601d41fc821307fe0b84278889f004a0e4c2c78950842713c444f86af0a9e15d43eb8a84837b05244b040fd8fbe4254a0a807481bf0e4c13c40af85da005c14d898b00e900a61fc86ae802f00a400b80af01be28cc1e980fd02db2b2420b8a4681fb009433d89931471037e0148025015e4e7c51d404d95162cf45594029804a005c014813101fa037c1f7804d0cf60e3c0b696110f1e426c2db8141037905b61908a570c42364a026c0df07de03f40b6804d2c221e3c84d8ccf05e9013606f80fd009905b60128017273e28b2026ca4d009a295a06fc0fd004a005c9cf816d0cf6463406f95f91525037e01280df02db03f4012939f024f29fc59e8a9281fb009400b81310a761d6c07e83ef024e333c1f796110f2a1efc42294932b51049eacf832114b6049c2ca84bf2c5e107467f879121462174346923f1531049e3f5872519fd03f60128017273e1d6c5278a970c1e20743df8025273e16548c685b281bf084c3ef40178b2602bc00b80fd157e285406f83e50dba009455b883f27e21f7c3f18ab9212a1c7c1c784971cba1a340938ac111e24e7c55d4127a8e642da07ec0170296005c52a8575004a0ff460d86af11a21ac485b8a56802f02bc00b8a15024e28ec16895df015e05b200bc01707de009407e96110f1e4254478935d189a2aac4658a84802f005c0938a9084a32654547424b932a259a00bc575004a4e7c01291d707fa306c9f893d70d6229fc0a0801684270b841c7825081fb15d4296821281bf037cad0802501fa4e7c20b8a4e81fb296c06fc0af01fa037a0b6c59307e228ba07ec0fd2b420094125939f07b6) (ReplayFast.packedGroup 6 0x2a8c5f18dd115362a440eb901b2b41084e050804d19f6224c54288cd155502860508575009a084c62a82f508c2164c5348a9d085e45ec62942f584263154050857503ae0bd2109c0a10aea01342c983f527d60c3c10943f5814215d41fa424d811601341e885930aea0dfc2f14213952629a452b8dd1154902862ba83f91bea05340a98cfb0b26224c0678079009a005c0508213049a2a4c5438b19153912ae5338ca3154512864b1849d949e2554530427992de29b46518aa8809b013413c90c28603215454742c98a4e0c0213cc279009a56c454d849d05922aaa24ed3e519f602e45338be315450b261648aa288870d9c33e42c98a4e164c46385ad14ce1f7c4499095059110e69f393eb01722e845a78be3174909e602695b104f231541fc843927ce02e422184618b2614842d687df0fc242543dc891b25da298a21cc04d2b6209e41fc8c5508722a1c54e8a5714d20fdc46744398b26148496a43f98b2631546fa889302820fe4543889f086d0fe629085ad0fbe1f243598c1684f30134ad8827907f24f9c9f580b90872110e54e8a6917c62a9221cd0c50b1a0c3a15bc24f0cc62f8c26982b715190c3e290830e87f30134ad8827907eb14b42c984371506231c52f42a787ae298c5468a81056e0d9c40a4279809a33ec449824d15262a7452b937b1549093629085932b6216b43ef87e1212a1ee461e90f10ee1084e0458cfb112629e453a92e314dd013600b804d0aea29541098567054e0b4c62a8aab0d66443c55142138aea29dc2ba8aa32b42154c13c918718aa084c80d8aab09aa093454242798aea15441f883f9150a09e455593e519f60fd21fcc55127ce224c1fac0b913f6135213cc55305be0d9c12694db09aa05046fa418f8cba1bfa026c04d031e25a41538c551556149c62a8aab0b2616b43ef909510b22a8a0c7c18f18aa227c13c43eda09a25ba13cc18f18aa013413c836f9f861c741f092ab086e2a1a13cc18f06de09e21d3c4a10d6245aa1b7c4030b5209c21b5c58f25a90c5e07d8322831f013418b840b19f6063a1adc95f03ea29c2191ca9703ea25ba190c36d2a6d0c5e2908593061f16b43ef90950d66576c2508a8e86030db44034271872217e2026c04d0602075e1098c55061e246c41290a303ae29543078aae83af246c4148773104a428c04581d727ce02e49838bd114b5075e0eb86d7104a428c9838aa904e22aca187cc550426227c80d81d70f561b5a186d55115050c061098a6718aa0bd6534852118aa29a435981d2857b0adc6c541d78b1e3ba2026c2130116075c9f58593009a2a445478a61152609c629088c683af084c0eb4205840e29220ebc08b031e2a8c52a8a91150a299c97882d107a60fc41b390be831f164c0c78a4f151e2984463824f0cba0aec2908c4b09fe2a4a0c7c08b009b0fc4017882d0e4a006c1e890fc805f246ca598a6480370af44904017802e01342bb801b03ae063c2d4802f04e2081459b81e7159108162d49635256a528c31a820514724d7488593a884e315d450a81e71385075e2d789be831f005c00d804d0b5615e42a6818f03ae159c0f889c9136a270416594a30c6a4c9c32e8c4f0fee1ffc1d3839f0ed61edc072827083af0bb400d873f002e0c041ee818f009a16ac2bc854f0a9a16a409d92b503ae2cdc5598bad1515075e0678df5027610240e294a30d4a0bd40eb8917285d0c0600b801b009a15e41808b3703e62a5a180ca2d031f006c00b804d05da1cfc2d585750a9e15344e181f103e6159c8c3813b256a2aac5d68a84803701342ba8579002e0bb4180856703d6063c03a808b148e2904a5186350035063e00b804d0602159c0f585770aea15e41869591147a291c5208393031e1a9433d81310a0e4a94191430d861e4e7c00b804d0602159c0fa830c861f005c204804d0602159c0fa90ff230d0c0600b804d0aee0bb418095b12b520c3c04583211a190c3ead495b10eb63fb42d58577273e2a346868df50282304a180c2ed061e022c00b804d0aea15e41808317061a27cc190c39310d63122186c5a906190c5e176829b011601d400b804d0b5615d42a7854d142a295412794150d66209c15d865f0f9a4f3462543018b5210340f68300861f005c026939f042615d42bc85a9060207b48c3830da6724632180ca4726722902109c0791bea033c0a9814d01430284083404d843e084c0269599002d084e259804d0b5e087c4de81610b5e1f044e2876d110104662d781610f821f7c3f090950f72254c1f68a0f0752284205ad4b31505013608c84b302320bb4026808b18e615942ac8561019e01e420493e3038a084c28f889f0262431c2748305061e0f3412d80b5020d084e176804d01160464449840927c631cc2ac8593019e087c2d48317061a0c048c78213278e2a62180c32106022942190c43716410c3632986c314b62acc3598de30c762a82109c4371705013600b804d043e0bb4109829b05f6252c03a42fb89e256b2109c1190966084a173c3f1048f445451f4213802e013410f85a9014e3434109838f0b2618ec05793a9059a56b4aef87f514ba1d6c84a92068427005c10f8d0d0b52029c10995ad05cd084e17d8017009a16a410f80a7061a084c588870f2bbe40d41c38af30b26091a186c2fb009a046403f90c7164d0bee00b821f1a1a16a4053851f05cf)))) (q (q (ReplayFast.packedGroup 6 0x28e033804d001601e420580852b52005c05185a502ae4844358853b097e1454228859327ca02e49f18cfb07d2084c38188251052428c39086eb04be12b433184a713210216026800b00f2102c10e806780ce01e4201800b18aa3f0c8a0871c80cf013403c800b002e102c9f280b7049a14ec25f85a502ae145403380d9290a12040428b0f2a7902de29d84bf0b4a055c28a8409016e019c068812e849b14ec25f85a502ae1454908861d038a1b74614847f086508762d28157242214ec25f8515038a1b742c48509049a50cc10e8067011a2e7a126c5a502ae48440e2853b097e14542c486dd0a12187436085d9090a02349f24205840a2db45b78cd916e508160fa82cf195a20c42bb8b7883b32a5c1918cac8017002c03c90c2836f257c6218962835b310c53a40ad92b6259c6f789628017002c056804d0b521c4c2a38d568353293453f8def150502b6056800b80f203f4201800b0b5209c452686b315060b4c88740fd8ace259c069c527263d02b6005804d00f2005c1ad81b702aa43149f3821d0352034c0ec8d9680170ca42788079009a005c959800b015a100c0d680fd2322077406980d10ac2151c097c5d7291d03f6005801700f213c419492b3015a100c0d680fd0b5201340a6812f0fde42ac2b08547291e069c2fc412f829a054c00b8b0f08060134278812f089a07648558205229a130496b86a9281200dc2e3924508f108162a3804c83b3002414441ad83b20b7c00b84f106524acc05685a90e161b0c2c7842905921adc1e78a6d14b635243c540fd802e01e427883292566002c056804d01fa09348c840fd80f2002c00b84f106524acc05684030b5201340a680fd0fde42ac2b085f9035a069c91f41d9802e2baa07ec04d025e33a2056c31706b5002e278807906524acc02681c5002e1b7407e868d03b2100c1f0800b21ba10a4377953d1ab247a40a680ad0d06560414240ad8806002415b8d108017005c03c84f106524acc07e868d03b20f84201804d040a46440ee80d301a215842b1826f001602b4a9e86ef23f1081600b807909e20ca495980fd0d1a076410282df080616a40a085f906ca536a15bc14d02a60a262b0826f8a8e09ba102c95f149629d4169912683b30d6c35c8c3d06da149c97040fd89e201e419492b3009a161c00b81d9011603f40d4840307c2077437e85610a8e11220d4c8e71b16128207ec1d90dba0ca42c381c5028203f420183e10dfa081414281a90ac25374ae690aa8353161c67481a9089108162c38009025e11346198d1083b3102410281d9049b034c06885d719d1081620486dd065207142d4814102a6053407e83e1040a1fbc142825b079a43dca7a4205881204bc22684eb035a17e207ec28b06b5031e2c788f7151501e606380fd00f212cc02680cb150e224c10240c780f20adc04584b3009a0a2412692a7018e4b3215bc89301fa01e42598a4d150612a454040fd80f203f407d808a840b295c30d8a6881fb081403c84b3009a032c00b8c731bea16340a080fd05162c6a07ec28b01fa2dd2102cb4700f312cc02680cb040a0af415b80790602031c21c430197222c941878b4480f3224c5cd807917110ade259804d01960af4102840d150e4f9c44980b914ae2a9415b8a68857b0af410284b3009a032c180832127ce031c54780b9149e0adc530432194be2934540830f87f6233a180c893151601e453f42bd89660a261f8858f0512022c15e85770a4e1eac99642bd94a20af4531428987e2163c6fa81410a4e4cb460987aa818f4f9c69381550722031c10e897b197d0816259804d019608141fb80170602295c54e88cf14d1032e9f280cb018e175c1444301827637d453c82a782820a2a144c1570a762062102cc3d104a428c144832909e2163c2598017054e022c1b58205061e26a2102c04d09660a24190808b065213c436180170b120f843349387060208121b5d55114c50c86194836b15190a9e1948df502820a9c03c828b14f90a9e538828b86da0b7c43e40799bea05340a9807907c210c48e042898966005c1f586b9187a209c41487830e420c8404582df06ce0ccc1538a4907a219f4145828914a649d452842a7987a20b4392840d06520a9c1b5c5770a4e0daa190c6b91bea05043ec887714e50c3eaa88a8a8603163caa842f58a4e063a102ca650d66081432e8fac84f30f44221424d90762092109c9af132e2f8c4d641b38cba18f2050c697064101360d980a1009a29544b4821318aa2a441f884890f1e1e5484a87b90f7e576c35884ab02ae102405b8aa3017210742da85510a3e425c6d5421383662aac1098a91009a4bec55184030fbe425461e8a8502aa0c3c3589104842706cc555801714ee013462141b3849a084c0458575014201342c981b3093a315444f82f50b621f848519307203609e452d42f5809a084c2c98575113e16c43ef90950dae4b3453441b38aea259c4b1895d0cc6315444f81b2849b084c1f8824c842715d40508cfb113e084c1b7840a842715d467d804d0812005c959815504260bd4180857519f6164c204889f0b6205543f1871f061e1ac434b83830da90c3e1c8916a85eb29c453a8391074d084e050804d002e310c5258cad12bd075e621808a8143084c050804d14aa299c0eb8a85119a2aac62a887f1521075e050821314ce295402693e70172) (q (ReplayFast.packedGroup 6 0x28400580dd14650286042800b146612cc1874085814602bc042860f102642548dc859503d65892042c0af0dc616a438580a10a8e028c00b888b0966194c31c860f1f56204c84a83fd040e0212057c0a10a8e005c2d480af0e1629f44459568815f02bc09790c2815f04bc05085470146002c00b80af0296037453a888b2551052e2b3824a815f07ac05780fd12ce2cc48589493290a209408d868d0ef60bfa097c0a707c212cc05180a7014201fc00b814b0c76089c53a820f025d089e1fe92f30f1a02e4471414b953249a454082cd224d04be89587f31ef9028e09780a30016089a097c0a701460284005801707c216249c392a9146d028e0518017040e0b341c189db0142029c051800b0296326c09783e1002e16249c3912b0a8e081c1c88a39059e12fc23584e709ca069c3509276859f2cc448185270d6e3e6a148c9891bc5083e10792c30a8e24320a5c2910296005c2d4870b059e4abc88d92ad0c110a46053829107660ebc0a580170b521c2caab82cf042257cc88b82aa859f55a405142918296028c053800b0b523a9c64d829115a5052e05080a3014e0f842c48017270e12cc005912b24b21fcc1298f7d0cba18ec57a40a1814229540508323062e0b3c2ca80a10296247452d431781420c8c05383e1014e02840a586971f8a29341c891c1062e2922191c01714950c86883891a861f07ac4ad42cf8016028451942bd85963bfa050c00b057a290405081eb2309028605082bd12d10b2632f8acc858719744b342bd802e002c05082c30a5a1a5c2c982bc858702bc2ba8a3704eb165413a85b2857b0e0c36d89cb10150a6684a91b884eb1f7c84a83fd010907e68998a80825f291c0f5896e818f031cac4826b1c21031e7cc84471ff902be51b81eb12bd028605780a1059a037c21a40af818e02bc05080a7001604bc03f83d70a3e07e479981b906ca0e4408d8ae505be4d74103912083f305040ae828b15c904be29680a0818f227c05040af8142005c2968a768143028405385a90e16555c00b80a10b521c2c0978655015e081c06340af8d2602ba063cfaf2be6446c1c540af955e40bc54540a1815e165406380a103f2029c13a8299057a2a1214cc36d053109d60538275057b0e440ae8f3284eb1a5c7e280a7002e2a042c583e1270e081c16685411ef107e6053801714ee0f842ba827503f229ba13ac6b5058502be00580a707c202bc50a83912382252c51a40af802e002c0538a15015e09d457286b5059d09d68178a38815f0f840fc80af15a907e62c98391238207e40e740af8d6a0af2050c0a10aee09d42ca80ae84eb02840058a430b1e031e2bb80ae8143002c0508017025e0b242ca95a1018e2abc47b8aaa818f002c0508017025e0b242ca80c7123a2aca063c00b014e028400b812f059209d4063830187223ce2063d5a1018d0b265218a470b1e46ea097d5a114fa29dc1ed92e5103a1efc0978a748143028416480a707c20c041c891c1061e2aac1c18fb126ad0c3e34b830f14d20c5e1c18dad12350c3e2ca88e926ad0c061808a8515560db442643018d2e0c047e28a86860309d42598a8081430b24053800b01410b3e0c78afe814328541f08a4314821a5c0508a390722470451a81d987063272050c0a110161efc0ec42c9802e29dc53c85750d660b0e0c78a74857b063c56b42b7821a05da13ac69706da09d2142c5931149091e1f5960881a31a5c58040ada6b21e3a053c0d10016029cac880ac83a30ff42ab40d1850a034412381ed0b2a02e41f781d121361f7c3c78017056e3d948c942b7802e4d54539428581a202e4005801709665644142859507de074484d878f056e0f4c2f08c2106fe257a142c00b0966564414242b7a6aa292a091ca8b260e2a12068c0d10016029c091896314762a3c54685771849048e05380d10016564400b82b702460af454c8f0514a50af60928c25213615dc3c7951114e5048e4b3895b12ca3d943f5872502450ade4ac8a33167e32b2068c00b014e564406880ad815a0a2651d81a981ba2a3a068c00b014e0344ac880ad050a0a240568593059e0f4c2f08bdd197a1e3c3ca909b212a1efc2db81250b6a05045548a652bb642cc35884f70cae102c31f899303510a1651f8def146503460059591015a0344142828981ba294a142c2cf07a6356c2ba951d154509c61618a60849b56a420b8aa0840b165410285b2843b09c40e740a7814e0874126826f09662a32137c57704a1029e2d4800b014e093410e84b31a1a2a3c1fe863b249d087610e824d848e09342598595002e0a145288a4b04de314a142c5951c3a1e543df8c531bde2a62123c24d07e2002c51982d1002e28dc1e884190f1e42541234271988629a2137c3ef0fd61c9441e425fa8b21fe2126c1ed0016005c03385a9014e28fc1f89115144620b210ec00b1475084e0268a8f10561efc097420587de42ba068c0d10016577a068c0d10147002c05141d9947e04be2c885ac81a3002c50a80b787a2164c46a40a3802e28da042d11514e9019e0338a7080f304f40e391fa80cf07b451b404d951e42c451d400b80f2002c033804d18aa02cc4b5871d1f863e3c1f092ab1c750136026800b00f2102c2d281572422019c04280a3016e56a43588593002e16cc7b487e12146293c10293b703b102de051800b00f2102c0fa8cfb0941) (ReplayFast.packedGroup 6 0x71406783e105fa31cc2b285590ac20cf41a4825b1916059432b844b09ce147c98e40c9814600bc2d4963518e61634017831702c20e9c06489c48197058418b89f513e24d3c17a40c982322212000c2550002173a057c8f71391028e0178317136e0e9c0b088fb010b0fec0b083170f8216b43ef9095118e497c38140759392019e2c788f680ab0e3c427402f80ce0154005802f2c1601d40428a5f1516028619093b6810b01d407d80a100ea0154017800b0b521c2ca7f8084814301d4033805501f629b2042ca470b2a554203ac06700aa00bc2d481cf010a01d42ca870b08560e4c24c8a7c810b01d4033800b005e582c25980ca80eb019c005808500aa00bcb058a47146e28e45a3832280cf16a4005802f07be3a9c02ac0af001600bcb05806700aa028403a8577228a45bc6e74055801600bc03384b3015e01540e7801d228a2a62033c0af001600bcb0582552202100403380a3051a0d942ca83fd22c250643ef821918a62a0435a935d05be4c82057c0f9001600bc06480a10b2a582c03a80af173a0c32057c3fd14be02bc2194075801600bc25985952c1601d207cc0c9039e002c01784b30142582c0658b9d14ea0a6c2bb81268197073c5398a991502235c19140c9805e0284051800b04aa0a340e5960b0b520324ad880f90195032612a828d08024c949cf960b0b12136431a86ef009e080c7ed81170192033418785d72a16169a07cc59507fa03e45418a8511d2445207cc3fd051610dc0e692f30869032e54c8a810cba42ec21b88290a5a1fec54d85550ce1028e0058255051a4e7cb058a6f14e615dc21b852d00fe29dc26c8635044e29d2050c00b005e015403384b32c16164c03a80a11472554451a40a18aee002c01785932c163154051830d17c602e48c880a102a6053429240a392ae297a03ac36b1501019e02a82ed2c1609548808d45051a0d9451c8b3f147a164c9ae8cb1104a10dc34687b30a3e577c5fa84d9012618d49fa8a3e80ab582c0428a3714724e7c03a873d123500be02a8067147600bc051827100160954146826f1519028e8c6825080cf01540058b6714c200bc8a2891b151a20ac05387bf151e463420e4055805e032c03380a300aa0f4476840a3805e032c033820507a2002c07c85770b2a16a4aff80a281f3002c12a828d0aee165454c8255051a0f4484c865d017243d400083671501015602a8aa88147381c5314067805e019c0518579025e028c2bb802f0196019c0538a3d03a208c2051c02f00ce028c615816d14c9028e07c802f00ce164c0518c5281f300bc61580a71531019e005825516ce019c59f828d1591019e0058b6700cd032e01780cb020e03e42ca8c530fc2428c6a58577021103e6083802f019603e453e82d717b901561ea85790b2a20c466e805481f3041c01780cb01f2073c19182c508de2aa4293832c82db323c55440f9805e002c12a83e3049a02a487995ef04f618d4015919701f215e455482d726ed03e62ca8c2b15522a0c1ea80f8820f00bc065810702da45140e7416d805e032c083800b0aee21b405c8001005e165462987eb0e4a15dc4ca88fd1505041e005810714e605b40e7846f153105b600584fd15023bf454e875b2b622c52083c3e70b2a02a432590f3039e11bc53a88d915461e5c41f40cb8016021451b80cb064601d42c7810715920a545234107819601d4191858f0016041c51e8c530fd61c9487c410791b2290441f8267147d032e0b6800b04aa0a3459f8067985628fa026c3d5268d00be017806714760ff40e184b31a1a164c2bb800b009a2a3c109882508fa4bcc5ce87b30e2e02e453082550142024c246878d099a18d431b8a9109b22a5a050c07f020d019e01781ed07e212cc6868593147e52cc412882b105a428c3df87251a96291c41e85770b5a28dc17d8a430eb6577a017c4b3005e2a340058b6714c22a3c330859108fa15dc04292f117c6231c41480b90e424f9c9f284a514fe2a4c27a84f305be086c19d402f80162d9c259802f00ce02846a5406780162d9c1078084805f002c5b383f10cd216a40338713005e028c0fe80cb11e62a9422a93e683fb002c2c985770b5a2d9c1f8889f15ce4f9405c81fd086500be2bb8593110a002c5b3802f0fbd10ce9798a648147164c05144318a46228220cc38f092d105e29584f8813f3a3c04f43f98afa135a123c3d1048d0fd62cb93c8814b07a42f04097814a025a1f4ca1d00190e9e18b89d08717071c3f4436f838a24421adc2ed0e7d0c8e176829a822f045c344407585da01d218bc1790b5d0c3e36e86f2859f167c434424b838e43020a5c65d19110286409802fa12a00ba033c00b0b520284033814b0b9a2a345b3820f94c6074648d800b16ce2304531414b8016029c54b81ed148e2d9c097ca6d152e16a458540a7ac02002a051c7df212a00bc6528a6080cf021403340a180160bb40428d0d139a2a5c0f68a46810b2d9c045400b810a002c05080a3146616540a580a714b604bc2d987e1214644b419140a38142029c03f8085014629445298a5b0c6e089a097c30f1465029e051812f014e0f8404280a1029607446e786b524d22c8a0e8c085014226540a5c57714a104be04280a314a6029c04280a114a211f400b8a4b07c249a452681d1015f073414540a38016021451940a1810a294c04284b312b6))) (q (ReplayFast.packedGroup 6 0x6c617e8106834725bc52383fd0361041e0d180570426041c59b87790cd5084e0d1859300ae2a5c72d89bc8347015c0848c430e862a5a02bc0a700ae471425785030e5e293454382d304e1048e3618919021102de2d494f680af015c13780a7016e015c2c985890dba16d43ef90950f72068c4e284bf042607142d294330ae2048c4e04213936603744e041a38d6644144e04057814e164c2c486dd0ace16c43ef87b901fa25ac25f805712b207142d294330ae2259c091c0b908f64cf202bc01d016e015c4a2831705fe256c05383e111ba159c2c483fd0c8a4e1c944912a80af02dc09181a30426015c205828527d60a2202bc057050b0fc42da87eb0e4a19ac24489b480af164c145888700ad084e05b8107050a2a4c9f58212850b164c2d887df212a216454741a3816e580418b83a7020e26f2091c567020e258a05bc01d00163b0400596010212310c0848593151a15dc95d8cb2814f029cad085930b621f8485180b727e2048a05bc593014e02dc0d189c31cb62aba0d1c0a7016e56842c985b10fc61d3c69489c9034625ba05bd5a1016e002c00e82851d822a42142c00b003a34a47608a9681a3425488a8aa2814f029c08480d10aea159c4e1826f8b6a1f943f187410ed21fec3a7871f0509034605385930b621f943f187410ed21fec3a7871f04de0344142c01d050e014a0d1c11f0345034608489c30b2616c43f1871f01a109be3f1871f04dd029e62180a6820f0f44142837d25f9029e0538593020e0c342ba89c31136015e2da87df0fc642543e4871f0a9e308c3ed86b319a61a3c34a865b0cb2197428080570f5e114a186d0c30272164c2c585b10fc21f1418685930b621f8c38f87e50ff60f8427885a90a960c3c4e183850d664042187c30f023e3a52187c5930b621f8c38f84f1269a1a5c369430d928a25a48aa938e85ff0954a934107937a041c54840a7803a430c05383e100160954a9242fd803a3b0400542f58ef60a6ea499543290903e689594850a72524c34692770236050417f877d294d028e8518d4a8053199c084401d814603e4014801d01160bd453640a385fa038418680a3003a00a407c829b062e1b7420181c514d2169442d430d805203e453285292655028e00e808b005203e42c98a6505fa038426a80a30b6636043ef87e114ce292484a877b070a1a5c08f83d726fe445217ec02902da257217dc7b710561f6a14dc0f9003a022c14d83f107a210ea07cc02901f226dc084c00b005e360207cc029136e03e400583df02110a6e0148a6081f313c401480f884cb19745a540a380520074045810714cd00a617e802919c2270401480a300160f7c0708d810213007462a8075a4d24aca014c01d014600a44a28109011601d41fd8551138a0bec6a0865f1409075e2bc83d90d26277437440a3814633844e0826501c2002c6c081d7003909966708a8e8147007404580a30536164c1e889c10cc6099214dc01d011600bc0058c431b01028e4de802987f6002c017829a803b007451a802907f60074164900f0cd900a600e8029005e26ca00ec01d0146403c6fd40a3803a028c014401d803a00a417d82fda01e246a17dc02f13810be61978a3885370a6c6c042f58af2164c98d402985ea36040148a350016246c41588ef13650bd60148b4114690a6e2b386ae805300a406e829b14c9095e34b82568537506c014c0290ace4a0a014c0291b02007432f86690eea260a014c56700510a5e1f1838f08821064170926521a6387a14aca4b1bee29d2146cd09137109464bc825115a508765af821c82c3058401a800a8517002c4de42718a723c72137c0d112d1099e06080bb12cd019e2bc806684a302fc05d8b04849f2cdc4e48d13138109364b380c112b9089e9f5871c843f1accad7421d961a265a107c5590ac2012464c84e682df01740b7420587a20dec16a841284070da476441fd88064a820e8c24f0759073e08f8a90831f296c1038a7c82db12cc0004165805e01d404589b9025f0004394801682131e944db4075805e0424371857900e90466054864b07ce43ca084c1090b1e13c401789bd269a149c4e0818f0cba045e882854f104e20ac3e687b71caa1402084c001005e272420685a90e26362c19c8e668197000401785a92c6a28dc065835a820f163c29785750d2e491c9c740f9843a2982065c21f0152058a064c35b1371028e01789b6800300bc0b08317138a00bc00083a7024d02161fe835e800300bc18b808513a600040b089d90b1e314c3f087df0f7242542bb80c8810b032c0178001004a0c5c05180f9010a26e2065c02f0002009418b89b9005e0c5c4de802f062e310c32840c987522752000c02f062e26cc0648109005e16a40e28403010a022c0678df5020e00bc0b083170002005c4ff8a0110aa27f2042c02f0b52021408380851bea033c176802f02c2100c2d482971452152c2fc839906920be42418be0810b00bc18b83e902c228a404280ca821300bc05180c901f20c5c4d940f9805e16a407c81078e164e4c08440f9820e37d406781c5080200bc0b083170b5200042fc8017073203e45004107805e16a41768107021337d406784010e1617e496d8e2b0731041e176802f062e31cc2ac8df5019e071420081610b520f8400085f907324e1c24180f92256279a07ccdf5005e0e9c20085a90bf2) (q (ReplayFast.packedGroup 6 0x15240df412f97d2090466b412790421cb475c41239b2a2f6c7a74119a0d238c483541178dbe1b840ef410981c207e2083c21b150103f61d7926e81f7000454440a180022ad2033c067014103e60008a6a81ef0bc4134826b1c1d034e0008a948193180445a8050816f02dc06480d31566034c07b8f8b102503de0008ab12a0e12d454e40d386fe0fc4359932d104e1c7c0698001096e2ad2069c6930da903260008a7b016e29e41f8932d104a428c53e83d519760322065c00114f5032625a8a72816f000425b807a815f10c452b40a7814e2b643488ade814f1a4c07b40a19b8a398c07480ea8117022c82f903b0d9e41da045d1b720c21b4481e4085a22a20b439281a080cf03d40768d6880af3f9c3688ffa806b168c721402f858a277a012c00117f9007600090e4802f0004a30400b897a148c5df40018002005c0f681f30016009401789b3138a04ec4db801d129e1e3a00ec001002e07cc00581ed1366009401789c5027626dc00e89b927d626ec1628246805f00940058001002e07cc20685a902ca58d2012c00b0002327c00b400b8002005c0fa802f001600d402b4017804a019c050816d011610042bc86e3000216a45e581c5010a25cc00b848b006a095488093250e3a337c29391e7062e126a042c00117960bb404280010b262f2c2bc86e3015e03ec053408b8af2000406481e7016e034c04580ca81a7034c0648eb701f229a49f580fb14bd03e607d93b71026425421792f12271034e00080c920fa00040f390cb276d02de00080c906b625cc5e58085800207c437180b727d60212064c9b703ae0322053c227137502860338025000216a4acc9635137a007453880a114c204ec75b8a928143009403380010b5258d4acc801d014229c2042ceb70e39019e01285790dc6002c01780350e3a0214033939f1d82029c37d8a6e816f0fb44af4067810a002c01280b7005e1b8c01a871d00ce022a05bc00b07be00bc37180350e3a15e400080b7005e2564371800b006a1c742bc8126816f07ac93486fb1471029e017800b0dc600d4033871c810b00bc01286e3001600d438e857901090096000802503e216a405389c9152e002ca89873114d9029e000802503e2038405380b72306270432e84030002034c01a93eb0b4a005c4dd81dd054e25ca069c593138a4d3447d8117134502de07085a9001602dc06982552061034e00580e1006a022c069833921d63f0c34686b301f24d8c53240f98a4e0762069c00b01c200d477185270d661cc411881d2816f03840058035000207ac52187310baa3b0412a939f1472549c59f86fa814f009407080012b32002c01a840b103e02160698a8e80eb197c13240299846200c40290950ef64dfc3814025804a05b40008567005225145e5922927d6015e07e896a8053159c005803512d600a476086fb12c100a6005803512d6257448d88270f060c044b086b90052080c045402986022584005803512d625640a48527101900960b68962803b00bc097835a8003000400b8025003a00bc12a80350052102409183e3199205541c788ed2c8e5172014c0290002009403a8109119a28e2014c057000200942bc802880eb000400b8025003a4e7c2d486c700a9015e00080250212005c00e939f0b52015c5238a3b00a61bdc1f88b3f05f1015e0008017004a00749cf85a902123bf402b86f70e224a8c5454057800200940848efd00ae0214540405780020094084858f002e007420282e1071e014c958886f1541014e36e838b052d000602b800114fa014c00e807514e2029c51b81c518e60a542b28df51e763512053c05700020d8413a407580ae00041b087d48003015c029802f137200740008a7108020f8403a813b14f237d421193090cea29ba03ac05700a600bc4dc8533146e015c4418a748003015c00e8053000204645258def14e9014e2c98075014e014c2bc86e300ae00744af8a1b1372360418b8c1d0b664c2451b87e514de07143a080b680eb01d4053c05300ae257c7838a7080eb0424005803507be01d2029c05714fa014c2998527014d014e02b80f912be007414385b50fbe1f943f190950e821da43fd874f0e3e041c02989b8820f015c9ae82fd14dd03e602b895f14e20b6c146805714e2002cb008a730aee1f5205bc2131a3202e428e40a7821226e202bc0a700ae063c299824e814f015c2998057016e00bc4728001003a04648c080a707c223742c589c10cba4e1c12991af225502de0c7805701f2149c6c080b723020f5c29988fb11ca26ec16f935d06da0bd441240f9820e063c05383e10dba015c28f88e50b1202dc46e88fb097e03e40e281690b4a15c4907847f0d7a364207cc057031e041c47d80a707c2239405b88dd1b02460428f888b0a66239407c89b2816f0c5c0b089c4814f015c0b380b7014d063e05b805682cf015c0b3802f15ee14cc00e8001023200bc8c08def1381059e08381091b02102c9f5805723020f5c57b853307e225144d982cf19da2702083c52700ad02de2938108814f17ac05b405782da029c02b8107031e059c4e48a8b26121c7418b8fc50d1a52120b3c1090e86059c0844107820e063e2bc85931159041e05381b100ae272418b81070346296c4b7818f293e0af20d1c9c9062e164c00e8d81034607141098d19127202e432b82fb1551084e1ef86432201) (ReplayFast.packedGroup 6 0x32c1e880d283631ad407d401d803a093c05f81b086b7023c1e6434f84a6075a19ec25b27ee0244154911722320d3a19dd2891271012e30c804a8673217c005419f833e2b8c5c8432f8c76026a196c6930d2e2aba191c5cb2c650c865619218827712dc09d4117822e319209dc321062e04ea190c13b256a0674005431d917e234c11d88b6862f1b8ca8942b1856242c207bc0f729150c3e81b8f9d047e400a186c27305fd0c0635a8a7e839f073c53842ff90c6011c854401b92de25a400d896085fb3b8480081811d490bee92885c2824f195409c812685f314dc2fe8a172645025604a800a85ef0f8c13f91ad04f509f6334827c819f033c09d81d3296620948518d4b05f5033e06780d2827701ec05040cf80f60284067866900020be403d870b059a4062067c0cf05ee0be409d821301f6208c17dc4b303cd0be6005807b12610bde371870b29fe074c00580f90b360bda17acf4b1b1e062476342f1994240aa177c4f309ea3bda0cfcae302862be204fce8f013d05f60cf8ec2813f027c177817d032a3b0a177cd89030235d2171c65f0cba2d4a12cc3c704b10b76298801a841b083499640b7870a02da111c709013a1a6c25f85a10b0a4ec436e857104461af422b85fc859f168429f8926819f37d4067840300f61c2c2fc8e2b08510af63858c3a852f19740e9427d8e2209bc80c4261a93a0702118c50d211215c2116c3f10aad02be35983f50f9e441200dc379059d002e11681ed001608c451985a30036293c4938a5b07b258740a080af136a0a5c34980b714ae4fac52683f70d6a3efc44e87032a661e0205bc5970d6614ac171401b815e26d41168231146607b41f883d106fa02dc968801b082a1e3c84a911514a502de11680af136a0f444ad81ef2a3a294a057c231146602bc62a8a4f19f629240f692ff149a00be1fb802e815f295c1168231146607b497f8a4d05be0bb42d1829729b60504b0e81dd149e102405b8d8b2b72256a005c1ed0b8207b42a1822d05da08c451981ed14aa002c9f5853f149a26d409c86b50d2e047c75d94e51d71002e52a822d04c226d408f8a570b2e08b41188a3303da02bc0058a4f1e02296a130c54903d908b615e82dd0e1a294c15e8a4f07e207b41188a330cba08b470280b925ea09f2116ca49057a293c1f88a4b03da08c451985a30dba0f940178a4d080e4fac664822d04c242aa16eca5305de296c0f6823114660b744ad84b514a24b4452482bd1166293a177c231146607b416e895b25a20af45278a4b0b0a0f9489e801b2796294a16ec2bd149e292c0f682311466168c529859b05ba07bc4da92ff18a2293452a83730d6a4da4412882721461c7c6028a5b0b0a0f9437c85c30d1a4c5a00fc537003d0b760f682bd149e294ca8e82db079e567c9bb8585279d0af652582bd256a293215ec1ed046228cc52582bd14ae1acc2cb8c5f2c3a018c0a0840307ee30f441387830f9a1c7c9be8a550b020b7487f89b485bb0ca41ee8179082e214442b817309760b74346812b064a317427642cf8d6a0fdc3488a0d2472103c40142bd83da08c451984b114a24fac5268c5f0172499c52942a78b02211a14bc231146607b41c2836d136a4bfc526423183da08c44ad8a531b7209f62588a50846312dc0f6420d8f9e0fd20f8cf31298a3cba0ead41f0ece487a0cecc9b0195065e0f682070195064e956938b255e446c0ea4101a24a1f6a071c52b1845035e3af8d8d1c06038c72440c58f8603140ce8d74818b064c8d38e8a815702ac59d819f032e35aa055cd771dca0654746409b94a218e45504065958a2af431c8afc809f260462c82310c7607c2002c005009e18d406283c7038e0ed4200809b024257bc13e80ab188a0f0c6048065019a08348d78296813707240e280d7018a013c31a806500b6356439c810118b2026c02786350ade157c4c0849f08d623fa080c1c52c9231ac11d8c66819b1e7c1538007078503161da840108460314002c0cd02020012062c393038e072461a80c500460194153c79f18c60a5e47f8be6852b0f14015831c851b14ac41a428ba49636bc7b3823b1b3d0a266ee823b1fad0a161d8943c84eb3d1c27a8f4084e336140708f0b087a08dc77f94cb18c65694073422d8dba0f9466484070b4607142c285d90ba218b431886bf2bba528c2b8880f09921924009822c80030004a82426f80020bba03dc00100f50036000800c84d70004501426980022f52132c0011701094e0008b2a849f00045684231800226aa113c0010a69084e0008ab08407000452241f980022b720fac00116e107ce00089c683e300044c341ed800229620f5c0011151079e0008a9e83b3000455641d7800225b20e9c001154d06c60008b02834700045be40b580022a242d08537016a29fc0d189271515068e5418001151212c400080b514fe2a240d18a3918be02e429b81b112c2433452681c50dc612fc2d0858115024904793804114bd06c60008a8925a212d452f8be31501068e0008a89096e25840d18a811b722a0a0d1c00109622a2205ac001151206c40d189bb05b607bc618878f212a02d20d1c0011512068c0d8c4b712c1068e541800105b62a240d18a8b118a204c6a584b11501068e3ad8a6f07a20dfc1f89380831f40b477384f5204d05b67eb8f9f046a40ea0b3c3d912bd05962a184ea82c3))))) (q (q (q (ReplayFast.packedGroup 6 0x6146be417f83c628f2092c3db0015041e153846d0ac24762043c12500ea05fc0438393035e06acb0e8391036a0d9408382cf08da19540db869708ea417c75884d120a1041e0d781ab072206d4481821f08da119423a82ef20c23acc82984d11555021e23a8075024a041c4818465096206d41c881ab12760d7403b807f00fa0e4c2d082cf04f224cc249841f0842131c2b68f95186a1a1c04382bf11b638ba083c07f00ea0e4c0d581252c3a06d423282ef0a3225ac56d810716f505fe03f8075024a06ac0da81af045a240c232817f08ea0bba0bfc5811f8605fa0dbca8514822abc2cf904483030eeca6c80fc8207439c98c407580fe01f4081812503560d940db85a1030200d48cc81f903da01d479141f9a1c602e4037836705ae07e20c0c1b7024a16840da81ab0206060423a807f096201dc2328515098e30d42b485190d6201f41b2806f06c230341ca8093073a256443a82d50e450e764bb936315d90e5604880b9147625641b3c2d524f90d8606180b31c0106de03f8103036e0e9c02841b7836e1b0a1aec1c9038e30d2165c0b307d906de1c7925300fa0c8c10a8475020646a20c0c07f0302040c0db81a9036a040c03f8181036e0b6c1f7840b0b320d9420d878f21364254660936909ee3c720dbc40b06ca258c16b913712c20e3c0db42c1953233445544181820604940d581b506ca060425884650a321ac41608c4d210e21d2160ca8d1fd22a3a13cc5a123fa119499a418180fe06d409281af045a11b4081896312d20b5c0c04103820601fc127827912ce258c06fc2d701bd093e4ac8a3f049e28ea13cc1e9020e2a3a026c57f0099093e1f8814a845b160423693f8840b119428c4197952229040f48968820f0ff40a541038356049408185a303ba10240cb810705aa46aa083c1250356438c05c85a303ba10240cb8205045a12c497f81070eb22a0a116c4b114ca298c23e822c840b06ac092810303f3168c0ee8409233206cc0fac4752009041e1d58755020d065e0d581250206168c0ee8409032d07b616c82c1131d065e2588963151a2a3c3aa8a608207040c871412586ca065c1c7839100fe075c127812527d6102c0f680d2824b0d940cb838f072201fc12781d70ffa08140fa81f905aa0fbc0928412840b065c1c8820501a509d613a8ec4840b065c1c8807f03ae1ff4101835d07de426c10241ed85aa55c20cbc19700fe075a0cbc19701c207b40694197832e0b2c13c421981c2086213cc0170015065e1c980172236065c129c4751ef507b607d825307d6075c16a840d03da09e420593e519f602e407c835f0756074a0f6c40d06ca032c0f6836101410d761b3820284a710340eb87fd04a60e52177c2ef07f10086291802085f30e341ae425987920962027c635009d0bd61d882f4810b0fc404241cf839e26f214ac5a105f108361f8820c831716240c541ed80f607b2128c3b70529004e009839c843b0874128441d9f86102c9d8871c883307a4195c32b1479099613281d684c343fc1ee813107260ee4130441783ae0d3c87f91da882b24d427a84f31dbd0bbe1778eef09f64182064c0c91281103e76d893509ee3fda1fdc25507be10041e643f99dda415427b905887ef40a42b843f588f212c427142fb8b420bea0a5c2d90295008601083f90d2215f41cf87c726510fb632980c300ca380a149d1cf0526258a1f4c6c3011505fe2e1846d24b503160e08175001902ae055817f01890f960888115053706e414d43b18762066c0c28d7a87633bc40c18dd28303190478d40ab815623d40c081891ae1062e34d8cd482ff05fc0c581871ae5068e03d83b0824b1e3c84d812503450f5e359896a879f4b4406743b183ae0ec407d83c387ee0b640a581d2876307b40eb8253256a1d920f6c1ed004b00940eb41eda83a075c129963703da0e4c1e183b0878f07b41e1cca303a50ed604687b087634f7407c4029870a14ac359859700510eb6a8c952c875312fc92042058f1e08121d3c6b308150e8e83c907b0d96418a1c5c59f07fa426c84a94a70e064d5c0a086b11226102a19dc63b1bd50afe4af809514e5030e0618958855f025454d429b813e0032149c1e512b1086e242862f055d07b607081ed002e592200ec3df299e205c2f7833a802f0f7c934838b03ae007400b82550972549c134401781f60a4c7278c55080603e41c581d707be0afc10d84231206005c7de429387be49a41c581d7003a0a6c1ef80fb0406032c1c1870b036231342cf8827105232c438f87fb0d2e40442c481d8803b0e2c9cf81d72c16507407c82bf01f203ec00e829303a50d7617083ff06b90e2e03d870b05370f7c96d80f907be4aac07d842b072653fc0658fd10405086607d81d7004a0e2c0eb840304a6032c0d883f705be0db410c826b18aa074c0f9859b0e062094416877b0f0a0cd414d8141289d0a6e0e9836d05be0fdc19992f3113a079c34b829b03b108661d18333104e20a43c18773043203e416393c303a50cce85d81d28433094c06583d700160b7c1fb81b10666086487d89388717075c129820301f6032c0d883fd22120b7c1b68c4d192e034c41380bb0f0603e4199840129e208641eb941900150df6934964886f70f747b7436b8afe123c9628d4a86d314fc0dc4367824a074a1b0c0d301f6074c1ea8f5486bf03ec10d80f8849f) (ReplayFast.packedGroup 6 0x80c0618065182108e600a8565079615ac2ae82130b8612dc258802b07921b74386824508ca11b411c8261075a04e4a5e924109ca0434081828306423f0c02785c51a45098636e892f27fe20846204245801a15742b58245125e094c274872c84a730dc617819b178d0916006802b07920f2c2b2855d0dba15ac1d6813924820a0c4c08d2317da066c63e423982364ffc39642358dba01ec3298bec84330f5c0a44213802a17042388d38840705140f18c468403118c91541fd9e5a3afc27a8f2a83e700542d0853704a507ae1ff909324d1009e013822d03d636ea013c027048a08e20f8cf9524ad07ae11a82431b51079e0d2841283b33af40cd8edc83af14ac7e141878c0a31c20bec17d033643220bec06f035e061c0be41d381f63f0a076c0c901f603b41ed41618d2607c2081c4c712650006000810303a21c342a0815d02c20814a11874c83a30e4438641038e16000608184b72aae09bc3348000820709942a0815d0206118c499855b2631040e132854102ba09e408181bf069618220d8c2cd001506ae29f801483472084053869116b1053e1ff839102ba053c21681bf0072137a0cec095153103064d080c11319064e0c98df31b42530c70d4193847609047058df12986384a0aac2930019052602786531bc504ee0d580508203024c1fb40fb882a103a07cc5c1002903ae73e86cd1cf5034e4b2863712dd033e063800a8003000480c40a181422ec431d8b328197197408040b7a0823e941218de08153168491986331265028631c86371659024e1ad857080f70cbc005403187a6002a012c11f146d005e2ac855b23a6144a00ac017004a00c400580a10152024c14b807b002a09f2050c01701a6032c1bf8017004a01ec0e980a101a502a607d801701a60dcc012807b03a6028605083d51211024e0e9802500f60284018800b002e034c04980a906d6079a012c017004900c60e9801701a600c406581a3278e0282018c017004a005c069807b019e02848688202802f00c407d801706ca10ac1b680cb03461c2a00bc0b7040603ac07c803101f6074c331859b03624b4c41387830276005c0f9835f06ea500c0a081fd042504ee01880fb25a620a43b980eb01f2080400540b7806203ec05b82df0196068c05083a10b3e072c969882521464b940ec813b029210bc0f980170a7609820a4c03101f603ac07c859f25a6209c3c181b1066d04ee01880fb0b3e4b4c4138783036203ac07c821302920cda05bc1cb01d603e405b813b014201ec1e381d68277167c0e181cb006203ec07580f907e606c49698825104e1e0c19a842f03e6005c005812503a103ae09d80eb10264254018833301f504ee01880fb014201ec1e181d681d703ac18b800a81d71b8c20086e7057a032a05bc03101f602dc0eb813b01f20f3c10180eb01964e7c46f81f281d700c407d80b703ae04ec07c83cf0406100403d80a101d60494a78413b8276080c075800b016e075c03d80a1024a00c407d829d03a504ee14380eb001600c407d8e4f056903ae05b81d7006203ec00b81f306f203ac1e781d301f206c413590bb03fa209c0a092f681d700c407d801703e6237c10140b7843200c6018807b016e0f841be8031016e01ec0eb81a301960b64101941b01f23c7c00e800b255e081a018c03101f204ec13440318062038405b80eb0fce0d3c06580a10d260b1c79294c51e3d00c605b80a1040607ac0aa81e70062074a0aac4b303ad03ae0f980a1016e005c005863901d60ffc20b819c81d7005c005839102764a540c98207019502de05b807b02764fac05092b501f2084c06583830d2610c464e81f30a3e0e440aa88f8816f074c0eb82d9221e1acc0754029816e05ec01444318d261c9a075d3eb0425019e03380ea885f03ec0a1820284d309a40eb431d863a229c44c42d585aa07ca103c2cd040d106e77084f51ff1081e103822c882711cc5c543f9822a51021f6c58124f242a21edc3db07da13dc27d8e7287db2ffc71e43e3a2ba0a821edce751cfa13d472043b5876a1b3c3658e6e876b3a243688e70876301448778f310d9e3d321d5c0511e5e1b3c7a343a7a152570c9774395a36604f21b3c6b31f85010e0219290836b06d45464361947e07a454742f185e236240788dfe85e303d40798d5084a7160425f9323076a15c2116c2531b3208b47bc83a706c208b47bc83671f061b2c7c08f7b04a6366423182f11eed0d867bd839504a636641b082d486cf0eac7bd846b1eee094c6cc83671ee90eae2318f7a874f066c77f439588c63dda1b0c3611eea11ac7bd436188a205e41168f7906c212dc1ca8f8309e648543d686cf1f0a1f4c7b98fc3044e146426881a71d390e560bc8367845a1144037843f08f218447bc922f0c4a3e04267851b0f421f4c1b34361845a1144037843f08f205e47bc83610f361e843d387d3242a3e0c308862522e23e042678367844e1b4427884f51ee634841a68ecc86c308b4228806f087e11e47bc851b1f0205e4178c5f1045a3de4312922f0ba63e0c27992150f5a1f4c11384cb27d2068c35342d589620032116c4711ef507e606d80d900c658720dbc639001506d651e81e912c9025e6418097204a13ec819409789ea0bc200ac2e107c657bc12a809724fe101400a827a835f361c79681891d7d06ae0d58ef3030637520d5c0510336)) (q (ReplayFast.packedGroup 6 0x2a82007c3b7001d08262f6927b041102fe57a80bf15950e56a1f8108828b558c1ca4143828a050a197c171065e05ca195c10d008a008a0edc1db03ba1024a3e41b7836e0bd217dc1e306550bd653e811f155d04ae11e812b0bb90a3e05e8a6484f353148b88393051d005e13482fb03a234741ff8017084d083e0d98821210103b699283df08520eec17a90b9228617bc1ff842b07324b2c101827b08e2347492b846b08c6174c7ca82fb069602742b086ad06fa083c0d380ed03660f5c4b590671f5a09e4119901681db0b640768ace85eb0f7c21483ff08564c94101827b0726003423892591a3a11d423182fb02e20bd40d980ed10f50cb61968a770d2229f213dc41304f60f7c1018401000a0954a558415102e533a20ac25508024f7440b8cde84f70f7c209820304aa558c13d816318c5104e10180da881f32343d1820887ef078c52140f181e23c821f1c2390375050e4e28143150d0ba625f95d083bf0ba40ef4147a0e241d4337900a827f061c09f4143828e050c5214145828e051451c40cd877a43fc06643af83d229820c0c3af03010dde9258ca91b5e3692149c293180d0a3e863958a84f33b5c27a8fca84b719741f640c188ea09a40d5807f0696000462a808701b619a40d990391cfe0ddc060897483c311b40f3847504d206ac1a581fb010e01dc03f91010ca6096c0278279256a078481b905b0d9e05220f0c3e3223a4a940f042798caa2084836425b88da079c12d82d900fa01e48218475010e06ac8bc915d07ed096e043807d047e11440d5815d085a00549ee813c80f311b40f3808706ba01f403b823f08a206ac1348279002a0e2c0dd8199186a15a42b5825b051e0a8468b8078851f06ac04381bb08da079c03e828f035608fc228840118aa01fc1f990a087ef096c89193bc87eb1b4482e43f3a3c60e2a1f6c36112cd0f4e2be86e48577002c15d895c81ef098c32980b301ed034e06983d303690a3e202828f198604f211fc07d08da021c0d584f102f2119423a823f034a409c82790551e823ab42688033044e1f443ce8749088a17b41f68f93250e0fa61768bf8847f06ac23a8465010e06ec11f929907d2409a1f6d04f0bd2415a1f4c3e920a908fe23a8465047e3e4a151c1ab08ca005461a838b0ad609e428c8087037607ec23a835d03ce0a8ca11825b24420c6430186f50ca63b0438643198632497211fc465010e11d4813823f1fe90fa6368905683cf09a40d584bf03ce0df2067c27f019d0f6e134849287a718dc20c8a96876b09344ac422ba7fa08aa018c03128d103ae1da80eb1cd104be09781c921d90ea613483a8879f12fc1be43cb88be0e82037c4bf04d201bc1e3c6331f0d0f161578697057d0ea611e83a885630ac44b343c38a22022a1d3c33723da0c72081c72b07d100560818014803f007c00a40a9815200521b4c369002909e613c8014820f041c00a43a19b6200521c5c93300290df68ec801486eb0e9c00a41f983f200521b6c3ed00290dae1fa801486bf0e2c00a435ba5de005217dc2fb00290c36186801485ff0bfc00a4295852a00521accf010029088e1118014859f0b3c00a42a7854e00521abd319002905960b28014806b00d400a402f805e00521a7c85300290d2e493801486630cc400a43379226005219ac5fd00290cce6078014865f1e6400a43259c0a005218ec86300290c5e8548014862b587400a409d813a0052163d61900290af69d78014856b317c00a429d98a2005214bcc5900290a1e967801484fb4bfc00a426fa1c60052135d1fd002909a62d0801484cb16e400a42618a6e0052129c545002909162a18014848714f400a423d8b02005211cc549002908d62d1801484271c2400a4203896e00520fdc4b1002907462e18014833316fc00a41958b7a00520c6c5bb0029061e2c28014825f160c00a40c3a48a451c156406f802a16043a2406d90860052007c0150aca157410985c3096e003c036847508c601bc0df812f02ba3f0c43880c2825f15942b58d1d0a263f0c061c60b0186090c11e88bb11560d5c45f40c399ce33942798cf480df00542b2856b08c611d436e84b703a234742898fc30d66182c0fd8241114501b6036806f025e22c2036c06d01862fa42368d1f19d61b7c2b283bf0dba0f142b586d10d9e34cc69b8809030e0d640ae81a504a20c820c3c6dd28f644749ff813123ed030e0438be880db00542b2855d0b86119406181bf08b6347c0368cea81871b740e8923306390196a048da2801f084c00780150aca1574b1e85c2801f00542b2856b0aba084c2e180c308da003c258800d096e00ac36e83c52736061c19293ff0e5601946f2807a830f0c54272946c8187005425880c317d2193492c88af17b1030e00a821309620034061819b0306066462b8ce71a3e00ac90b8d9c818731dc5e68b1f030e0624623823718f6485c634400f802a0f2c2b585650aba084c258800d096e00ac1e486dd0472003c0618253075a04e49208283031a2f3460180f118d9063636e823500f6066c69140c3818606340c88be4818731dc0ca8bcc801f005411c82130962003425b802b0792119400780c304f6005425884b725d5030e36e865300f601966918c7d032230fa007c015001a15942ae85c300560f241e583bf0dba15ac1d68139297a00e49208019021a040c141800f1f86) (q (ReplayFast.packedGroup 6 0x19c03283ff04fa0e4480d8203037e0564934842b117207ac1db83df251607ec0598199031a15c40448015226a022e19e821a802b036c334801501cd022632980b30016052406786cf01ed01e616c86b300df01446e380ef01d2388c732803f239901960fd806700de0664033806f00f218942e8808b21fe174c9448213031a080c0078065019a15c44fc8485056a00246318088811700041de83bf083e100c0e081bf021a05dc0cc818d03f658c203cc06700de084c13c85c70b9217cc2fa8203001e06640c681fb09ca01e420f95d9012101e627290ff011603342b889f9090a023c15a82a900f1022e0ea8225243e55d4213406f8856080c1c9846b011617c42fa82c7012210a403783b301fe4b2a048c09d0802100c96580db0111022e21581fb08d6080c1c98625251201bc200840301da036c04c92af052e09e4163807880df10ac92c81fb08d600041018393057a10a413c83b307be0b1c15580b3255e083c16c8943078a3682033c61100020c8c3124015820e248a003c015016d000600082cf0356001c11e802d097e118c235806500da19fc18e40078406000423a806f07260e44033800718c63d0c0fd82cf18aa02244a180b904f6473441083c503260b646a740678c2a485c90f957506d1001e000806f07260e4423a82cf035631540038067255e558c0449217054102267a1807924b20ab2033c0070012000403783931e8611d416781ab18aa007442580d524b2019c41081b31fba405411d8de680cf00041c98f4308ea0b3c196806680f32f5c4a181a3043901be000847503f60b3c0d581c104f207c4037861100f200fc148927100f501e6000806f0c2a11d403c81f7004d01e600081ab08ea07040df81512202024409e406f800218942fa81ab08ea06fc0ae81d5004d005606b81b2800301bc16780150002057403c401580de021c0d58015082e02a200ac06f010e0b3c060823f08a206ac04481bb002a00e4096813c81130b3c03780c1010e10aca3d8199117206ac03f800f18aa09a40ad81510a1a15c40548c35226a0b64044808b1e3d030611f8451035609a411e802d097e191c1d081a5125102a60f080c0811739ac0728e2480df04a4101806f0726022c0248391059e06ac09884bf01520a2a098c65510423e7c80382411bb904a6167806f0726022c16c81290262371432a91f508ba0cd2098c1ab059e01bc1c9808b05b204a409881fb06c6038400780ef08ba051432a8067008638820a2c269047a12fc14382950842107c08041319e4a19548fa84bf08ba01b2094c68d03f60d8c03783910726022c16781310842107c196800f035609a418b812909c2069c974851682630a1c196408b828a04c403782cf035611e41c88393074e022a0a2c1ab040604c40378391029e0da4167847907260e9c9828c55028a019a0a7c06f035611e41c8839302620e9c167832c826301bc1c881ab08f20e4c16781a70a220f3c04582d90caa401c80486cb1ff5022e32a820308f248cc4108289200d01be0fd808b035604c401681c106d611e494b95d900de3c62045c1ab026206fc288850b02ba0704134808b06360f1a098c131035606fc0e082cf0caa043409e8047078611e2098c1fb026101be0d581c1037e056c3da83dd02ba003c0a781fb00dd053e0e4826908f2142c28881990116043c0494131835606fc0ad815d038201bc23c851101160b3c0988ac3243e3732037c1ab037e05740e084e3008e022c0a7813100dd053e023911d089d04b69ee8090825725844ac83b5272102460838203283a036c334809105b23c8c73080e903ea370a048c20302561ac4048412b8726080ca0e80db0856084c95a8669005a04aca3d83b51cda3a0c3688e78825743fc1dc83930856084c33483dd005a419c82386d120e642048ee949a820f197432f8a6481230e4c04881b3020e04ac1348c55029e036c164812d017602f435a8b42825b0b3c1c9802d01d617c435384c508c601b2095c08501230e4c2158367025611d41c9842b033209a409583dd21fe0ee48ee83bf0776507406d821311724ad401681c1037e04b48218201012215c426281fb0d4e0c7c0758bcf043a262435a8637171e25943488066825719a41c990390d9e4172083c1b3010a315406d82c922ce099c14740858d6621ea016c2ed0996094c09881fb084e02141ee83930416431c128826d020e01dc1ae846d1c1a11d40c6812b079e10640eb82632c1630343618e99056a100c8e683cd060e1acc7598e3320a63e84016820883af0e4c1ee8d3d283a3a62042c2030262094c04290c7020e1c343528e0c810b109420581fd0d66075c36181fb06ca021c14e80b30362388c6e380ef0016258c0428966853b04c40fd8253084e109420581fd0d6610b40eb86c30d3e0c4c14e870d29461a947f184eb0896117423580350cd24e34311431382ee0dd4a8c86a506260bda216c1531e6e0fb412d87db221e20a40d882d70ff607b494d8670884f0a6c04381ba884b08f41ab875b0e1907f620592b303af04c4129867b071e1c3408390c6835f28fc0f1896680531a4c1ec802882fb080c0be81af08ca0e840eb81fd030a3baa0fec17d035e11940fe83a11f863cd220cc40b06961c720d7cf0d035d064670c8dfd032237e210cc2130431105e16c9178841f0f5c107441587761092209c96f012a) (ReplayFast.packedGroup 6 0x17402f82b51a323b8401d88610622067c12182fc807700ec46194d7042a47c40a3407587be098c070817900ea0bb47e640759f0a11d403a407785b21c346e48475201501d609b840f061600f47f84067a57e09fa02cc2ed062208b42078f1a80af0f7c482404f81de386a025c001001a03e41098653009e012c5508a510c723d242988a9a809f084c10189650ca6026c6c680b301e2380a025c47508ca11b41098653001e084c0c680f904062594000800d047a012c25f83cf1c9a0e848cf810d00460724115857113f20ad454c80dd1479012e07c82030e3a14ac7a3404783b2060c0c48f1c806700cc11c84751ff500ce01a846d08ea011c78f846500fa05e47fa80331fde3a8c2688227009e1f42019c4f1047200d42368475008e3c7c003808703f601f42798fef1d464024268803322ba3edc02c860d0096013c3b180570d86401c19491a104421984802404f80661e743a484450bca17b47bd83e90429012e2799009040613c400083ed08a609f43d4879d088a17942f485e7200e400ca4a850f2015011e04384751fcd00d60d28006804f065c05783ec804306f44ac400783f6001c01a8087037611d43f884e3006a021c0dd87f125320eac33f835d00ee008478194230c3e487c1a88355004e079c18c82a3022d009e01a82030002102c2328274800f11d40008203006a1194003820505de102a003c027040600040da8035010e11d41f6847d08ca11b4358800703ce0e2c0cb84bb0af6011c1c3800107da0e742cd910503861e22023c001032e0fb48169021099e1b544648802800f00d404381bb0002009c101847508ca11b40108199031a003c03e835d00ee102c71880470096001c9cb802d009e1a1435f404f8002171c30f821502da063c12d83f480970fb42b884e5226a065c735852320aa128c82e4047a532486430f86c8806b03e40104027840607ec01382352332324c0008475010e09bc08281dd004200d416b81ec806b08e470d8057008e00d40d99004808f0b8c8024035812a03f408386ef2029009e01080010e1900860138021046a324a010c203000200840fd8465006a0fb40da804726f60b5c9bb863501a6061c89e83e70015011e101802108ca000411c840b12c60b6420d9000806b08e4000840b1e9e3d1427a8eca804f080c01a80210cd2000403a802708ea3d5a013c00108161acc1f6825b221e009c8244035846a09ac13e800100ea0084205819508ca1b0c00080c9012e03ec013c41103d900860d5823f06ae114491d400184720002003c111022a0f8a000c001000e01fc043842b04263f0c010803524d24ad41ef8027001500d6000800700fe0084043842b006a3f0c0d9812b000e021c00086c300fe00841eb8035036619a480b840308460f7c15d4035800e01fc01080872202002c9ee800108563f0c109807f004f446c16682071332267431c80ca804307ec0108001000e01fc043842b1f865464059810507be0ad493486c305b23a6407d846722f10086003807d004e001c03f8087004200b423a8035008e0afc1c1945a808f0f7c0c08422806b00840168007010e10ac1098e25250e4ae413f807b061d00860038001010e00d4010804b0d860b64023404b800e021c2158213256a1954712922d251207aa010c001000e01fc043842b1f86084c01083df24e249a40f881028043104c1578125004240fc08d814107c500d6003800100fe021c2158fc3064600d416c804700960ae4084404b87be34b488640479c4638643678e16806b001c043842b042649a495a83df0caa446c32984750c05009e2368007804e00d40008007009601e40248203008e0b6492540478d860f5c1bb4035800e00043618079009e0d2c0258027001e019c0e28315056a100c0a9814d1c9e34d487b8035053e2b0c02383cd038210841d1406780ce01e61c9812c80cf013c0008027228e080c20c800703f61b0c033819900f20bbc03482b680f3013c1a58007009600040e081b9045201a48bb81770b8e2b0c08a8bc480cf009c027834b054e19541d1404f800e009c00086c3009e0e4c03c818d00ce06e41d1808522ee4e345618401057902160138079031a013c1c982f280f31174025404f831a10aa003c39108560634025839103824ad402381bf021a04f426d823d02b2008c93483df042e0edc45c8203203609f41ff812f09c249040599135067a19a400a804f000d012e01384790002451c02583910e9a116c0f5404b804e11e4000914700f2080c36180850802012c12a90ff04ba07ec8de821901860b642e382112495021600086c3004e11e48a382030cd2021404482d9036637a411d8fde81131b0c3348107202d021633483d7010a0b6480240798002009c101847908560e4c1c8923303f6240c03c8401080619a406d810721060f5c5f582d916fe09c203cc001057a10a41d983df0096194c334814680cf009c1b583a280cb1764a97402780020194101855b0ac207441a5871d004e0e4c1c8890304f2118c0fd846b07ca019c26484eb034e4a3403c80fb1d9e08641eb8233048200749658db680cf172ca4c402783f606fc0008065038220bc101856106961c7401383df220249a421186c3080601e45e083b501d5009e03381c1004e17d472b406780ca15841a58203000202cc0df81c1105e4a2c03380890762194c03d884880cb)))) (q (q (ReplayFast.packedGroup 6 0x103402a840b0146071405d84bf047a0fac066804d058a359c2b8895d04aa10248558c8113f247fc03282fe8147080c20681fb005e00344b280cf02aa028c1b840bf81aa25a2055c20303f6259431b80d50c6a02ac05f94a312d102fe010820301aa103402a840b13621c3411e826103a102ae10181fb12ca18dc4b7820303f6259431d800b01aa18d41f3833112d2080c194802f081a0e5c0fd800d00fe015420580d712b21a6c130836f05d649cc087805b017e02aa06bc20301c246ac06b40e18406257a06bc20303f600bc006838907a20b7c12381ff12b901560fd802f00aa0032026c20303f600bc0068389009a259206ac02f01a9034e12f867080ab0fac1c48906805f080c02a827d005d015610181fb12ca0154069800a80ab080c070800f01ae01544af837f07a224244b340d7840625640fd896512c2021c1b98c4d104a209c41490a30e3e1fec6a5896f07ce0b5c36a80d70d1a0cc2070c20303f625944ac895d173a259a06dd0952966259a051c791014625ba06bc6350cf1035610180d503f60034206815512b2141414c878e81ab03540108203080e07749f58141041a25aa06ac203005f07ec4b2802f07e20c9422a8966805f080c4b0802f12b9034e9bd8966819f080c8a940cd840625ba065c0f9085500461308010818b03e423c409584060f5c04a40c385f60032060c23d0e6902fe13083ca817709841d440b78472566a058c23d280102b600381b881270004546408d84c20f3a03fc1e511bd01f62cd865d1b721d5498a8a3b00fe298200fca8f0f761c8485188290cba445400f839f19762a5a00fc6dd04061ee43fa833b00161c8441487bb0ef6121c882911521621d543ed86b106020e7c1d28a3b14c2102c13e801f038a003454882a514e2073c12b4075862e0c74130844b08ba1aac03e406b88ba01f2034c021047a019426e92c080630bb400081390caa01a417a806b065a00c2035caaf00d301a41ec82ed15360cb431b86ed1eda206a034c699023e0bb432a8001027200c62988eaf01f23ae2013c20300160b4c39640218406009c11a802100ee06bc32e8265031a00c4101802704d2008403b823507ee25aa013c203004209a4013871d07c201a41ff8fc3085101a61348021046a00ee10f8094806309a401080770d6614ac08c402784ca06347a7803b0043080c11a824f04060084334823501b6009c0d9824d031a3a1a013c203004219a411a80db006202ec32f8e4b040600c432f8235004e0fb2018c021075e008406e8a648043080c1348069081615941fe80210062258c77e80750f1e482c005896100aa01aa03ac20304d24d642054031840601d416d802101ba09a42058efd00d22a0c05685652b5600c41e8805514e901d60d48021840608d41f6825b0042009e0f480bd07fa4bd40fd8a8c8043080c1348069046a0fb41fe82390816258ca59882d0e4a009c15881410042001c0df838f00d5009e10181cd04d201a411a83ed12c652cc416872507fa102c013802d00d720f44af406984ca080c0fd800d031a08d414982692862102a011c12300ea06140c18dd6802308f40168269097e003c04980b1016e01a42b881fb00460044118806a804704348ab8023011a0ad2034c0b7012602c401681c52606455c0348203066a44740fd91cb017e48b423c40bf88d602fa05bc203012602c41348287097e0f3c18b80b70392071c5ef802300d601a491a8611017f23fc39c40b7801e0f7411e85710922031420f8305020102c6099844b079d024e00784bf04d20f7411e838d07fe0b84049910316a204cc06240938392024a057c4c109b61afc30884788153003c19b83a10c3a12fc13491d507ba08f422c81fb08ba0a6c18e8133246a0c2401183ff0392040204dc17d1e5902662728165098600d601a94bc812f080c4b44095812a01dc0008142812b00040b886c300ee3bdc23a84710275016602c8a368123080c9cd816e811f102411a81c5056632541d983c90201022689a8570810f080c92a4085840608f425f928480ff02e4192407d85d20e2a03cc23503b501de00082d480eb3be423a8ee11afe090411d8ed525163b62033ca070cba06ba02dc4c306f9016608f89b280971a4c89692c701c5009e1018001004d00ee000852b05a900de04e832d12850016002825507be0d0c69a4029805200040068037264a298c01d94ff147900ee2cf85fa806f00040068a730702084c01b8161154100a6000800d02fe29cc18a8359154200dc0149101153a298c0b48759150100de07082d900e201dc01b8d85007605fc15a8dbf03e2010453191ef288500ee329807b1b8100de03b82d9006e194c01d809b202500ee07081790076517c02595630ca60c540b4834d1f861acc02bc07b1bc5012e0708179016200eca2f803d00b613bc05c804b062a0504ab08243079e0644209810905ba0aba025c0e102fe37f41ca82ca80770ad40bf804a806f05e4070807705b200ec03a805700fa0ad402c80370616346403c405987be098c17b806702fe016203ec05b188a13bc17b405782f2038403e805b28be3114277803d00ae09fc95c8165265e0cb4758407d82f20e641b182b5001e08bc070846508e601e442583492492074a03cc4752352397c0f180be80eb05e4070955f00b60ad40bf84751e3d00ee0bc80e100ee0b6403a955f00b6) (q (ReplayFast.packedGroup 6 0x7ec00181fb003e013c36e81c5047a12fc043824502f201549f5801d001a4524a518495244e021200ec04f07124fac02a81790736013c9f586dd038a007c11e84bf010e09140be801d08d608040c59438809f00040278a3a80a712fc11e8053066e0d1419f810080a70d1c1a0810080a31c3408b404b80a21acc078401f83f6012c001ca8d151e007c001404b8712015402583f11a0e03443c7404b8a620e2402a804b1a0e1e3c84a936d01e2090c78e404f87120154683878f212a0004173401d8fe20eac0ba845b06d500360068d948003013c00e8001012e0ff497982d503f6024a027c0df0001007604d80cf0001003607c8d888003013c00680011381003600e81b1003a003404d86e3001618e479081fb0ca5007600e89c10002013e0508a8f001a0fbc371804e803b0034371809b003a2a3c1f7804f83f604aa00ec09b009e026c46f8a83091600740268f1e801b2aa4006805300022704005809b019a0d3c532405380a6028402740538016029455280a128d63bf45418a8f1382014c0d640a5814a2a3c05083891a0e1e3c84a909b0b3e047ca539369154605043588531048601c41028d88814b028454789c107de167c0528a8306e61ad49df8d06814b002c027825500a6101453a8879229d013e0668a64801b003402740a18396048a027ca8f014a1e4c3fd80b303f618ec54c400d8002098c006804f04262a8c4e0809b04ee14c455281fb048602540968e2c809f00045db8a27009e026c13b85311e3a090c077400d83f60004131800d013602841098095025a51ac46f8c15154a088c54140a184c602843298f14825f041c043407d8d060dba001c07d0005007e00f8002806300c40014085a2a2000a010c021010900a6014800280cf080c033406f8006080c03740158006080c00a4079840601e2061c0c3000504b60ce800282570b04001412984060eb2093c2f10005010e1018042824b080c0fc412386c2000a090c14b0005047e101835e82030084080411d8406107208dc2030595046610182be822f00841534111840613ba087c2030615029605280028213080ca2f404184060102083c3630005040e1018f1081ff080ca8c40fd840654d207dc021209503de101947c81eb080c67840f384063f0a078c203081503be101871c81db080c12440eb80420d2a039c20300e503a6101811c81cf212400140e58e32000a071c0e70005038610195a681bb080c3bf40db84064e6a06cc2032abd035e101956081ab0084a2b40d38406509a067c0dd00050336a0d8002817f008444a40bd840600848df40b58406008468840b3a64e000a058c02121c102ae10191cc81470084135409b83c6000a040c2030101025e05e8002812b080c059407180e2000a047c0ef0005022610180d8810f00842b8407f81ea000a03ac0f3000501ae074800280ab07bc001404f85a6000a026c2d90005012e16d8002806700840e8402f8406008489780888037000c16c8032802f000c0278dbe8007080c4b38203000607ec4b2801b0c6e42c441487fb00a9000e10189590406000c0fd8001001a005c295896b0a62259415a93eb017225a405a926712cd005e1018003002e084c4b78203000607ec4b28637000200344b3865d005e4ad4043896106f2034a017c203000607ec4b3859b0cba25942bf8637000200340b3895f1c6e0e14349804b12b24c2cb02401b8406000c00b821312dd005e01081fb00060004006801b069600bc95a8017009a14c468e9062809b008410182a712d1005e0108203009a07ec001801b0696000401792b512c21ad400683dd20d60e8c2958463002e25aa026c021040607ec001801b06960004153802f256a258435a800d12ca2f4ca3d8de320d618dc026401b80420a9c001801b07fe0af40108003054e006c95a802f8042080c153802f0005006e10182430a3e07ec0018001001a025418a83590282006a001c2030006258a02ac65d0ce1013629889b0805f00040934003840602fc122820303f600bc006800312d600fe1f889f68007008425f800308ae144c35e804c80070a1c206870d009a4fac010804d0dba12fc11e802f081a0a1c01f857103920154911800280ab0c5c17f831d220601aa001c20303f62594001863b0242002a01fc021040608f4206802f03f60554143804d0dba12fc006838912ca15bc02a94a300ea1bc4139863127fa08ac03f816b2206224401f832b0506002c31d82c31eb101fe010870723e6026a02ac4bf0c5602c491181de809b02d419480ab009a028c06780550d823f8c66340558042080c194840d00aa102c04b804d03f600bc25f80cf01aa061c03f86dd038a15c42e884850012023c046831d0d4a1aaa047c02104060ca420680550816013404b807f03f600bc0068261097e061c36e81c50ae217444fc80cf08ae144c8898809011e06cc30880cc81ab008425f82610e0e50ac28a40cf8042080c20680550816013404b80a300fe07ec017800d04c212fc1f381c5030e09642ec85d3061a1a6c18b86dd049604d46978409036644640c5846b019b11b47a8905d0336376a03fc20303f600bc006807f12b1028e005820303f60fac017800d0712068406d878e812f080c05f404d83f600bc0068389009a028c1ea9471012d028e10180d51361013610183eb0146002c168804d12dd028e010820303f6) (ReplayFast.packedGroup 6 0xf740144009800a004c0018243007500160018009002605e4002800b013e07ec0818171028203ac083800f001a004407180dd0d760fea008c001020e004c0058179018628e452380e705ba02ec520400d8002000c004801302f20014005809f03f6040c0758023023500160fd800301d60034018800507ba0f7c04a8028800b003c00180eb0012002c04f8011000a0054011803f0215005600182b5038a004c0bc828100820f0403940058006004420184290332003c15a81c501d6002c004809f02ea004c0bc8653256e3e544cd92270162001403983c1050a20441754005800a24e2008c00f0006100c15a81c501d6004c04a80bd01fe0fec02092b71f2a266c43982ea801b000c15a81c501d6002c004809f02ea08f4019800f0842004400a835b001a021a00ac23d0006100c00981790ad212fc05f4011801e08f4001840301aa0714009800b02f2004448080bf1a0a4b9c65740138012002c00183ff002600541ef824502ea027c007833f0032071415a815f003900660fd800b0012004c00a8003048a05d404f833f047a003c01983df07fe041c1e680d301ca14ac02980f2802b004c11e800307fe002400582bd002a0914019809f0842003c1a681fb020e025432980530046246408e40158012002c00a80028027000c004800b00260056065817480270064001801306b2005432a93eb07fe035418a800b069200dc004800b02f20124108938b255e171c00f8eb5004e06dc801401fa296031200cc0150006004c1ac93eb07fe035418a815f056a07140bc83df08460d246488019005600761e68f3b01ee03ea00cc6550006002c01b4015a56a000a009c003256a000452080130012002c038804d1add004e00080248013000400180130012002c0bc8015048607ec00c8a4101da14c40938021256a46c200cc2430016000c00880a8802b000c0048013256a00ea009c179027200640fd800f097e08f4097801902f204e400784bf047a004c0048003001607ec094802f002a10040454019803a03cc295807100320914026801e8043011c00fc00b1b790026001801d0426002c0bc81c5056a0c54031810d003e04e4355824503f60024007806901120bfc060832f01e63cec01c86b3004100e622d80ae803f000c18a8179021a0ad4031801f00060c5415a8063066600740058179002207ec8cd8009008a02240b180030426194c19c80238ca6002c03d80e68043194c02b401fa56a05ca00ec01d02f2045c09c401d822e007400f8003071a05e4a579169062a00ea00fc17900060f74a12801d022e52bc71493dd05f200ea00ec11700060f740bc94af003a007ca12886122ad007e0bc94af00060f741c691f922ad0076121800b004500660bc81388017000c00c800b02f2036c00e82450042024400f94bd003a0064706401f807600f4234805f01c100760bc80db00060064005801f003a00e4303803b2882090c10240398002002c0018019013a007c0bc80a7007211dc12180911dea3d4c0bd8eb0803b000400580030032027400f801d009e11dc02880a7009a401a028c01f003a002c00c803d0005013e00c8003001600e401ec607007500e60008003001629042988019013a05e401c401d8002000c00f800b148214c400c809d02f2090c00e8039814e0164757401d8002002c001801f0032181c1ee8243148214c404e8d1d0072184c17286c1222607ec00e40399a3a002c0bc80db2882090c040806107b6185c0fd80010016290429880030032027400e401f8002002c520853102f2000c00c809d01ea03a401c8111021e0184234803b048614640fd83db07e6347400ecf95010500660bc80190486036c010946d02f200641218021003e0074001803d227e17fc1bd947a807b0064121804e803b05e400c82430006007c010801c8033007c01e832100320914027c0eb000500f6001801f0d8619fc00581792486024423440198006007c361867f003a006492184688033000c00f801d07ba1b0c1ff867f001605e40b7832700ba0d4c637834d0032071c1288caf233a084c20a401da7d2007200fc00b02f2007c048803d0006002c00f803b0bb619540c38213014500f6005801f007a091411e84650146000c01d85db02f2084c0798ac300ca03243328067051900f6122800b02f205bc637846d00b5007e00f84650669007e00f8243040a002c121817907f21194036401f80060ffc00f908f0ca9007e1218003052e084c2fb846500da1a0443086ac803b195494983e1042604fa005c17900060ad4084803d01b60c54074800b05da0d640fd8031003e091400e8165222e11d407792b90a56020a005c1fb0016013c001840301aa0c540bc8245004203a406c837b01ad013e0058003062a0d640bc8245004203a40778e0d08ea14ac19083028053000c1ac86550ca6013a005c003056a04141ac8179021200a4329800b0caa013e46d8119065a38d2005c003056a04140bc831501d2042420180d501b200a41bd89010486002a01fc00306b201ea005c00306f60d6432982b50172002c01a8531018d00d654d8a8524ce2a8a014c00900060ad40148163024900a6001835914fa00a431b8a77065a02cc85283d2803f091411e8099006a1aa4260837c803b02341b6845f0669003603289f88007007c02881fb001a03c401f8002801b007c12281790042))) (q (ReplayFast.packedGroup 3 0x5403c8000800f005400380028033004c07e8017800a000c67d8000802b001400181570001004e002800327ca0002002c0050022005410f80130e1a1b0c078800d009a000c0fd80110002006c7ff806f1b8e148c056806b011e053401a8e651c4600b402180ab012a059403e80f6802b001400886c30095004e00280110d8603c4359804d203d0046001827d0001003611c800280170714000400380060b52000c00100160fc40908a3e801700140008a3a8013005c03f80751aa5001603b80038006002418a801302f2100c06a8005048605cc08981151a0a09141ac81c5001e03e40ca81fb006203fc05a8101264a) (q (ReplayFast.packedGroup 2 0x1c0078008801b004468e4005801a005428c8004800701340018f0a800308dc000400b809a001c6c24001809a00041164003802200140068017277100060008003000e005405b400180360064000800b0279003e000801303f602aa005c0190026003c00a8005001600040f9401b802a000c00680ac8003) (ReplayFast.packedGroup 0 0x100060012000c4630001000e0068001800e002c0008002800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36630 : (runProg 6 (evenMask 217) (s36630,get4 s36630 0) p36630).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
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
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h20 h56 h60 h63 h64 h78 h80 h88 h100 h103 h104 h120 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u60 (R u56 (R u20 Z2646 20) 56) 60)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s36630 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R (R Z7672 u64 64) u88 88),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4985,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1581 93),(R Z6042 u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2558 113),(R (R Z6940 u52 52) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4142 u14 14) u78 78),Z7849,(R Z188 u84 84)⟩,⟨(R Z1145 u88 88),(R (R Z5129 u14 14) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z1906 109),(R Z6336 u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2927 113),(R Z7160 u52 52),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u104 Z383 104),Z4402,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1335,(R Z5286 u103 103),Z1335,Z1335⟩,⟨Z2212,Z6550,Z2212,Z2212⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7400 u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z569,Z4804,Z569,Z569⟩,⟨(R u20 Z1427 20),Z5645,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2356 109),(R Z6779 u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3574,(R Z7509 u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,(R Z7691 u52 52),(R u65 Z32 65)⟩,⟨Z962,(R Z5029 u103 103),Z962,Z962⟩,⟨Z1645,Z6130,Z1645,Z1645⟩,⟨(R u113 Z2617 113),(R Z6979 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z277,(R (R Z4164 u14 14) u78 78),Z277,Z277⟩,⟨Z1187,(R (R Z5163 u14 14) u78 78),Z1187,Z1187⟩,⟨Z1989,Z6384,Z1989,Z1989⟩,⟨Z2989,Z7223,Z2989,Z2989⟩⟩,⟨⟨(R Z482 u14 14),Z4519,(R Z482 u14 14),(R Z482 u14 14)⟩,⟨Z1356,Z5443,Z1356,Z1356⟩,⟨Z2243,Z6634,Z2243,Z2243⟩,⟨Z3335,(R (R Z7429 u80 80) u88 88),Z3335,Z3335⟩⟩,⟨⟨Z590,(R Z4841 u103 103),Z590,Z590⟩,⟨(R u29 Z1469 29),Z5719,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2409 109),Z6801,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3637,(R Z7555 u52 52),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4006,Z7723,(R u65 Z67 65)⟩,⟨(R u20 Z1001 20),(R (R Z5066 u14 14) u78 78),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1734 u36 36),Z6224,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2769,Z7066,Z2769,Z2769⟩⟩,⟨⟨Z320,Z4208,Z320,Z320⟩,⟨(R u56 (R u20 Z1208 20) 56),Z5216,(R u56 (R u20 Z1208 20) 56),(R u56 (R u20 Z1208 20) 56)⟩,⟨(R u109 Z2115 109),Z6434,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7298 u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z512,Z4668,Z512,Z512⟩,⟨Z1390,Z5523,Z1390,Z1390⟩,⟨(R u100 Z2277 100),Z6680,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3395,(R (R Z7455 u52 52) u80 80),Z3395,Z3395⟩⟩,⟨⟨(R Z617 u80 80),(R (R (R Z4913 u14 14) u78 78) u103 103),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1493 93),Z5954,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u104 Z2478 104),(R Z6824 u88 88),(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨Z3688,(R Z7582 u52 52),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4076,(R Z7821 u52 52),(R u65 Z118 65)⟩,⟨Z1091,(R (R Z5104 u14 14) u78 78),Z1091,Z1091⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z6292 u64 64),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u56 Z2797 56),(R Z7114 u88 88),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z353,Z4318,Z353,Z353⟩,⟨(R u93 Z1281 93),Z5247,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2180,(R Z6488 u88 88),Z2180,Z2180⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7342 u64 64) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z551,(R (R Z4756 u14 14) u78 78),Z551,Z551⟩,⟨Z1411,Z5566,Z1411,Z1411⟩,⟨(R u109 Z2318 109),Z6741,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3498,(R (R Z7487 u64 64) u80 80),Z3498,Z3498⟩⟩,⟨⟨Z776,Z4957,Z776,Z776⟩,⟨(R u93 Z1530 93),Z5996,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2519 113),Z6874,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3759,(R Z7629 u64 64),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R (R Z7676 u52 52) u88 88),(R u65 Z20 65)⟩,⟨Z908,Z4995,Z908,Z908⟩,⟨(R u93 Z1593 93),(R Z6054 u88 88),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2588 49),(R (R Z6945 u64 64) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4146 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1154,(R (R Z5133 u14 14) u78 78),Z1154,Z1154⟩,⟨Z1943,Z6350,Z1943,Z1943⟩,⟨(R u113 Z2939 113),Z7170,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4438 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1343,Z5296,Z1343,Z1343⟩,⟨Z2229,(R Z6566 u64 64),Z2229,Z2229⟩,⟨Z3306,(R (R Z7410 u64 64) u80 80),Z3306,Z3306⟩⟩,⟨⟨Z574,Z4811,Z574,Z574⟩,⟨(R u60 Z1432 60),Z5657,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2361 109),(R Z6786 u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3591,Z7517,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3884,Z7702,(R u1 Z37 1)⟩,⟨(R Z983 u84 84),Z5036,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6156,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2708 113),(R Z7016 u52 52),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z289,(R (R Z4169 u14 14) u78 78),Z289,Z289⟩,⟨(R Z1195 u88 88),(R (R (R Z5170 u14 14) u78 78) u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2000 u40 40),Z6396,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R Z2994 u124 124),Z7243,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z489,(R Z4524 u103 103),Z489,Z489⟩,⟨Z1360,(R Z5456 u103 103),Z1360,Z1360⟩,⟨Z2249,(R Z6652 u64 64),Z2249,Z2249⟩,⟨Z3351,(R (R (R Z7433 u64 64) u80 80) u88 88),Z3351,Z3351⟩⟩,⟨⟨Z595,(R Z4868 u103 103),Z595,Z595⟩,⟨(R u29 Z1475 29),(R Z5730 u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2435,(R Z6806 u88 88),Z2435,Z2435⟩,⟨Z3644,Z7559,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4020 u103 103),(R Z7729 u64 64),(R u65 Z71 65)⟩,⟨(R (R u20 Z1014 20) u52 52),(R (R Z5088 u14 14) u78 78),(R (R u20 Z1014 20) u52 52),(R (R u20 Z1014 20) u52 52)⟩,⟨(R u100 Z1749 100),Z6238,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2779,(R Z7077 u80 80),Z2779,Z2779⟩⟩,⟨⟨Z329,Z4220,Z329,Z329⟩,⟨(R u20 Z1212 20),Z5224,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2133,(R Z6450 u88 88),Z2133,Z2133⟩,⟨(R Z3051 u127 127),(R Z7305 u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z531,Z4736,Z531,Z531⟩,⟨Z1394,Z5533,Z1394,Z1394⟩,⟨(R u100 Z2286 100),(R Z6709 u64 64),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3413,(R Z7469 u80 80),Z3413,Z3413⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4919 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1497 93),Z5966,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2507 113),(R (R Z6828 u64 64) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3716,(R Z7587 u64 64),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4099,(R Z7829 u64 64),(R u65 Z128 65)⟩,⟨Z1108,(R (R Z5109 u14 14) u78 78),Z1108,Z1108⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z6300 u80 80),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z7121,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z358,Z4336,Z358,Z358⟩,⟨(R u93 Z1293 93),Z5256,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2185,(R Z6510 u52 52),Z2185,Z2185⟩,⟨(R (R Z3181 u61 61) u64 64),Z7351,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z557,(R (R Z4761 u14 14) u78 78),Z557,Z557⟩,⟨(R u20 Z1415 20),Z5587,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2322 109),Z6745,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3512,Z7496,Z3512,Z3512⟩⟩,⟨⟨Z785,Z4961,Z785,Z785⟩,⟨Z1553,(R Z6008 u52 52),Z1553,Z1553⟩,⟨(R u49 Z2530 49),Z6879,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3763,(R Z7638 u88 88),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,(R Z7680 u88 88),(R u65 Z24 65)⟩,⟨(R Z931 u84 84),(R Z5004 u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1623,Z6084,Z1623,Z1623⟩,⟨(R u113 Z2603 113),Z6952,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z244,(R (R Z4155 u14 14) u78 78),Z244,Z244⟩,⟨Z1167,(R (R Z5141 u14 14) u78 78),Z1167,Z1167⟩,⟨(R u104 Z1951 104),Z6358,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u60 Z2958 60),(R (R Z7190 u80 80) u88 88),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u65 Z441 65),Z4450,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1347,(R Z5423 u103 103),Z1347,Z1347⟩,⟨Z2235,Z6582,Z2235,Z2235⟩,⟨(R (R Z3314 u120 120) u127 127),(R (R Z7417 u52 52) u80 80),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨Z578,Z4817,Z578,Z578⟩,⟨Z1445,Z5674,Z1445,Z1445⟩,⟨(R u45 Z2384 45),(R Z6790 u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3615,Z7532,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3979 u14 14) u78 78),Z7715,(R u1 Z42 1)⟩,⟨Z988,Z5045,Z988,Z988⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6182,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2726 113),(R Z7024 u52 52),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z296,(R (R Z4182 u14 14) u78 78),Z296,Z296⟩,⟨(R Z1199 u88 88),(R (R Z5178 u14 14) u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u104 (R u100 Z2067 100) 104),Z6406,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨Z2999,(R Z7280 u52 52),Z2999,Z2999⟩⟩,⟨⟨Z501,(R Z4592 u103 103),Z501,Z501⟩,⟨Z1380,(R Z5483 u103 103),Z1380,Z1380⟩,⟨(R u60 Z2258 60),(R Z6662 u52 52),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3372,(R Z7441 u80 80),Z3372,Z3372⟩⟩,⟨⟨Z606,Z4887,Z606,Z606⟩,⟨(R u93 Z1485 93),(R Z5794 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2458 u64 64),Z6813,(R Z2458 u64 64),(R Z2458 u64 64)⟩,⟨Z3671,(R Z7566 u64 64),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4050 u14 14) u78 78),(R Z7756 u52 52),(R u1 Z92 1)⟩,⟨(R u29 Z1056 29),(R (R Z5093 u14 14) u78 78),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1765,Z6250,Z1765,Z1765⟩,⟨(R Z2783 u120 120),Z7082,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z340,Z4228,Z340,Z340⟩,⟨(R u56 Z1216 56),Z5230,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2151,(R Z6466 u88 88),Z2151,Z2151⟩,⟨(R u60 Z3068 60),Z7313,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z542,Z4742,Z542,Z542⟩,⟨Z1401,Z5537,Z1401,Z1401⟩,⟨(R u45 Z2299 45),Z6724,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3460,(R (R Z7475 u52 52) u80 80),Z3460,Z3460⟩⟩,⟨⟨Z748,Z4926,Z748,Z748⟩,⟨(R u29 Z1501 29),Z5976,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2511 113),(R Z6838 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3726,Z7616,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4124 u14 14) u78 78),(R (R Z7836 u52 52) u64 64),(R u20 Z158 20)⟩,⟨Z1119,(R (R Z5116 u14 14) u78 78),Z1119,Z1119⟩,⟨(R u104 (R u100 Z1861 100) 104),(R Z6308 u80 80),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R (R u56 (R (R Z2861 u40 40) u52 52) 56) u64 64),Z7126,(R (R u56 (R (R Z2861 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2861 u40 40) u52 52) 56) u64 64)⟩⟩,⟨⟨Z365,Z4346,Z365,Z365⟩,⟨Z1321,Z5263,Z1321,Z1321⟩,⟨Z2189,Z6524,Z2189,Z2189⟩,⟨Z3197,Z7379,Z3197,Z3197⟩⟩,⟨⟨Z561,Z4769,Z561,Z561⟩,⟨Z1419,Z5603,Z1419,Z1419⟩,⟨(R u109 Z2328 109),Z6753,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3536,(R Z7500 u64 64),Z3536,Z3536⟩⟩,⟨⟨Z795,(R Z4971 u103 103),Z795,Z795⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6016,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2550 113),Z6887,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3774,(R (R Z7651 u64 64) u88 88),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3876,(R (R Z7684 u64 64) u88 88),(R u65 Z28 65)⟩,⟨Z936,Z5010,Z936,Z936⟩,⟨(R Z1630 u64 64),(R Z6110 u80 80),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u113 Z2613 113),(R Z6975 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z269 u14 14),(R (R (R Z4160 u14 14) u78 78) u103 103),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1172,(R (R (R Z5157 u14 14) u78 78) u103 103),Z1172,Z1172⟩,⟨(R u104 Z1963 104),Z6376,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2965,(R Z7200 u80 80),Z2965,Z2965⟩⟩,⟨⟨Z455,Z4490,Z455,Z455⟩,⟨Z1352,Z5434,Z1352,Z1352⟩,⟨Z2239,Z6596,Z2239,Z2239⟩,⟨Z3318,(R (R Z7423 u80 80) u88 88),Z3318,Z3318⟩⟩,⟨⟨Z582,(R Z4830 u103 103),Z582,Z582⟩,⟨(R (R Z1463 u84 84) u124 124),Z5693,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 Z2395 45),(R Z6794 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3620,Z7547,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3992,(R Z7719 u52 52),(R u65 Z63 65)⟩,⟨(R u20 Z994 20),(R (R Z5061 u14 14) u78 78),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6210 u52 52),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u56 Z2749 56),(R Z7035 u64 64),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z300,Z4196,Z300,Z300⟩,⟨Z1204,Z5210,Z1204,Z1204⟩,⟨(R (R u104 (R Z2080 u103 103) 104) u120 120),Z6422,(R (R u104 (R Z2080 u103 103) 104) u120 120),(R (R u104 (R Z2080 u103 103) 104) u120 120)⟩,⟨(R u63 Z3018 63),(R Z7291 u64 64),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4628 u103 103),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1385,Z5509,Z1385,Z1385⟩,⟨(R u100 Z2270 100),(R (R Z6672 u52 52) u64 64),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3378,(R Z7449 u80 80),Z3378,Z3378⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4908 u14 14) u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1489 93),(R Z5823 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u104 Z2466 104),(R Z6817 u64 64),(R u104 Z2466 104),(R u104 Z2466 104)⟩,⟨Z3680,(R Z7574 u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4064,(R Z7785 u52 52),(R u1 Z104 1)⟩,⟨(R u93 Z1077 93),(R (R Z5097 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u100 Z1800 100),(R Z6270 u52 52),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u63 (R u56 Z2789 56) 63),(R Z7101 u52 52),(R u63 (R u56 Z2789 56) 63),(R u63 (R u56 Z2789 56) 63)⟩⟩,⟨⟨(R Z349 u103 103),Z4247,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u56 (R u20 Z1220 20) 56),Z5240,(R u56 (R u20 Z1220 20) 56),(R u56 (R u20 Z1220 20) 56)⟩,⟨Z2170,(R Z6474 u88 88),Z2170,Z2170⟩,⟨(R (R u60 (R Z3077 u52 52) 60) u64 64),(R Z7331 u64 64),(R (R u60 (R Z3077 u52 52) 60) u64 64),(R (R u60 (R Z3077 u52 52) 60) u64 64)⟩⟩,⟨⟨Z546,(R (R Z4751 u14 14) u78 78),Z546,Z546⟩,⟨Z1407,(R Z5559 u103 103),Z1407,Z1407⟩,⟨(R u109 Z2313 109),(R Z6733 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3467,(R Z7479 u80 80),Z3467,Z3467⟩⟩,⟨⟨(R Z771 u80 80),Z4931,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1507 29),(R Z5984 u88 88),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2515 113),(R Z6869 u52 52),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3738,(R (R Z7622 u52 52) u64 64),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z178,(R (R Z4135 u14 14) u78 78),(R (R Z7841 u52 52) u64 64),Z178⟩,⟨Z1140,(R (R Z5121 u14 14) u78 78),Z1140,Z1140⟩,⟨(R u100 Z1868 100),(R (R Z6326 u52 52) u80 80),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R (R u56 (R (R Z2866 u40 40) u52 52) 56) u64 64),Z7154,(R (R u56 (R (R Z2866 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2866 u40 40) u52 52) 56) u64 64)⟩⟩,⟨⟨(R Z377 u40 40),Z4370,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1328,Z5279,Z1328,Z1328⟩,⟨Z2203,Z6536,Z2203,Z2203⟩,⟨Z3207,(R (R Z7387 u52 52) u64 64),Z3207,Z3207⟩⟩,⟨⟨Z565,Z4782,Z565,Z565⟩,⟨(R u60 Z1423 60),Z5623,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2332 45),Z6772,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3563,(R Z7505 u88 88),Z3563,Z3563⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4979,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1567 29),Z6024,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2554 113),(R Z6905 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3828,(R (R Z7659 u64 64) u88 88),Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3858,(R (R Z7673 u52 52) u88 88),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4986,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1582 93),(R Z6044 u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2574,(R Z6941 u80 80),Z2574,Z2574⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4143 u14 14) u78 78),(R Z7851 u64 64),(R u1 Z195 1)⟩,⟨Z1146,(R (R (R Z5130 u14 14) u78 78) u103 103),Z1146,Z1146⟩,⟨(R u109 Z1917 109),(R Z6342 u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2928 113),Z7167,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u104 Z386 104),Z4414,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1336,(R Z5287 u103 103),Z1336,Z1336⟩,⟨Z2219,Z6552,Z2219,Z2219⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7405 u52 52) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z570,(R Z4805 u103 103),Z570,Z570⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5654,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u109 Z2357 109),(R Z6780 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3575,(R Z7510 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,Z7693,(R u65 Z34 65)⟩,⟨Z979,(R Z5030 u103 103),Z979,Z979⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6146 u52 52),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2626,(R Z6980 u88 88),Z2626,Z2626⟩⟩,⟨⟨Z283,(R (R Z4166 u14 14) u78 78),Z283,Z283⟩,⟨Z1190,(R (R (R Z5165 u14 14) u78 78) u103 103),Z1190,Z1190⟩,⟨Z1996,Z6386,Z1996,Z1996⟩,⟨Z2990,(R (R Z7232 u52 52) u88 88),Z2990,Z2990⟩⟩,⟨⟨Z483,Z4520,Z483,Z483⟩,⟨Z1357,(R Z5446 u103 103),Z1357,Z1357⟩,⟨(R u60 Z2245 60),Z6636,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3337,(R (R Z7430 u80 80) u88 88),Z3337,Z3337⟩⟩,⟨⟨Z591,(R Z4851 u103 103),Z591,Z591⟩,⟨(R u29 Z1470 29),(R Z5725 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2412 109),Z6803,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3639,(R (R Z7556 u52 52) u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4008,Z7724,(R u65 Z68 65)⟩,⟨(R u20 Z1003 20),(R (R Z5067 u14 14) u78 78),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1735 u36 36),(R Z6230 u64 64),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2770,(R Z7069 u80 80),Z2770,Z2770⟩⟩,⟨⟨Z321,Z4210,Z321,Z321⟩,⟨Z1209,Z5217,Z1209,Z1209⟩,⟨(R u109 Z2116 109),Z6444,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7300 u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z518,Z4688,Z518,Z518⟩,⟨Z1391,(R Z5524 u103 103),Z1391,Z1391⟩,⟨(R u100 Z2279 100),Z6682,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3397,(R Z7459 u80 80),Z3397,Z3397⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4914 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1494 93),Z5958,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2484 u80 80),(R Z6825 u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3707,Z7583,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4088,(R (R Z7822 u52 52) u64 64),(R u65 Z125 65)⟩,⟨Z1095,(R (R Z5106 u14 14) u78 78),Z1095,Z1095⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z6294 u80 80),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u63 Z2807 63),(R Z7115 u88 88),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z354,Z4322,Z354,Z354⟩,⟨(R u93 Z1286 93),Z5249,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2182,(R (R Z6490 u64 64) u88 88),Z2182,Z2182⟩,⟨Z3158,Z7344,Z3158,Z3158⟩⟩,⟨⟨Z554,(R (R Z4757 u14 14) u78 78),Z554,Z554⟩,⟨Z1412,Z5567,Z1412,Z1412⟩,⟨(R u109 Z2319 109),(R Z6742 u52 52),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3500,Z7490,Z3500,Z3500⟩⟩,⟨⟨Z782,(R Z4958 u103 103),Z782,Z782⟩,⟨(R u93 Z1531 93),Z6002,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2521 113),Z6876,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3760,Z7630,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R (R (R Z7677 u52 52) u64 64) u88 88),(R u65 Z21 65)⟩,⟨Z926,Z4997,Z926,Z926⟩,⟨(R Z1604 u127 127),(R Z6078 u52 52),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2589 49),Z6946,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4147 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1155,(R (R Z5136 u14 14) u78 78),Z1155,Z1155⟩,⟨(R Z1945 u40 40),Z6352,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2942,(R Z7173 u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u1 Z421 1),Z4444,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1344,Z5305,Z1344,Z1344⟩,⟨Z2230,(R Z6568 u64 64),Z2230,Z2230⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R Z7411 u80 80) u88 88),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z575,Z4813,Z575,Z575⟩,⟨(R u60 (R u20 Z1433 20) 60),Z5658,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u109 Z2363 109),(R (R Z6787 u52 52) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3596,Z7519,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,Z7703,(R u1 Z39 1)⟩,⟨(R Z984 u84 84),Z5037,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6166 u64 64),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2713 113),Z7017,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z292,(R (R Z4170 u14 14) u78 78),Z292,Z292⟩,⟨(R Z1196 u88 88),(R (R Z5172 u14 14) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2001 u40 40),(R Z6400 u64 64),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2995 u124 124),Z7246,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z495,Z4536,Z495,Z495⟩,⟨Z1370,Z5459,Z1370,Z1370⟩,⟨(R u60 Z2252 60),(R Z6654 u52 52),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3352,(R Z7435 u80 80),Z3352,Z3352⟩⟩,⟨⟨Z599,Z4871,Z599,Z599⟩,⟨(R u29 Z1477 29),Z5736,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2448,Z6807,Z2448,Z2448⟩,⟨Z3645,(R Z7560 u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4024,Z7730,(R u1 Z89 1)⟩,⟨(R (R u20 Z1015 20) u52 52),(R (R Z5089 u14 14) u78 78),(R (R u20 Z1015 20) u52 52),(R (R u20 Z1015 20) u52 52)⟩,⟨(R u100 Z1753 100),Z6240,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2780,(R Z7078 u80 80),Z2780,Z2780⟩⟩,⟨⟨Z331,(R Z4222 u103 103),Z331,Z331⟩,⟨(R u20 Z1213 20),Z5226,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2136,(R Z6454 u88 88),Z2136,Z2136⟩,⟨(R u60 Z3055 60),(R (R Z7306 u64 64) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z533,Z4737,Z533,Z533⟩,⟨Z1395,(R Z5534 u103 103),Z1395,Z1395⟩,⟨(R Z2291 u124 124),(R Z6712 u64 64),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3417,(R Z7470 u80 80),Z3417,Z3417⟩⟩,⟨⟨Z724,Z4922,Z724,Z724⟩,⟨(R u93 Z1498 93),(R Z5970 u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2508 113),Z6832,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3718,Z7603,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4100,(R Z7832 u64 64),(R u65 Z129 65)⟩,⟨Z1111,(R (R Z5110 u14 14) u78 78),Z1111,Z1111⟩,⟨(R u104 (R u100 Z1856 100) 104),(R (R Z6302 u80 80) u88 88),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z7122 u52 52),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z359,(R Z4338 u103 103),Z359,Z359⟩,⟨Z1304,Z5259,Z1304,Z1304⟩,⟨Z2186,(R Z6512 u52 52),Z2186,Z2186⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7352 u64 64),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z558,(R (R Z4762 u14 14) u78 78),Z558,Z558⟩,⟨Z1416,Z5593,Z1416,Z1416⟩,⟨(R u109 Z2323 109),Z6748,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3528,Z7497,Z3528,Z3528⟩⟩,⟨⟨Z786,Z4964,Z786,Z786⟩,⟨(R u29 Z1554 29),Z6010,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2531 49),(R Z6880 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3764,(R Z7641 u88 88),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R (R Z7681 u64 64) u88 88),(R u65 Z25 65)⟩,⟨(R Z932 u84 84),Z5005,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1627,Z6086,Z1627,Z1627⟩,⟨(R u113 Z2604 113),(R Z6953 u52 52),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z247,(R (R Z4156 u14 14) u78 78),Z247,Z247⟩,⟨Z1169,(R (R Z5142 u14 14) u78 78),Z1169,Z1169⟩,⟨(R u104 Z1953 104),Z6362,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u60 Z2959 60),(R Z7191 u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u65 Z446 65),Z4462,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1348,Z5424,Z1348,Z1348⟩,⟨Z2236,Z6584,Z2236,Z2236⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R Z7419 u80 80),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z579,(R Z4818 u103 103),Z579,Z579⟩,⟨Z1451,Z5675,Z1451,Z1451⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6791 u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3617,(R Z7533 u52 52),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3980 u14 14) u78 78),Z7716,(R u1 Z44 1)⟩,⟨(R u20 Z990 20),(R (R Z5058 u14 14) u78 78),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6186 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2731,(R Z7025 u52 52),Z2731,Z2731⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4183 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1200,(R (R Z5181 u14 14) u78 78),Z1200,Z1200⟩,⟨(R u104 (R u100 Z2069 100) 104),Z6410,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7281 u52 52),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z505,Z4596,Z505,Z505⟩,⟨Z1382,(R Z5486 u103 103),Z1382,Z1382⟩,⟨(R u60 Z2261 60),(R Z6664 u52 52),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3373,(R Z7442 u80 80),Z3373,Z3373⟩⟩,⟨⟨Z607,(R (R Z4904 u14 14) u78 78),Z607,Z607⟩,⟨(R u93 Z1486 93),Z5802,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2459 u40 40) u64 64),Z6814,(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,⟨Z3672,(R Z7567 u88 88),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4051 u14 14) u78 78),(R Z7757 u52 52),(R u1 Z99 1)⟩,⟨(R u29 Z1057 29),(R (R (R Z5094 u14 14) u78 78) u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1788 u36 36),Z6254,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2784 u120 120),(R Z7083 u88 88),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z343,Z4232,Z343,Z343⟩,⟨(R u56 Z1217 56),Z5233,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2152,(R Z6468 u88 88),Z2152,Z2152⟩,⟨(R (R u60 (R Z3073 u52 52) 60) u64 64),Z7318,(R (R u60 (R Z3073 u52 52) 60) u64 64),(R (R u60 (R Z3073 u52 52) 60) u64 64)⟩⟩,⟨⟨Z543,(R Z4743 u103 103),Z543,Z543⟩,⟨Z1402,(R Z5551 u103 103),Z1402,Z1402⟩,⟨(R u45 Z2301 45),(R Z6725 u52 52),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3463,(R (R Z7476 u52 52) u80 80),Z3463,Z3463⟩⟩,⟨⟨Z750,Z4928,Z750,Z750⟩,⟨(R u29 Z1502 29),Z5978,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2512 113),Z6865,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3729,(R Z7618 u52 52),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4130 u14 14) u78 78),(R Z7838 u52 52),(R Z163 u36 36)⟩,⟨Z1128,(R (R Z5118 u14 14) u78 78),Z1128,Z1128⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z6310 u80 80),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R (R u56 (R Z2862 u52 52) 56) u64 64),Z7138,(R (R u56 (R Z2862 u52 52) 56) u64 64),(R (R u56 (R Z2862 u52 52) 56) u64 64)⟩⟩,⟨⟨Z367,Z4350,Z367,Z367⟩,⟨Z1322,Z5266,Z1322,Z1322⟩,⟨Z2197,Z6525,Z2197,Z2197⟩,⟨Z3198,Z7381,Z3198,Z3198⟩⟩,⟨⟨Z562,Z4770,Z562,Z562⟩,⟨(R u60 Z1420 60),Z5606,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2329,Z6757,Z2329,Z2329⟩,⟨Z3540,(R Z7501 u88 88),Z3540,Z3540⟩⟩,⟨⟨Z796,Z4972,Z796,Z796⟩,⟨(R u29 Z1564 29),Z6018,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2551 113),(R Z6889 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3823,(R Z7653 u88 88),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3877,(R Z7685 u88 88),(R u65 Z29 65)⟩,⟨(R u20 Z941 20),(R Z5021 u103 103),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1631 u64 64),Z6118,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u113 Z2614 113),(R (R Z6976 u52 52) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z270,(R (R Z4161 u14 14) u78 78),Z270,Z270⟩,⟨Z1173,(R (R Z5158 u14 14) u78 78),Z1173,Z1173⟩,⟨(R u104 Z1966 104),(R Z6378 u52 52),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2978,(R (R Z7201 u64 64) u80 80),Z2978,Z2978⟩⟩,⟨⟨Z459,Z4492,Z459,Z459⟩,⟨Z1353,Z5437,Z1353,Z1353⟩,⟨Z2240,(R Z6600 u64 64),Z2240,Z2240⟩,⟨Z3325,(R (R Z7424 u80 80) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z583,Z4831,Z583,Z583⟩,⟨(R (R Z1464 u84 84) u124 124),Z5696,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6795,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3632,Z7550,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3994,(R Z7720 u52 52),(R u65 Z64 65)⟩,⟨(R u20 Z995 20),(R (R Z5062 u14 14) u78 78),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6212 u52 52),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u56 Z2750 56),(R Z7036 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z308,Z4198,Z308,Z308⟩,⟨(R u56 Z1205 56),Z5211,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2083,(R Z6426 u52 52),Z2083,Z2083⟩,⟨Z3041,(R Z7292 u64 64),Z3041,Z3041⟩⟩,⟨⟨Z509,(R Z4644 u103 103),Z509,Z509⟩,⟨Z1386,Z5514,Z1386,Z1386⟩,⟨Z2272,Z6674,Z2272,Z2272⟩,⟨Z3382,(R Z7451 u80 80),Z3382,Z3382⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4909 u14 14) u78 78),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1490 93),(R Z5830 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u104 Z2469 104),(R Z6818 u88 88),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3682,(R Z7575 u88 88),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4066,(R Z7818 u52 52),(R u65 Z115 65)⟩,⟨(R u93 Z1082 93),(R (R Z5100 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1817 u103 103),(R Z6272 u52 52),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u63 (R u56 Z2792 56) 63),(R Z7106 u64 64),(R u63 (R u56 Z2792 56) 63),(R u63 (R u56 Z2792 56) 63)⟩⟩,⟨⟨(R Z350 u103 103),Z4248,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u56 Z1221 56),Z5241,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2171,(R Z6477 u88 88),Z2171,Z2171⟩,⟨(R (R u60 (R Z3078 u52 52) 60) u64 64),(R Z7334 u88 88),(R (R u60 (R Z3078 u52 52) 60) u64 64),(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩⟩,⟨⟨Z547,(R (R Z4753 u14 14) u78 78),Z547,Z547⟩,⟨Z1408,(R Z5560 u103 103),Z1408,Z1408⟩,⟨(R u109 Z2314 109),Z6734,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3472,(R (R Z7482 u64 64) u80 80),Z3472,Z3472⟩⟩,⟨⟨(R Z772 u80 80),Z4932,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1509 29),Z5986,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2516 113),(R Z6870 u52 52),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3739,Z7625,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R Z4136 u14 14) u78 78),(R (R Z7842 u52 52) u64 64),(R u100 Z180 100)⟩,⟨(R Z1142 u88 88),(R (R Z5122 u14 14) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1871,(R (R Z6328 u52 52) u80 80),Z1871,Z1871⟩,⟨(R u49 Z2895 49),Z7155,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z378 u40 40),Z4374,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1329,Z5280,Z1329,Z1329⟩,⟨Z2209,Z6544,Z2209,Z2209⟩,⟨Z3208,Z7395,Z3208,Z3208⟩⟩,⟨⟨Z566,Z4799,Z566,Z566⟩,⟨(R u20 Z1424 20),(R Z5626 u103 103),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2334 45),Z6775,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3564,(R (R Z7506 u52 52) u88 88),Z3564,Z3564⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4980,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z6026 u64 64),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2555 113),(R Z6932 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3829,(R (R Z7667 u52 52) u88 88),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3859,(R (R Z7674 u52 52) u88 88),(R u1 Z18 1)⟩,⟨Z883,Z4991,Z883,Z883⟩,⟨(R u93 Z1590 93),Z6046,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2575,(R Z6942 u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4144 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1147 u88 88),(R (R Z5131 u14 14) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1920 u103 103),(R (R Z6346 u64 64) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2933 113),Z7168,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u104 Z392 104),Z4416,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1337,(R Z5290 u103 103),Z1337,Z1337⟩,⟨Z2222,Z6554,Z2222,Z2222⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7406 u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z572,Z4806,Z572,Z572⟩,⟨(R u60 Z1429 60),(R Z5655 u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2358 109),(R (R Z6781 u80 80) u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3579,(R (R Z7511 u64 64) u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z35,Z3882,Z7698,Z35⟩,⟨Z980,(R Z5031 u103 103),Z980,Z980⟩,⟨(R Z1654 u88 88),Z6150,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z6986 u52 52),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z285,(R (R Z4167 u14 14) u78 78),Z285,Z285⟩,⟨Z1192,(R (R (R Z5166 u14 14) u78 78) u103 103),Z1192,Z1192⟩,⟨(R Z1998 u40 40),Z6390,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2991,(R (R Z7237 u64 64) u88 88),Z2991,Z2991⟩⟩,⟨⟨(R Z485 u14 14),(R Z4522 u103 103),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1358,Z5448,Z1358,Z1358⟩,⟨Z2246,Z6644,Z2246,Z2246⟩,⟨Z3339,(R (R Z7431 u80 80) u88 88),Z3339,Z3339⟩⟩,⟨⟨Z593,Z4852,Z593,Z593⟩,⟨(R u29 Z1473 29),(R Z5726 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2421 109),Z6804,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3641,Z7557,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4016,(R Z7726 u64 64),(R u65 Z69 65)⟩,⟨(R u20 Z1006 20),(R (R Z5068 u14 14) u78 78),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1736 u36 36),(R Z6232 u64 64),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2777,(R (R Z7070 u80 80) u88 88),Z2777,Z2777⟩⟩,⟨⟨Z323,Z4212,Z323,Z323⟩,⟨(R u56 Z1210 56),Z5220,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u109 Z2121 109),(R Z6446 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3049 u124 124),(R (R Z7301 u52 52) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z519,(R (R Z4733 u14 14) u78 78),Z519,Z519⟩,⟨Z1392,Z5526,Z1392,Z1392⟩,⟨Z2281,(R Z6706 u64 64),Z2281,Z2281⟩,⟨Z3399,(R (R Z7460 u64 64) u80 80),Z3399,Z3399⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4915 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1495 93),Z5962,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2505 49),(R Z6826 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3708,Z7585,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4092 u103 103),Z7824,(R u65 Z126 65)⟩,⟨Z1096,(R (R (R Z5107 u14 14) u78 78) u103 103),Z1096,Z1096⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z6296 u80 80),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z7116 u88 88),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z355,Z4326,Z355,Z355⟩,⟨(R u93 Z1287 93),Z5251,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2183,Z6500,Z2183,Z2183⟩,⟨(R (R Z3179 u61 61) u64 64),Z7346,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z555,(R (R Z4759 u14 14) u78 78),Z555,Z555⟩,⟨Z1413,Z5572,Z1413,Z1413⟩,⟨(R u109 Z2320 109),Z6743,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3506,Z7494,Z3506,Z3506⟩⟩,⟨⟨Z783,Z4959,Z783,Z783⟩,⟨(R u93 Z1533 93),Z6004,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2522,(R Z6877 u64 64),Z2522,Z2522⟩,⟨Z3761,(R Z7631 u64 64),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,(R Z7678 u88 88),(R u65 Z22 65)⟩,⟨Z927,Z5000,Z927,Z927⟩,⟨Z1606,(R Z6080 u52 52),Z1606,Z1606⟩,⟨(R u49 Z2591 49),(R Z6947 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4148 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1158,(R (R Z5139 u14 14) u78 78),Z1158,Z1158⟩,⟨(R Z1946 u40 40),(R Z6354 u88 88),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2946,Z7177,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z434 65),Z4446,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1345,Z5418,Z1345,Z1345⟩,⟨Z2231,(R Z6578 u52 52),Z2231,Z2231⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R Z7412 u80 80),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z576,Z4814,Z576,Z576⟩,⟨Z1440,Z5661,Z1440,Z1440⟩,⟨Z2382,(R Z6788 u80 80),Z2382,Z2382⟩,⟨Z3613,Z7520,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3886,(R Z7712 u52 52),(R u1 Z40 1)⟩,⟨(R Z985 u84 84),Z5040,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6170,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2714 113),(R Z7021 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4171 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1197 u88 88),(R (R Z5173 u14 14) u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2002 u40 40),(R Z6402 u88 88),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2996 u124 124),(R Z7259 u52 52),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z499,Z4547,Z499,Z499⟩,⟨Z1374,(R Z5473 u103 103),Z1374,Z1374⟩,⟨(R u60 Z2254 60),(R Z6656 u52 52),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3353,(R Z7437 u80 80),Z3353,Z3353⟩⟩,⟨⟨Z601,Z4874,Z601,Z601⟩,⟨(R (R u29 Z1483 29) u61 61),Z5738,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6811,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3647,Z7562,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4028,(R Z7732 u64 64),(R u1 Z90 1)⟩,⟨Z1042,(R (R Z5090 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1756,Z6242,Z1756,Z1756⟩,⟨(R Z2781 u120 120),(R Z7079 u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z332,(R Z4223 u103 103),Z332,Z332⟩,⟨(R u56 (R u20 Z1214 20) 56),(R Z5227 u103 103),(R u56 (R u20 Z1214 20) 56),(R u56 (R u20 Z1214 20) 56)⟩,⟨Z2138,(R Z6458 u88 88),Z2138,Z2138⟩,⟨(R u60 Z3056 60),(R Z7308 u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z539,Z4739,Z539,Z539⟩,⟨Z1396,Z5535,Z1396,Z1396⟩,⟨(R u45 Z2297 45),(R Z6716 u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3422,(R Z7471 u80 80),Z3422,Z3422⟩⟩,⟨⟨Z729,Z4923,Z729,Z729⟩,⟨(R u93 Z1499 93),(R Z5972 u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2509 113),(R Z6833 u52 52),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3719,(R Z7612 u52 52),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4122 u14 14) u78 78),(R Z7834 u52 52),(R u65 Z130 65)⟩,⟨Z1114,(R (R Z5113 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u104 (R u100 Z1857 100) 104),(R (R Z6304 u80 80) u88 88),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7124,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z361,(R Z4340 u103 103),Z361,Z361⟩,⟨Z1307,(R Z5260 u103 103),Z1307,Z1307⟩,⟨Z2187,Z6514,Z2187,Z2187⟩,⟨(R Z3183 u61 61),(R Z7364 u52 52),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z559,(R (R Z4763 u14 14) u78 78),Z559,Z559⟩,⟨(R u60 Z1417 60),Z5599,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2324 109),(R Z6749 u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3530,Z7498,Z3530,Z3530⟩⟩,⟨⟨Z787,Z4968,Z787,Z787⟩,⟨(R u29 Z1555 29),Z6012,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2532 49),(R Z6882 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3765,(R (R Z7642 u64 64) u88 88),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3874,(R Z7682 u88 88),(R u65 Z26 65)⟩,⟨(R Z933 u84 84),Z5006,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1628 u64 64),(R Z6098 u64 64),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2605 113),(R Z6959 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z263,(R (R (R Z4158 u14 14) u78 78) u103 103),Z263,Z263⟩,⟨Z1170,(R (R Z5143 u14 14) u78 78),Z1170,Z1170⟩,⟨Z1960,Z6368,Z1960,Z1960⟩,⟨(R u60 Z2961 60),(R Z7195 u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4464,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1349,Z5426,Z1349,Z1349⟩,⟨Z2237,Z6588,Z2237,Z2237⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z7421 u80 80),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z580,Z4819,Z580,Z580⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5680 u103 103),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2386 45),(R (R Z6792 u64 64) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3618,Z7537,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3984,(R Z7717 u64 64),(R u1 Z45 1)⟩,⟨(R u20 Z991 20),(R (R Z5059 u14 14) u78 78),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6200,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2734,Z7028,Z2734,Z2734⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4184 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u20 Z1202 20),(R (R Z5185 u14 14) u78 78),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u104 Z2071 104),Z6414,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z7282 u52 52) u64 64),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R Z506 u78 78),Z4600,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1383,Z5494,Z1383,Z1383⟩,⟨(R Z2264 u36 36),(R Z6666 u52 52),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3375,(R (R Z7443 u64 64) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z611,(R (R Z4906 u14 14) u78 78),Z611,Z611⟩,⟨(R u93 Z1487 93),Z5809,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2460 u40 40) u64 64),Z6815,(R (R Z2460 u40 40) u64 64),(R (R Z2460 u40 40) u64 64)⟩,⟨Z3675,(R Z7571 u88 88),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4052 u14 14) u78 78),(R Z7776 u52 52),(R u1 Z101 1)⟩,⟨(R u93 Z1070 93),(R (R Z5095 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1789 u36 36),Z6258,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2786 u120 120),Z7093,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z347,Z4234,Z347,Z347⟩,⟨(R u20 Z1218 20),Z5235,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2156,(R (R Z6470 u52 52) u88 88),Z2156,Z2156⟩,⟨(R (R u60 (R Z3074 u52 52) 60) u64 64),(R Z7319 u64 64),(R (R u60 (R Z3074 u52 52) 60) u64 64),(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩⟩,⟨⟨Z544,Z4744,Z544,Z544⟩,⟨Z1404,Z5552,Z1404,Z1404⟩,⟨(R u45 Z2305 45),Z6726,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3464,(R (R Z7477 u52 52) u80 80),Z3464,Z3464⟩⟩,⟨⟨Z767,(R Z4929 u103 103),Z767,Z767⟩,⟨(R u29 Z1504 29),Z5980,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2513 113),Z6867,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3733,(R Z7619 u52 52),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z172,(R (R Z4132 u14 14) u78 78),(R (R Z7839 u52 52) u64 64),Z172⟩,⟨Z1131,(R (R (R Z5119 u14 14) u78 78) u103 103),Z1131,Z1131⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z6322 u80 80),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R (R u56 (R Z2864 u40 40) 56) u64 64),Z7143,(R (R u56 (R Z2864 u40 40) 56) u64 64),(R (R u56 (R Z2864 u40 40) 56) u64 64)⟩⟩,⟨⟨Z370,Z4362,Z370,Z370⟩,⟨Z1323,(R Z5277 u103 103),Z1323,Z1323⟩,⟨Z2198,Z6528,Z2198,Z2198⟩,⟨Z3199,(R Z7385 u52 52),Z3199,Z3199⟩⟩,⟨⟨Z563,Z4772,Z563,Z563⟩,⟨(R u20 Z1421 20),Z5619,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 Z2330 45),(R Z6764 u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3542,(R Z7502 u88 88),Z3542,Z3542⟩⟩,⟨⟨Z797,Z4973,Z797,Z797⟩,⟨(R u29 Z1565 29),Z6020,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2552 113),Z6896,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3826,(R (R Z7654 u52 52) u88 88),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3878,(R (R Z7686 u64 64) u88 88),(R u65 Z30 65)⟩,⟨(R u20 Z942 20),Z5022,(R u20 Z942 20),(R u20 Z942 20)⟩,⟨(R Z1632 u64 64),(R Z6122 u88 88),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u113 Z2615 113),(R Z6977 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z273 u14 14),(R (R Z4162 u14 14) u78 78),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1174,(R (R Z5159 u14 14) u78 78),Z1174,Z1174⟩,⟨Z1969,(R Z6380 u52 52),Z1969,Z1969⟩,⟨Z2979,(R Z7203 u88 88),Z2979,Z2979⟩⟩,⟨⟨Z462,Z4494,Z462,Z462⟩,⟨Z1354,Z5438,Z1354,Z1354⟩,⟨Z2241,(R Z6630 u52 52),Z2241,Z2241⟩,⟨Z3331,(R (R Z7427 u80 80) u88 88),Z3331,Z3331⟩⟩,⟨⟨Z584,Z4836,Z584,Z584⟩,⟨(R (R Z1465 u84 84) u124 124),Z5700,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2397 45),Z6799,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3633,(R Z7552 u52 52),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3996,(R Z7721 u52 52),(R u65 Z65 65)⟩,⟨(R u20 Z997 20),(R (R Z5064 u14 14) u78 78),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6214,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2754,Z7059,Z2754,Z2754⟩⟩,⟨⟨Z309,Z4200,Z309,Z309⟩,⟨(R u20 Z1206 20),Z5213,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u45 Z2084 45),(R Z6428 u52 52),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3045,(R (R Z7295 u80 80) u88 88),Z3045,Z3045⟩⟩,⟨⟨(R Z510 u78 78),Z4652,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1388,Z5516,Z1388,Z1388⟩,⟨(R u100 Z2273 100),Z6676,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3384,(R (R Z7452 u64 64) u80 80),Z3384,Z3384⟩⟩,⟨⟨Z615,(R (R Z4910 u14 14) u78 78),Z615,Z615⟩,⟨(R u93 Z1491 93),Z5838,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u104 Z2472 104),(R Z6822 u88 88),(R u104 Z2472 104),(R u104 Z2472 104)⟩,⟨Z3684,(R Z7576 u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4070,(R Z7819 u52 52),(R u65 Z116 65)⟩,⟨(R u93 Z1083 93),(R (R Z5102 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6278,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u63 (R u56 Z2795 56) 63),(R Z7111 u88 88),(R u63 (R u56 Z2795 56) 63),(R u63 (R u56 Z2795 56) 63)⟩⟩,⟨⟨(R Z351 u103 103),Z4314,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1254,Z5242,Z1254,Z1254⟩,⟨Z2172,(R Z6478 u88 88),Z2172,Z2172⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7336 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z548,(R (R Z4754 u14 14) u78 78),Z548,Z548⟩,⟨Z1409,(R Z5561 u103 103),Z1409,Z1409⟩,⟨(R u109 Z2316 109),Z6735,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3489,(R (R Z7485 u64 64) u80 80),Z3489,Z3489⟩⟩,⟨⟨(R Z773 u80 80),Z4952,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1527 93),Z5990,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2517 113),(R Z6871 u52 52),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3756,Z7627,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R Z4138 u14 14) u78 78),(R Z7845 u64 64),(R u100 Z182 100)⟩,⟨(R Z1143 u88 88),(R (R Z5125 u14 14) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 Z1873 45),(R Z6332 u80 80),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2901 49),Z7156,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R Z379 u40 40),(R Z4392 u103 103),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1330,Z5283,Z1330,Z1330⟩,⟨Z2210,(R Z6546 u52 52),Z2210,Z2210⟩,⟨Z3209,(R Z7398 u80 80),Z3209,Z3209⟩⟩,⟨⟨Z567,Z4801,Z567,Z567⟩,⟨Z1425,(R Z5627 u103 103),Z1425,Z1425⟩,⟨(R u45 Z2335 45),Z6777,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3566,(R Z7507 u88 88),Z3566,Z3566⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4983 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z6028 u64 64),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2556 113),(R (R Z6934 u80 80) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3830,(R Z7668 u88 88),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3860,(R (R Z7675 u52 52) u88 88),(R u65 Z19 65)⟩,⟨(R u20 Z894 20),(R Z4994 u103 103),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1591 93),Z6050,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2587 49),(R Z6944 u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4145 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1148,(R (R Z5132 u14 14) u78 78),Z1148,Z1148⟩,⟨Z1924,(R (R Z6348 u64 64) u80 80),Z1924,Z1924⟩,⟨(R u113 Z2934 113),(R Z7169 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4422,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1342,Z5292,Z1342,Z1342⟩,⟨Z2225,Z6560,Z2225,Z2225⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7409 u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z573,Z4808,Z573,Z573⟩,⟨(R u60 (R u20 Z1431 20) 60),Z5656,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u109 Z2360 109),(R Z6782 u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3589,(R Z7516 u52 52),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3883,(R Z7699 u52 52),(R u1 Z36 1)⟩,⟨Z981,(R Z5034 u103 103),Z981,Z981⟩,⟨(R Z1655 u80 80),Z6154,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2682 49),Z6987,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z286,(R (R Z4168 u14 14) u78 78),Z286,Z286⟩,⟨Z1193,(R (R (R Z5167 u14 14) u78 78) u103 103),Z1193,Z1193⟩,⟨(R Z1999 u40 40),Z6394,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R Z2993 u124 124),Z7241,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z488,(R Z4523 u103 103),Z488,Z488⟩,⟨Z1359,Z5449,Z1359,Z1359⟩,⟨(R u60 Z2248 60),(R Z6650 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3341,(R (R Z7432 u80 80) u88 88),Z3341,Z3341⟩⟩,⟨⟨Z594,Z4857,Z594,Z594⟩,⟨(R u29 Z1474 29),(R Z5727 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z6805 u64 64),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3642,Z7558,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4019 u103 103),Z7728,(R u65 Z70 65)⟩,⟨(R (R u20 Z1011 20) u52 52),(R (R Z5071 u14 14) u78 78),(R (R u20 Z1011 20) u52 52),(R (R u20 Z1011 20) u52 52)⟩,⟨Z1737,(R Z6236 u80 80),Z1737,Z1737⟩,⟨Z2778,(R Z7075 u80 80),Z2778,Z2778⟩⟩,⟨⟨Z328,Z4219,Z328,Z328⟩,⟨(R u56 Z1211 56),Z5223,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u109 Z2122 109),(R Z6448 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7303 u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z522,Z4734,Z522,Z522⟩,⟨Z1393,Z5527,Z1393,Z1393⟩,⟨(R u100 Z2283 100),(R Z6708 u64 64),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3412,(R (R Z7468 u52 52) u80 80),Z3412,Z3412⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4916 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1496 93),Z5964,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2506 113),(R Z6827 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3710,Z7586,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4096,Z7828,(R u65 Z127 65)⟩,⟨Z1107,(R (R Z5108 u14 14) u78 78),Z1107,Z1107⟩,⟨(R u100 Z1854 100),(R Z6298 u80 80),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z7117 u64 64) u88 88),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z356,Z4334,Z356,Z356⟩,⟨(R u93 Z1292 93),Z5253,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2184,Z6508,Z2184,Z2184⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7347 u52 52),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z556,(R (R (R Z4760 u14 14) u78 78) u103 103),Z556,Z556⟩,⟨Z1414,Z5579,Z1414,Z1414⟩,⟨(R u109 Z2321 109),Z6744,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3510,(R Z7495 u52 52),Z3510,Z3510⟩⟩,⟨⟨Z784,Z4960,Z784,Z784⟩,⟨(R u93 Z1535 93),(R Z6006 u52 52),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2528 49),Z6878,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3762,(R (R Z7637 u52 52) u88 88),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R Z7679 u88 88),(R u65 Z23 65)⟩,⟨(R Z930 u84 84),Z5003,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1612,Z6082,Z1612,Z1612⟩,⟨(R u113 Z2602 113),Z6948,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4154 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1161,(R (R (R Z5140 u14 14) u78 78) u103 103),Z1161,Z1161⟩,⟨(R Z1948 u40 40),(R Z6356 u88 88),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u60 Z2950 60),Z7181,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4448,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1346,Z5422,Z1346,Z1346⟩,⟨Z2232,(R Z6580 u52 52),Z2232,Z2232⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7416 u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z577,Z4815,Z577,Z577⟩,⟨Z1442,Z5673,Z1442,Z1442⟩,⟨(R u45 Z2383 45),(R Z6789 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3614,(R Z7521 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3978 u14 14) u78 78),Z7713,(R u1 Z41 1)⟩,⟨(R Z986 u84 84),Z5042,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6176 u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2719 113),(R Z7022 u52 52),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4172 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1198 u88 88),(R (R Z5176 u14 14) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2003,(R Z6404 u88 88),Z2003,Z2003⟩,⟨(R Z2998 u124 124),Z7275,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z500,Z4548,Z500,Z500⟩,⟨Z1375,Z5476,Z1375,Z1375⟩,⟨Z2255,(R Z6658 u52 52),Z2255,Z2255⟩,⟨Z3359,(R (R Z7438 u52 52) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z605,(R Z4881 u103 103),Z605,Z605⟩,⟨(R u93 Z1484 93),(R Z5791 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2457 u40 40),(R Z6812 u52 52),(R Z2457 u40 40),(R Z2457 u40 40)⟩,⟨Z3649,(R Z7565 u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4044,(R Z7735 u52 52),(R u1 Z91 1)⟩,⟨(R u29 Z1044 29),(R (R Z5091 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1763,(R Z6246 u88 88),Z1763,Z1763⟩,⟨(R Z2782 u120 120),(R Z7080 u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z334,(R Z4224 u103 103),Z334,Z334⟩,⟨Z1215,Z5229,Z1215,Z1215⟩,⟨Z2150,(R Z6460 u88 88),Z2150,Z2150⟩,⟨(R u60 Z3062 60),Z7311,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z541,Z4740,Z541,Z541⟩,⟨Z1400,Z5536,Z1400,Z1400⟩,⟨(R u45 Z2298 45),(R Z6719 u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3434,(R (R Z7473 u64 64) u80 80),Z3434,Z3434⟩⟩,⟨⟨Z747,Z4925,Z747,Z747⟩,⟨Z1500,Z5974,Z1500,Z1500⟩,⟨(R u113 Z2510 113),Z6834,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3722,Z7614,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4123 u14 14) u78 78),(R Z7835 u52 52),Z141⟩,⟨Z1117,(R (R Z5115 u14 14) u78 78),Z1117,Z1117⟩,⟨(R u100 Z1860 100),(R Z6306 u80 80),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u56 Z2844 56),Z7125,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z364,Z4344,Z364,Z364⟩,⟨Z1316,Z5261,Z1316,Z1316⟩,⟨Z2188,Z6518,Z2188,Z2188⟩,⟨Z3195,(R Z7377 u52 52),Z3195,Z3195⟩⟩,⟨⟨Z560,(R (R Z4766 u14 14) u78 78),Z560,Z560⟩,⟨(R u20 Z1418 20),(R Z5600 u103 103),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2326 109),(R Z6752 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3531,Z7499,Z3531,Z3531⟩⟩,⟨⟨Z794,Z4970,Z794,Z794⟩,⟨(R u29 Z1556 29),Z6014,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2549 113),(R Z6886 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3773,(R (R Z7646 u52 52) u88 88),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3875,(R Z7683 u88 88),(R u65 Z27 65)⟩,⟨Z934,Z5007,Z934,Z934⟩,⟨(R Z1629 u64 64),Z6106,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2612 113),(R Z6971 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z268 u14 14),(R (R (R Z4159 u14 14) u78 78) u103 103),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1171,(R (R Z5146 u14 14) u78 78),Z1171,Z1171⟩,⟨(R u104 Z1962 104),Z6374,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u60 Z2962 60),(R Z7197 u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4482 u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1351,Z5432,Z1351,Z1351⟩,⟨Z2238,Z6592,Z2238,Z2238⟩,⟨Z3317,(R (R Z7422 u64 64) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z581,Z4824,Z581,Z581⟩,⟨(R Z1462 u124 124),(R Z5682 u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6793,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3619,(R Z7546 u52 52),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3990,(R Z7718 u52 52),(R u65 Z62 65)⟩,⟨(R u20 Z992 20),(R (R Z5060 u14 14) u78 78),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6208,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u56 Z2748 56),(R Z7033 u64 64),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R Z299 u78 78),Z4194,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1203,Z5208,Z1203,Z1203⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6416,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u60 Z3009 60),Z7284,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z507 u78 78),Z4616,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1384,Z5501,Z1384,Z1384⟩,⟨Z2269,(R Z6668 u52 52),Z2269,Z2269⟩,⟨Z3376,(R Z7448 u80 80),Z3376,Z3376⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4907 u14 14) u78 78),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1488 93),(R Z5821 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2461 u40 40) u64 64),Z6816,(R (R Z2461 u40 40) u64 64),(R (R Z2461 u40 40) u64 64)⟩,⟨Z3677,(R (R Z7572 u52 52) u88 88),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4062,(R Z7784 u52 52),(R u1 Z103 1)⟩,⟨(R u93 Z1076 93),(R (R Z5096 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u100 Z1799 100),Z6268,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2787,(R Z7095 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R Z348 u103 103),Z4246,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u56 (R u20 Z1219 20) 56),(R Z5239 u103 103),(R u56 (R u20 Z1219 20) 56),(R u56 (R u20 Z1219 20) 56)⟩,⟨Z2159,(R (R Z6472 u52 52) u88 88),Z2159,Z2159⟩,⟨(R (R u60 Z3075 60) u64 64),Z7330,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z545,Z4745,Z545,Z545⟩,⟨Z1406,Z5554,Z1406,Z1406⟩,⟨(R (R u45 Z2312 45) u61 61),Z6727,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3465,(R (R (R Z7478 u52 52) u64 64) u80 80),Z3465,Z3465⟩⟩,⟨⟨Z768,Z4930,Z768,Z768⟩,⟨(R u29 Z1505 29),(R Z5982 u88 88),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2514 113),(R Z6868 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3735,(R Z7620 u52 52),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),(R (R Z4134 u14 14) u78 78),(R Z7840 u52 52),(R u100 Z176 100)⟩,⟨Z1139,(R (R Z5120 u14 14) u78 78),Z1139,Z1139⟩,⟨(R u100 Z1864 100),(R Z6324 u80 80),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R (R u56 (R (R Z2865 u40 40) u52 52) 56) u64 64),(R Z7152 u52 52),(R (R u56 (R (R Z2865 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2865 u40 40) u52 52) 56) u64 64)⟩⟩,⟨⟨(R Z375 u40 40),Z4364,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1327,Z5278,Z1327,Z1327⟩,⟨Z2199,(R Z6532 u64 64),Z2199,Z2199⟩,⟨Z3206,(R Z7386 u52 52),Z3206,Z3206⟩⟩,⟨⟨Z564,Z4773,Z564,Z564⟩,⟨(R u60 (R u20 Z1422 20) 60),Z5620,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u45 Z2331 45),Z6768,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3543,(R Z7503 u88 88),Z3543,Z3543⟩⟩,⟨⟨(R Z798 u14 14),Z4974,(R Z798 u14 14),(R Z798 u14 14)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6022,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2553 113),Z6897,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3827,(R Z7658 u88 88),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3879,(R (R Z7687 u64 64) u88 88),(R u65 Z31 65)⟩,⟨(R u20 Z943 20),Z5027,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨Z1639,Z6126,Z1639,Z1639⟩,⟨(R u113 Z2616 113),(R Z6978 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z276,(R (R Z4163 u14 14) u78 78),Z276,Z276⟩,⟨Z1186,(R (R Z5160 u14 14) u78 78),Z1186,Z1186⟩,⟨Z1975,Z6382,Z1975,Z1975⟩,⟨Z2982,Z7210,Z2982,Z2982⟩⟩,⟨⟨Z475,Z4506,Z475,Z475⟩,⟨Z1355,Z5441,Z1355,Z1355⟩,⟨Z2242,(R Z6632 u52 52),Z2242,Z2242⟩,⟨Z3333,(R (R (R Z7428 u52 52) u80 80) u88 88),Z3333,Z3333⟩⟩,⟨⟨Z585,Z4838,Z585,Z585⟩,⟨(R u29 Z1468 29),(R Z5717 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6800 u52 52),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3635,(R Z7554 u52 52),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3998,(R (R Z7722 u52 52) u64 64),(R u65 Z66 65)⟩,⟨(R u20 Z1000 20),(R (R (R Z5065 u14 14) u78 78) u103 103),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1712,Z6216,Z1712,Z1712⟩,⟨Z2768,Z7061,Z2768,Z2768⟩⟩,⟨⟨Z310,Z4206,Z310,Z310⟩,⟨(R u20 Z1207 20),Z5215,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u109 Z2110 109),Z6430,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7296 u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z511 u78 78),Z4656,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1389,Z5521,Z1389,Z1389⟩,⟨Z2275,Z6678,Z2275,Z2275⟩,⟨Z3385,(R Z7454 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4912 u14 14) u78 78),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1492 93),Z5841,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u104 Z2475 104),(R (R Z6823 u52 52) u88 88),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3686,(R (R Z7577 u64 64) u88 88),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4074,(R Z7820 u52 52),(R u65 Z117 65)⟩,⟨(R u93 Z1088 93),(R (R Z5103 u14 14) u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u100 Z1848 100),Z6282,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 (R u56 Z2796 56) 63),(R (R Z7112 u52 52) u88 88),(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨(R Z352 u103 103),Z4316,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1255 29),Z5245,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2179,(R Z6486 u88 88),Z2179,Z2179⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7341 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z550,(R (R Z4755 u14 14) u78 78),Z550,Z550⟩,⟨Z1410,(R Z5564 u103 103),Z1410,Z1410⟩,⟨(R u109 Z2317 109),(R Z6736 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3495,(R Z7486 u80 80),Z3495,Z3495⟩⟩,⟨⟨(R Z774 u80 80),Z4955,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1528 93),Z5994,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2518 113),(R (R Z6873 u52 52) u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3758,Z7628,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),(R (R Z4140 u14 14) u78 78),(R Z7847 u64 64),(R u100 Z185 100)⟩,⟨(R Z1144 u88 88),(R (R Z5127 u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z1905 109),(R Z6334 u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2921 113),(R Z7159 u52 52),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z380,Z4396,Z380,Z380⟩,⟨Z1333,(R Z5285 u103 103),Z1333,Z1333⟩,⟨Z2211,(R Z6548 u52 52),Z2211,Z2211⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7399 u80 80) u88 88),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z568,Z4802,Z568,Z568⟩,⟨(R u60 Z1426 60),Z5638,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2337 45),(R Z6778 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3572,(R Z7508 u88 88),Z3572,Z3572⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4984,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1580 93),Z6030,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2557 113),(R Z6939 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3831,(R Z7671 u88 88),Z3831,Z3831⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36630 ok36630)
