import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s35480 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440973) (lf 57349) (lf 57349)) (node (lf 10478020865789331144716) (lf 116557896908816) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 106115624304824) (lf 137998641618964) (lf 106115624304824) (lf 106115624304824)) (node (lf 6778560549) (lf 972885280778911752) (lf 6778560549) (lf 6778560549))) (node (node (lf 9739988966106397196292) (lf 3506557) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 92919941079177) (lf 7895981168451274506268) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912724082885) (lf 118757658837006) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906480301) (lf 130851414065166) (lf 15906480301) (lf 15906480301))) (node (node (lf 96216999387275) (lf 878300894926897196) (lf 96216999387275) (lf 96216999387275)) (node (lf 1369129474381430800) (lf 123155906297886) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 134704470204565) (lf 16846323828) (lf 134704470204565) (lf 134704470204565)) (node (lf 17248985273) (lf 135251071254566) (lf 17248985273) (lf 17248985273))) (node (node (lf 117110136348821) (lf 15033983072) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416622745) (lf 7896161321232462676012) (lf 12416622745) (lf 12416622745)) (node (lf 15101304989) (lf 1130537660042870852) (lf 15101304989) (lf 15101304989)) (node (lf 3490077) (lf 891813885987192880) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597587) (lf 3473751) (lf 1597587) (lf 1597587)) (node (lf 105014031999119) (lf 864783497632940056) (lf 105014031999119) (lf 105014031999119)) (node (lf 46734412161093) (lf 1130512367248523272) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274535) (lf 6051171644292049518604) (lf 7047274535) (lf 7047274535))) (node (node (lf 756688309946753158) (lf 1008913528579162128) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 90068884478223274941366282) (lf 8265006121918684200988) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854107422429315212) (lf 1130512368053829652) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17248919761) (lf 13959856148) (lf 17248919761) (lf 17248919761))) (node (node (lf 26939175837705) (lf 918829986595848227) (lf 26939175837705) (lf 26939175837705)) (node (lf 93089501971846011145191444) (lf 963869287578779700) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 122610110881991) (lf 1098968479434702884) (lf 122610110881991) (lf 122610110881991)) (node (lf 1711438234930479164) (lf 127555697705016) (lf 1711438234930479164) (lf 1711438234930479164))) (node (node (lf 10268893331) (lf 702640711539064848) (lf 10268893331) (lf 10268893331)) (node (lf 1548443) (lf 11677532206) (lf 1548443) (lf 1548443)) (node (lf 1843297) (lf 127557308735592) (lf 1843297) (lf 1843297)) (node (lf 3227943) (lf 1062963874422947908) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221568645) (lf 3195235) (lf 13221568645) (lf 13221568645)) (node (lf 10773348927599370608674) (lf 7822284261949826400280) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 5839052807) (lf 10403020812) (lf 5839052807) (lf 5839052807)) (node (lf 15503777959) (lf 135249326424076) (lf 15503777959) (lf 15503777959))) (node (node (lf 42333143932933) (lf 918841536836894748) (lf 42333143932933) (lf 42333143932933)) (node (lf 103915460010125) (lf 11275583518) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728595) (lf 138002669158422) (lf 1728595) (lf 1728595)) (node (lf 7852679253) (lf 108861718052886) (lf 7852679253) (lf 7852679253))) (node (node (lf 1204243) (lf 12080144436) (lf 1204243) (lf 1204243)) (node (lf 12416606375) (lf 963886879764824148) (lf 12416606375) (lf 12416606375)) (node (lf 123709622509781) (lf 1130534359494672422) (lf 123709622509781) (lf 123709622509781)) (node (lf 3293443) (lf 129755660517446) (lf 3293443) (lf 3293443))) (node (node (lf 1253401) (lf 92368640999440) (lf 1253401) (lf 1253401)) (node (lf 4362575901) (lf 7822338320538517733428) (lf 4362575901) (lf 4362575901)) (node (lf 1153045214564942032) (lf 1099005862830047336) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3309873) (lf 1107999870830952518) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4764917767) (lf 3178869) (lf 4764917767) (lf 4764917767)) (node (lf 1368103) (lf 7822131141761518780444) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 1062934733606715404) (lf 1663051) (lf 1663051)) (node (lf 7315742795) (lf 972886380558991372) (lf 7315742795) (lf 7315742795))) (node (node (lf 95118293049477) (lf 94569275613228) (lf 95118293049477) (lf 95118293049477)) (node (lf 91276186993368266130636814) (lf 8264952079822667284510) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1531287650685304900) (lf 13154607172) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 1684411689229664342) (lf 1044953870872936470) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 46732801187861) (lf 1597512) (lf 46732801187861) (lf 46732801187861)) (node (lf 1405158271937314840) (lf 7822230229749414133804) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1810643) (lf 114361558589496) (lf 1810643) (lf 1810643)) (node (lf 3408145) (lf 17181638784) (lf 3408145) (lf 3408145))) (node (node (lf 119309428007061) (lf 7822203192758487072784) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362592303) (lf 8265096213702441074752) (lf 4362592303) (lf 4362592303)) (node (lf 1892547) (lf 9127198728) (lf 1892547) (lf 1892547)) (lf 3506497)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359055) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103914386137229) (lf 7084252369413516525592) (lf 103914386137229) (lf 103914386137229)) (node (lf 140750441922744) (lf 698136016694919176) (lf 140750441922744) (lf 140750441922744)) (node (lf 15638241445) (lf 8707754990291166740488) (lf 15638241445) (lf 15638241445))) (node (node (lf 9740205143287027277828) (lf 123158389325859) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 128104447402121) (lf 7895990175650529263644) (lf 128104447402121) (lf 128104447402121)) (node (lf 121510062301381) (lf 1062934733740933134) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449927727) (lf 972885281181564942) (lf 7449927727) (lf 7449927727))) (node (node (lf 96217938911371) (lf 918828892922937388) (lf 96217938911371) (lf 96217938911371)) (node (lf 12148170899) (lf 94569274867756) (lf 12148170899) (lf 12148170899)) (node (lf 9002984002601856041108) (lf 17181139072) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17248887001) (lf 13288128560) (lf 17248887001) (lf 17248887001))) (node (node (lf 7822230220957885309074) (lf 6346364587667236257808) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 516157) (lf 123156845821996) (lf 516157) (lf 516157)) (node (lf 1008927826794610844) (lf 138002669551686) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3440927) (lf 114362497417264) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409359877) (lf 3473755) (lf 1409359877) (lf 1409359877)) (node (lf 999903581552459918) (lf 11275534360) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 97926681115941660810297348) (lf 138003205914632) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986798663) (lf 8707502790911056789516) (lf 7986798663) (lf 7986798663))) (node (node (lf 9597722763) (lf 878300893584719896) (lf 9597722763) (lf 9597722763)) (node (lf 11745452171) (lf 7822338307344378200092) (lf 11745452171) (lf 11745452171)) (node (lf 7449862215) (lf 1044920335634071572) (lf 7449862215) (lf 7449862215)) (node (lf 130857723298000) (lf 134150351650836) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 1225005488064806920) (lf 11677319203) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 99517816152213) (lf 918839888374759488) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116164807) (lf 882796796832153638) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105473) (lf 108864805060676) (lf 2105473) (lf 2105473))) (node (node (lf 118208171548823) (lf 6346391609265000529936) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564827) (lf 116559910174766) (lf 1564827) (lf 1564827)) (node (lf 193522637217886) (lf 138004682899566) (lf 193522637217886) (lf 193522637217886)) (node (lf 3326251) (lf 1153035866970521668) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11074183301) (lf 3211625) (lf 11074183301) (lf 11074183301)) (node (lf 95119098552453) (lf 10201137176) (lf 95119098552453) (lf 95119098552453)) (node (lf 117661100425350) (lf 85221546786828) (lf 117661100425350) (lf 117661100425350)) (node (lf 1621353597059760200) (lf 8707601870102859120652) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 86321394720907) (lf 13087506460) (lf 86321394720907) (lf 86321394720907)) (node (lf 846771849111306380) (lf 7527046288075924013086) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7718232147) (lf 1071941933532561430) (lf 7718232147) (lf 7718232147)) (node (lf 13724904574675183108148) (lf 129752439291926) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12013707411) (lf 918841539252813888) (lf 12013707411) (lf 12013707411)) (node (lf 16577405079) (lf 14362673238) (lf 16577405079) (lf 16577405079)) (node (lf 123709622509721) (lf 138001997414448) (lf 123709622509721) (lf 123709622509721)) (node (lf 3482023) (lf 140750776959046) (lf 3482023) (lf 3482023))) (node (node (lf 31337759285257) (lf 11275468816) (lf 31337759285257) (lf 31337759285257)) (node (lf 499765) (lf 8265096207105371308084) (lf 499765) (lf 499765)) (node (lf 827459) (lf 1130537662727225452) (lf 827459) (lf 827459)) (node (lf 3424565) (lf 9445795924111591833670) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10134560903) (lf 3252619) (lf 10134560903) (lf 10134560903)) (node (lf 10847144907794593103878) (lf 783718704608559132) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13758980235) (lf 698139315632504846) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 1044953870201847820) (lf 16040943819) (lf 16040943819))) (node (node (lf 6346382602072256233604) (lf 11275624520) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 855780147877691534) (lf 7822284265248361283614) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1531287650685190164) (lf 1704091) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 16577781975) (lf 108862657576996) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108257235091) (lf 1008918473160097859) (lf 117108257235091) (lf 117108257235091)) (node (lf 1515701) (lf 864785691287486508) (lf 1515701) (lf 1515701)) (node (lf 1827027) (lf 891820488761327684) (lf 1827027) (lf 1827027)) (node (lf 3195157) (lf 140753058660456) (lf 3195157) (lf 3195157))) (node (node (lf 972878684850667668) (lf 810727102596153360) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953575599) (lf 123158187999296) (lf 12953575599) (lf 12953575599)) (node (lf 1990851) (lf 13959757832) (lf 1990851) (lf 1990851)) (lf 3227973)))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 1335429) (lf 1335429)) (node (lf 990895282651873428) (lf 8264843990133075312664) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 581699) (lf 10402988040) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 1071971069651173384) (lf 16443547845) (lf 16443547845))) (node (node (lf 84122371432581) (lf 774698305241579536) (lf 84122371432581) (lf 84122371432581)) (node (lf 128105521160329) (lf 810733699665920028) (lf 128105521160329) (lf 128105521160329)) (node (lf 130306155323533) (lf 9932333076) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040960233) (lf 1153040261393154062) (lf 16040960233) (lf 16040960233))) (node (node (lf 783705509597364358) (lf 1008900880973979692) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16308920467) (lf 1008900885806055468) (lf 16308920467) (lf 16308920467)) (node (lf 47834326425623) (lf 828752501791981604) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153056760913526968) (lf 15838576688) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 1237015) (lf 7822104113566684741648) (lf 1237015) (lf 1237015)) (node (lf 516123) (lf 98967723868206) (lf 516123) (lf 516123)) (node (lf 6510338079) (lf 1130531063107223622) (lf 6510338079) (lf 6510338079)) (node (lf 3178789) (lf 127557845188656) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483134469) (lf 3375457) (lf 2483134469) (lf 2483134469)) (node (lf 352291) (lf 94568200896536) (lf 352291) (lf 352291)) (node (lf 1026937276964839618) (lf 1071941932593037320) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16577798375) (lf 91268860657676) (lf 16577798375) (lf 16577798375))) (node (node (lf 1155085) (lf 1008913529116033048) (lf 1155085) (lf 1155085)) (node (lf 59926672416811) (lf 8265096193911231774748) (lf 59926672416811) (lf 59926672416811)) (node (lf 1504253957554880526) (lf 1098963531162615828) (lf 1504253957554880526) (lf 1504253957554880526)) (node (lf 1990771) (lf 972885281584218132) (lf 1990771) (lf 1990771))) (node (node (lf 114908697059465) (lf 864790088998453300) (lf 114908697059465) (lf 114908697059465)) (node (lf 103915996881045) (lf 12886278208) (lf 103915996881045) (lf 103915996881045)) (node (lf 122609976533143) (lf 114360350629926) (lf 122609976533143) (lf 122609976533143)) (node (lf 2105537) (lf 129755526299716) (lf 2105537) (lf 2105537))) (node (node (lf 10671546515) (lf 711647910793822224) (lf 10671546515) (lf 10671546515)) (node (lf 2056371) (lf 864790089333997620) (lf 2056371) (lf 2056371)) (node (lf 141302345490641) (lf 127557845606504) (lf 141302345490641) (lf 141302345490641)) (node (lf 3506477) (lf 8707908145663846449220) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1006706695) (lf 3342697) (lf 1006706695) (lf 1006706695)) (node (lf 99517413499013) (lf 116558433779736) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259987013) (lf 1130511268005314572) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908967) (lf 8707610877302113878028) (lf 1908967) (lf 1908967))) (node (node (lf 112710479093899) (lf 810734798842003486) (lf 112710479093899) (lf 112710479093899)) (node (lf 8707709974640019669132) (lf 94568603549726) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16309215443) (lf 11141341222) (lf 16309215443) (lf 16309215443)) (node (lf 16443547861) (lf 118757322522646) (lf 16443547861) (lf 16443547861))) (node (node (lf 1220629) (lf 1008911876090257472) (lf 1220629) (lf 1220629)) (node (lf 1107989974287270054) (lf 783720897994670124) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 14564368537) (lf 127553751547952) (lf 14564368537) (lf 14564368537)) (node (lf 3178761) (lf 15973613678) (lf 3178761) (lf 3178761))) (node (node (lf 1261038683667218440) (lf 774698305577123856) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12953559221) (lf 918839882200711232) (lf 12953559221) (lf 12953559221)) (node (lf 106994141370981130044981282) (lf 76974940848136) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277113) (lf 1108013065641574504) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11208351879) (lf 3449251) (lf 11208351879) (lf 11208351879)) (node (lf 127005338443943) (lf 918826693429919772) (lf 127005338443943) (lf 127005338443943)) (node (lf 42336231399437) (lf 747682759824424974) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693645) (lf 91268994875406) (lf 7315693645) (lf 7315693645))) (node (node (lf 7527046286980775231620) (lf 123158389915744) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1071961176664227982) (lf 10603790366) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 117112149942421) (lf 2056408) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577896665) (lf 129753378816036) (lf 16577896665) (lf 16577896665))) (node (node (lf 86321931657349) (lf 1008922871206674499) (lf 86321931657349) (lf 86321931657349)) (node (lf 12416524441) (lf 8265006130714777223212) (lf 12416524441) (lf 12416524441)) (node (lf 1728715) (lf 118760410406980) (lf 1728715) (lf 1728715)) (node (lf 3277079) (lf 140753461313646) (lf 3277079) (lf 3277079))) (node (node (lf 1269787) (lf 864770298124697616) (lf 1269787) (lf 1269787)) (node (lf 12819226783) (lf 15033172040) (lf 12819226783) (lf 12819226783)) (node (lf 7852597349) (lf 135249057988616) (lf 7852597349) (lf 7852597349)) (lf 3162439)))) (node (node (node (node (lf 1335431) (lf 3539285) (lf 1335431) (lf 1335431)) (node (lf 10551816850382935736334) (lf 8264852997332330070040) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1630403) (lf 85221278351368) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 1044953869933412360) (lf 1892455) (lf 1892455))) (node (node (lf 6198790635083801870468) (lf 107212047974416) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560118005452542083208) (lf 98966515908636) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8707854109071898132676) (lf 747682760227078164) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040927441) (lf 9932505108) (lf 16040927441) (lf 16040927441))) (node (node (lf 1187857) (lf 13087637548) (lf 1187857) (lf 1187857)) (node (lf 31339638464533) (lf 1008901985317683246) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104422856248672278) (lf 118758262923300) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153055660596461752) (lf 107764488110136) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 47830836371475) (lf 6346382602065745772560) (lf 47830836371475) (lf 47830836371475)) (node (lf 11584834534455200006170) (lf 7896071250339426730030) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101321431) (lf 1153030366660919366) (lf 15101321431) (lf 15101321431)) (node (lf 3309861) (lf 1044949475108126776) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630814725) (lf 3490145) (lf 4630814725) (lf 4630814725)) (node (lf 1400995) (lf 7084360455804573614104) (lf 1400995) (lf 1400995)) (node (lf 8412670172895966150788) (lf 1130538755527983112) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911047) (lf 13959790604) (lf 16040911047) (lf 16040911047))) (node (node (lf 15944059559941) (lf 878297595318222876) (lf 15944059559941) (lf 15944059559941)) (node (lf 59926403915789) (lf 774711505488019486) (lf 59926403915789) (lf 59926403915789)) (node (lf 123709085556881) (lf 882790749182656534) (lf 123709085556881) (lf 123709085556881)) (node (lf 16443662547) (lf 1062968269248233492) (lf 16443662547) (lf 16443662547))) (node (node (lf 936828446616682632) (lf 1008905279020367907) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9002857885867424759956) (lf 1376328) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061571222) (lf 1130531060959739942) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3187075) (lf 140750642741316) (lf 3187075) (lf 3187075))) (node (node (lf 118208171532423) (lf 774711504548495376) (lf 118208171532423) (lf 118208171532423)) (node (lf 9224227824150015983770) (lf 8265006135112823734324) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 141302345441489) (lf 1062977065811017832) (lf 141302345441489) (lf 141302345441489)) (node (lf 3506479) (lf 1044949476047650886) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1543626759) (lf 3309933) (lf 1543626759) (lf 1543626759)) (node (lf 8412526040113757855906) (lf 6346391615862070296604) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1477237857281687620) (lf 138003205947404) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 15638241449) (lf 8707691942095406694412) (lf 15638241449) (lf 15638241449))) (node (node (lf 112709673787525) (lf 954849988058832926) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941189316623) (lf 95668115193886) (lf 26941189316623) (lf 26941189316623)) (node (lf 1744981) (lf 2056240) (lf 1744981) (lf 1744981)) (node (lf 1103514964915290292) (lf 936857584211116054) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 29139004497941) (lf 112163272884296) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107989973884518550) (lf 8264925065921484406828) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 778315) (lf 882806692436803640) (lf 778315) (lf 778315)) (node (lf 3293449) (lf 15839461484) (lf 3293449) (lf 3293449))) (node (node (lf 119307280507029) (lf 94567664025616) (lf 119307280507029) (lf 119307280507029)) (node (lf 12685058205) (lf 7896125303430559924288) (lf 12685058205) (lf 12685058205)) (node (lf 1876163) (lf 972858892499451912) (lf 1876163) (lf 1876163)) (lf 3350935))) (node (node (node (lf 13356032135) (lf 3391869) (lf 13356032135) (lf 13356032135)) (node (lf 11745419399) (lf 11275567132) (lf 11745419399) (lf 11745419399)) (node (lf 1495237412451287052) (lf 891797947900542990) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906726061) (lf 108861181181966) (lf 15906726061) (lf 15906726061))) (node (node (lf 2080514063) (lf 783720904101576748) (lf 2080514063) (lf 2080514063)) (node (lf 35737416622097) (lf 112160789856286) (lf 35737416622097) (lf 35737416622097)) (node (lf 119311307415701) (lf 16846258284) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577798361) (lf 107763280150566) (lf 16577798361) (lf 16577798361))) (node (node (lf 117108257235077) (lf 14362001475) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115288703129) (lf 11543314476) (lf 106115288703129) (lf 106115288703129)) (node (lf 1663131) (lf 1062957274601717828) (lf 1663131) (lf 1663131)) (node (lf 3375389) (lf 118758262046756) (lf 3375389) (lf 3375389))) (node (node (lf 1302683) (lf 105562780467216) (lf 1302683) (lf 1302683)) (node (lf 11806492703664705601592) (lf 123158993305676) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315693637) (lf 118756382998536) (lf 7315693637) (lf 7315693637)) (lf 3408201))))) (node (node (node (node (node (lf 548871) (lf 3457357) (lf 548871) (lf 548871)) (node (lf 1279038238836817932) (lf 117657408552976) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1153027620231151800) (lf 2056219) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906709733) (lf 8707745983091911983112) (lf 15906709733) (lf 15906709733))) (node (node (lf 9740205138888510980100) (lf 3539325) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 128104447402149) (lf 94568469331996) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912724082829) (lf 138003205963790) (lf 114912724082829) (lf 114912724082829)) (node (lf 1067481769849749676) (lf 135249460641806) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 87420906365063) (lf 864785690951942188) (lf 87420906365063) (lf 87420906365063)) (node (lf 1466419) (lf 783720904437121068) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406084) (lf 16509747227) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443580633) (lf 140748629475366) (lf 16443580633) (lf 16443580633))) (node (node (lf 117110136283269) (lf 5756068777307456864272) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953526441) (lf 116559775957036) (lf 12953526441) (lf 12953526441)) (node (lf 14832804045) (lf 1107993270875504708) (lf 14832804045) (lf 14832804045)) (node (lf 3522845) (lf 114362363183152) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 855771350710796430) (lf 92369177870360) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 55531042086981) (lf 114359612276744) (lf 55531042086981) (lf 55531042086981)) (node (lf 7986864231) (lf 7231763265011608305676) (lf 7986864231) (lf 7986864231))) (node (node (lf 756688309946753156) (lf 9664225296) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 11745468587) (lf 105563585773596) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898083468) (lf 114359612375060) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17248886993) (lf 14496727060) (lf 17248886993) (lf 17248886993))) (node (node (lf 10035244958226898321416) (lf 918829986596020270) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 93091568025198314593337364) (lf 1008905283852566580) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122610110881943) (lf 1130537657895387172) (lf 122610110881943) (lf 122610110881943)) (node (lf 208915800162364) (lf 129754720993336) (lf 208915800162364) (lf 208915800162364))) (node (node (lf 118207768879251) (lf 7822122127965194256400) (lf 118207768879251) (lf 118207768879251)) (node (lf 2056381) (lf 8265060175009817395246) (lf 2056381) (lf 2056381)) (node (lf 193522637217886) (lf 138004280246376) (lf 193522637217886) (lf 193522637217886)) (node (lf 3260711) (lf 1071971073677705284) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000375941) (lf 3309923) (lf 10000375941) (lf 10000375941)) (node (lf 10773348923200854310916) (lf 8265006119719660945432) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 56630687883271) (lf 16845471756) (lf 56630687883271) (lf 56630687883271)) (node (lf 9076870068535266164902) (lf 6125057699778824273932) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42334217805837) (lf 954870333855924252) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304812884133) (lf 6420241643651337650206) (lf 130304812884133) (lf 130304812884133)) (node (lf 5839167571) (lf 1044920335768289302) (lf 5839167571) (lf 5839167571)) (node (lf 7852679221) (lf 13959872534) (lf 7852679221) (lf 7852679221))) (node (node (lf 1543675923) (lf 13087703092) (lf 1543675923) (lf 1543675923)) (node (lf 12819308711) (lf 1008922876038611028) (lf 12819308711) (lf 12819308711)) (node (lf 14564384981) (lf 138001057775664) (lf 14564384981) (lf 14564384981)) (node (lf 3350935) (lf 130855172161606) (lf 3350935) (lf 3350935))) (node (node (lf 13745439023113) (lf 918826692624613392) (lf 13745439023113) (lf 13745439023113)) (node (lf 532541) (lf 8265060178308352278580) (lf 532541) (lf 532541)) (node (lf 1153045214564909264) (lf 1108013062084804712) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3162419) (lf 1153035867104739398) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4765048839) (lf 3277173) (lf 4765048839) (lf 4765048839)) (node (lf 56628003266567) (lf 8264852999531353325596) (lf 56628003266567) (lf 56628003266567)) (node (lf 630859) (lf 1071941932861472780) (lf 630859) (lf 630859)) (node (lf 7315742763) (lf 8707754992490189996044) (lf 7315742763) (lf 7315742763))) (node (node (lf 112710479093893) (lf 107213927809068) (lf 112710479093893) (lf 112710479093893)) (node (lf 91277957943850287122169870) (lf 98966650126366) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1531270608053633044) (lf 16845930564) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1684411689229664342) (lf 1062968269382451222) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 83418980840614172431630340) (lf 954875276826345539) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12953526453) (lf 7896017206044386557996) (lf 12953526453) (lf 12953526453)) (node (lf 1810635) (lf 138002669436984) (lf 1810635) (lf 1810635)) (node (lf 3457297) (lf 129757942218856) (lf 3457297) (lf 3457297))) (node (node (lf 119309428007049) (lf 8264925050528321617936) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362592287) (lf 116561118134336) (lf 4362592287) (lf 4362592287)) (node (lf 1892515) (lf 101164197019656) (lf 1892515) (lf 1892515)) (lf 3522881)))) (node (node (node (node (lf 1106053) (lf 3408207) (lf 1106053) (lf 1106053)) (node (lf 121506572181645) (lf 702645109585575960) (lf 121506572181645) (lf 121506572181645)) (node (lf 140750441906360) (lf 1130481580922486792) (lf 140750441906360) (lf 140750441906360)) (node (lf 16443613413) (lf 118761215557640) (lf 16443613413) (lf 16443613413))) (node (node (lf 84122371432583) (lf 1597475) (lf 84122371432583) (lf 84122371432583)) (node (lf 101716168319113) (lf 8264925057125391384604) (lf 101716168319113) (lf 101716168319113)) (node (lf 130306155323589) (lf 1071941932995690510) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943791) (lf 972886380693209102) (lf 16040943791) (lf 16040943791))) (node (node (lf 96217938911367) (lf 918841537910636588) (lf 96217938911367) (lf 96217938911367)) (node (lf 16308936883) (lf 918828893258481708) (lf 16308936883) (lf 16308936883)) (node (lf 9003002017000365523092) (lf 17181925504) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248755897) (lf 1703984) (lf 17248755897) (lf 17248755897))) (node (node (lf 7822230218758660702340) (lf 6641512492847125954576) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 499763) (lf 810743595270570030) (lf 499763) (lf 499763)) (node (lf 1826911) (lf 118760544624710) (lf 1826911) (lf 1826911)) (node (lf 3473695) (lf 118760543928368) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483101701) (lf 3490139) (lf 2483101701) (lf 2483101701)) (node (lf 8191210140077751713934) (lf 7527046284777389129752) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681115943859833552900) (lf 1130531058946473992) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986798631) (lf 7231799293808627335180) (lf 7986798631) (lf 7986798631))) (node (node (lf 13624254603) (lf 878307490654584856) (lf 13624254603) (lf 13624254603)) (node (lf 15772016811) (lf 8265060165114212745244) (lf 15772016811) (lf 15772016811)) (node (lf 6375923727) (lf 1130531059751780372) (lf 6375923727) (lf 6375923727)) (node (lf 140753462198480) (lf 135249863294996) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 1225005488064790536) (lf 11678277678) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 134702322573461) (lf 954868685393788992) (lf 134702322573461) (lf 134702322573461)) (node (lf 118211661586583) (lf 1130511269750145062) (lf 118211661586583) (lf 118211661586583)) (node (lf 8657838145) (lf 13960249412) (lf 8657838145) (lf 8657838145))) (node (node (lf 10268893319) (lf 6420178585559972954128) (lf 10268893319) (lf 10268893319)) (node (lf 2056383) (lf 8265105211006091182126) (lf 2056383) (lf 2056383)) (node (lf 23623368801) (lf 134154378502260) (lf 23623368801) (lf 23623368801)) (node (lf 3375405) (lf 1044953873959944260) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221666949) (lf 3228009) (lf 13221666949) (lf 13221666949)) (node (lf 125905692598437) (lf 7896125281440327368728) (lf 125905692598437) (lf 125905692598437)) (node (lf 126457193447558) (lf 828747552983023628) (lf 126457193447558) (lf 126457193447558)) (node (lf 1621353597059760200) (lf 7231871351402665394188) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 95117487743115) (lf 774708756708950046) (lf 95117487743115) (lf 95117487743115)) (node (lf 1062952877763674276) (lf 7822194193255813709854) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14430150867) (lf 1130534358420930582) (lf 14430150867) (lf 14430150867)) (node (lf 16443662549) (lf 135249997512726) (lf 16443662549) (lf 16443662549))) (node (node (lf 14161191059) (lf 954868679756505152) (lf 14161191059) (lf 14161191059)) (node (lf 12013854871) (lf 15033761888) (lf 12013854871) (lf 12013854871)) (node (lf 14564384921) (lf 13959913520) (lf 14564384921) (lf 14564384921)) (node (lf 3514795) (lf 1769680) (lf 3514795) (lf 3514795))) (node (node (lf 10330428896601853558792) (lf 6420241635954756255760) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4094009373) (lf 116560312827956) (lf 4094009373) (lf 4094009373)) (node (lf 876647) (lf 1130537662861443182) (lf 876647) (lf 876647)) (node (lf 3522869) (lf 127557846040680) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11208302727) (lf 3277175) (lf 11208302727) (lf 11208302727)) (node (lf 1324114368157466630) (lf 810740302372831260) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1053954476615417994) (lf 698140415144149006) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9224444023324234301610) (lf 1062968268711362572) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7526974222789667537028) (lf 13087604808) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1071961176664260774) (lf 7896071241543333707806) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311307530437) (lf 2056400) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023655) (lf 13959987236) (lf 2023655) (lf 2023655))) (node (node (lf 99516339626131) (lf 1008918479804039244) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953526441) (lf 7527136367765052981292) (lf 12953526441) (lf 12953526441)) (node (lf 1827019) (lf 1130512371275055172) (lf 1827019) (lf 1827019)) (node (lf 3277077) (lf 135255768875116) (lf 3277077) (lf 3277077))) (node (node (lf 7969822186296669536392) (lf 7527082309176361648144) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953575583) (lf 13690830920) (lf 12953575583) (lf 12953575583)) (node (lf 8929278100447367282850) (lf 14496628744) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260741)))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 1597573) (lf 1597573)) (node (lf 990895282651873420) (lf 85772107743256) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 614467) (lf 16845438984) (lf 614467) (lf 614467)) (node (lf 16443547813) (lf 1098992667415445512) (lf 16443547813) (lf 16443547813))) (node (node (lf 92918464454789) (lf 810727102260609040) (lf 92918464454789) (lf 92918464454789)) (node (lf 828755251310133384) (lf 7527082315773431414812) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 130306960629957) (lf 10403086356) (lf 130306960629957) (lf 130306960629957)) (node (lf 17248936173) (lf 82473304375316) (lf 17248936173) (lf 17248936173))) (node (node (lf 783713206245908618) (lf 1008913530458210348) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1482805) (lf 11544100908) (lf 1482805) (lf 1482805)) (node (lf 65426780905495) (lf 882795697320525860) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153056760913395896) (lf 15972810800) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 17044108140563) (lf 83572547584016) (lf 17044108140563) (lf 17044108140563)) (node (lf 417835) (lf 864786790799114286) (lf 417835) (lf 417835)) (node (lf 778327) (lf 1062958374113345606) (lf 778327) (lf 778327)) (node (lf 3195173) (lf 936856486981173304) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630618117) (lf 3408225) (lf 4630618117) (lf 4630618117)) (node (lf 417827) (lf 7895990173451506008088) (lf 417827) (lf 417827)) (node (lf 954875284410613892) (lf 1130534357481406472) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15638257863) (lf 9395634188) (lf 15638257863) (lf 15638257863))) (node (node (lf 15944059559947) (lf 10200834072) (lf 15944059559947) (lf 15944059559947)) (node (lf 26941055082509) (lf 116558702215196) (lf 26941055082509) (lf 26941055082509)) (node (lf 1504262754990112782) (lf 10403102742) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 7986913395) (lf 972886381095862292) (lf 7986913395) (lf 7986913395))) (node (node (lf 114908697043081) (lf 107214463893556) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702322458773) (lf 112161460944968) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116066455) (lf 138002669289510) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248821441) (lf 130855037943876) (lf 17248821441) (lf 17248821441))) (node (node (lf 118208171532435) (lf 7526983229984559317008) (lf 118208171532435) (lf 118208171532435)) (node (lf 1400987) (lf 7527136372163099492404) (lf 1400987) (lf 1400987)) (node (lf 123709890961617) (lf 138004280311912) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522861) (lf 9445795923012080205892) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1543577607) (lf 3178861) (lf 1543577607) (lf 1543577607)) (node (lf 125906229502117) (lf 117657945423896) (lf 125906229502117) (lf 125906229502117)) (node (lf 40136939708425) (lf 891797947766325260) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257833) (lf 114358604922892) (lf 15638257833) (lf 15638257833))) (node (node (lf 112711552835723) (lf 864777994370547742) (lf 112711552835723) (lf 112711552835723)) (node (lf 1062952877763625100) (lf 7084333437505344225310) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14430134419) (lf 16845684774) (lf 14430134419) (lf 14430134419)) (node (lf 16443547829) (lf 936849887629606934) (lf 16443547829) (lf 16443547829))) (node (node (lf 15944596496403) (lf 12885426211) (lf 15944596496403) (lf 15944596496403)) (node (lf 1107989974287270038) (lf 7527055302971760164908) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 15101272217) (lf 138004279394352) (lf 15101272217) (lf 15101272217)) (node (lf 3211529) (lf 16510484598) (lf 3211529) (lf 3211529))) (node (node (lf 1261038683667202056) (lf 7527046280379342618640) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 12953559213) (lf 954868679756546112) (lf 12953559213) (lf 12953559213)) (node (lf 1892581) (lf 78074452492296) (lf 1892581) (lf 1892581)) (node (lf 3359035) (lf 1153049061915361384) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355835527) (lf 3187075) (lf 13355835527) (lf 13355835527)) (node (lf 11342766215) (lf 954855490448949276) (lf 11342766215) (lf 11342766215)) (node (lf 59928551710733) (lf 85221681004558) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315497005) (lf 9529851918) (lf 7315497005) (lf 7315497005))) (node (node (lf 7527046286980976582788) (lf 1376419) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8781505959233624260750) (lf 7822338308443889827870) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510599237829) (lf 15570526312) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577896633) (lf 135250937036836) (lf 16577896633) (lf 16577896633))) (node (node (lf 99516339658901) (lf 1008922877850550356) (lf 99516339658901) (lf 99516339658901)) (node (lf 1515689) (lf 105564659515436) (lf 1515689) (lf 1515689)) (node (lf 2056403) (lf 138003206406212) (lf 2056403) (lf 2056403)) (node (lf 3326231) (lf 135256305746036) (lf 3326231) (lf 3326231))) (node (node (lf 237595) (lf 7527136352371890192400) (lf 237595) (lf 237595)) (node (lf 1581121) (lf 116561923440716) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 140746616209416) (lf 7047258181) (lf 7047258181)) (lf 3211591)))) (node (node (node (node (lf 1597575) (lf 3359063) (lf 1597575) (lf 1597575)) (node (lf 10551960965571011592206) (lf 86871619387416) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1663171) (lf 882790748243132424) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 1062968268442927112) (lf 7449944167) (lf 7449944167))) (node (node (lf 684626317392527492) (lf 918813493921603600) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1044936279962468488) (lf 864776895194464284) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8117504253868195217548) (lf 882790749048438804) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17248936145) (lf 101165002326036) (lf 17248936145) (lf 17248936145))) (node (node (lf 9346855575561) (lf 864786796906020910) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325255864357) (lf 11678318638) (lf 64325255864357) (lf 64325255864357)) (node (lf 12618104422856248573974) (lf 1044925283906158628) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056435) (lf 108863999754296) (lf 2056435) (lf 2056435))) (node (node (lf 10256524826167014998022) (lf 6420169578360718196752) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1564861) (lf 8265006131814288850990) (lf 1564861) (lf 1564861)) (node (lf 15101321375) (lf 1153059506604736582) (lf 15101321375) (lf 15101321375)) (node (lf 3326245) (lf 936857587298123844) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9463472261) (lf 3514795) (lf 9463472261) (lf 9463472261)) (node (lf 1466531) (lf 810731500642664472) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 698136016963354636) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 14496661516) (lf 16040911015) (lf 16040911015))) (node (node (lf 24740957921293) (lf 864776894858919964) (lf 24740957921293) (lf 24740957921293)) (node (lf 90671650296583557193433100) (lf 864783498035593246) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14027432081) (lf 1130511268676403222) (lf 14027432081) (lf 14027432081)) (node (lf 16577880275) (lf 1098997066267262996) (lf 16577880275) (lf 16577880275))) (node (node (lf 114358941237388) (lf 1008905279020490804) (lf 114358941237388) (lf 114358941237388)) (node (lf 9002839869819446395028) (lf 963882481718313036) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076770979996205891734) (lf 1062940781927301158) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195139) (lf 13960265798) (lf 3195139) (lf 3195139))) (node (node (lf 14429708439) (lf 783718703803252752) (lf 14429708439) (lf 14429708439)) (node (lf 1548349) (lf 105565196386356) (lf 1548349) (lf 1548349)) (node (lf 9445746397716005191888) (lf 1130533264412213352) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3178801) (lf 1062963874557165638) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2617368583) (lf 3342701) (lf 2617368583) (lf 2617368583)) (node (lf 8412490009117514285188) (lf 6641539521041959993372) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1477220814650114056) (lf 1044920335097200652) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 15638241449) (lf 972885281047347212) (lf 15638241449) (lf 15638241449))) (node (node (lf 95118293082253) (lf 1008893184392585246) (lf 95118293082253) (lf 95118293082253)) (node (lf 61026184060967) (lf 7084360459103108497438) (lf 61026184060967) (lf 61026184060967)) (node (lf 64327135158341) (lf 12349300792) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023543) (lf 972886381230080022) (lf 2023543) (lf 2023543))) (node (node (lf 46731190542357) (lf 116561319460936) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515577) (lf 95669054717996) (lf 1515577) (lf 1515577)) (node (lf 680011) (lf 1130511270958104632) (lf 680011) (lf 680011)) (node (lf 3326217) (lf 15973679214) (lf 3326217) (lf 3326217))) (node (node (lf 119307280507017) (lf 7084333429808762830864) (lf 119307280507017) (lf 119307280507017)) (node (lf 12684992669) (lf 8265060184905422045248) (lf 12684992669) (lf 12684992669)) (node (lf 1876131) (lf 82472499068936) (lf 1876131) (lf 1876131)) (lf 3375425))) (node (node (node (lf 7305658333200028598407) (lf 3416479) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15503581351) (lf 6641602571436743295004) (lf 15503581351) (lf 15503581351)) (node (lf 1495254455082893324) (lf 1130512367651176462) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 130307900154029) (lf 13959806990) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3154255887) (lf 783720897659125804) (lf 3154255887) (lf 3154255887)) (node (lf 35737416605713) (lf 116558836432926) (lf 35737416605713) (lf 35737416605713)) (node (lf 134704738771093) (lf 15973179502) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577667257) (lf 108862791794726) (lf 16577667257) (lf 16577667257))) (node (node (lf 117110136316053) (lf 14362894422) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953526453) (lf 7822338316140471222316) (lf 12953526453) (lf 12953526453)) (node (lf 9224371956932425629850) (lf 1130533261996294212) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3391773) (lf 1062963872409681958) (lf 3391773) (lf 3391773))) (node (node (lf 1269907) (lf 918813493921644560) (lf 1269907) (lf 1269907)) (node (lf 11806492703664705601584) (lf 117661971955796) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7315693605) (lf 1152996279987863560) (lf 7315693605) (lf 7315693605)) (lf 3457353))))) (node (node (node (node (node (lf 286739) (lf 3490125) (lf 286739) (lf 286739)) (node (lf 1279055281468424212) (lf 123154966773776) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1153027620231151800) (lf 138005084799003) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443580645) (lf 936857583271591944) (lf 16443580645) (lf 16443580645))) (node (node (lf 9740205143286557491204) (lf 3383707) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 101716168335497) (lf 7084333436405832597532) (lf 101716168335497) (lf 101716168335497)) (node (lf 112713566560397) (lf 1044920335231418382) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 140747018862606) (lf 1957999) (lf 1957999))) (node (node (lf 96216999387271) (lf 878307491996762156) (lf 96216999387271) (lf 96216999387271)) (node (lf 11289920812058490978322) (lf 810742502201393196) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 8117540287063797563540) (lf 16510050422) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443580601) (lf 12348489776) (lf 16443580601) (lf 16443580601))) (node (node (lf 6641530511650192507012) (lf 5829855753602429288464) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953526425) (lf 8265105209906579554348) (lf 12953526425) (lf 12953526425)) (node (lf 14832803997) (lf 1130538759554515012) (lf 14832803997) (lf 14832803997)) (node (lf 3359007) (lf 118760409694256) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1089541) (lf 3391835) (lf 1089541) (lf 1089541)) (node (lf 999886538786652302) (lf 954855490180513816) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 46734412128261) (lf 138002669043720) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449927751) (lf 7305550241306580729868) (lf 7449927751) (lf 7449927751))) (node (node (lf 1006739467) (lf 13087408144) (lf 1006739467) (lf 1006739467)) (node (lf 11611234443) (lf 954848888547246108) (lf 11611234443) (lf 11611234443)) (node (lf 7449698375) (lf 138002669142036) (lf 7449698375) (lf 7449698375)) (node (lf 1153052362330144976) (lf 127553281785876) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 1224988445433233416) (lf 918841538044854318) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 93091568025196665124454420) (lf 12080971828) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804250415303) (lf 1153011674963247140) (lf 135804250415303) (lf 135804250415303)) (node (lf 208915800096828) (lf 135252279214136) (lf 208915800096828) (lf 208915800096828))) (node (node (lf 87421443301511) (lf 85771570872336) (lf 87421443301511) (lf 87421443301511)) (node (lf 1564851) (lf 112161863598126) (lf 1564851) (lf 1564851)) (node (lf 23623114846) (lf 129756331991148) (lf 23623114846) (lf 23623114846)) (node (lf 3309863) (lf 1098992671441977412) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074117765) (lf 3342691) (lf 11074117765) (lf 11074117765)) (node (lf 10773348927598900822020) (lf 105563317338136) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 98531217821732469624815622) (lf 738675560435449868) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 7305649320498383061004) (lf 1908841) (lf 1908841))) (node (node (lf 80999653353768227677749252) (lf 963877533110681628) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739076749) (lf 6641602572536254922782) (lf 130303739076749) (lf 130303739076749)) (node (lf 7718215763) (lf 1130531059885998102) (lf 7718215763) (lf 7718215763)) (node (lf 7852564533) (lf 14496743446) (lf 7852564533) (lf 7852564533))) (node (node (lf 3422740499) (lf 107215269199936) (lf 3422740499) (lf 3422740499)) (node (lf 12416508055) (lf 14228455508) (lf 12416508055) (lf 12416508055)) (node (lf 119311441764505) (lf 107762541953072) (lf 119311441764505) (lf 119311441764505)) (node (lf 3416479) (lf 134153707094086) (lf 3416479) (lf 3416479))) (node (node (lf 31337759301653) (lf 954855489643642896) (lf 31337759301653) (lf 31337759301653)) (node (lf 4094074925) (lf 112162266251316) (lf 4094074925) (lf 4094074925)) (node (lf 1153045214430691536) (lf 1071986464089030764) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3195187) (lf 1044953874094161990) (lf 3195187) (lf 3195187)))) (node (node (node (lf 79187223900077411688054791) (lf 3162487) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1324083581831888902) (lf 86871887822876) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 876619) (lf 1098963530625744908) (lf 876619) (lf 876619)) (node (lf 16040960235) (lf 9445624755439914237964) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552835717) (lf 95668787241006) (lf 112711552835717) (lf 112711552835717)) (node (lf 96218744414351) (lf 864777994706092062) (lf 96218744414351) (lf 96218744414351)) (node (lf 1531287650685304852) (lf 13288824902) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 16577880279) (lf 11006246948) (lf 16577880279) (lf 16577880279))) (node (node (lf 86321931657363) (lf 963882476215304259) (lf 86321931657363) (lf 86321931657363)) (node (lf 12416622761) (lf 8264952087519248678956) (lf 12416622761) (lf 12416622761)) (node (lf 2056413) (lf 138003206307896) (lf 2056413) (lf 2056413)) (node (lf 3490065) (lf 130857453863016) (lf 3490065) (lf 3490065))) (node (node (lf 828746454143238280) (lf 95667175669776) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4228243487) (lf 8265105220901695832128) (lf 4228243487) (lf 4228243487)) (node (lf 1990891) (lf 107761266884616) (lf 1990891) (lf 1990891)) (lf 3547567)))) (node (node (node (node (lf 1138821) (lf 3457359) (lf 1138821) (lf 1138821)) (node (lf 846763051944411276) (lf 7526974227183351070744) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1597507) (lf 698139315229851656) (lf 1597507) (lf 1597507)) (node (lf 15906676933) (lf 1044949471886901256) (lf 15906676933) (lf 15906676933))) (node (node (lf 92918464454791) (lf 684626312694005776) (lf 92918464454791) (lf 92918464454791)) (node (lf 128105521160357) (lf 95667980976156) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912724033677) (lf 1130534357884059662) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911023) (lf 1044953870336065550) (lf 16040911023) (lf 16040911023))) (node (node (lf 6420178585566483398790) (lf 954857684640227372) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1466515) (lf 954857690277511212) (lf 1466515) (lf 1466515)) (node (lf 9003002018649834291348) (lf 747687708499165220) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 15638143161) (lf 1769520) (lf 15638143161) (lf 15638143161))) (node (node (lf 7822230220957683957892) (lf 7084234350616960499728) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 516147) (lf 7527082325669036064814) (lf 516147) (lf 516147)) (node (lf 6510338135) (lf 138003206422598) (lf 6510338135) (lf 6510338135)) (node (lf 3490079) (lf 1153030364848504880) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630585349) (lf 3539291) (lf 4630585349) (lf 4630585349)) (node (lf 303139) (lf 7822194189957278826520) (lf 303139) (lf 303139)) (node (lf 125908377247941) (lf 1062934733338279944) (lf 125908377247941) (lf 125908377247941)) (node (lf 6912794663) (lf 972859992279531532) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624270987) (lf 107212584845336) (lf 13624270987) (lf 13624270987)) (node (lf 8633859947400709554314) (lf 112160655638556) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449665551) (lf 1062934734143586324) (lf 7449665551) (lf 7449665551)) (node (lf 140753462165712) (lf 972867689397911572) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 79724190736521) (lf 11677491246) (lf 79724190736521) (lf 79724190736521)) (node (lf 101716973625493) (lf 963875884648546368) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116164759) (lf 891803996086911014) (lf 135804116164759) (lf 135804116164759)) (node (lf 211114890362944) (lf 14497120324) (lf 211114890362944) (lf 211114890362944))) (node (node (lf 118207768879239) (lf 6641539514444890226704) (lf 118207768879239) (lf 118207768879239)) (node (lf 1466539) (lf 117659421818926) (lf 1466539) (lf 1466539)) (node (lf 123710025179345) (lf 138005085552756) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391789) (lf 1062968272469459012) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221798021) (lf 3260777) (lf 13221798021) (lf 13221798021)) (node (lf 99517145063557) (lf 112160387203096) (lf 99517145063557) (lf 99517145063557)) (node (lf 1035945575395639430) (lf 1130504670935449612) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 197919140266056) (lf 7305658327697637818380) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 112709673787531) (lf 774706001822973982) (lf 112709673787531) (lf 112709673787531)) (node (lf 1062944631225090188) (lf 7895981169550786134046) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16309199059) (lf 11007123492) (lf 16309199059) (lf 16309199059)) (node (lf 16443662517) (lf 140747555733526) (lf 16443662517) (lf 16443662517))) (node (node (lf 14161207443) (lf 954870336271843392) (lf 14161207443) (lf 14161207443)) (node (lf 16577257623) (lf 6641611587432091074604) (lf 16577257623) (lf 16577257623)) (node (lf 15101272277) (lf 16846028848) (lf 15101272277) (lf 15101272277)) (node (lf 3547567) (lf 15570960488) (lf 3547567) (lf 3547567))) (node (node (lf 1261021641035644936) (lf 6641602564839673528336) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 499757) (lf 117659824472116) (lf 499757) (lf 499757)) (node (lf 876611) (lf 1108016360619688046) (lf 876611) (lf 876611)) (node (lf 3178809) (lf 129756869296236) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13355786375) (lf 3309943) (lf 13355786375) (lf 13355786375)) (node (lf 11745435815) (lf 864783497901375516) (lf 11745435815) (lf 11745435815)) (node (lf 1679437) (lf 10403037198) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 9445795892225754628108) (lf 1941613) (lf 1941613))) (node (node (lf 7527046280383705464964) (lf 116561320149076) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1071952929991475342) (lf 8265006123018195828766) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 119311307530389) (lf 1769499) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023639) (lf 14496858148) (lf 2023639) (lf 2023639))) (node (node (lf 117108525670547) (lf 13690830915) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526425) (lf 7822284272944942678060) (lf 12953526425) (lf 12953526425)) (node (lf 2056415) (lf 114362363895876) (lf 2056415) (lf 2056415)) (node (lf 3162391) (lf 140753327095916) (lf 3162391) (lf 3162391))) (node (node (lf 972878684850667656) (lf 7822230214356251344912) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564847) (lf 14227767368) (lf 1564847) (lf 1564847)) (node (lf 1876069) (lf 127552476479496) (lf 1876069) (lf 1876069)) (lf 3293509)))) (node (node (node (node (lf 1138823) (lf 3424597) (lf 1138823) (lf 1138823)) (node (lf 8117414155484147122316) (lf 6346391613663047041048) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 680003) (lf 738675560167014408) (lf 680003) (lf 680003)) (node (lf 15369543845) (lf 1107999866670202888) (lf 15369543845) (lf 15369543845))) (node (node (lf 92919001325701) (lf 864770297789153296) (lf 92919001325701) (lf 92919001325701)) (node (lf 1044936279962468516) (lf 7896017197248293535772) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 121509793800333) (lf 16845537300) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040960209) (lf 936831195797438484) (lf 16040960209) (lf 16040960209))) (node (node (lf 783713206245908614) (lf 11543085091) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 31339638579237) (lf 864786797241565230) (lf 31339638579237) (lf 31339638579237)) (node (lf 12618104422856248672326) (lf 891802896575283236) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1108019664322756792) (lf 16509747248) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 47830836387863) (lf 5829873768000938803216) (lf 47830836387863) (lf 47830836387863)) (node (lf 417819) (lf 7527136368864564609070) (lf 417819) (lf 417819)) (node (lf 6376054815) (lf 1071965573368102982) (lf 6376054815) (lf 6376054815)) (node (lf 3227941) (lf 936857586492817464) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483200005) (lf 3440993) (lf 2483200005) (lf 2483200005)) (node (lf 1351843) (lf 8264925054926368129048) (lf 1351843) (lf 1351843)) (node (lf 1026932878448541828) (lf 1130537656016338952) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638257831) (lf 107761535320076) (lf 15638257831) (lf 15638257831))) (node (node (lf 42332338626571) (lf 10201096216) (lf 42332338626571) (lf 42332338626571)) (node (lf 59926672416805) (lf 117658213859356) (lf 59926672416805) (lf 59926672416805)) (node (lf 1504262754990080014) (lf 738675561106538518) (lf 1504262754990080014) (lf 1504262754990080014)) (node (lf 7852679219) (lf 1062963871201722388) (lf 7852679219) (lf 7852679219))) (node (node (lf 79724123619464) (lf 918833285130903604) (lf 79724123619464) (lf 79724123619464)) (node (lf 6936804533563976614036) (lf 116559507521608) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061571270) (lf 138003206160422) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17248821441) (lf 134153572876356) (lf 17248821441) (lf 17248821441))) (node (node (lf 14429642899) (lf 7822131135164449013776) (lf 14429642899) (lf 14429642899)) (node (lf 2056363) (lf 7822284277342989189172) (lf 2056363) (lf 2056363)) (node (lf 141302345474265) (lf 138004548747372) (lf 141302345474265) (lf 141302345474265)) (node (lf 3359023) (lf 9445831951809099235396) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617319431) (lf 3195245) (lf 2617319431) (lf 2617319431)) (node (lf 125906229436549) (lf 123155503644696) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259986953) (lf 114359612309516) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257833) (lf 7231952416195958210572) (lf 15638257833) (lf 15638257833))) (node (node (lf 86321394720901) (lf 878307491057238046) (lf 86321394720901) (lf 86321394720901)) (node (lf 1433647) (lf 7895990176750040891422) (lf 1433647) (lf 1433647)) (node (lf 16309182611) (lf 393243) (lf 16309182611) (lf 16309182611)) (node (lf 16443416757) (lf 936856484699471894) (lf 16443416757) (lf 16443416757))) (node (node (lf 29139004465171) (lf 12885450816) (lf 29139004465171) (lf 29139004465171)) (node (lf 1107986675349635222) (lf 7822203208151649861676) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1008925627905638552) (lf 129752774836272) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3227913) (lf 17181573248) (lf 3227913) (lf 3227913))) (node (node (lf 84122774184073) (lf 7822194185559232315408) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559197) (lf 12885491776) (lf 12953559197) (lf 12953559197)) (node (lf 1925349) (lf 81372987424776) (lf 1925349) (lf 1925349)) (node (lf 3391803) (lf 1062977069904658536) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208417415) (lf 3219847) (lf 11208417415) (lf 11208417415)) (node (lf 15503532199) (lf 963862689703706652) (lf 15503532199) (lf 15503532199)) (node (lf 59928551661581) (lf 1130504671069667342) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429720636300764741676) (lf 101164599672846) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1171471) (lf 1597608) (lf 1171471) (lf 1171471)) (node (lf 35737416622125) (lf 7896125284738862252062) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510599237781) (lf 16846225512) (lf 121510599237781) (lf 121510599237781)) (node (lf 17249001705) (lf 140748495257636) (lf 17249001705) (lf 17249001705))) (node (node (lf 117108525703317) (lf 14227767363) (lf 117108525703317) (lf 117108525703317)) (node (lf 1515673) (lf 918828887084433452) (lf 1515673) (lf 1515673)) (node (lf 1728667) (lf 1044942876092203076) (lf 1728667) (lf 1728667)) (node (lf 3424537) (lf 140753863966836) (lf 3424537) (lf 3424537))) (node (node (lf 253979) (lf 7822284257551779889168) (lf 253979) (lf 253979)) (node (lf 70922862534705) (lf 8265105227498765598796) (lf 70922862534705) (lf 70922862534705)) (node (lf 7047258149) (lf 9002758780282980319240) (lf 7047258149) (lf 7047258149)) (lf 3293511)))) (node (node (node (node (lf 1204363) (lf 3408215) (lf 1204363) (lf 1204363)) (node (lf 10551960982613777399830) (lf 774711505085366296) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1728707) (lf 1130511267736879112) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 9445795890026731372552) (lf 7986815079) (lf 7986815079))) (node (node (lf 756683911430455428) (lf 954842291477438480) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1044936279962452104) (lf 7822284264148849655836) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8707800064226900869260) (lf 1130511268542185492) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17248919785) (lf 107762072190996) (lf 17248919785) (lf 17248919785))) (node (node (lf 26939175854093) (lf 878307492130979886) (lf 26939175854093) (lf 26939175854093)) (node (lf 64325255864341) (lf 864790095776448564) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441748167) (lf 1062939682415673380) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056427) (lf 13960151096) (lf 2056427) (lf 2056427))) (node (node (lf 10256777027746147745798) (lf 6641530507245635469328) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1548467) (lf 105564793733166) (lf 1548467) (lf 1548467)) (node (lf 14967038111) (lf 14497218715) (lf 14967038111) (lf 14967038111)) (node (lf 3162407) (lf 972886384317087812) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000343173) (lf 3539297) (lf 10000343173) (lf 10000343173)) (node (lf 1351717) (lf 8264952076524132401176) (lf 1351717) (lf 1351717)) (node (lf 5839069255) (lf 698139315498287116) (lf 5839069255) (lf 5839069255)) (node (lf 16577781959) (lf 127552744914956) (lf 16577781959) (lf 16577781959))) (node (node (lf 42333143965709) (lf 878307490923020316) (lf 42333143965709) (lf 42333143965709)) (node (lf 90673421238059478307651620) (lf 963862689837924382) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15101206673) (lf 891797948437413910) (lf 15101206673) (lf 15101206673)) (node (lf 9224480056519836713138) (lf 101165136543766) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114358941237384) (lf 1008913530995081268) (lf 114358941237384) (lf 114358941237384)) (node (lf 9002857884217955877012) (lf 1008918477992099916) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061472918) (lf 1130533259983028262) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3219847) (lf 14497136710) (lf 3219847) (lf 3219847))) (node (node (lf 14429642887) (lf 810740301567524880) (lf 14429642887) (lf 14429642887)) (node (lf 4362575925) (lf 954862082686779444) (lf 4362575925) (lf 4362575925)) (node (lf 1013431976714764496) (lf 1071984265065775208) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3211569) (lf 1071971073811923014) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4764852231) (lf 3285391) (lf 4764852231) (lf 4764852231)) (node (lf 8412526037914533249156) (lf 7084261378811794538524) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12101532526851584983048) (lf 1130531059214909452) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1908905) (lf 8707745985290935238668) (lf 1908905) (lf 1908905))) (node (node (lf 112710479126669) (lf 10603749406) (lf 112710479126669) (lf 112710479126669)) (node (lf 61026184060943) (lf 7527082316872943042590) (lf 61026184060943) (lf 61026184060943)) (node (lf 64327135158293) (lf 16845832248) (lf 64327135158293) (lf 64327135158293)) (node (lf 1684411689229664342) (lf 1044949472826425366) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 46732801155093) (lf 589859) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953542169) (lf 7084360466799689891884) (lf 35737953542169) (lf 35737953542169)) (node (lf 1558297153620230170) (lf 891813891691561016) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3195149) (lf 16376332404) (lf 3195149) (lf 3195149))) (node (node (lf 101715094446217) (lf 783705504831881232) (lf 101715094446217) (lf 101715094446217)) (node (lf 864795044384964764) (lf 112163071557696) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1925351) (lf 936831194992132104) (lf 1925351) (lf 1925351)) (lf 3408193))) (node (node (node (lf 1122313) (lf 3441021) (lf 1122313) (lf 1122313)) (node (lf 8486285992611741450374) (lf 774704902646890524) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12249124496039062568972) (lf 114359612325902) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15906676941) (lf 14496677902) (lf 15906676941) (lf 15906676941))) (node (node (lf 3154370575) (lf 878297596391964716) (lf 3154370575) (lf 3154370575)) (node (lf 1369129474381430828) (lf 8265105202209998159902) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 134705007206597) (lf 16846274670) (lf 134705007206597) (lf 134705007206597)) (node (lf 17248985321) (lf 127554489745446) (lf 17248985321) (lf 17248985321))) (node (node (lf 99516339626117) (lf 15033720928) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973658265) (lf 7896125292435443646508) (lf 101716973658265) (lf 101716973658265)) (node (lf 15101305045) (lf 1071964473856475204) (lf 15101305045) (lf 15101305045)) (node (lf 3440925) (lf 1153035864957255718) (lf 3440925) (lf 3440925))) (node (node (lf 1269899) (lf 9664266256) (lf 1269899) (lf 1269899)) (node (lf 11806492703664705568816) (lf 123159530176596) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 7852564549) (lf 936849886690082824) (lf 7852564549) (lf 7852564549)) (lf 3375437))))) (node (node (node (node (node (lf 548883) (lf 3539277) (lf 548883) (lf 548883)) (node (lf 1279055281468424204) (lf 6346382606463792283672) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 140750441922748) (lf 698134917183275016) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638241477) (lf 972886380290555912) (lf 15638241477) (lf 15638241477))) (node (node (lf 9740205143287027277830) (lf 3178881) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 128105521160359) (lf 783712101901647900) (lf 128105521160359) (lf 128105521160359)) (node (lf 130305886871693) (lf 1130531059349127182) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449960495) (lf 882783596853985294) (lf 7449960495) (lf 7449960495))) (node (node (lf 96217938927759) (lf 107213927022636) (lf 96217938927759) (lf 96217938927759)) (node (lf 1482931) (lf 864785697729937452) (lf 1482931) (lf 1482931)) (node (lf 9003002018649834406036) (lf 16846340214) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443449529) (lf 13153894448) (lf 16443449529) (lf 16443449529))) (node (node (lf 7822122132367603810436) (lf 756688309945827344) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416524441) (lf 117659287601196) (lf 12416524441) (lf 12416524441)) (node (lf 14832738461) (lf 114362498113606) (lf 14832738461) (lf 14832738461)) (node (lf 3408159) (lf 1153029265336860720) (lf 3408159) (lf 3408159)))) (node (node (node (lf 872488965) (lf 3440987) (lf 872488965) (lf 872488965)) (node (lf 999903581552459926) (lf 1008898685709058072) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 97926681079912863791333380) (lf 118757658787848) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927719) (lf 972855594232954892) (lf 7449927719) (lf 7449927719))) (node (node (lf 2885787659) (lf 878296495538143256) (lf 2885787659) (lf 2885787659)) (node (lf 15772000427) (lf 10469572636) (lf 15772000427) (lf 15772000427)) (node (lf 5033746447) (lf 118757658886164) (lf 5033746447) (lf 5033746447)) (node (lf 140753462198504) (lf 129752305074196) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 1225005488064806924) (lf 1008901980485607470) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 93091568025198314593222676) (lf 105564391145536) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441649815) (lf 91269867372582) (lf 119311441649815) (lf 119311441649815)) (node (lf 208914994790460) (lf 140749837434936) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 10671562903) (lf 756691608480759824) (lf 10671562903) (lf 10671562903)) (node (lf 1564843) (lf 8265096203806836424750) (lf 1564843) (lf 1564843)) (node (lf 193522637217886) (lf 130855843618926) (lf 193522637217886) (lf 193522637217886)) (node (lf 3326247) (lf 1107999870696734788) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221601413) (lf 3178857) (lf 13221601413) (lf 13221601413)) (node (lf 99517413531813) (lf 954846689523990552) (lf 99517413531813) (lf 99517413531813)) (node (lf 126458200121538) (lf 747682759690207244) (lf 126458200121538) (lf 126458200121538)) (node (lf 197919140266084) (lf 936838891842076684) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 81000834017446539126980612) (lf 10469531676) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304812884109) (lf 7084324430306089467934) (lf 130304812884109) (lf 130304812884109)) (node (lf 5704933395) (lf 1130533258909286422) (lf 5704933395) (lf 5704933395)) (node (lf 7852433461) (lf 127553416003606) (lf 7852433461) (lf 7852433461))) (node (node (lf 10134659219) (lf 918839882200670272) (lf 10134659219) (lf 10134659219)) (node (lf 16577405095) (lf 1008923975550238806) (lf 16577405095) (lf 16577405095)) (node (lf 15101272279) (lf 108862053597232) (lf 15101272279) (lf 15101272279)) (node (lf 3449251) (lf 135253218738246) (lf 3449251) (lf 3449251))) (node (node (lf 31337759301641) (lf 1008898685172187152) (lf 31337759301641) (lf 31337759301641)) (node (lf 4094074909) (lf 7896161325630509187124) (lf 4094074909) (lf 4094074909)) (node (lf 843877) (lf 1099008061853302892) (lf 843877) (lf 843877)) (node (lf 3391797) (lf 1062968272603676742) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9597689991) (lf 3211639) (lf 9597689991) (lf 9597689991)) (node (lf 1324114368627269666) (lf 774711505353801756) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 15772262603) (lf 1107970729880502284) (lf 15772262603) (lf 15772262603)) (node (lf 15906726091) (lf 1062963870664851468) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552966797) (lf 107214062026798) (lf 112711552966797) (lf 112711552966797)) (node (lf 131403384938639) (lf 7527136360068471586846) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544308434414017740820) (lf 16845946950) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023667) (lf 107763145932836) (lf 2023667) (lf 2023667))) (node (node (lf 99516071190675) (lf 1008918477656555596) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416622745) (lf 98967589650476) (lf 12416622745) (lf 12416622745)) (node (lf 1810587) (lf 1130537659237564472) (lf 1810587) (lf 1810587)) (node (lf 3522833) (lf 135255500439656) (lf 3522833) (lf 3522833))) (node (node (lf 972861642219094152) (lf 7084360451406527102992) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1581247) (lf 117660629778496) (lf 1581247) (lf 1581247)) (node (lf 1925315) (lf 108860778528776) (lf 1925315) (lf 1925315)) (lf 3195205)))) (node (node (node (node (lf 1204357) (lf 3539279) (lf 1204357) (lf 1204357)) (node (lf 990878240020267148) (lf 7895909108658213191704) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 565315) (lf 698140414741495816) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 1062963870396416008) (lf 15906676901) (lf 15906676901))) (node (node (lf 92919001325703) (lf 711647910458277904) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104447385737) (lf 7084360458003596869660) (lf 128104447385737) (lf 128104447385737)) (node (lf 121510062301325) (lf 698140415546802196) (lf 121510062301325) (lf 121510062301325)) (node (lf 131407344877742) (lf 1062968268845580302) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 711647915559436422) (lf 1008900885470511148) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1990835) (lf 963864889532268588) (lf 1990835) (lf 1990835)) (node (lf 1761367) (lf 90170355744804) (lf 1761367) (lf 1761367)) (node (lf 1153056760913527000) (lf 15570108464) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 7822230220957885309060) (lf 7526956208386795044880) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 516139) (lf 8264952088618760306734) (lf 516139) (lf 516139)) (node (lf 794719) (lf 1044943975603830854) (lf 794719) (lf 794719)) (node (lf 3522847) (lf 129756331606064) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 1409392645) (lf 1409392645)) (node (lf 319523) (lf 7895981166252251250712) (lf 319523) (lf 319523)) (node (lf 117111747289221) (lf 1130533257969762312) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040927463) (lf 90169349013516) (lf 16040927463) (lf 16040927463))) (node (node (lf 7453250302387237781643) (lf 918841536568459288) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1417261) (lf 7896161312436369653788) (lf 1417261) (lf 1417261)) (node (lf 1504262754990112838) (lf 1071941933398343700) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 140753327947984) (lf 936849887495389204) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 114908697059469) (lf 13087653934) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702591025317) (lf 1008911880922333248) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804653068487) (lf 1130512369261789222) (lf 135804653068487) (lf 135804653068487)) (node (lf 2105569) (lf 127556503011396) (lf 2105569) (lf 2105569))) (node (node (lf 14429659287) (lf 7084261372214724771856) (lf 14429659287) (lf 14429659287)) (node (lf 1466523) (lf 123156980039726) (lf 1466523) (lf 1466523)) (node (lf 141302345490649) (lf 135253890130038) (lf 141302345490649) (lf 141302345490649)) (node (lf 3457325) (lf 1153040265017032772) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1105927) (lf 3309929) (lf 1105927) (lf 1105927)) (node (lf 125906229469349) (lf 8265096191712208519192) (lf 125906229469349) (lf 125906229469349)) (node (lf 1035945575395639430) (lf 882790748511567884) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 197919140249672) (lf 972868788372684812) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 95118293049483) (lf 878296495940796446) (lf 95118293049483) (lf 95118293049483)) (node (lf 1062952877763674252) (lf 8264916051025648255006) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14295916691) (lf 16845668388) (lf 14295916691) (lf 14295916691)) (node (lf 134706483601589) (lf 972867689532129302) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 7748434236364146507923) (lf 963877535526600768) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855785096216887446) (lf 7084333445201925619756) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 123709622493337) (lf 16846094384) (lf 123709622493337) (lf 123709622493337)) (node (lf 3358983) (lf 15839395948) (lf 3358983) (lf 3358983))) (node (node (lf 1261038683667218452) (lf 7084324422609508073488) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 499741) (lf 123157382692916) (lf 499741) (lf 499741)) (node (lf 942115) (lf 1130538762373087342) (lf 942115) (lf 942115)) (node (lf 3211577) (lf 1062977069367787624) (lf 3211577) (lf 3211577)))) (node (node (node (lf 10134610055) (lf 3342711) (lf 10134610055) (lf 10134610055)) (node (lf 96218610196615) (lf 92369446305820) (lf 96218610196615) (lf 96218610196615)) (node (lf 59928551710789) (lf 738675560569667598) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742797) (lf 81373390077966) (lf 7315742797) (lf 7315742797))) (node (node (lf 7527046286980976582794) (lf 117660831776854) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1071961176664260750) (lf 105563719991326) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704470319301) (lf 1769627) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577896681) (lf 127554355527716) (lf 16577896681) (lf 16577896681))) (node (node (lf 117110136283283) (lf 13691805772) (lf 117110136283283) (lf 117110136283283)) (node (lf 1581241) (lf 7896071249239915102252) (lf 1581241) (lf 1581241)) (node (lf 1826971) (lf 138002669535300) (lf 1826971) (lf 1826971)) (node (lf 3211543) (lf 135255903092846) (lf 3211543) (lf 3211543))) (node (node (lf 972878684850651272) (lf 98965710602256) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1564831) (lf 14362001480) (lf 1564831) (lf 1564831)) (node (lf 7315726437) (lf 129751499767816) (lf 7315726437) (lf 7315726437)) (lf 3342661)))) (node (node (node (node (lf 1204359) (lf 3473749) (lf 1204359) (lf 1204359)) (node (lf 1302559) (lf 7895918115857467949080) (lf 1302559) (lf 1302559)) (node (lf 1614019) (lf 1130494775062216712) (lf 1614019) (lf 1614019)) (node (lf 9003074085041038983332) (lf 1153035862943989768) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 92919001391241) (lf 89619861930000) (lf 92919001391241) (lf 92919001391241)) (node (lf 1044928033423917192) (lf 8264952078723155656732) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130305886822541) (lf 738675560972320788) (lf 130305886822541) (lf 130305886822541)) (node (lf 17248936169) (lf 91269397528596) (lf 17248936169) (lf 17248936169))) (node (node (lf 783713206178758790) (lf 11543273516) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64324987412517) (lf 95668786495534) (lf 64324987412517) (lf 64324987412517)) (node (lf 12617996332616565440534) (lf 1130512369127571492) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1153056760108089528) (lf 17180917808) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 47830433718279) (lf 756690508969115664) (lf 47830433718279) (lf 47830433718279)) (node (lf 352283) (lf 7822284274044454305838) (lf 352283) (lf 352283)) (node (lf 778271) (lf 1098987171132375110) (lf 778271) (lf 778271)) (node (lf 3260709) (lf 972886383511781432) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630683653) (lf 3473761) (lf 4630683653) (lf 4630683653)) (node (lf 1368227) (lf 95667712540696) (lf 1368227) (lf 1368227)) (node (lf 1026937276495052932) (lf 1107970729612066824) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577847527) (lf 108861046964236) (lf 16577847527) (lf 16577847527))) (node (node (lf 42333143932939) (lf 13087473688) (lf 42333143932939) (lf 42333143932939)) (node (lf 59926672416781) (lf 123155772080156) (lf 59926672416781) (lf 59926672416781)) (node (lf 15101206733) (lf 747682760361295894) (lf 15101206733) (lf 15101206733)) (node (lf 16577896691) (lf 1044953870738718740) (lf 16577896691) (lf 16577896691))) (node (node (lf 936828446616682632) (lf 918841538447507508) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9002857885867424759972) (lf 117659019165768) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8191327264458147414166) (lf 1044926383417786406) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3162371) (lf 135253084520516) (lf 3162371) (lf 3162371))) (node (node (lf 10671546503) (lf 86871082516496) (lf 10671546503) (lf 10671546503)) (node (lf 2056347) (lf 7896071253637961613364) (lf 2056347) (lf 2056347)) (node (lf 141302345474257) (lf 138004682965102) (lf 141302345474257) (lf 141302345474257)) (node (lf 3457327) (lf 118761216065606) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4764803079) (lf 3244397) (lf 4764803079) (lf 4764803079)) (node (lf 6641602578041397330052) (lf 756691609286066204) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729259970569) (lf 118757658820620) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908965) (lf 7305739392490930634764) (lf 1908965) (lf 1908965))) (node (node (lf 95117487743109) (lf 918821190502998046) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941189349391) (lf 8264925058224903012382) (lf 26941189349391) (lf 26941189349391)) (node (lf 8929188018558074372242) (lf 1269808) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 134705544077493) (lf 8707745990788493377558) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 15944596496389) (lf 13087801408) (lf 15944596496389) (lf 15944596496389)) (node (lf 1107989974287171734) (lf 7895990184446622285868) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 778323) (lf 130852286480432) (lf 778323) (lf 778323)) (node (lf 3260681) (lf 15571026024) (lf 3260681) (lf 3260681))) (node (node (lf 101715094462613) (lf 8264916043329066860560) (lf 101715094462613) (lf 101715094462613)) (node (lf 12685058221) (lf 7822338327135587500096) (lf 12685058221) (lf 12685058221)) (node (lf 1990885) (lf 936830095480487944) (lf 1990885) (lf 1990885)) (lf 3506491))) (node (node (node (lf 13355901063) (lf 3375485) (lf 13355901063) (lf 13355901063)) (node (lf 127004935774343) (lf 1008898685977493532) (lf 127004935774343) (lf 127004935774343)) (node (lf 1495254455082893380) (lf 882790748645785614) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 15906726093) (lf 107761669537806) (lf 15906726093) (lf 15906726093))) (node (node (lf 25840603766799) (lf 783720896249823267) (lf 25840603766799) (lf 25840603766799)) (node (lf 26941189365777) (lf 8265060166213724373022) (lf 26941189365777) (lf 26941189365777)) (node (lf 134704738771141) (lf 15838961772) (lf 134704738771141) (lf 134704738771141)) (node (lf 17249001689) (lf 11140464678) (lf 17249001689) (lf 17249001689))) (node (node (lf 99516071190661) (lf 14228676692) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115288703145) (lf 954857684640268332) (lf 106115288703145) (lf 106115288703145)) (node (lf 2056395) (lf 1130531062973005892) (lf 2056395) (lf 2056395)) (node (lf 3522841) (lf 140753998184566) (lf 3522841) (lf 3522841))) (node (node (lf 1286299) (lf 8265006115321614434320) (lf 1286299) (lf 1286299)) (node (lf 11806208975238779568176) (lf 117661435084876) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852630117) (lf 114358336487432) (lf 7852630117) (lf 7852630117)) (lf 3342663)))) (node (node (node (node (lf 1597579) (lf 3424599) (lf 1597579) (lf 1597579)) (node (lf 10551960982613777399822) (lf 810740302104395800) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1613893) (lf 891797947497889800) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 78074720927756) (lf 7047274567) (lf 7047274567))) (node (node (lf 756688309476966532) (lf 963849490866397200) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 3154485291) (lf 7896071240443822080028) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898132620) (lf 891797948303196180) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906709713) (lf 108861583835156) (lf 15906709713) (lf 15906709713))) (node (node (lf 26939175854089) (lf 107214061240366) (lf 26939175854089) (lf 26939175854089)) (node (lf 64324987297813) (lf 954862088324022324) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441748119) (lf 1071946881670430756) (lf 119311441748119) (lf 119311441748119)) (node (lf 8658002029) (lf 14497022008) (lf 8658002029) (lf 8658002029))) (node (node (lf 87421443301523) (lf 7084252365015470014480) (lf 87421443301523) (lf 87421443301523)) (node (lf 1548459) (lf 918829986596061230) (lf 1548459) (lf 1548459)) (node (lf 123160269340830) (lf 16846094544) (lf 123160269340830) (lf 123160269340830)) (node (lf 3211559) (lf 1044949475913433156) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074084997) (lf 3162467) (lf 11074084997) (lf 11074084997)) (node (lf 10773132750418740527108) (lf 98966247473176) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 6912925767) (lf 698140415009931276) (lf 6912925767) (lf 6912925767)) (node (lf 16577781927) (lf 129751768203276) (lf 16577781927) (lf 16577781927))) (node (node (lf 42334217707533) (lf 107212853280796) (lf 42334217707533) (lf 42334217707533)) (node (lf 90673421238059478307651596) (lf 1008898686111711262) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 123159329734800) (lf 114359612391446) (lf 123159329734800) (lf 123159329734800)) (node (lf 2007157) (lf 107762206408726) (lf 2007157) (lf 2007157))) (node (node (lf 114358941221000) (lf 12080021539) (lf 114358941221000) (lf 114358941221000)) (node (lf 9002857885867424645268) (lf 13691584588) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798001593970114710) (lf 1071947981182058534) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260675) (lf 127556637229126) (lf 3260675) (lf 3260675))) (node (node (lf 7895918115861830975622) (lf 864783497096069136) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362575917) (lf 12080185396) (lf 4362575917) (lf 4362575917)) (node (lf 1153045214564942040) (lf 1130534363923857512) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3244337) (lf 1098992671576195142) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2617434119) (lf 3482023) (lf 2617434119) (lf 2617434119)) (node (lf 8412526040113556504708) (lf 7526983236581629083676) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1477237857281671176) (lf 1062926485121359884) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 7449976939) (lf 9445615748240659480588) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552868493) (lf 13087522846) (lf 112711552868493) (lf 112711552868493)) (node (lf 61026049777679) (lf 7822230222052832739358) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327135043605) (lf 13153894427) (lf 64327135043605) (lf 64327135043605)) (node (lf 205616661282918) (lf 1062963871335940118) (lf 205616661282918) (lf 205616661282918))) (node (node (lf 46731190509573) (lf 589891) (lf 46731190509573) (lf 46731190509573)) (node (lf 171527639564312) (lf 7527082324569524437036) (lf 171527639564312) (lf 171527639564312)) (node (lf 1827037) (lf 1130512370469748792) (lf 1827037) (lf 1827037)) (node (lf 3244301) (lf 16510550134) (lf 3244301) (lf 3244301))) (node (node (lf 119307280490633) (lf 7527055287578597376016) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564735) (lf 7896161332227578953792) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 90169080578056) (lf 1990887) (lf 1990887)) (lf 3473729))) (node (node (node (lf 40133852274697) (lf 3473789) (lf 40133852274697) (lf 40133852274697)) (node (lf 101716168335525) (lf 7527046286976412385308) (lf 101716168335525) (lf 101716168335525)) (node (lf 1495254455082844172) (lf 138002669092878) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 15906676909) (lf 127552879132686) (lf 15906676909) (lf 15906676909))) (node (node (lf 87420906365067) (lf 810742495423397932) (lf 87420906365067) (lf 87420906365067)) (node (lf 1369121227842879504) (lf 117658348077086) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 121510330671253) (lf 16375513115) (lf 121510330671253) (lf 121510330671253)) (node (lf 17248985305) (lf 130853024677926) (lf 17248985305) (lf 17248985305))) (node (node (lf 117108525670533) (lf 15033172035) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416622761) (lf 112161729380396) (lf 12416622761) (lf 12416622761)) (node (lf 15101305037) (lf 1130534361507938372) (lf 15101305037) (lf 15101305037)) (node (lf 3473693) (lf 1062968270456193062) (lf 3473693) (lf 3473693))) (node (node (lf 1286173) (lf 112159850332176) (lf 1286173) (lf 1286173)) (node (lf 11806492703664571351088) (lf 123159664394326) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 7852564517) (lf 936856483759947784) (lf 7852564517) (lf 7852564517)) (lf 3391821))))))
set_option maxRecDepth 524288 in
private def p35480 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb42145141882e45028a3c7650f0d451615583b8a28708bc315c62b04d545060258436a27f08bc316826aa17b08bc0e390bd010d44f616c8268a2770b5408b51398086427289bc8470c91214642887a6a26b0c743e6911aa267002c00d861109ee10da898c4f9030d44be41787a4a25b17bc32545238bca1a3a28fc5230a3e15ea29ec2db04d114ee29d85690a7944ae03c9052a253132c29c51278d6e18442f551258c2213dc8554ffd882e3ff2428c7d910a2191a723c02b004e391a891c6290a261112890d0f900ae213c0428759905e1d621abc1db00d2027a1aac355074a0d5a88fc03b025a436a84fc22d213d446e117911aa23b002c0df511b8c42017c13544478832111a88cc22f02860714135819d0f461dc642e8770a22f0a44050511580e6112a19fc24d03060cee19f839d0675444e2be85990b7944460d4859d0a71443e0ba85850a0d443629284468dbb174436e884110ea219a885c3c3079a2d72884c72b1695441e78f81c91d451b7e43988650dbd441611a804504ad440e1f18591212944060a38184a1ff00740689002a1fb02fc84c8673057e43ee43f87af90be1eba3d9c7e50f6543e630f864aa1ef0a7c17150f58c2a097a879c34d06920a52878c4f10af543be05480e884530e841cd859b045143b61f6834ea1d7051c0df50e98e5e170a873c7ff10f6202a872c7d910a1090e11680310572090a871c147031543861c190df8e62028a86ec0a90221436e05480eca1b305b486c45c58706028a2e1c5c50abe170a86cc58507f9084e0fb8212a1af0e0c20050d58b3616f2869c0a901d543460fe81f701d5433e26686bca19b02a408750cb84720a9401150c987d21002863c41100c61112431c85d10c5431618383b8a1870e841d982c8a183012c0c350bf846e18ec2f550bd84d642ee08a8750a173053428f84d6a16f019c09d50b581061e4e3c988750ea521a642587bf90d21efa859c64904d242c608a88468f7721cc3dd50af89c242b643e881590e22052855c417008210da43cc5eb0e361aec2bd474590f21d14854c8330b4d429e1e083f8884f103c21347f190e61fc2852c22d0485428e034809a8d731c6c35c50a18ebe1e5235cc6b90af5427e18c85f5006a09123e6c35f0f3a21cc3e6509d828e061a079c46308f103be077800d01e53ffe1f78ffea13707d41f280fd043d41de1f09076a1330f343398724a12f0f0c2c690958b520fec849c83910761f82113c1f9044d102e28c818f8e8e1e220c4c189001e063a204c235007e184c197828b04b9028e205839b08110286051800b014142460258432a11f134c01080170a7214dc31e844aa11b1d4c39ec0090e7a1cea845c66908d54226055848301d9113e03b844e8eeb21c43ba444f883214cc31e844ea10f181c21844fd80ae048427e8f08a10b17d412150658832419227ec12100aa013c8298ef6889b149422644ef89de13f42bd50838c361932840c30f077141fe2c1849ea0fb1b5438a507b860e0d4283cc04b031541de1e183faa0eb41a43e747d190ba1f42224c419089141ce20b8235009a008a838c4cb0af5124e3068493086141be836864a8ed321d43b44c8d991a322c2bd506da0d22122835c615009a10d23f6c82f0fd941a643a87928893149c22450678c66417a832c5270899418e0a483b88f37051c024833303151d0e3a1879a815f07f405750618832112282fc4190895417631c90578c820baa829c41920ad1d363c785a90e9a20f23c2d0530f09416e25890598e921e2a82bc64108953f962c08fe4a0ab0f6c10848099012414e4428830a0a305fc0b68022a09f0a8c17742118b0a0842826c5830a09412e20c844ea0931064320844ea07707dc81d504787aa101a822c7e90ebf21a43af503983ee40e2821c88510111fae0b187eb0ed721743b5485790d2215a820c57f09351f2e3a687ca8fcf21d43f3481b910a206a406c76510651d263a4880c8f5b21ec3d6503f9fe620ca81ec81b110a21da3a3c747103d40ee2c3903987aa084a81bc7ed105e1e627f3c5871fcd40d63e488710ef940ce32590318fce21d4424502f83f207f4087502d8f9221c443e502b85460baa814c7811101409e058866d203940961e98400a0470de47f542f386b20eb4179502181c6084a80fc23904760ee280ec2a3059d406e033809d001a043a3bdc7dd0ecb21ec3bd474b8e961d9280cc24707ae0b2280bc10b0451405619187dd0f8f21ec3e34899883610742bd48979132225c0114fe1879a3f82809c4c30a314046072825105a1403e0a886bf0a0d4036183900b85460f5c1dc420583e60812804cff30fb9401e1ec900582e60ff2801c213041e0f640c5500186e207b27ffc1f9034e089a7fec611086d20fe3c8811590e61e72089c113002a04523f1c74d0fc51ce639c883f0ba13fee1b8808f035607b23dbc85f0f6d1ed644287b49ff3051c0114ff783f208a27fac4cb0a0d3fce43d88789fe31f6c7f7c8850f091e3641d878c9fdb02c4167437786ee3fae1e884009fd30f5c1654fe783ee039c7f2c3db04253f8e1f083c103e60bd41fd80bb0fc2081c3c0c74b0f013f860f980bb040e3f7e09387618ef621ec3b043ff8b1e16a2108c1f702ea08421fec1f704210e261ff838907f93f760f983c104093f6e0fa859107c608727ecc46709313f5e33583b30af5) (ReplayFast.packedGroup 6 0xc1c1a95075a0ea0d7a904c2df240f020c85d8268a40b190413e520380d6027a900d0ff013547fe0ed90a2a06740cc21351fd80620acc85251fb806e0c6412251f9807e0a3c1ab51f780be09aa8fac527224d47ce27291f1902a1f5a8f7c30707da0d4a434c2ff10d2171a8f6c55f0a7147ae2e9905ea3d30f5c80e51e781be12720d1c1a3029d479616c8b16a3c7182412d51e18fde1d0c12251df8daa1422180c05b05b2188418050378c02429481b8428a3bb41bc41351db8c6a18248ecc27d04ba403412d51d78c2a09720c9c1930e6d47561d382cea3a7185412d51d1807e095a8e7d09f0bea41ba8e6d0691092191a8e5c0410139472627d818aa38f05cc8e2c3d90b0e0ff28bbc5f50c95128e01c8429048a13648bb449d893a158c251462b8c5a018c08a862b04d1470e34086a890eb0b9c43a44f587de0d4a276c4f509d9470626191bca37f0db420051bd8b4e46ee3d48832a373051c83c51b7860e0cd28dac63f04f946ce15585eaa35b077c8d651b187d6101a8d7c6d50a0541162fc80a500660adc0639045084d46b626c8186a3571d947ee51a9873e084a8d3c3e908094696332882aa347213c2e351a182de053a8cfc5f10c9546762fe8428a33717cc42251998512027a8cbc041232b181c21a51938ad617028c8c11504c9463e1ea83fca31b0fac111518b8612053a8c4c551086d461e11b8023230b0c340a751838b0e083a8c0c5710935193e3c7855c8c9b0dd41aa45c78c9e171c326517f8b3608928b3c5011ff9449e0369060a24711a40574d179a2a345c2bd42f387da0bca890d0970be600dc42487e7085143f602d9166a167188413450978be61922842c6392095408638c86b70e2d405e3068434a00703240114fd78b363fda442c733014521ee2c0820e90eb18ec13e48738be643e23b5c5ef0c8d00263b580088d73226435c487188aa4482435c72b212d217e0fb9002908b1884859484383f221aa044c061011120ee1e690fc90731c747eb473b882e1cea417c05122cd20b602a913c9057105c893462980c618a2414c4112245209e1169084843307d410c421f83ea087a412c587204109061168240847f08b411f4245845a0912103c1f3040d08060f98200840707cc101442b881e10aa10ec1f50439086e0fa821a84cb08bc132444588221112134c22f04d1099e11782668fcb0fc480b478f8fca1e3a3c1c7e50f051dde3f287768ecf1f943b347c390761f0a402c83b10711f6641d880485431f64150475b8fb21d6a3a0c82f0e811fd641787f49007217c40147fb90be1fea3b1c85f0ec51f2643887c88f5321ec3d4474f90f61d3a3ffc87b0ffd1f1644287c480cb2214032430590ea0c123aec8750eb91cfe439873e8e6f21cc39b45d1908a1742411c8430ba11576416855c8faf209c2ae47d5905215723e2c8230ab91f0e415855c8f5320942ae43998fae0e623a7c7d507310c163e283048e7f1f0c18242a18f520a82032c74f00c9002639f80088e6f1cdc00447418e8200228a7c1f7229d45f631c8446a2271504889511783c6445a89fc063227d445620c9114a1eb08d487a50cf8e36433a121c5fb048542e620e90b8a117106c845509b8b2e426a848c417212140961f49024889301dc2244493882e124a843c417210d419603b90649fcb07dc7f2414f83f6053a35ec71b0d790ab611c82ac84fb08dc13e446b883611aa106c1f70419083e0fb820e842b07dc10a425f846a097a12ec23504b9096611a825884b708d412d4433882e10ca21cc417087119ae38e866a89af107426b4257846a095a112c1f9044908ae0fc822a844707e4111506b879e1c8a21ac417086910c620b843090cb105c835473b891a10d2370c3ad074e0d42169c19f00450b36166839f05a5173e424884710ea21cc39d88650012173c370517b80da45e631c905e892b183424a500d87da40328bbc31303151e9e3ec87a6a2eb158429a517388d2127a1a0c341077142ce11782db216545c60208356903f157440f8518a16342c432550ff801a0442435c3ef044521762c390fe909b1acc370886b10ba2134323510d8c7a44328b7c833102721ec409516d8626058a8b5c77b07ed1ae635c857b029a135a878c079209113fe27f90f08853103c214426b845e09aa8b4c11b010514f6117853c903f207c4388826a2cf188489e5165815615ea8b1c5f30c3619228b0c5f121f1446681890f8a1cb1d6c872864890df43943ad452fa1760202294c52f0a5113b6276857a90cf017c88c48418b06141a3b9c63308971064036844a800b188c32f86e110ce21bc43a87d910821dcc2e880050339215643a8854a2bf010430390ab0aa2027a8aec5fd09be1b228adc2b70bf211d48a551598f3a0bfa180c22f0601455e0ef803d013d450630384f922811f4e44287d30731455632d85eaa27b08bc89e515383be00f404d450d8dda0d52284c5090ac214328a8c6ed0a7510de20b8436a29f161410747bb875a0ba2180c26906021e763dd879ca29b0e7c174476d90e61db224ac4170929452e32f8674a25f050c0ce486d899e15ea371c5e10bc6008a315c2d5022118a62089123227e44bc3fa4495808e125c21a4485892a12142bd45298a5215ea226c4190c621132044c6290822448c28987f50dc620bc4364087845e01543154001810e00040445149881e)) (q (ReplayFast.packedGroup 6 0x313c6298039274a316c30f845123b94e962b38579082e128415a890b27421a6462a53a1882e00c423a8d6d27421a646ba53a380ae49a29d0c2b50832105c6b485fb0c3e4734413539f8bb2106420b939f056e242c23a8d131ad2096c1408283183635d422a8906a73f07ec0fb8c4f18a631142fc825b04fe0a041418c4b180e316c016845700ae187c3248849109e1f9c3ac8429010a13640e081c9030e30f29cecc6318c217bc1d083b3059e31240fd83a903fa311c17582db11f20ad4622823520e6008c627841918a6018c228884491f307ec0fe88fd11f2008a9cdc2b518894e660fe81fb20e6313c30d823704b2008c20c85d918a6096c22884ad0502192461d8c07109e00b402b875901064e5e08c902e84b307f40fd9073189e009401f8049180e30f422b91210c92137c4278c650eb2184c9ca81c9189609fc12c539583fa07e4000926d0232043c61d539388a2241a9c8c19504354e3e3208079248d09661978258a71b030c103538b84da0dc414d437d82f60df40f553898cee19f42f552998186081c94c931ca70f167437681bb0a714e1611c823705d1477e0c191dea70706cc0dc8022a7030aa4177537f882e106c24c537d87de16740dd8226a6f716345f3537987de069c11153778b3a06a4112537589621d2441053738b3a06a4113537187de06dc111536f8b1e4db67dc936b901a16a29b4c76710794d9e0718214a6cb1d3410f534b8a8a4d2a7dcc3cb0176081a7cfc59115dd38367cf8e0d08a63ee29b1c4db08f94d862b5849f0936012c97f535f8d8e1c9c856935a8ccf199c235535d8b32151c2de535b89861392947d28f264d4d661df82f526a14d5e04b813e85e3184c12f42ed85e20e9c176535582ea453a998c3d926614d4e3a29098a6a30a7c15f534f89861f129a6c26d06a94d2e0ba8504a6931604803534781ba083a9a2c72f0b7d4d0e1f482eaa68302c4106533f853e0bdc41d533d8d8e0c8a99dc03d01394ce61f483d5070a1ccc202533787a20de42025335889e41241a85317a62e21f2999c0b105754cc60b9820ca5a7054496952a587d2408a3c6c3cb254a1b1c3c18883264d0b8e3c682e2a65f0dec20247b98c1e09623c6c78d0f714cb639480a2a53715f494d532b84da0baa994c0dd20754c9e3398726a64b184c38a5323871a0c8a990c097070e197414e531f82a2138a98ec46308f54c6e2a985bea63312f42e05317902a139298ac27921d94c4e33f86790bd546fe1f391bea6231534965530f87921b1c391530d87b6036c106816502e2022c04b90cb25c54c2e23187c48197035c06553098aa64b2a065c0cb00454c1e1838338a60b15ac24f5303897a04fa980d0090e454bfe30684368f871f0c44052fd84e60d3a97dd0090e494be62b8849ea5971cbc96552f788c611da97ac72925954bce0bd8506a5e316047f283fd0086033c0b28022a05b0f248168722a5df184421a52ed8b020ff2972c3db25c94bae267814ea5d309e408282e8a5cf1e0c40c52e58b024a32971c0db041a0b3c164817125c3183c12e52df879e4b763368724a5b705cc19c52d9848e0cda96bc3d325594b562658536a5a71afc19c52d181b60832967c73125894b361c28884a59712f42e152c98b3215242df52c788c612ca962c38501454a5e1459296a5871a0406f82cea0b3416425952c187ce0dbc20052bf8b363ffa95ec3e706de1012950c3f125414aee31e8446a5730564102502da05a0c8a95bc3ad05954ad60c083fca5670dec05152b1902a1382957c5990a8e16fa956c3e9080d4aae2618514a5531ccc951529b8b324a6a953d29908f14a961e280c302c20802951c54d253d4a860838fd6a53f15f42df529da532080294dc5410b7d4a66401877ea52f00fc04f52958c7a112a949c7d911014a46235857aa51f21fc401847aa51b036c109528b8096405a7f5c3e706c63faa944c36f01454a1e0248256a50b0dbc442528384da0ba2940c581207149fe2c08212a4fb01dc830527b87ce0db42025279817e03dc17b9277843e49d609392738ec61e2a938c60123f949be0ea90eaa0eb483c18d9074a4db014408f8080a3f707248fd8793000147260a381d9008647227fcc06f1ff149ae3168268a4d347f409090b4a4cf00ac09090b52481499604284fd0001498e0418759109e43e2930c3f501462c9a92fc07322f14626304804d2311467626f919ca4bb00b4438525b8e921f5292cc6150e7521d60388874a4af0f5420052558c420144929c75124a30454135524f808a096a11fc319047d48c630a9230a49b17fc18f80810f260912251c6010945492e2ce8ff6a49304f4077436187ea0d82923c615009a4762922c81d0a29490e02384328a6314c482552418bea47f291fc615009a10e291ed1a3010548ee30f8455005648e62fa922e855b0ab41dc5237805a02128d1c759234548d62fa861b20de47f2872d0e522d3009c0289168a467149c8245231809a10da917d0e5010548b6290851d0af548ae3ac884f210548a62f99220a44f13e484852258c0e1cea911c04d23b5459e02591668e77011c39d52218852109c90fc4c3243b11ec90dc8030fa9476e14191da8a7b189c29e521980f2419a90bc6271059483e18d920ea42b01dc83352138c02109a908c63322294826313802702364822907c5ff04894836233866aa417) (q (ReplayFast.packedGroup 6 0x4545a98011188e015429e40118cbe31142fd8025214a41a442487910eda08b400880131932316c31a82870632313c207844d0e721ac48aa444d8c4618946338c53089a315a18ccc4b188a0e841d7804b187a0cd418c8b669933186c324845708aa313c6298c57009648cc8248c3d187e143c630c053185b070c8974b5387420ecc16781fd03f2355458148cb919631024acc1fd03f2371a465c5670af211c402084a107420ecc167825919f6197c65681fd03f2232c2fd82430f2a215c3df915b0cea4e944678dc718ed233e16e811d05fd232e02081fd03f2344c23a8b5316160b74049810d18dd21660a9874084b3096467d480f8c6a09f212cc5670af207f40fd9073094211c4024803f004a0e841d982cf10b2232c6278c07187a17e44078c4704fa186431a825918b5232e15b88cb08ea2dfa465c2b71836232c694827d0c8218d46b48d7508aa2c22465c2db16052166024803f03fa07ec8398025049a232c15b88591836326c09088cf1a520b6c313805505fe1e7413448cf83fa07ec839827f050635646ba81c90c36233c896886f24c9233e1d483af08aa35a46b890490c824194292835290b30adc0fb84750bf2456c5a98a7f16be216416d87ed084e10ac0b08c99181a0a0c22b8ca89197012401f81fd03f641cc0128c4f180e30f42fc880f188e0a0c62d861b04b1203e0fe81f905b6189c02a82690f4a1d6462b8117187612b49368c530386112461f447187420ecc167857903f60ea42b381fd08e2232c11a823d20e6203c4ac8023094210644678c2d056e4e7c6318c4f18a6311c9ce82eb05b6316c1478c0708a6247a616c4190ace15e425083b303ee0ea46308dc51af2364c61682eb1a760b6c49280c3117130b6312803305020a0c6168db90242114c02b93a8919f33dc1d083b3059e159c2bc81fd03f6232c83984a1046a008c4ac823d08e20ea49cf82eb1b49232e23883a107660b3c0fd83a903fa232c4678cad1a3a0bac11b89190045347665681fb03fa23e489d8da51b8a347416d8d3b046e008c9c993a31b71369647c81fd03f2045c0fd81fd183208dc01184171b4944ee47c81fd03f2318c6aac2dd022e30ea656ccad27363182467c8cb08e20e841d982cf0af207ec1d4856703fa128420b8023046e0bac4848c1911f232b44678c60995b0acc15b8d1c9833306416e82d91a7d30662bc856f0ace15d463882db191924260fe81f9022d232e23883a107660b3c2bc81fb0752159c0fe81f91aaa31246ab8d0f12120ae42508417004608dc1758d2711f20b7c08b8c7288e30e841d982cf0af207ec2b381fd03f211c46aa8c4912b2343c15c89090942105c01182370bc6232c693905f0486351c3c8862d00c6045413482d5022e03f463949099a1e0ae40fd81fd121211d46a284170046176c21a4959989235541d083b3059e15e40fd856703fa08d4839880f004612846a2841908ea351c4ac845108a635441478c18919f311c61d8c4505b20ad447c480f83f607f4467447188e20e841d982cf274207ec0fe880f056a0adc62282350046315415b841918a607f40fd82b5188a41cc62785670af2128462383b3075232b41748c3b05b219cc4924cad80c618b447e8c07005a114c644c1fd03f2045c81782d50232481a471d0bb0105233e12d82350bb2008a407c3a107660b3c9d084711912159c2bc84a1195a24249d280f50d0a07ec1d481fd03f244ec9d682350046176446788e304be165c23183770966241440783e30f1e087a9d6c1fb03fa4eb401193a711c54eb647093a78d320a5a485c3e307f124260fd81fd1212242c01153a598aa11d46b6513b91fa33a2656c3b303f60ea40fe81f905d223e46d28023119632b44844da583f2242c4678cad81fa31dc23a8c3a99130e841d982cf03fa07ec20b80230bb641cc23893a10af20ea42b38435093e36944708c89188e1a6414b88fd270a32b461d4da583fa07ec8398ccc995b0b6447c4c8983fa07ec20b802311c2176c21a846d03f2232c83983a90bf6090c3ca906910ae212434c829711fa4e1447c80fd0cea32142e5c5cb0c8d23f6098902e88e30e841d982cf274215e40fd856703fa318469d8471004608d42ed85e31a3a32246bc905f1b2610d424f88fd0f3e41a492093a4991334ec11a8d1d18c2178c9388791022a23f482f8d9291fb07f40fc862d00c623f2238c3a107660b3c9d08d3b18c21a140fe81f9082e10646bc8d93006618b403184711a3a0acc30090a519121e42238cd3b0832364c031862d082e35e401985d903fa07e412d825f08e236e41478c2d0242114c04187511913045447ed13d04d244ec64444719a7610646c980630c5a105c6bc8033076607c40fb83a908a217cc6568da50fda1fd42148427088a11c426185930f52202c25980f505b20ba445c80c311f93696031862d03fa07e43d290fd04d2322416a8da51b8f04c40864cad882e35e420c8d9308a2191469d8063006630b414d8121065a0cbc0418cad1b8e1d4c3f3919ca74307ec0fe82370046105c20c85d9274231846bc8d9300664e9c68e825b05020a0c6168db90242115c9d5c0570c3e4ea62f9922ea74f0acc6d29393274b1a646dc53a3882e35e430082b3006610646c988e3051230b422993a2a72710646c98417272635e29d0c5670af2105c2508419273e0ad42fd890b2742) (ReplayFast.packedGroup 6 0x35f464d9083004e213c3ac8da49a4310640138d21109e1d646cc8da5a4ca11c40e08cad197d34868b190970c3218746908dcc996f2a1c8d18cb69b3307ec0fe8235004601246514cb7804e49948b48083038201540298cad196e232c6354d83804e0acc92092670f2a1e6402880530f7e1d6417f926505aa0704656890918d535e65438c571af2360c622802b23464e5404181c100a6364a6c1cd79083207ec0fe82350c1e41cc0118c4f004a012461e8d83272a11c40e08d93995a30fa6c1c7530eb21f9c427919d22c6425c6328c630c3a18843328c67188e1adc85f4d7983f607f46298b9f0c3e015c8398c4f1ab300b49d44a878242315218ccc1119ae2a1c18c812118810c66008869519ae15e42b785670aea0c645cf8d591a2e48d46ca4d59804e015c5c580832456347a5cfcc4518a62e2e02b923a8633004434a81fb03fa41cc5c58c4f18c6314c016916300ae0c625c5c1fd03f641cc5cf8d7d1b2a187c5c54b9f83fa07ec839861b19c22e2e0139097109e1d64041805719c92a1e608864519de004434a8cd70cda2a1c8178cd707660e841d483af05de2d444e089dd1832190482490650a4a0d4c13f836b059227c417a89d096a3047c0908c3a950f07e41d981f7075207f425d905f0dc61904175811718322a1c58b8b9f052e09341248b8b16a20f1c94c4d55827e40ba69dc06310893486292904a9a3b012c8804cb580ae1112658c665217d32b60fd81f90a4e06fa64cc5f30bea35140268d0e94ff183453dc48b08691b8e0fd81fd0dc5274e63984ad1aad1d5634f80108ddf1e4c040401199ae004467b447180a6070c0404011802233ba226c0a5023a031a008c3a107660b3c23880110dde3044226804119c2159c2bc8041094200f401f82b708ea1d5423a85670af212841d083af22f22dd464f845119521c0c19e8c988eab45e45ba87550f8333942288cf28eab010401f803d0e0607dc53f83a10ace0ebc2ba833d0a162d7c0b08b7a889b00946038041007e00f46278cad188a1d5462d844d0e06315a226cc3d188a313c1d08567075e15d4632833d0a1611323aac5f9104e41a4424917918a6114487c46ef98820044238802507420ecc16781210dde1f0402b875510d2321448482d505ce34dc316826919121e7c22990691aea090c0268d1a90d3015c2f7845524c51d5602b841102420adc01280a510d21d546ba804d0096346c654822d04861e443ca87990e6e1d7c3ac80c502a602023aac12108a61d52434c5ef08aa187c87247c1804a45e409082b71b1e1f043a9879f0f7a0bfc16a88690096327c4848c7921fa49b469681c3039232f44ccc3451ab921a62bc8567094235a423a845716e91f062f7857903f615bc2b3857503fa1f9c83482431a2e41cc6b4847508ae109a377c121056e0044238802507420ecc167857903ee159c1d786ef047a08b42fd91fd0f221e643ac88691962127c3e0841100ae49a404084531ada36ac025833d19460c7c53d8b5f016e054c39b47c18af2159c24f88690bf647f43cc87590f2208b409082b700fa00941d083b3059e1f0404089990272497c6cb86970e3e36624ccc02503ee274c4cc8891274a02dc025873702a6328a3e0c0510f8132c634c801090d31a643818d9c8f8331f492f8d868ddf004409082b708e200941d083b3059e15e40fd856703fa21a43e08cb520e60124126828d0942326465884751ab234a464d81c900aa02043a8811522861bbc6c14cb183ee29fc5af85670aea32c40b08b7b0e061412658c703194d32662b38579094207dc2ba850b19322d7c53f8b7b0d8e05846584cb580fa0a4c3828d1d1a411f060088cb50f81347638f86971a4932d615b801107420ecc167857903f6159c0fe907309422c2c64cc699274921a609082b700fa00441d083b3059e21a443a89b90d3204e2434c28310d1232e0fe81f905ce045a434c0110f831a64775475588ea4112226c4df063e2d82008c3b30752004417782d508e20e8416781fd03f211343e080250eaa21a46038041007e313c6568c450bf20bfc852886fa0d21ef2434c2b705fe1ef442a906922b6090c434804d00823052434cc1b007e344a3aac5790ace318c61882b7008212846be84751616024c4e9444d87660ea400882eb05de0b5423880250eaa32b422685fb214a1e543df82ff07660ea49cb82ee8eab0ecc1d4801105d60bbc23883a1059e15e40fd856703fa07e483984a10eaa1f0608c810e8eab01240fe81fb20e60b54012886f10d21d5446582b705fe1ef43e088550eb2456c0408c9b038607245a9ccb9068a3562465cc4f08a6232a3aac1fd03f641cc04187530eaa1f9c3df82ff056e313c61e85f9233a315c63293990e06316a434c2d518c635f415b847516160a0c6de845710d121be0fe81fb20e6015c465886f0d623652465c6b118a521be15b82ff0f7a21548ad8d690d63190488a444d804a15e42b785670aea32b46228d1f0242113417f87bd0f8221543ac915b1a26012c64b82590102015c35842598392070c68883451969004612c8011199920e62c893648d63445468b444d8c32190431a8d151a36015c2f78455245d0c6643780828023004412c8cfb195a090c3ca87bf119e07f40fc811718d9004646583a107660b3c238825919f632b42b3856f0af215d441c8025188a301c2fd90a50f22)))) (q (q (ReplayFast.packedGroup 6 0x426c47ccff107f123de09f811291d7354422a8d4691d3115c6b848b980f2481244bc1fb03ee44c2437c693018a0e841d4886f138e3424203872b137d21be349856f0ace17023e0c1f9134e0ecc1d482ef137603f463e479d973e316a2f1d24105ff21bc17f437781fa2ae20b1c2db22b214f2004c00902c503160088cd7188204740908c6d00ce3042008c0110f3a1a043ce8011018a33a43aa85e319ae07ec1d481fd0f8208d4307803f051e097c0118419112e0ddc60d894505f6241a44bc4190eaa07ec0fe84bb1836225a3e0c011018a33a43aa8ce119ae0314674879d188211b40198ccd056649c43ca875f089a23f4636479d99d200441d083b3018a1e7401f82c90d2a1d542f18cd70752310467d88b905de0bac6dc828918361f0245cc03f199a0acc4ac8c6d023a0b7447b47c199e63104666923519f5176e2ec85db00451e760088ce90d3e31040fe81fb0f82008c20c8011018a33a43aa85e319ae0e841d4879d0d2a1a8445c82850502100c474823f13960acc68d8d111a4a11441fa894491d32a1c48248e19a3e12b463748b9876607dc1d482eb12b2306445c88f9018624923cecc4103fa07ec3e08023083200440628ce90eaa178c66b83b307420ea415782c9050223843ce8d690d2a0bac6be8959195d238634a84191b1e0ecc1d482eb1b7a25642568c848f3b10641d983a90d2a0bac4ac8c19123e11446968c791b2a43f43ce88ce8f8300440628ce919ae0ecc1d482370d2a0bac4ac8c1912551d56306804114f5178e60a8ce9018a335c1d983a10eaa08d416488e1047e178c15988fd046e311c1d4938518760b6447245e38bc608d482f8c1f11d11d561d083b3018a23ac01f82c9182a1d5466b8c271882338415992410f2a1efc58487c122f236e467d88cf18d9309e01f8ccc91d707f40fd88eb0045307e2288d1491d710643aa88eb18371f046704c1599e61d563aa8ce890e711444394c0f98b60acc68d423f847e313a606c375035e30263768352971b05749af4b5182b6324a543cd0907ea336a4e5c5790ade159c2ba8c530566345a491cc8505b234da484cd0d05b231ba47bc9cb01262c0a377c1fb03fa105c02080228dc71b8c82f453f932e270c06189b8850f0ecc1d48908847f0acc68940c587660ea40fe81f9124630246c38c0d1b4e03141758117095a31f2062c923184630246c38057181e335c5438c55018a36841d981fb074207f411b8c1505923bac159853f050e358411f86ef0046105c6b6845311ed1bbe02b8b8d0096114c6b6423f9ac2328c5a886ef047d14fe77582b31b0e15bc2ba8c1b068a0d1c29f8cbf1b5e144c5874c1b9dd60acc1d083af1ac236743818dab066e0c6c5824b8d8566020c93487530c0241a46b6823f1719305649180c51b4218d460683b307520a0c13e8d5505dd303e0fd81fd032641cc4904c0d8022031449186911b413026062906719e5301e04190bb0a792e360258ca296a3328c0e48d608a5f0154297853c969b04d44dd4923818a1d5467941e183f607dc024832d03c20612484c2eb12112486013802d189d23ee670845319c923de30092688b9f428406341938056009c62240c58022031434a8192863345e418c845708aa35e218ccc1f08a2306a0c9cc2307420ecc0fe81fb06321cf483982c9018a335c0fc8455150e367462a8e471dd6361c11682b32482497c84287910f3204e463e85270eb222444d480a500a232fc0c9926c818b0c640fd81fd018a173c839873d9846115c6b645cf818a0c6466b8c2303f607f422b8455150e35b46ce8c551c8e369c7758d87082e0acc92087950f321efc3ac82ff05b634c411b9233004632fc02584711945031618c8cd700220ecc1d085cf0592301c22b8455018a315c6228c4f18a600ac306848b251610c46dc8c3d09ee2d4461d8c6500a249340e081c31b2503164948cfb1b7223dc0628d190e7a320247bcd130e7a31da062cdb907420ebc3068a7f0916012c21884f7067a031464b8c690e7b0acc920886f119d03161d983a91b720bbc09080270c8a07dc06282b318de029402882dd0f7a030c5c6873d02b233223decd2114d11cf606181551242248c39e40c58242009c3de875d20d2490463780a500a20b7406288f711f62d340aa873c8f7b048401387530f7a11c446782ff18d648cc60c49298af215bc2b385751a2e24a46ca4c078b9e335c6038c31182a24a630d85f5239a49022e7c31903f607f48398929180e30c460d861b08a2307c6138db9181207f40fd82350832008c0248c0d014a41cc60d80330be6103c886844920c230dc607850f00b2050c2e78646925307f40fd9073046a335c1d983a908ae11546b88c4f1afa35a401381210832008c0248c9b1b720bbc63b80a500a20b742248cb908e2050c4968929211936e61d983a903fa07e408b9057222933263a98080995f12b463b4c2d995e30b46644d9980a2014c640906518d535e68bc8d689a43414c14b4cb7995a32e218cccd71822004418c8a871af232dc6908d991b4b2e2c7754d998c8a15e42b785670aea345c933923500aa01440298d951a5a31e465e8875068a0a726c1cd691716344a690ca8703f607f48398d6d004e4eac6c34cb7863236740088cd718220c646bc8a871b06333418c801119ae30446bc8cb7150e10640fd81fd046a41cc01180491a42) (ReplayFast.packedGroup 6 0x64c08c83771a8e355c02b84a9004a1292254cc451a95129630f80b119ee07c40fb8047008a35146878d4b092203bc15788270f221e643f887ed09490dde08c8cf70af215bc2b38575023e0ddc2548c8d1b4e3114005902e8953187c67b81f70952078486880ef004a011c02282af1a2617d48ee44a98c3e015c05881f1005a458c42488470fce1fc4252c44509521294914437799ee07dc6ca8d870922311460f80ef004a01146b482af1a2a458c8368826832700640fb8193046e21bc3798d950c360ddc8b185f31092213c3f387590852020c00084d900a6070465e83451aba072489c8c9e86ef33dc0fd81fd1ad2105c023802306ee013c91c46f3816233dc0f881f703fa015c30f80830ea61d443ac87e720d21fc442784450de624a447b8d7d0f3a125c41382af01e123de2c985f311ee109a494c593016207c402380451afa347c2f9921311ef118c91046f399ee12b48b18b8b0de6011c0228d828de707840fb81fd0de603ac078812f11d70b14775486f846e33dc0fd81f703fa0094016802b0f3a0ddc25686f300e2008c20b8d83058a03c42488d6c86ef15e40fb856f0ace15d40fe8d1706ee35a23cec1f703fa35f41bb8d1e8de707dc0fe8c7706ee31ba314c0250c5108fe097902e832700641d983a905d6064c6a38d57095a08fc6394629805a00ac6a28d0f06ef125c16280f0847f07e46a5812f0225064e0c9801919f6015467b81f703fa14f442281630f4a17cc15787590106009407881e18922125c6b64193803233dc0fb81fd1a5a2e2c68682c5008a03c42488d30803333dc00880c50016013c0f0819300e2006411f8377188e009c0418d310eb2213c53f892086ef00440c98071003233dc0f0823f06ee01bc02780c50c4218a40138c4918a630fc47b8c631a7642f42f88c4b0de63192314c011009e1884062925301050dde008804f018a354462d8d371b7a009c603423f8022002c1bb823f10de363a11fc45511d5006667b86650022064c037807103c2013c00580c50d2a18a400c8d87047e0b544948011009e07840c9807100de361c3ce8c5b188e23dc30f90b30d6e04546328847233d1e76008804f018a009c0418751022a00440c98071009e33cc8598cd0803300440c9807103c2006400d80c500fa33dc0fb93890bd6183c33f8377052e1e745378b0901862cca314ccf70d2a18dc6c38cf711ee009c4e5886f1a6e330c3148dc29397115491e48f798b630fc6238c6708aa18a211fc19319ee1a5403e81f911ed064e0f08193047e363c63c8c5319ee23ac8d1916891d7361c22b8d251ad108fe11f8cf711d6009c61d84ad18c61a5462a48eb8022115402780c5247909de2f98426847f32146888cf683270784008804f018a33dc1d983a903260ddc041875320d209dc11f88e184f20ba213bcd8f1a8e272c4138d14847f08fc062827711d62e2c47048eb99ee1a546d24277802201f414b827700ea0314027819319ee07841bb80830ea21fc43a990690032354468d8c5b190a330c9389269095a20a46ba85ff1b7a370c8d28dc086ef004400588eb06ee24a622a886f981e36821bbcd8f18a6361c34a8928847f430c0f08011001601f467b81f9047e21bc4e98b4d181e272c63c83771605303e22a845314fe35d25a6c0c503c221bc2bc856f00fa159c2ba8b4d195e274c8618011009e03140fc879d24ce0acc1bb8c8493a7274c6a3486f80fa34623e0c69519ed08fe06287c119ed0786062801100fa33dc03c807303c20a5c11f87c1827221bc3e0423f80fa004403c81e1052e0ea403983b305d2013c0058cf70d2a29fc11f8d371a1a349c6238c0f1a5108fe008804f047e355c6de8d1f18c635f4607c45724cd08fe0c990c30022013c0628c270f4a1d640418ca305be2c0c620823f08ae303a620cd5108ae3512613c6270a7a09a4491c2df18e50786008807300f201dc02780c500fa33dc690829b184e1a5469281e11aae35146938c731aa2312422b920883c307844918c8b190a31c48cd8c76924731043a88759022a213c490882f242e36f2490cd371a7e458c69441e199ee34944908ca31246115c4748d29197207844178c9b0f4a1d6423849239242330c69b89231951328e642845718ed309e008807900e601dc027800b018a352c6138c7d00fa33dc6d0873d197e315469892ff1b3a009c16c84f92322328c3a88470995346446d8875103c211c46544c2780e601e40278d5518b6321469b8923184d3556039807700f2013c6b08c7118d630ec0138d550105358603c8c410ea2045487e8cd0988345a46204d558ea2045488d4d21802201cc062807d1aaa35446b081391a421f026b0cc49002201cc63980791a4e013c03e8cf71ac248246908d569ac3115c6928d449aab00441d48073076601e417480c500fa348460c8b4c9a4b122c4324d21802201cc68cccf70d2a04e44374d11895a36f434a8da099b71a546a54c81808a320244bc04b112d33260d781e8995f238468b4c9783aa0262640c60f058a096a622c49121a130f6005803b0021176e0fd81fd0bb530de3868338984f309c8b44c3185b2071c9368c27a176099260fc047091a434260ac133007602725cfc1fb03fa08dc03c80229573180401c90b5214929ee196850692b31524223492b8016045a492c071022d247e39e93a91ad9241e1e7872491fb)) (q (ReplayFast.packedGroup 6 0x21be137829505261a4403382ec905f1fcc2f5871b0616402a416c0db26611fce138868d20551fbe06e93548aeb19742ba47ed8b1a169a205c40b04391f0610f927302510026052802f00111ef62ca819504391e761f692828f27118c2ae476d8daa4bca3a8c1a707de0d3a3a1c3ad073a091c165473d87ae4adc19b46f387ae0dfc12392b725b11b8e1d3839b0d020b3a314c587042515e605e82068aeb036c1ed824706fe406414e83ad011a024c19a816b219512a602282c504bd12963058cb089470fbc113432d8b26130c9ba85168633015485942918fce41a4251428780d60a248af42598072180421440d783f607f406b423f863e09120f8d0b104d100060008cee8327180401c8258800308fc000806d187a1b8a062c09b013a078c14a4001800230446748c3d032633dc1d983a90eaa07c4062801100d6019c1748291050e335a148c06718d90a1e0358c1b19a2479416c808d13b909668ce831f23c108fe0008c1083e304cc62241e18072180485241938ca233dc348869d0d3e00040c98011047e07c40f0803b184508fe14389d3050e0ecc1d482eb002207ec1d081fd1846306401d8407047e0a44543891b123a008a11fc1fb03fa2394473802283e3308c00883b3075204b414482ef04f9064e67b86910d3e1a74000800b032607840f8806b184507c66a583b307520bac611806718320e841d4808d080e1c345438b1483c307dc0fe80e90d0203aa0c9ccf70d220ea434f800107663044033806b05d242dc6d381f9022631f42568d86818b046462280c4821b0ebc1d4834e800333dc000869f19d1006600c898b02b6267200cc16102ba260a000c07d19ee0ecc0fb83a90032000424a8c4119e6115422b873d11d207846b4810d0016009402180450632326c6898d7d1b720bbc2fa8c7700a2047c16e87bd0326020429787530ea234a4834876d0c82412412290650a1e05540ce8cb8832707040e18cb6821b106467b81f703fa2e7c62280f11a5204bc15782c50c4231dc689882d005620fc41340d7846a0114011400199e6006403e8cf703ee07f406b841900020094016802b00522e7c0f0810d01e212a4475400181ae006467b8001047e064c2528cf708322e7c02386951ad9064e00c80d7000208fc20c8193173e011c02180451a8a07c408c811f205e31da0c9c01901ae000411f8cf703f607f40c9907309523bac6d38d4b1a6217d412c41939a52064c02a8d4518ee047c19680828953183439d432d9a8a3064196423f99ee0784005804f00f201cc86884a9023229fc0418d2924aa31da000c0d7003233dc0fb81fd083e000411f800b009e01cc25484910d2a31140788119055e0b140418ab91a1e242419644a99a9612a4698423f800233dc11f84a58d2a34c402a84a50c421f0464484a998fa047c471882e894b336c67b423f800217cc20f80d70832006403e83b307520bac11f8d271a96355c02a84a5008a0a5c6dc8923162d129667b849103f607dc0fe8c45004603c408c8235055e2ae4687423f8326306411f8051065a0dde08f8082865b1d443ac8115109e42cc490423f98e208fc12cc0551089064e03e80f5205e08fc08c812f0c3634c402a891e8003035c20c801900f22e7c02180010232335c08f8193205e31a20c9c32d023210645cf80450c8201e42f9811f047e096430d8849109e44848348759032602148178d98865b01e48bc400181ae10645cf8019008601142f9800100f201f467b81f7065a1d4c3a887e720d21db4252837711961f047758827055e49221bbc07908322e7c022804300fa0ecc1d4837705de22e414e83450c82366403c9163185a143c824437781ea0962196c419173e010c02285f30002190403c808300a236644658259a2c608fe2bc856f0ace15d4646823f1b4d00060058849109e1f9c83487590852020c00080530382064c6478cad194d064e0c9825883e3344c64d85f51afa186c3248849109e41a43ac909f08e22d4a0c9c15d048904366898c9b0c1e3204162825f065a0a6a06bc01919ee064c1bb80d7004a00b401581e103ee07f407882c5092a344a06bccf703ee07f406b810d023203ac62280e9094a0abc16287ef0de63baa086c0d719ee043402b80830ea61f9c0f884a588da12920f8c05701061d4c8348cf703ee07f407882af058a209c34a8eea821b33dc0fb81fd1b0e1244622812f01e231e415782c500a234540418793104d035e67b800b0086035c0f8846d01b204343f384a584ee078206bc0450086002c15780d7021a41a44138ccc821b04340fd81f90ea61fcc0418085023e0704672861f088a143c81781bf18d2070c635410d83fa07e402b805500a234b463c82e7021907c60228043008e02c40fb80ef023207c43a9808300ae01540298d69193e34546968cbd0be647ec4cc41f19b061f9c2f981f1193e34548fd919d1aba365c3838d8a83e307c402b861f01061d443f888f708890dde67b81f703fa351c02b84a50952020c3a9875920d2213c314837701e2326487c462999ee0abc16288271a1d12a60fb81fd0c51129602b8cf703ee07f408c84a5004a00b407584971a89129608c8cf7094a12a2379c743104d129608c861f016207c40fb8047008a32646a28d0f094a03bc15788270f221e643f887ed088a109c23185932451129667b83778922352a0c9c01919ee) (q (ReplayFast.packedGroup 6 0x197442d829d00d6026c070803d20320eb419a4ce58b0a3392829c0fb025140161838da7201a1c6c8024c8fa0a6323c5a583ed05460f5c123836504da0b2c81586910529323e18382f907ae3434545824706ca0f0c19b83350d7e0544102878311061c9c3368c8ea0a70da41eb80a7023240bc5a582471bc2216c035809b060e00f419a504986d240da822c3ad067940de1eb8307123940be52a807f17e1407e1e18722a00b0c1c80683ed0e3a322a723c54b035207a20bdc6d502f60cea6e6c0b11b8f091c1664dc58da6093c19d4dc38daa1bca6e0c681059936f607c92749b73451c2bc4db1817638ca6d2c24d066934a61e08578814f0e040534cd780ce01bc0f34ca784da0d4223fc673017e108423f4c858cba1ab2494c7db105f3fbc67d47b587c633ea10cc5610ae21282053c0a704322d2c18383ed11ee06ac0d7933517e22e245ff82fb087a3c22169c76505f60b4a3d8c65d0d4d0b4e3ee83fa847708ec69440a78432029c15183d705a60fd45a5824705961a044948c8517e22fe478c84210daa2ff23d5c3d707e24cc480280cf01c2157c2b287e51b0e008a169c21919b20b4a3a1cff325b91c867f9876518461c941c7c0b10cda47a2170c55f2609029e10c83d7014e07dc0b9897d13020b846478b4b0cf219fc123882f074a0cd2170c17303ee0f0c17083fb19b2329a170c7dd1fe61c845a540a784320f0c55b80a7191e19b4340872517f222043c08578814f0b5405383e316020c1c3a8826d1695029e1e180a707f50b4e66b900c84330f0c18382d316b20e3c3948baf17120f8414f82190ef21eac3a182bf07b205cc3d88bf884332ebc7f787b504322c043a8826105c10e3e1838b5907862ebc5c49077071e0a7c3ee8bf90eca1eb43a183d902e61ec2169c30707ae0b4c0b98c47066a1afc1238d0d221236926d7d30107f536961e18baf260241da169cbaf07ae0c1c1e183e11b4a1ca44be8981156e369c6d78b0104321e1c3b28ff3040a05441699108843303dc65c821917fe0644376854b06aa454438b865d117136be0fc83ef034e0d4c6388dab8e3a0a9c1dc4da787ae094c36983369b4b0f8417c83d7060e0f0c1fd87dd123a2ada6cac6850d511d0e5c48fb9156d0b4e1eb824706760cd4639866d0e850a860d282d2814f0f5c15787dd1b2a1d947f98c230af241ac39280a70bee0a826d0c06701391c861eb82470e41349e0738d269b3b10f479d47b1866a161c11e933304291d2e093874b0f6136660cf92ea9b2f10f42584721866a0cec3a186bf0cda1c8242dc65d048e0a52331c5450996443a150c6630542216c33a4d958fba1f6c0f9891d06061f4a6c9c3e5043d363e7f987249b17471c5ed4d8783f60c248054d83879e35b41024d37821634da6bed099252633426bcc17d26cd35d614a806b053932e607b83e5197135c60898e729adb40a48354d6981763ee43d7d3590f5e1dfa6b0c25121a5357603a827c9aaf05ac0be80229aab3fc41fd4cd18ce633426a8c3e107c62b5a6a5d0770fb6351e7f7909a9a8b02c46114d3f875a0e7c1d98d1e9a6f04240114d3182ce008a696c30b0d79244e19b83390092096a487c90f122617aa694c30900450b8e84d83e505c51f6617b829f079a19cc05f82bf0f621f6498e4d278b0e0852690c2fb1621346e1fe8d1b0425347e80f91b307712d6617c82fb16b1346e02180ec9a33084c1fe804321b5345e17d838e9a2b0c2c1dc4c8999120cf2689c3b9203e0a9c2f54d11822639cc07d80f915ad343e7f883f69a1b0be458c4cfb81f2165c10f4cf38322072a672c1810429336e17c9076924316144904cd1817e4c7215fc673057d333608980fb1ce5330e153920c997f1f8c1fc4cbd8d7e142265cc595043d32de1f1821e90770f6c07382ce871f0f0c84c883b11060e3c3f183fa995f0fbc1dc4cad854e19aa654c78f0f25329e1f0900d175d328e1ec8b4c993f165410e4c9b8ae2126264cc17b0a113216336898112fa0be417d8001175e2e2433c867f1909323e17c82fb16962ebc5c48247191b0a8c7f44c8b8bd631c413d835099130eb41684c718dce31c2642cc3f074a20ba15fc0bf057d31f63ec87b098f3054498344f5860e13d263bcc690d4d31ce35f872698e31bac2f54c6f87b20ff2170c0fb05c131b61eb825318d70a8c1654c698d161a342f54c678dda1c5a632c3e524f1318e416930c986301546184c558c4244b2629c3cb25312176006885c8bff1634809423f8bfe08fa5c6c3c91719312e265934a989316549c84471805211c2623c3d925b531161e392b89883009c9324c3f87ae4b6261ec039206d30ee02d913c8e7f08cc39f430584660c12150c231054130b60e29134984f0f2c9c64c23879e081a60fc03924253066031926a981f01dc6564037806e4672298c6390a61301e034926e973f0f349934b5387b64a325a6c585256920a6030882896670fac7eb482583ee20923f2c1f90fc92c5e1ea82108953183c2544ab988322e7a543c04d23a5274e02690f493970fac9b949998b36153c2df492990ca248e24a82c892430ff410980a920a1247e0bf8214923b0f3c3b28ff3040a4b4c835491b82b624261e7820491ef09b487648eb893212742b880b10a16054410048e98dce1bac9c448e78afe12dc2dd48e5877e0bec1fb48e38daa141a465c3db25e1) (ReplayFast.packedGroup 6 0x3bfe16e82d91dfd2c0e58a93ef160d26ee58189ba9b5f0f0c6d7462981ba18a29f9d3f315860be44d453f385ea0bec4d553f1815200ec07653ef85ee26fa9f5c561029d4d962c883e326c926ee9f589ba96070bec17c8b02a7db01fc22d528f8ce60f3494753eb85ea26e2929c58516a5063600b800b03191b2e3659252a7d3309c3bd9064a7cf025c09e53e587c62c02970c2cf00924b823dcca870f72441424e526b879e1d947f98c230e4a02c493553e3835609e41aa53e1925223929efc17504294f7613a829a9897161462553db8b0a084a9ecc37304da1b843ce53d78c1e097a6e2c37f1b894f56070817104194f4e7198de1023639ca87dc00d21f54f46006800b021d4f3e01f8098a79b03d49bc460b8c161b629e0c58702e24f0218ac1a106294f2e0d6806703d94f2601d81e49a4f0f6c693491f8b0a0f6c070891ea78f03dc3e053c587a64af2558c15915614f0e2ce91288397072c10e4323877a0c8a190c151047a0c829e0c0e3041d4efe18693a4a77b069c0f453bb87861c929dcc04721b54ede37284d10a694ed637286e926254ece92490b6a763150c36c48798c7a21e29d7c15d26b54eb614f83c50e9d46c61ea91b0a7571a0441d53a987921c9a291c5df0a454e961b988f6862f003400e818a857b1eb43a7831705794e8e0ac8e9a9b7336e467d53a18d0a4e429cfc26d06e21d4218fc31f04094e7612582cca737092c14a46538cb2194a9ccc387272f197414d5395803a005c088526b8cda0b3281ac3c724ca40d493552d78e524b5a9c9c30f06a14e4613683ed2055135626a86bca71b141428386d108694dd638d831107714d9e363815d20594d7e34292c6a51b0814835815125192ac60ae8ab0a6974994814930ea67b0c9411e82caa34b0d748d28c44a66f092404a829ca66b466c33a5333872632fa993c235046e0a52633c54b18cd4c36153868ea60b092407282cca60306240ad8e9aa5fb00ec07552f387a6435a978c30d06a54b761f592db87a6101a96cc9d30a114b4e1b9835085e30a54178829aa57303e462452b78b2a2ffa95ac6330bd54a661f7924aa5271ca42e2526fa4de1e72946c6bf23f549be1d688f69b17362c3be4393879e49ba18ac30d11ed0bc601f82f085770e4c18a82baa16b4de40d390b50ea14a2e1a582e8a507182412e5279861e1b2c86752758dda06bc28688b9221949ce30482cca4df1d947f98205063a41aa935c16126790c7e18f906aa4cf1b4438c5265878e05841025027879e1d947f98c23204e1c928ebc04d23ad498e0338110a4ab003c00b8098a4a71b442f550d3879e434c611524f808a010c19a524d8016061a866c33900920cda175c2ef05d601c48665249802a002c07640e9803e004c074523d8b0612842b8850aa14710f479e4123a45600fc19a40a786d2029c5a5812304da0c1c47b81190cba0a5414d824d214530260c88c08814f3fac0538be8a4770aa40689122a4732a1c24e5235836e4c52919c17d04ab095419d4239847208dc175522f84f24c5403782eca4570cd4412825aa4530c1c36986cd1915451638e9144a42f06dc0d88022a40f160c8fd4d158e363452902c043008a0cea091c369024541c62c19070a1f7002c0884d798b0e0f646bc4da587b205f46d25065877e0fea817c7891b171dd40e74d118d7e25f60a8935a82472ebc0918729240a0bdc4be8be9014e41dc817920692d70fbc832496792ce25ac0114c8f8daa161490b4b4d904a493c19a497d8e62048a412c3350c260ce2195c6210c8d048e051812306562fa405383d9169619745a687110e321bb42aa432b975e344464780a316b2048c1ec81f70d7e362c5c4829f194625f44c08b4b21f6161c42e882507fa0cac0b59083004548863ff881308f2156c270508387de420a657c307195d482636d871096b32d649048b9aa1f743ec5fc4d11991e028c08c8baf241234426c5c123191e029c5cd8b7124120a7c87d8d8aa42f06048fd41cb8f121dd40e55213988e0e9499b520985f20bdc5b852078fbe1d8c8295205991e2e228fdc5431fe9048e55b90df23f6323c5c48baf240a0bdc05d902f0245481607d8baea3f7323c0538b9b16e23f8617b80fb1fc147962c18498a1f70f345cf90fb057d35b66b68fb8a3c3197435751d387d6408a869c78321a546ce05d8122a16b42d41a94d75819e35d401151a58ef60fe2205c4c30b2a102a8cfc0fb024d46763b0812aa337215c4255191878245a60ad8204a2c7019c03582e8a2bf06ac98a4d0d9a1a2cba8acc15b26b541b61eb825120d945561eb8251214144f60098021030d10161f58404a27716740dc822a840702f410151398ad6033c0575135879e15e2647cc8f1fd62fa2898c6510e2d44be26886e50d9a34b2886c54b0a751c560f583330e2943d62288e048e430f3c39050e5860e0d3a7d7c4211f5d434e4418726a1a3089c0378ff6a1870f5c0be80e104193c4e04c90bd007a083277bcef71ce60b7c78950bd80760262329c6530bd542de01d809aa16b18fc038827ca16701f40f5412398461d84091432986520ee2858c3d704a205f419a50a180760b2284bc27b05d510061f58400a11b00f419d5083836e4bf2839c41f09c5402e1f8900a98db19fc636506d81c20b22832c6ed03760d4a82bc191044d323e5a58247191e0f5c053811906fe))))) (q (q (q (ReplayFast.packedGroup 6 0xdac25344298852129e0778e3a885317bc0778111085238dc1b5c0670c3e1924423862b001a0daa214c06701de129c721803f06d7154c04d411180ce077421481111c9a1144725411186d638dc31085ef08a2214408844ab856a4292088c62100ce306416a8111001a47fc8fb8e2a86d739842288e5a83bb219402084350866472c1b5809b0c2215f414a81dd28be141a214ce6308a239741b58e6a85fb080c8bd84bd096e03bc719869505fa12ac4428041086a10a42f68e631ca2187c42548859c6e114471a44298bde45ec2148e4d0c42212a214c61f08a238d42148e4f1097214487e44ab9c4a11447118e27085301042a6843285fb12f425b80ef085217d4253862105fa19247148849056a41a442544a78bea394472682b50c3e41bc4254429896e10a47288e291c920bf443285f31cb910a62f784291c9a389417ec05b05f910a670f85ef00ba38c417ec2d903e1080e8bd84bd096e03bc71986990d2a1a6c10189a113820bf4717861f01de17d43248849108e1f9c83487f110960ad462f8e2900ba111425384ab110a00e4214921f183d22164428e6a90972dd453e8241214a078423183c7006a4a7423c42fd934239947318e251c8a0ad42e389d11612212c07d82850f7e395c1fa82fc938301ac71b8451110a396c0208435239618441428718934301ac01f82810139221644280411c692216035809b0a9e10cc71a436b8082026c2a78432840701ac1738113257e4802100c4bd096e03bc719836b097a12dc07786990d2a1a1444280571726315c30f8201023e38fc1018e308403187c02b807d01de27444fd89a11382118c1e5829710ca356423c8e5d100e21a43c180290401080e2f78c5503e2211c17b87f10406431a62bc4b7097a1a64627c0ef1c792e4e22a8e3c910b12f425b80ef0d32221471b863922f2111c00a800b21162e4c62e8c5b1cd216cc9164b9388ae2e4c2d9854108663144627922c9727166472d8c5918ae10cc21a84ff171718447fa4885897a12dc077888513a227ec4d084630ce611ec4038783184d221608f8e3724be387a1b5c4bd096e03bc8958e37096e12f40778e33096e12f434d86950d3203bc71e84550c3e1a145c5811f06d638fc2f78649108e1fc465a820305f60bdc70f82e7110a2e4a1b5ce3f023e115430f86850bde192442387f1196a080c1b5827f10ea387a101c59316ea29f423192c703e6202c3b287ff0f52080c23c84c322410dae17d82b505ee3884173887506d62e4a5c5c455171627044e889fb1caa09fc3398e489cab115403e829d10ca22144f88e5910d200b472f83f51ca9396673683f51cb1520e398837b234d52061ea820ca303160c8c0850a83e318840f8528b875a4a2a6c5c15b1b1645a2a3fc4bb28fb1a04355547b81f24d92a3cc7e128ef20142d3547582b6242440687eca8e7166c1f582268f4330ec226875f0f411f363e6913ea8e31be437a8f60a8df037424e546d80ce026aa35c0550105431e31690c6a8d30ad41204a9b92122a6aa33c6ed17dd4cee2b485ba831b063499d54658b06140a50ec9b900fe2872926c017249951862be9460a8c720342d252ab887a4aaaa30c50328bf15a42df545d8b1a4d6c8b7d16f0b49516e2c082149feb15f42a08ff499130f5c1238c88a8b324248a3821ca8af31148a387bca62f18cc223505981fa4162909d30f0d8e4c5a6ccc3c704090de61bc921290b70dfc42d485d83ee217218ac371062910161ea8404933305a46cc44d58afa266211fc035047d0c4618884d48a6301dc29843a18766000433683a1059d51560158eeaa5c70f6c971537583f64dd2a29c94926a62412a28c33722ce0cd2a27c3cd0e4551361e58206a89706bc8a8544987360d4a6c7c3c31b1d05ee1c0817aa88f005400580f08347059c0d154458b22163457f54438b2226daa20d029213150fe1f187bca87b1d9461180b107ae0b3c1d6891c9fdb247461183ad1fd9429e1f190a69b2703dc6c9543b80ee412aa13c6410bd550062c8936aa7a74f4ca008dd30242387aa04c04708693eaea048e7a9c033eac7004e1987824252700ce01284e3862a1cc077044950de1e58204a86b0bdc5b9543385f20bec5ad5431817e4a3aa17d093071150b600e800f01d950ae23a8e38a8531b542854d618296061a672c3d70596358416746cf87b23392184c4cf06110c2e18586ce995f07e465754259aae0ff27e2c3c1040d3eaea128fab08a63f12a13c4511c0d509622a84571f39508e918849ca843481486d41a389a6068a8dad1b52415399e15a82b31ccd507e43284312122184419d46058c0a182419b5415a82a10caa0ec607086d506e5518bdd017a27e2a0cd03f0e45505e4ec89e505ea27e2a0ac3d902fa011c10653f7a7ee3c2a11dc3d904760ce419b82351aad504e2c38498a8230f0c485540f87ca4fea11bc235046d503605e8a588e9b16443a6821aa343036401143098612468258ac3e51629068e18481a2a817493c07554099e16047c6f454078dae0cda367c6cf219d3f2e1eb83389a270f5c6894d31808634c211bc2370525382e7db8fcb08aa382aa02c60d0861500e01e8d31013d500608f811d1ba14ffe036803f01394ff63c2821ca7f716443a6821ca7f302fc05d8a5ea7ef38e40908de8a7eb177c26b53ef80de01c48724b0385ee2e624ddc9bb1605) (ReplayFast.packedGroup 6 0xed41d1809f0246105c2ec825b04ba058c60a82cf0402189c34f8db28403027c1d183b106661c0c67a89c1082e338a0b1c3a30762367c44283330e06368a091c085007e027404f83b50aee0e8c1d882010656048c6cf826523ad048e2bb83b5010a00fc04e82010656007404f83a3076208d46cf915703c6048c0658b4d04ad048e042803f013e021c2bb83b5013a08041958d9f03c6455c1ab888502321c7438d83a307560ec411a80af02020b7c8da8123104a0abc2f58da31a9a34cc4e8862f02c636a2195cc15026202ba100c085007e027c1d88573046a008c1008d9f182a0b7ca0181a1029d0b7e04283b50746095c12e860f059d08061ab9157029d021e16f8ce3010e0cbc04293ff076a0e8c1004265a24a0cca100ca8725862192043c2df0656021c6bb832b046a18541328d39010a3154543408785be080420c80850e3a15dc1db856d0aca08d40438a870c2a475c214886524620abc13288790626186431c846d09b211ec2548db71b9e13dc6e586b30d92218408a911b0892332a254c4290c32191c02a886508da021454382af1092211c42a8115229610ec62f8d251b6a446c2248cc688f72c246a0865f266a1daa043cd73010e360423d8d2b00f243c48bc850f0a4a35fc6c2861b109911ee31080550c8e49444234087883210ec38e871b046a184c13285eb183234ac30c808684030b7c20c871d0aee0edc2b683ab0aca0ec411a85ed04ca21e423d8d7304021c1c1a8447b810a475c91886d518b90cbe16f8c1d0c2a021454383b507463094692862a85bf106438e8577076e15b41d58565076208d416f826510f20cbc03b8358865f0cbc22b823505be099423d871d083215b42b28577076e21e461483ab076211241ac447b846a1c6c38e84190bd618e430c8265010a0ed42bb83b10ae600fc9ff809f04b60abc23d835722ae078c0a78023019602bc09891271a6633046528d630a1e219a23dc1191b3e36dc0988c831a9e34d41b5c05b02c50cce8ab81e306710b7e19784570c26183c2e985f3081e0eac1d8911523d6013c03b807900da305c6148c2f186a302c3108c591866197c16f833318721bec1a74333845e1acc2e887a704d10cbe67a832b846a182461542838cbe1b7213fc053038e29f2042c32b2256021467342658e3a1c6c20c9426810b0994609808506560a0c67a40858656021413a8428810b115402b832b04fe0cbc0428d431ab6359c23d824d048e21cc0168849109e1f9c3ac8277010611b408c8121023e313486d8c74810b0cbc22a861f010a00b41998c0506d6072425443338be600b423d833310e200b422a861f03923004254c8731092211c3f387f11a5e09dc65a84c309ca118c2c991f088f7184c38d86d909b221cc8188d2e810b0cbc6c08085038207240e38d73193a32ec27d879a810b0cbc6c084550c3e015c23d87f70fea1d6c4278085188244b40148c511af6327419984a888f70cbc6c0845500ae11ec65d8d73105231442e3884f0eb202140148c9d06664722414c4552346310223dc8291ae61bc46c2432f99c60cac13f832f08aa187c02b8411005a34bc13b84db22c2211c42787f10eb232d453e808319ba0cac13f828319b2071c090811f1806118c2c985f10d7e1f5c3e287a90e8e1ff4418880b202611ec2d292c70db61acc32f87110e721cbc05386c712710cbe2f8845522310cae66982651826316c08a88470f3e1f9c62b8b93198a367c1958c7b0e360cbc30986d909b235cc697c5f308ae4522195c32b0bde34946da4cc598b604544238c570c422e4c3838cc518ba191a662cb930e0e316c08a884718ae31ee31082010c8d317e6a690fd0a7a36a46c4925f18fd31762f785f11b9234946d64c5b98ae188402a826a98b31c741da83ab0c72497c174868e98af2e4c1468cf498ab185462a8c5d0e76368a62ac4290c7236fc15780551aa6313e090816298571c7438d84192569306638e8577076e15b42b28d851ad6106443c408790a2021a5c9c265272d2dd623a8426961334cc6958d251a7929f622b923693f7115422b8d6a86d717cc92e426584ca0a2c14082fd87620eac1a7426593f60a04145826505fa0daa4e0c45119cd0bf61d583b105fa0d42442cd8908a235ba17ec2fd0c4e1bac21446279b1a11446b942fd807e47fc17e8d5f1a9234bc08c86f71b3636241fa8131060231ea17ec2fd08a21bac2148d2b0de244fc31388508c571cec16746278bde17c41008dad0eaa37221b5c28f19e90996147888506d609946c8436b910a0a3c3158115050244fc69c4265851e0a044428d530c56045469c8265198a0dac6df862705b6099a1b5c44f1381099638e805f23ee14f430c826506d636fa442c28b05020eac1d8834f050222144fd82fc910b18ac08a888504d60a0466949fb87620eac140828b089e0d42442c885089e0a04673806319a5274669980631b11270614591f508320a3c38e871b046a18e499285ea910b0ec41d5828105160d42315c28f108e171c67a44a78c6e1a3a214c71d0e3608d420b86150bd50dae16a868e85fb187c3108d2e840736446bb8453185508062f985f11b0107c63168c3b107e0782088c699022212f425b8c4e8223080425e84b701de04446e841dd80c607c2088c4bd096e03bc71986990d2a1a6c8bd820305fa019c0ee81110852398c7288e5d0be6)) (q (ReplayFast.packedGroup 6 0x8b47a585af0b6a15ea116c41b083a16c42db857a80bb189c7b0403392c217842ec84190036004c20b8005183600cc6718f291e563cbc22a8de51e5a10ac22685ab10661d947f9890920d6241c01786bf00ba07040f181db1e323afc6168ef9045a476483a8ee6845b105c01984191e5225840028f2f089a16ac4198765121211546f28f2d1e5610ac7f9890720d61afc02e81e31e32076c75f8c2d1df20c740a882811e0e49ac19d82b712010176336802f02a202c420b84191e52103400d80130136027c0988f071cee0adc02e80a50ebe08b43a0815502a622a464488a6845b08bc116865e889b10ac019841708323ca44b080051e5e11546f28f2b081a006c0098889089a1d6c0988f071cee017405285fd013e22c43af84fb1d3a00bc42c44fb8026006c4b084170066106479480051e5e11546f28f2d089a1d6c2fe809f127a10ac05881ff227a13ec442475f8f4a1e6487e92410cbf3be41408ee68bfb025c478444d8066105c20c8f2912c200147978f2d08aa37940ff8313269625cc2fe844d1d3917f6010801303be0612226c1590aa222c2215c033082e10647948961000a3cbc79684551bca3cac00d8013184638d43b28783026620cc4419153013616ac8358e9d03c61d6c18e8f1880672584002801b0f2e114c2288f4d1eae37b441f8f21006602c40998c2322a61d943c18ea51066220c2d5906b063a1d6a019c9610f2e11440028f4d1eae114c6f6883f1e423da4010801b0026007c71e803311da11348a991ff01363a9476381c1028610ac41985ab0eb622844b3934b10f225ca215c65f07261fac215444d92c200143cb84511c7a3da47a68f0f089a0adc431444d92c21e5c228800508a637b47a681311cfe3c3c7b48e3d11da00cc010801b0026007c226875f0fd210ac41985ab0976259a215cff30cbe41ac2fe842a91db11d4431c6a11ec520fe00d801303c6026c04f813302620a2c1428f0f1c7a39fc7778efd056607c23cbc96108323cec0028f3f1e92115c6f38f3d0832006c00986f70e161bfc7a38f1b1e8a1e5c04f91570aa23a7c26f88ec8f2f1acc30e85f303fe10643cb8ee905023c2477d883f0832006c009915323fe3a7c6168ec0907f17cc20c8131109639e23cbc4190042004c01c831b241e1e5c431915d0d9246b474f40058832001479d86a31e91001649c840d0036004c22989c11eaa3d846f994710e061c347bb8f750bfa1acc41f86990d3e027404f83571ee23db409881c11d9a3a1402c8513000920fe793828f05123bd47818039227e20fc90749c18e121a8c7a54939882e3ce43518f2a921f115c87a48798b06179c2f085d9083617a420b887909421afc6b68681121d22162f385e10bb2008400d80130bd2007c43c8967110a22043c08909184e054448783d7048e411480c48858bce17842ec85e9120e42643368dc7121d21e620d8417083a160c28584a102a219b436ec6dd121121c6a208c2690cf1fdc89a474f846208cc3a7484d87a2520a3fac8a519b6255a313c62719d233ac3fa8f5490530fc4113481f81ea31223fbc0bd254d18263fb8609082e16c42db8ce319c222623fbc4171e551fd62da85af11311f363be881509c51e9e41983fe8f370f44203475b9142029c49e46dda052241a32fc7651fe6242426f906a8c571afc0a88d828c4f16e468485b90b5a16cc68588988c33157c7ff4609882e3ce20b1c4570be6058a1a1c69f05990d061a183408ba305740ac8a728b8f2c7c535815b143d046e08d808089570f5495644a98b3616fa16fc5f905bd11ee2fd84aa8813154428443338afa16f2197c04d010a2ae49c7432b80d2325a17ec2db06310b7e0198b7484cb130c8f8935a84a7442459841639092211c42787e70fe21d6430f802d229209fc65a84270986164c231881e810f49540c54085810e021459c4123984a114c6b7408782c6021c04291d72462094c8a08cf0810f048c043825799ce304c2298ce284a70e8c2b283b10ae61b5461b850682c7058c67a423593f630842288c1c82c7021c0918ce708aa304a091c087010a0ed41d1803f0246058c941825723ae097430782351b2222143138253014204cc167425380d601a41d583b103c609946af4235810a058c8eb803f2506048c034806b010e08d416f81330142338c2288db303c60bf211ac8851b45058e091808702c6094c442801b0e3a1c6c11a8da30c1219442f542538246058c0338c7f065e02140918163150e10a443282530142107c1d5806b00d20ec42568da90c5e33d4132832a865f021c0b18d8884a70ed41d192c282c7021c04283b50746058c050813319ce094c2288ce3150e1d541674253810e048c033806b00d2006c1d5871d0e360ec411a8253065e321a129cce70e3a1c6c11a8cf50c1217ac31784ad19f9058e1d5812300d201ac00d80870e3a1c6c1d8823502c6094c6c8832f8c1217ac318835884a7048c034808700d60eac1d882651abe078c129426586b60d3a0b1c12303820c4c035816308a20cac1ad87cd07460ec469a8d2b03be0992195c3a30762094c0f181df1ab60996892833884a7021c2b285730c4e3594918840914f5058e091806900d6058c67a863107560ec41ac420187620d3a0b1c3ab076a048c033806b05d2022c00d80850e3a1c6c11a85eb0c12094c6a990231375048e01f8087010a) (q (ReplayFast.packedGroup 6 0x22ac4a7894d11aa065425981dd18f622f2259cca51a6a22ac4b085b10a8e253c46a81950042006c0df854d0bce176400984170b024b9442f890501ba252425986830ce63b5a69ac9610b62151c2a68d3500ba16b463f801b0026197404f8c5680bb017439493189a6b15fc69a41238832105c091423581d208d269ec5650ada1702699c0f51a6522be1f388ae9a673bfc77b4ce181b60b22663c3d3258132966528729198d329661a8c9698ab0f2c8b448af86c6482a453c8af26a6229a61ac3d52581300e00d8013013523ee3988404918316344bd4235846a3d442568e7a917f0f548df45e185720acc7c7449b8e6246c220dc3b51949095e44285b30b0215fc45f88c0846b106479d412382463622101c419082e095c11a889883bb221401080130aa615340c340e98bce17840ee898101d2080c39a88fa840703a40ee89810b0207dc20d889919c2126c39485c104062582462c72f0b81126e0ee842b8856260220dc41b03ba26042cc8ce10042006c2cd81bf110a16b420c849b11aa22ac61a81951db1126e0ee8981110a25842a6859b0b5a166467080e91a6a315463f441b83ba26042cc897a845f130c0ae9212840707744c084190036004c20b8699097a026c10140e983ba26044428553118a300c0ee8981096e08bc34088c9082e106c2bf849b01d234cc20b841b0afe126c058888518461de47f78957116e237ca1f854712f5231660181dd130212dc11786932511230e2a68884917f221420c84170a8e153445f88c51186108421e8f9a9a73351409d4d3592de25ec4bb88b7163e237a699c1dd1302179c2f092a10d1d300e0ee898119c2221420b854d227a25bc464897712c2300c45b4cfd9e220fd47914ce78e1a1aba670c1dd130233162a9888499030f5439492ac928b1cc4255473d820e4a62313c097273112ce313894487070db481241dd89661cf40ee87291989077639e8cc103ba1cf4640838311921ca44b78ce101864f1448c43838e52179c2ec801307aa411c34183a70146036c164838306f60972670c73d0e520774009801f19c24f140784ce1896638e2654c3d5257932060ee873d1902330439485e70bb24f143414c818e7a33040ee896f0e7a12cc0098417003e32040758ca899030f5439492bc8e7b12cc39e869718fe258239ecf550967163c0ee8ce112ae12cc34a8ce70b5220cc41e8ff30fc622241eb873d07c60f8446f892f03f20a8c652900c8e7b255c1e1872307f21afc1ad873d048e23d22f4c943261e25da259c4b319ce1a6c0ee85d90bd2105c4b7894316ea258436c897708421b1c7da44b399fa22dc673869503ba1a142ec80130786325c4b7894306ba34ac1fc83e1125e163c23185a9106220cc8218ff30966222407a83db05461e746404d2b8fc220142d54cfd99ce1a6c2f385e112ae1a3c95683d5192d33be4b38c4499cf3304670c69b198d334e2d084be99971ca46608cc78b8a23d2640c25d0595077647a81dd2526330247dc4ab0d1d077623685e70bc2106420d8417192e31542c38ccb2826126c3498fa91f863f4c47d861f0be6331c7758c81206600b470b82810d1e3df416a81dc99971a6c4b98960998f17cc01c9032889b041c2264cc58d5e197447a4cc18e56255a65fc0b10275300e0ad8c0299770f841fd4ca99e5650ac7a74ca5810a0b2a47dc419082e3ea47e184511fa508d620c841711f5080e11a820299330f2c15b8206992f00cc4644c89810a0ed41d182ca990f50fc7f8890a99070dcc9a6493392664c3c4ad4c7f8832105c7958f3b08a23d3263dc15b1d2531d6395947a98bf0f048814c5d8786440a62dd46324c925ce20b89731e71305e1ed8c1698b311546ff4c578832105c79d8f2b08a637a262ac41b082e1a64348941298a746ec2d24c51900620da614cc29287d31367f98c418e56407a61cd09307f123ee47d8c109573169440691688303060455c4c379852426a61ac94f087a2512619c5a5101a3112614c7850b4930961f293c6984316142a18502983b02148ec4c1b87de069c9054c198daa154464c4c1781b64072605d265180b4b9c2724c0388423a72600d02d11060e3465f42e381fa0b8a5c9c41b082e161c25d80dd09352dd62a88884969b0dbc86f440187a20dec2004b1f8b2e07d42618ca9287d2c261b4833a9573105c20e8585285129f62c380dd042929ee1e88a1e94e7161c9a34a6b88a637b23bdc77b0409287e1838363067127ee2c7935293a30fac99749c18ce63eca4b9c4191e9200142288f6892cf20342d5493d90661ffc97b493981ea086a478cf5d1e3e0c6c77648ef8e524b12476c67318a522c64198ff3261d22a61f9803311920c1c00981f707b205cc9158335010a40343fa892e914315bc2df488992de426448c48858b62258243cc6d90e31218e46f80f7125d21662319430907f166429b47eb87d6492a3f4c38701351e5e1fa8f088ebf3c641fa8f068eb7166c2fec5810b7d16c62d8865d0bf9197e1f893728c4f2524210894c8c13157c1fe45fd882e3cb42fe84511ead17f620c8f3c8b63106479e8013003616c404f8419087a512c47745b5887a2f9a2d8c419082e13ee7968f3d08a637aa226c3f11fed10ae02e8960845f15fc9bf422d83ee22fa019c96100660176304822d00ba189c677422d8832339c228800519e9017602e841b083a) (ReplayFast.packedGroup 6 0x4fa6c6c4c31815362621a85049b0b19cc5c64d838e5e1d6a6c0c65d052d35fe7998f291aef12b473b4c77870e31da6bac681093d35ce9879009006535be2be854d0b7531fe2ca819518fd35b603f81d29ad73cf47af85131d89359e0d7850c9acb19749934d63878e46926afc2fb1c65356e1f193e09ab30adc77882b31e210ade15c82b71dc908b61f682a305de07dc1ed83b9061a0c3c11680cf01c2008a149c09504920a4a6abc0bf017a2a0a6aacd551bba3b4c0e48e949aab35546eb81c71d5d35560e281c31bf9129617788e105d108e617782391241106e183842b0e36021420d84a5066d354e00a800b01d5353e37693d89a9b3064432817a9a930c1c98a4d458b2230ca67cc015001633e26a1c30706ce0ce22adc4790ab6138a6a0c59b12dd34fe1f082f527d134de1f182f91aaa364a69ac3f11fad12d62c9843d096934c66a387789a4736f467d4d1f832a4fea68ec4c10a15344e1f881070445342e3958cc58ce63312680c3f1191533e62cd82a102060892678c78507fd33ae9b4812899bb3fdc86888f499b3007400b823a999f06547684ccb887a116a15ec2bd275133161e192fb07f50b4e1e080bb05a651323a2c745261d31a69ad8c690f7908b6151822c99830a8c827822d85d2407411682c899630e040f44ca58eca3fcc94645078a0e347428147e58b361f9264bcfef1fb5322e2cd8fd7000a089a63fc3e3205e087263dc7651fe62424807872298ef025c0f74c0582b63012638d0592135302e0b08c0a98d320543c44c638dda06bc88640c7856e031a62bc0a900860012601cff717270e6c1094b758bba0da418385df0ba623521bbc33b150e48f2028c05106ed2d460399060823743f485d926c804f0144013811a930312744bdc9d31dd500264848009184525de3978c8492e7130c2c6851692df15fc25c85c092c316449fe85a492b704bc86d4005800a3fe24abc005284908ee002823a929f0014689494d800a34c24a4c0051aad1b2e00286ca9287001490b42a1800a0a8249bc005276924ce0029228925f00146ba4921800a34da48cc0051a3d24160028d3e8f5700143d54901800a401247ac005124123a600288e891c3001465844a5800a12922bac0050ae9232e00288ca91bf001498948d5800a322a464c00518d1230e0028c769183001463848bd800a4e0a45bc005271122b600290508197001406548ab800a318a454c005230d229e00290ca914b001485f45eb800a17aa011c0050045226682f85dd08d522160988da08ca70da483d4427a43a109a30cc4f903b246e22fcc4f920f10a46042861919e2342c37f829119d6342c4428cf10dfe17e437b869b0d42194c323884920d2021466c8ccf28d233e2445c4c32425222602084328ca7187430d8dce8523194c66741d5828e075401e82908ca7337418d8d00846f001411b8652910b342c67a87090d46367a431caa7177e4d2c5f647f580d60a248ab4625813600f410a46199a161c2c67845f9810a17d42f88d228bd3187c8bb42e785ce1a3a2f3c5f900720ad48ee45e38aaa1c1c28545d9826642da2e8c11d0831171e1e09401040d16c61ae8c868967132c2a08502885700141f682a3060e40346c381fd0742493c01193ef11c110761d6839f0669106615985e2882f001406691a0881b001406a900285073af46f181c31d3508d62e885c6845b00143078cb081af001406b80108303003c88e40e986ce47ba009c2fb20c900160098981194a330407489610b62004c4c080050aa20ffc4198ff3192e17a45c9882d111103a6002818111be25842d88013130203a41f1855127f60dd41ff883d0fc620cc7f9936501ea064445288630bd249bc454418183022dd40024203860a1f4a0eec3ef034e0d9c90541818302004c4c08ca51982325a0c0c885002626046528cc107fe20cc7f9818112e61c2c37f870918fe17a40098005238e401c9988c470abe0e947fb812f097d06060028013130232946608933021f186480340e9994a255a00fc10726f1006e40a880080273314002cca501d200146608980800b001400d8013003e15942b6809b0406258200fc885000a006c009801f030216cc4b0809b18ad007e44280050036007c2d6859b021e08d20c0c005113207dc60188c3040607744ad822d16a222b2074c42b194a255c0028ca5114a22dc64b83c301d2440c46f83ff106220f440d87e30fea0e241fd892f06b60d741ef894311ea0604183826d12ee4e944b5907b032225ec12bc6db0bfd03a607482f905f624bc47a93911231048e8d5883280bb041c1f8904e80670ef41ae83f880431bb4641400592c200844c085b100ba15540198b931996143c0748419081a105c445897712de10844b980051e523ccc79586f70dfe3cbc31286a11e6e3cd42f88f310d660a0a02ec02113023294660896112e625842d885430066494c2c28ca3004226044608417083a1bfc285815117260174652945280bb00844c089610b621c242d588350eea1c2c00985d904be2e4c453805d03a60d744809353126d017603e829d11e900ce4648021130232946608032804325842d8854d0042077402e85b304ae3a8445b815b12ed01764b084b30b360172010c4b30b3607e44b085b10a9a0084009858110be22641d58fd7025e04b409144b392c216c42a68547194a008400d81bf1a6a)))) (q (q (ReplayFast.packedGroup 6 0x19c6f88f15009e3d7c8998f7303e200a40408f5e80c73aac68281931de6359c78090671e8e018c7af923109ee3dcc78a81e1051e0a346f88f250052020618e8f53018a4894720812101021d5c3e8870906c23dda0f0c1931de601347af8f151a0a359c78090671e8e018c8f182af03c23dbc7a99225110a39046278df083c33c54026869723121c347bb809f1e4a028c6f880c507ea28820c9ceab00623c047af8035050e37c4381870d1ee63c9483a80c583923d7c8a08eaa80633c54015cf53005637c40188f470ee63d9c31085f5018a212c74140c5805637c40188f47018a3cdc3b9804100da08f4130888502621fa414a40c5805637c40628e831ea604c40628e83007200ac6f880311e8e48448bd8f670326209c3c881151b96075676591f51ebd064e15782b505663dac720849127e103160188f47005637c4036823d04c2064c720803b03aa046483380c51ebd075601c8f53005637c40c98e4100b60b6407a841f00623d1c036826122f617640998f6f05da14f44ee879f20d211ec0f08f6b055e12444ef80ef0842278462591268327016c0158df100623d1c9388791022a14f402ad17b1edd00ae02a8f6703263cdc01580311e8e0754121405583263cdc30080550c42115c2f388451ed609a67b786951ea5064e02a80311e8e064c7b382690a7a43f47b7925f1d0509a6015879f20d2490423d8e41092a3daa121d2111d05064e0c98f5283e31c3479241d585b207c423d8f6b03aa3d9c34f8f5283ab188422b8319022a07520f8c0550f22045429e90fd1ede3d9c34c8f52832700c47a392111d061dcc91293d31c820acc1b5826a806307c40c980311be200ac2298f531e6e3d7c91291411c823aac090870d1be23c940e486990a5e3dba018c1f10c5a018c1218f3700723d4c7af8031222e3c94134879f20d2483c3818f7284d309a461d91f705aa3a0c765806721fe47fa121cf5303e2018c121419383e2018c71f8df11ea6064c79b82438eaa48947b58e4104861e843c8419383e238fc6f88f530062064c71e4e3f9ea600ac0f88e3f0f2211ec34f8f6a9c7f018c3d0c1150a7a09ae34c8f6e83e33d9c0f88f670c5a08f4130845508a237c47a98f371ebe00c41358041018a490403387911d06045461d426b9ece08f41308e4103e211542288df11e6e3d7c018803b091a03146a99249248616141ed84f907f907c6316806324a207562fa9136806318b409981311c823a0c159803118761e840f8879f08da3cdc8349197104e3d9a0c9c1d51d56064c7b987031ebd0756316806303aa1e7c1354e3d9c7a445c7af4e3d84c20d52719ceab03aa2122717c6e7061e0d4a660c65724cd2e4e00590608e271c4ca3887188d2712dc874448989964e1a20dc2250446157c5c942c7886a10dc244848109d615ea116c03f2405072e1f6938505460ba413c8e2f045a413c20d8cc10f3a0b1c1d083b907a6072c950825326f210a65928a79169633bc51441cb87da4e1415182e904f2330471782c707420ee41e9879d166238f41f6938505460ba413c8e2f045a1e7453c81cb07c60fb49c282a305d209e46608e2f058e0e841dc83bb209e106c13d879d164a358c5148c0d16924d2c5a283e31ac628a42a883a10d164c243658b4b1c6605442848429059a237c3498691204138ce2ca8c09a6d608120e5c3e307da4e1415182e904f2330471782c707420ee41e9822d209e106c3ce8e3304a62c9453c84bd261204e4514807d02b20d74a2b81cb18122d2271ec2a30f3a2b0271ac2cd1c63475c24e42c787da413c34582a3270a0ba413c8cc11c5e032c0fd83b9058e0f4c058822d0f3a38c43948253097a4a843578b3114f22b0461183e30ef2195c7f788c106a60644719821c9c630fb4151938505d209e4717822d0f3a29e4151879d07da4e1482782e904f238bc66080cb03f60ee41e982c1083649ac3ee88331c6238ce2cb858f15824a845a54e3196622c942d48b4b26124a845148ac107c600ca717c3ed05460ba4827871b0e3a322433f88a499830fb41ce830d061e032c660441b87ae106a631cc63198744ac66145e18bc2394a715c4bb28dd24ce1b489329c5320b497145b1877a16c24e8c3d113a1389e0fc900a8bdf17bc8a5476b874a4a2a30dc61b0ed531962c88c649acf02149114cd9810a476a2ddc57d0b75330e1ba8d66865700f41954957801e3362259c57d096524161d389048cf719ec661492f81c224ba475c58311d523561f688d4863f0f1c18f493387da24ca1c5c3d912ad0aee1c582ba9b2f164c6cb42bf879a0afa480c369120138960189268885310a4923476d8aa21db2711cca32829319e1ba8c66920b0ed44824e21861e1af270fc1751a4d37fe1f180129bc722e41aa4dcf85464eaa61ccc390b4d2c561f18b149a8f351c41847358e6a46c26c7c0df1b8134ce6c787dc99c30f6c67045cf8062173c85242db9a663bdc74082db1ce1372e02f853d22363d926e4c58f212936c617d8db09b7f0f1c2bc4dbd89ae4a426dbc4eb217136ce34a82ec9b5b0dd493a4d9f8d7e367a450c56711410cf619e8707066936a637d86f1067518ae19b862b0669368e39788e69b4319b49dd4d599ab238fc15bc2b71c5e0ad47194d6586e635926b9cd73071a4d9a2ddc5990a8216ea6cfc1511fe9364e2c88d929b37041c1744d918976) (ReplayFast.packedGroup 6 0x49422984b08c1310348d480ae8bc3399c2f0460182ca10322f9c59b0be30c6411345eb8916501202dc72b00b517a64b3891a8bcf0be484a45cf817e0a7c17b874b057d172e1838fca8a7b008c0c2818b019e4f6a297c3db0425148608382ec8953154c25444f789ee14845058161148d14860ac815d154913de5488a3b02b62ef2116c6bd219e15842b8849f247d03a6140822c807303a401c44f381d2315a24bc0e919f112560748d00892303a4645447b81d22dd2238c0e919b910ae074842a881b03a4206441781d2105a002c0e9000911160748c2a871703a41c5442781d225321b0c0e912910cbe07486ca863303a44a142a181d20a8217fc0e9126d0bf6074893285bf03a449742d981d2248215ac0e90f550ace0748900851b03a447a428781d223a2142c0e911bd09fe07488d484fb03a4464427781d2230a135c0e9118109a607486ee84c303a445e425981d222da121c0e91159032e07480ca848303a446541f181d220aa0f0c0e90bd5008e074802280bf017c8a141d5898642ba0c9c4631b2d058e106820f0736047e2af8226823712f409e40e99aca23ca062c3d90c51020e06187af184d018e2cc85471b4501863958c5c80b7164469b4057a17215ea02ac59b096e2312028c24b18d5013e35686650d5d013639792ae8073042c084802312864efa01bc65d005b0a6c01f82948057050c02c87368053013c7b380291e6e00b42288f47006e17cc428804f1ece00a479b802d08ae37c42288f4700563bcc78a803f007245ec0368f5f009a149c7658dcb1e0219044d08281222a22e404f80e903964742026c04f1ece00a479b802d08ae37c422891271e8d00ae01c8f25005a00a479b804f1ece11447a380371ebe115c6f8802b03b6077c7658eab213e1e4408a91f7009900ae01680291e6e013c7b38f5308a23d1c22b8df100da17647208f15009e3d9c0148f37005a115c6f884511e8e45ec7b785f3005500e60278f6700523cdc01684571be23d4c2288f4722f63dbc0368f5f0be6078c2ec8f151c824a5c779802ba3fa00ac15987951e021efc32088cf222a3a0a018c609044d00b601c8f15109e1d64423811500aa3d1c0148f37006237c4016804f1ece0144741925f222a3dbc32082fd1e01015602a80291e6e00c46f8802d009e3d9c68180570c3e21cc7af8849108e213c3f387f10eb234bc13b8cb50106118c2c984c30f8a1c2c38387fd1eee3dcc38f931d02423c5202acf25006237c40148f37009e3d9c01c884f0eb209fc7658d0302c63d1c2248f5e807300a479b804f1ece17cc87c864b1e8e00de0278f670c420132018cf5f00623c04035803922ae3aac78a80551e8e013c7b380291e6e21cc42487e7006e3dcc38386ff1e4a49847bb40399e2a013c7b380551e8e187c0188f0100523cdc14082851de63c9401c8873239e38ca01cc2811de63b2c030804f1ece187c0148f370bce00e42f98d0310e6212442387e720d21fc460f82592482111423184c30b26109a02ac04d006300c47b5804f1ece00a479b85f31e2a01547a38d3b04d1015678a805500c63a0a02ac0291e6e013c7b385f300b6211402a40639e2a013c7b380291e6e17cc92f8f6f108a017c0ea403180623bcc01f804f1ece18840148f370be6192442488470fce045416f8e411e2a43f488d8e831d9604b48ff8f5e809f3d4c7af87031ee61a7c7b58709009d00a601480631ece45047af408180964652031cf5f0052459c7b980630be2012c27c909124624bfc78a846d1de63dac15a831b04821e5483488571092172c33a40639e4a00a48b38f7300963d7c27c92ff1ed61c2c027c71f1eed00a60148f14809b44ac780402980520204779804d00c63a0c0278f671d563d7c8928f731ea62214098828b050247fc7928f01185a3b2a014c0811de6018c7418d051a0e00a47a3923110ca3d4c7af84f3090248b45a840299be23d4c0278f671d5600a40408ef31a4a3dac434812124b23902040c0631d06013c7b38eab006a020408d8f6b018a21248349241104e39041578047092e256c7a940c59be23d9c08f80c51e8d047e01586b11e01046e6f8802b1e023d9c01a847b20d2212406286b11e8d031622a85e8810300ac7808f67010241a442486b102363d1a040d241104e11ec72082af1ed6125c88f406380c63bcc0158f011d5600d40408f6b08f641a4424804f1ece031408dc5f50c3e191a040c0631de600ac780804f1ece3aac01a808105ba3dbc31d82d50bea183424a8e41023a029492082b30b9e1e642368759086a002c020827d1be20a7423883451d95031e23d82b505fd02060158f010ba2390404080c5a2563d1a040c61f0bea12547b591cd08f5018e755861500c600bc720873b1ea5018e30a804d1a0a02046f880c5050201ac1978063183903160408df10c2a013c7b38f0121fa1e7c3ae8f530eaa219439d8f6b08da390408e80a5018d020630a804d009e3d9c7558d051a0e047c04081c903863c947658f5f068a3c0487e87a50eb251ac7a98455058e3d1c290927c80c73d1c31d80628103046c780811f10ca44ac7a388691ed6122c7a9404f9d56013c7418f1501023d1c3b98df10052047c90c8f0100563bcc0269067246201dc26c8ecb0386050c61884711e4a1d4c146876922da4a0a040c04f1d063d4c34c8063895a3dba027ceab00c6)) (q (ReplayFast.packedGroup 6 0x4cc4106893b07b61b1c48888d389c242b45cf481d80aa103c20980b101aa032406d82a11222344c339892708fa31f49ac47e78fce163420a8411117a4cc410683db11fe207428b819102c6234c468872b109523fe207841510263fcc27086c7126a24c447f872b213122f605880db12da245c20784130ce611f4401887f213222be39589548fcf520406a80c911ba1d7615087348c5b004c3ab859503ea0154207841508261d74998882d01621f1431687e70ffa1b6c0c888af111e227448888f312d1223e2078413120623cc4a3475d8b2a07d43ae92cf111d1d7602a89710eba24ea009c75700aa161c00987ef265203748038a732782059445b88bd11b6164c4b8893b03ea1d7245ec151117a234c395892e916f084c1cd894d0446300c0d288b7054125969bc894d926603fc011492f882a236490988d0917b1634447c1f5113a2592009c757119e16344478012913b1cac497488f83ea104c20a8c528027004c70f8b17119e1634447889311a623341e189dc912705d4449488f82ea223c449c21127822532009c8cf117a004c44e888f238e224c42587290e5646c444a4013802625d24eec41508261cac17d91bd07224252009c8cf0b1a161c7f391c72782004c4d0c40f13421d743638cdf1ffa33fa4d0c40f082a24c48c7815122de138a009c41508261cac46f884b237a20f447f83910fc6004a45ec8bd119d25be4178830917b07d42c691c7082610543d4883311be169c39488bd12cb252c3ae893092b70bec1f1892920c925369aa839d01a226641508023073615444a4ccd70445250e1f882d904451d76207841508261b1c3ae4851881e105420988508eaf1d5c45a493792660fbc2c282231fee06c42b5840d0c122312499c10326e124be20a841303ea46f23abc757118d23561e1892e8eaf143c467858d11aa30d44aa840f082a104c39583c3237a24bc3ab8cdf19da071427c8c90925f10542098c39072246f2480c73511b123a620784130b4e314423c48d5919e235446388e90e5224048d888dc92431ca48d84901919e104420a858d0a2e1d1c41a88f591be2552479c67308f923a64678411082a163428b8747106a169a46fc72b0b4d23562c681f50fcd233e02a897e918b090c8a748b78ad618223d5c1030f5511c61ea83eb08e11d5e02a855519d91cd61f5811f231d17f6409931e865b0da490540558bfa25e445b88c500aa1d5c2088413118e1cd42c09281231e0f540588151119625b431488a301f20cb40ca927b1169232e20784150826006a45bc5fd12f2232c2ca88cf116e065445a48b780aa232c2ca88cf07ce06440f988c506da49ec1ce88b706a5233e0f987e69197237402a87570822104c599882128e523268ea92da918b1ccc02a48bd87aa49ea45bc6db0c5920860c880f506591d5e3ab805580aa25523abc75712ea231c41092cd116920860f985fd12f24aa42c5859b116e2372316c415082218b23abc8bd12ea1ccc58b83d50b0207fc20884130a9a16fc39a88b50b161d5c4108749096203f4461d2ad125922f62fe897891771ccc65448b7832a1f9a254c72f095117f62a385fc803711e400d84e28fef12dc2e045fd8bfa166402a87f70bfa16649a280550b0222ec96588bd11291fde6d189468bfb1fdc2cc87290bfa22dc97a88a2916f22dc46388bd881e104c43348b78b321fdc39485bf0afe25b244fc46703c11fde3998f608fcf105420887e68f5703fc1218a72831f3fcc3b289091b3e41aa02ac0552612015444f88b50fee1eac2bf84b926ba25e40c788dc8f571eac4b647f78f5625b42cd84b906661fdc46343338a9a0cca44fc8b52622160425e935d0f561e844468965031e235a446c581097a0374539872f26c225ba3d0c4bd10ad01563d5896d0afe015445b8547116e154c3d0888d113e223a45bc8bd0e5e22dc460c4b70b8522f62cc87ab1b4625b244fc18f113d1fde3fb897491730a442bd48b7881e104479e8f2d115b111c83085d3001610d2442c435096521ce03b905e8ff34244921945a8f571eac3fc872f0b8612f445187a191ba0f8c3d0463d8c7a445224ac3db1fca033c1fe80e109291eae3fc872f25961d6c45187ab118d213e2198431001647aa425c40f082a4c3c36390ae9057444429b86e922291e8607c87a08ff3151c4bc87f911ba063c42547f98a9a25d441588c70b02257c2a3859b0aa61cbc45a85c10ff212f445147f988da103c20a841310e6213c3fc87ff102611dc38f84e09057153441545158db61452316c62d248921ce207841127d921a6821881090af1cbc3df4851a3e2138a427c40f08223d244228f38831f16543ab818f287d212e2a988b4908b2e4c219482b92ea154c3fb88b4904f0f041ae916b18891fde20784150fe3056c3e691908fd30c1c4b547e78c5a207428b473591ba1cd446347d18afe01523dfc59b0b0217023d7c515103620423d5c40f08261fdc69447a18822104c2cb905b043d1e663ff84768f2b486c23c47918b0216f23b4c8c712da1fbc451475da5621f5a3abc4150822065428b47538b3a4b523a5c24b0cb20a72377d03f18811b2e35f8c4c8d630c1c1b28da52106008a325c2a3073a0c34165901d008a008a324cbfd156e4d2c5e74641901a36fa316c413082a1ea2310d30f242622042ab94768c3f118c10f87870f161ffc3b1874908f2) (q (ReplayFast.packedGroup 6 0x255c1b082d92475240e0738dc091eb15941c548cd94a62d3450188f511862ad446683ff10661d948138c4507ae2f32466c8c317ce23345d6490185f22eb247fc65d20f923d64618ab511d34dbc5c348dda04e1e9a46dc26d05e1235e46b8bfe91b324a401948d791a22d344618a0311ab51ec57f48d1969a2f9a467c72b119b34ac66d48cb81ee0be46b8405b8786016a464c5c718be047608e9364918f0bec58148c38e562f9a45ed027106522de6788d92916b0e7485a48af8b0249fc1fe80431139228e39792a282fb0f6493f858118de05f444ec3ef0be602a47eb489b87e2069c1ba8e2f04f60d4c44ac2850c95224633980828c570f5c12383070c55223e2c084a890ab15346d1485187c242523ebc2f51a9510563bc88771932241a001c8cf0b1e000a209c3690322482a001c0030fae233c0f98415082646f2425c8310b5120861239320903b1cc496e480b812e04e23ebc7d706de4cb43ebc7d712a9200638886571c4207823f5c32f0e22195c93c81e08faf1cac46747d58dd21b940f0476f85520c623b4c94d1fed03469e080d101c60a844a4475d812a0c5404780228ea70d746ad4209841205fc23884f3051a01cc3a947578b3a098411547359a6600ca071c0d101c6008a327cc5101e518b639583c318023102308c611086117f61089355073a0e6c06a80c90eb9173653980dd0b0e4f040b288b68b9305cc0d19331081a06b404581e688fb0dd40f7437986f24ddc0b88165129911c62ce84cb0b0a07dc1128ff7180609841d59164881f0f6c968437983524dcc9bb8163074a0e6c08183fd27d61032105c4bb0271066e13a81e080ab1cc482340138996150c9c340038006231c4bc820b12da01544bf80131146103c20a8413033602c423c88010ffe2054419841112aa0f541bc897509c613840a886bf0d8e287c4a044118e5616aa0cdc013114601544bf819b02a20834a4083db12aa245c3958d16833701544bf80131146103c20a8413033611dc4008803102a21fc271897506f225541c8c72b2775066e02a897f081e10543368673122e0f6c297901d0b0a24b44ba84e3102220647f787e31b26237424d89550e56336a009c05512fe103c20a84130336255400988dd03ea16443ea87d7100620541c89039290216140a884e312e90e4620784130162036c23e8673122d004e02a897f081e10542ce83eb0fd611c411390d101ea25d40d9840d002652042fe880a833701544bf819b26fa2372105c00312f201544bf88c708da082c64789410822228c3b49329116a25541ae872b072110461058543099601544bf837912aa066c9c388dc8723163c46a437987aa0de446e859d08e10de602a897f082a104c0fa85910aba46f43c787291b26230a105c97504161b1c4a0839112aa1cc41bc43919af20f6402a897f0336237420283910c52228a202c4d3036605ac8c5439180aa25fc0cd88dd0e5634ac02a897f0e56336c49682d925310de602a897f082a104c994837b109a228c202892d11ba07d42c8864f1b25082e4ba805512fe103c20a84e1102e20543fd887d1882255410593291146103c20892c5116a4fb44af420b8e52513c7f3891683af16747ff419b8b222272009c4110826001e2c784b08007231c3ab80130c5a075c10588cf0b1a000c44a889b0e56103c20985a326a620cc0038890800716340e0840f0826000c4a388af0b464d4c4198903000f1ffc1ed934108f1000e2c68007000610542e485cd0822104c1e1889d0e56277446f91bd106220cc1c8904310363fcc84a85170e4a066c3b788550cea23a408e84b08417075c02a840f08265204058820b12d211e402a8b1712e2103c20a8801102a138435f86c714f624ea105c1d729022c5c10583790b1a10542098735103a235a39ad18f0abe1044209873507d620847fb43798b1a5204058840f082a104420984790ffa20043ff881b0f8a2054419897303ea13842d181910d7e1b1c394873506f22342105c58d0162103c20a84110826258c23c87fd10361f1428b81f5032224020ebc40f082a104c0a8817102ea05cc42581d70162082c428858d111e258c23c87fd0ffe1f1441981f50b46248446c488f90a216341f989a090a301544b888cb12d1212e02a897f02ea05c40a8840f082a104c2c6884b12961cac8de843319bd212e2c6840f082a138c409883311e9075e0b9817502a201540eb896912c624d42c6884b10a21ca40fa91b111ad075e1ea817302ea054402a840f082a075c4b8893b09c6212c36388150e5221f45cf93a9122219b446441d7a072157c20a84130b1a075c46e881d83ea314a0ebc3eb044e075c92b462d80261d5c3168b1720aa08449aa839d07360354064875d016201542078415082622f44b488db122207d42ca86730f8a1ff423e47e7834206ac206475d9332253415082228c5b1d5c009862d0eba05940b88151081e105420987e709c6204440b881b100623fc05880db103a235c47988cc903b036c06480b100aa2534150918d117a223c40e896891ff05940b8805511fe259446d48ff82ca05c420889730322237420dc94d08351f9e4b288d88ebb015420a84110fce25c446c89630b1a1d74a40820d02c6252c1ed81910e56243428b903d21311d7606a80c90eba22f23f3c0550fce25a446d88ff01aa032440e875d12a123fe02a840f082a) (ReplayFast.packedGroup 6 0x19741c385c720421c64369827704fa1ab425b86830556231e1f6932a90cf2c3c17d8b2c8b8f19741c388db0e311356463892c823b034401592cd120203440158a0317ce04744a484d5156a2d242e384b712e9171e4a483c315fe36e45fb44d5823a154c39785811fce09047f285bf0162162c1378abd166e25a459d426f84de023c9cc411d8aa61cbc2cd803107e2135469a8da3044e042415082c314ea2d0459b811d16750b0e32e8387266d0476231842110cd03464d082b51406034449782c312a20bec5408acd023a2e12161c0d1125e0ad450185c7058623545ff48c187860e4c48542c397ca2a7c57588c301f20ffc3a6883303221d947f9902724d644d4484906b073a0f5c16082c317b2054435f8bb724ca2f7c91e93a523ad171e50185c71181282e6c989999fde20c44bfc5910b49171e17c8a8917562b5408ec72b023a171a497c0d1056a280c4978be705f62b3463a8b8492db1ffc668492f925e03445018dcf17ce25b45a38afd17ea0f8c2cb80f919f61e2c3a493a1258d25b65018be701a2235639588d4925f034415a8a03125e0be45d58c7515a924be0688a0311832f945cc8aeb1b263fbc41888c317ca2bac2c885a881a30ad40158a0301a22304497895105f62e1a4a8cbe516de2a7c461936e925f2ffc4618ab516920ffc4199027073a4e7a46ec3d711b924b65ab82f916dd034615a802b1406240449682fb17ca230c6be80d117b124b60158901170e00c61f882a307b6287c018894305b20a8489c8ff68063067c0b2803092030ad450188c192022f9a3c4c3c7040d0ad615a802b259a00ac15a88c10f122f9a46bc4b705c11e2646b8a0312da1ca45fb892f156a02f469487791fde24b44a48788925b166c1f88ff701ea24b2497c5530eb6252457f8951016202fc7f28b8691af154c34948c1856a00ac46b8a030aa61cbc49788c112fe1f045fb492f8aa6166c6d18bad12f22fda46bcbe7056a00ac55a888f0b02244450185530e5e170c25b8bad17ee2bfc3ec895111ae2e1a23cc42108f123a60bc81e8856b2ffc50583c30e560ad4a22894921290ad6505872b140624bc01582b5156a28ec47442b58e560ad44cc8a47834e3ffc9e086ef928615a40b29184856b1cac15a905507fe1bbc5e686c717f528ee3958ab507fe20cc41e87651fe6409c3f1890918820f5c1c4831d1799196632c875d271524be5ff892f1415287e1ed93d493332e1c6be8bf691f70e1447d482387aa0e1486447418e82208a068c3f111864dec1ff88331fe626645b7936d289e2a7c35f91c7176e4c3c5ef855102ea4d5488784cf01a126667f9876507e2373c3408935153e49ac8138bb7121241ac160839d2696054435f8bdf0aa248f44cc8841085a10bc16c84cd04fa413a505c9a117cd27763b28fec93434b3c015497f81f203ec56a4979817a03ec49649758d0225ce39791e092e31a048f0494b81ea34d2015c02b14a51f0605e892c82571974388402b92aa2334501802b02561f044b88949170e2bfc17d878901f2252a4b8c729170e12dc17d87bf156a2fbc7dc80bb00fe46723e0c02b12aa25c45c38a0305f6252483287c10fb525c646687d1025700ac4aa8a03170e0bec5fb8b87017e33444038767025525b63978f1680572334015896d0e5212dc34086af0cba2d224b6c8cd005612dc417c72f1ea91f067f7878999f62bfa3b0c71b210100ae4aa8a03119a1f044a4802b17ee2bfc3b08ab5017a25423b0caff17ee252450183db01f233ec3c587890ec61dd44a88bef016201fc094945b07ea05440e9402b92aa1f04466802b105e25243978d090ec22ad2417ca0317ee0f6c4a48aff105e21dc9dd866d203a02c44a8496981f2187a4a8cbef01f2165c30f494987c62bfa3e0c7c1005504ae0958bee8f830a8c5a4879d06e609b401b80388ec3358c1598bcc892b160424a402b92aa23340158761175a280c1f082f9129203ec3e08afe9293280c17c84b712921ca43df8b87156a03ec4a8494999b61f743b2859b096e1cbc42a87bf12922ad23b0c02b12aa23345d6876114060be407d8aff2136252e3c5876302522fba3b0cbad1fce166c50182f9156a03ec42a8bfb17de46443b0812980fe04a2015c8cd12962552001c0030055002600180088e6f000c39b48238006208a39cc0030e711d0600187409297252c5018bf7175a1f645c3494b9296280c5fb8d29017a1dfc3b18bad05f2467a4b1c2a50631252e4b1894b1759257e37980a09297257c50182f915fe03e43e0c59712961f024b1c8af1569257e1f183e115a925565f39285119925468d9894b80fe2fba4a4cfb912362e024a3c15902b62f1a4a0c6c7275124ee17b829f057d24d61f881f90d020f5c1518c6d23d2345464480e504fa361c11c412b80fe04aa498c15b28b124b67ef8c22851f0a3c35748d7816214ba468d243212221ea457c3db115d23365ff8a53119a235c468872b140624c417d8d17125a0ffc5fb8833107a3fcc3f18c4107121afc1ae890d179924b617d872b078624b2498c92f170e0fc439581f907b60a8c1ff88331fe64eec336901d19122d2407083b90f3a0c3416c492f8e560f0c5018901125b2eb4493c3e11b91245e1ae8b2092230f845d648f585460f6c1f881f918da3454836827d05de08e4085810911ea361a486cd7907b20c1c1b49307246a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20cc3768fef20861f144098029043612c426284e908420222491c1f71f3e2bbc2d288311fde364c1598b9c8413082424781a911bb163ca3148c99066169229bc65d070e4e6a104c7e90412123c5dd88c90a6e2f742c78be30d8e29140ae85a51066204c274842117a923262478b308cf719fc2ea85d300a22a42247c72b002106a6551941b1845004600881a9225e2e4c636827d178e2d02175c80d226906ce07e883883472f8c551891b148900465c981a918da0bac265912f0daa150c13e88dd03520bac5c9801107ae068c0d9848e8bdf409c854448f9f3e16a445e8aa28367150c151859d07e23fdc0d9892319c90bae00881a91726307449a8f9f03461a0464482a3119247a463683d7225e09f433d82eb03c20e941d486510d5210dc24784830b5220cc3b285ef12be48b4540895102a22a6a2f7cc1d0d0211b415785ee983b06a45c985a1052212fc674900c81a7044c0694b9380222e4c4fc4c0d822630064338e7c97eb169c406891a8bdf17bc7a54b9380224df45c94ad3822639ec433c0f901f62b4a128c2a307ae47a41658ce50d4e354c1288866978f1a0433d86a70ca207825a0d12f18da09f4669892f8d5a1aac328828491930f5c8084011919206a463682a3225e09f40088681126a24bc8f44011919206a4636912f04fa0f5c0d182b3060e0da491781fd28160042491c3d704a2248c8ef498b8ac2326a464c1a3119206a41eb937d2886169c41888331fde262c4cdc30706d224724c5c99b213626524afc54b0dfe257a4c2c6d30cae1c6247fc37f11fd01de265853500ee44a246ec68128ca19ec8f481e1091a194435448c99192262c46e81a8919326144c588c9078234ac2448ad8933b1afc379498b834651ec53289858fd206a230dc58f08c612c2244c2f9197506a60d185a10c3606a44f3899f0b1e16a4419876524ca31144fa898d0a8a1d9493289f51b3205447f983c7063e1c8c65286bf0b06142425f88651dd506a60d1861b035216442d488311fde3f6c41e87e310661d949b28489118203d44cb80fd0dda4f644cd4489832226741e08fdd12160544244835b038a07a44c541a98346186c4f78b410b1e16a441987651fba31140a88489035226141ba8cc88913150c2a580188353122400c81a9198645425bac50910ca0b325a0d37d1329186e30d81a326fa2dd45dd8aa307fe0f244198ca50eca160c5a04b75a8f629941e183ff10661d946528d290b062be230dc1a326fa186c2a58b750a9651ec59b461b855e2f1c23686811e963d842f7cf590d361a8c7ad8f570bde466c30d4bc78b4212fc7a5496f8a864f0c374c5430dd225ba072c42f01ca12725decbe3177649945514bab9b5a1974633482b835216744154b9997ba2eec6df8aa297272bbc45b8b9c970b20cc41e87e311812dd65228bbb19de2a8a5abc7871fde1f6c4604b4197ba44d455149919322280259bcafb15c6268450d4a6b81ca4c1471a49a39e763d3422884551e5601046f44991934a4d2c4f7495192a226442288a6a93233cfc22b8de692a33ca479784551bc9034e4a880d30045006600c89a3132205644f64b2da4624bfc1684b2187b6008c0d6817104292c0e07e936495fb0b3c1668049114d2bce1ed83fc95ab19a448fc0ad08d518860de81b50045075e1238fe883473f9c0d18ad513f227bc1e181d70996247c2a18aa513260d742d5883d0fc6242c9c389b683af27bc500862103ae510c3a24ad5834627e41e185ab10663fcc392901f0cda1afc37989c88fd30da43f4453b8a762b5403981ad0a5d2a965528c4a95ab15848f64aa5a5de198a310c993140227bc0ae8a010c4227ba4a8c95100452a4634786a6951303ec5ce4a818dfe1c2c19c4a759b4e253a194c0850651243e706890f18b23e6a51dccdb17211b6636c86510e1d134626885389343057431049758ba61b624b7c4cb065e1f54216946492a3229c89146bb8ac602ba327c4d10d7914f600e84d3252109260708249059908461de85e6835b033c35d41a3835a068ca3d85911fce0f6c0fb8bdd0b5220c44198fef20863fcc6c98b9d0dda0acc108858521b2247c2a183fd0a7a06f407c8463096210ec29d421197764c3c5f141a3835a51ec0d183db042206b42c88bbb0e8a2f8a316c59112de16a20d6c23d035a4df47f383db03ee286c57c895115f6132c2c28ca30a8614bc1fe8ae3016205441ae862d0d7e140c20f864f07fd25462d58833107a3fcc3f1930f19b62b8c1598ad8925f0fb4175423da6fa2bba0d9c59d07e23fdc11381b305b106b61ed821103464df411e82a30a96287c5778afb15c60f0c98786c710fa1f2437683ed06ea4f8c60681ad199108f65718aef15b22bec1f082f904790c963638af2847b1b1c6d741ad86060f6c0a88165064a008c11e80cf0591068e861817303464cc40678023035a152c658420987b616142a1852f04120ff2496c72b13f1240603980228a6f152c50f9377035216741c38e4703da4f2c0b28023015214bc2b08537252a14e2138c271052d0ab600b800b0315021e01e8086829300740a482ac91b709b41b8939291ab0bec691486799b20bb235dc0e100451a0e15492350475135635d814d09ad0ad61b491ee823b0d941238307195e107484190b1054a05ac01140d1a2023a6a015c2b50056280c068811d259a135443385530e5e) (ReplayFast.packedGroup 6 0x36c60b82b319c2086c3b0820d050a01243f9825c99ff05fc0b6c16d15bf040408280228daf0cb402a80110dae2b7a64dc42125ed1b5e2c886ed0dae16a2641c08501ad1b5e1f18591106220cc41e8fef1fe61f8c7ed821f0066064407a8c83056a296c36b4adf8b2216a44198ff303ee2b7c1598c53a1322dca56fc8331fe62eec84c83c916e61c943368c1694b70fb40fb83db0546036c60b876104361292390c3ed05da4e0413c8242865b01dc02a832d08571cac577432d8e562a8c629872b0b222a8c2d288330eca31145dd83d70346242436a836918f101de02a832d00ee0ffc419876519b901de2c885a9107a1f8c21583c300ee242a215c8330eca08f2212c36908550cb60088055065a0ffc419842514ca3fcc3b29191188a3f147ee80b102a20e841598a5b15be49ac35f854310ca1422212c76514ba1c8464d432d8b221bb42d483ed106220cc41e8fef0eca1f8c67f83e31fb600cc0c88425065a2a6267fc7651546311481383d7177508f611e8aa280ef16442d3883110663fbc3b28077079e081461381c51fb62dca02ac01107d2015467f4d058d360bb2681c685112917be1e985ee99ff004467f83e90dda0dbc960839d06a209b453c4cff99fe331c4768ad099ff21346638cff0eca20cc4bf4cff988a309c5b34cf9a1322a0a201c13b027a00ec078407793f62a0a008c077174a01dc2018729002233e46548a8c99f3331c4768b5a80ef01dc20180110e5233e21f3d047074e3fac67f40778022100c39483e700ee286c96e91b1146223b4509407787ce00442018729198e3fac6818d0526fa2b8c532878d18662bec2c580769a0b46c42e28ac09a072b441f591b10f362a0c5b3858f18650f9e00883e507ce1bb41b792c1073a0d4c680c19112c133fe2e283d501b63384970948080ef150c1f386ed06de4b0438b8077073a1974407835088070044201873119f3171459f4cf1a1322762676c0bf281933a684c8ad0958b42645ad4ac38dda0dbc6f191508807004420187a7158a3fcc84c937d198e2b0a562c5910b5220cc7f99099198e2d6a50acce91435100e00886ed26fa0dbc1f385ab10663fcc3988cc72566411c201839d06a60644a07909914291b5e84c8b0484ab1b5c0c1825494b741ac39183c914b528565628a5919de2852674ca6519cb33bc5714cdf949210845284cdd95a2309c5324cd99aae269406189d899af28dc84d8a1a824707140914c1d95363072044c8a7011104761ed811c86630d746b9432986620ca2669c5812635236e1f688da8be70fbc2f94cc3930a00aa652c2a30f3911ee1f6847a85bf0f3c65242c5858a0b7a11cc3f1047108d60e0823488570f5c2154c298b2a30a265dc3e107c62b6265ac3e113c932c61f08ba4966f0f0461c401180221cac5ce80110e562cda635c58f0b492cde9be8f9f186e2bba11ecc2716e500469be8011047a28dc56c83e30b2216a441e87e3006620cc7f98ba517220c1c9a9901f28222d6c35f835b187e2c6a11ec011173903066118907018202dc33786710e81004611e8cb126fa2c0c008491d85020b323f0ca7918d62a0a008c3e115f231f45688011123a036c1ed8cb5166e2b8c2a1858500661cd410a87e10cda05b44028afd0b52162c3768076996b15d4560491d95f231f45688a650b1e0f846b18ae307ae16a4419891d06e62b02212c3c11fba0714485423d847a4df47cf8d470b51108e21284230e8132c69be8a451606286a63ec3e118f9326e52e8c4515b506ce1f281b299232e9468b8b5a99172dcc551887117b931f617a8d0a98d72a649dd901f0cda267262fc35b123931661f082f520c9315e3ec8b7298a723b45b94c4f82b62ed2130c261044d11c62c2859d08e203546014c4d807a04d261dcb4f017e2e52618d43517391aee7fb83a70d76300a616c3c9221530ae1e18c38983f0a5414d803f0135035e15180d6983b279407e89b6981b12fc35749dd906624767f9891c930b00444c293c4883b00fc01e841d22a925d64ba8710923b4b7c4ee48958b1e4b1a06bc279112a035c1dc4895861e09ec44a46038c0649ca354c91d14f1129e16786a9054e129a5e3c5ab26d204925ccc4cb177a2e6404d42a5854a02ba5dec041007a14125ccc06900da4b52569cad317e52e4e895929506a92d06319829a95a72f144d08a4c953703e407d8ad888271c5c20987189523071c6ea4a8180e2019c14d49858e6200424afd1071bd5248e1519163013a00fc850487983f6418a379c6d11b11184e6a990b68a771ab4027868e891f408443c44138c261f5210dc2cf0c1e0b22104c279037a1432044c023035a02ba008c089125a0042044c0890d0200442d0820904361b54379825284370824897848f0b1e0224008872917c63f9c55183cf157229141c0854b130a1fa410d8c0c8413123c0448bbb04123f9c551801315de35146318a44843709f45e34209891e08247f3808884132eec5518bbd17c61d943638c0b1066155c2d240898112123c1048f9f17ba2bbc07c853b154606a41e787791b723fbc1ef821b0dda104a29dc48f0412248c044c209091e2eec0448f9f28c62e62044c48f04122f7404485850a860f6c247821321b206b44af82a30dda0fb413c81bd0a760ba24afc5a1097e2b4a044c48f15de03e45f186c718c62bbc0fa84631f3e29140ae85a51062)) (q (ReplayFast.packedGroup 6 0x2de00280b70b1a169c4188833107a3fbc7f987e3287e066c13189d918b22792131c933060e2b1462c8b1318820d946d286bf047603fc62940b7816e2e1a0a9c01101ae019400281530b1a169c4188833107a3fbc7f987e3287e098c16b89e5136e0cd601b89c885af0b5c6838ce885af2b14131c3e118b200cc5b3419b95a2316456c4153800a27ec5c340b798fa2eb2002c3db016e16342d3883110663fbc409943f000a054c6518a011392055e1838365048e0cd46888c3e82a715d456080c181b60f6c861852f041a24cc2b2816b114e32ba002c0b70b1a169c4188fef287e20cc7f98005043626dc4f783bd03361c92002c0b70b1a169c4188fef287e20f43f1800513de32d40194005800a00cc1f0925306622ea2002c0db07b616840028ae2816f280c2c780b7132a2f342ba8b48816f24444a4810714b5019606b801100ca16ac41987651a5202dc08c8cd901de357c54140b7823200ac2d588330eca34a453c88312086163405b8a8d0732098a05bcca5272203d49af40658022035c06082d70b1a169c4198ff319f2035c00880c105ae035c1e0858d0b4e20cc3b28207016e3f740ab8153184e24548b48c4503e620c47f7943f19ba3fcc392866f0ce211cc8de84c900ca2d6c221c037162501962c685a710663fcc620883d0fc6201441883e120ee0fe40e481c500c90b5e3908ab48183030416b858d0b4e20c47f7943f073220cc7f98307088629945468e2707861c943368c88888716342d3904910650e6618385a707c220cc7f98313055e1f842d388330eca0f5c1e08fdd187205441ad8335048e1aa216bcab5060e17a45fd83690daa30fc5a440c185ae16342d388330eca110c131858d0b4e20cc3b2839910623fbca1f80c11429110e4f78c45134903062c685a71062410c02e86850182118c257843d154d03062c685a710663fcc3b28831208607cc6228fdd127e054c23184af237a110421f84c901810e665c88c4515190b5e5e68cef1569098e1f084f50b1a169c4188833107a20143b28ff30fc600cc54c893f03e60f047ee820722d20fe41fd815302ae07240e280b718821c94337867108e646f426480658d92218439c873f0e6e0e64221826305ae019227acbcd1ac62ad20d4c96309e9066e3368ce081af00442e58b4d00564dec4fc85a510661d940d4935303ee2dcc06b82b312da04761ed81f7060e0da41f78dab1b4e2cc408e885b0e36066a06bd37b26a62dcc2d288331fe620c47f78bbb07921c943368d2507b640740678c8905460b2c1f68ce101ae2bbc40f82e89a4b4dec3b7c5a51062410c544819317a900e618383651b4a0c6447b403786e609b401b80390f3a1dbc93742bb85764eb2691d0e325e2062a685c2a319c21d8433f828504fa425a684c8790315338615183ef07b607dc80e82cb1912033c06b83b905d2042c3254c8ba6a62c4a0e8c19503a1314e1f78ff719c2088a2e5c0110b96322c4a2937b0b4e20cc7f98c529a0f041c2268d1319c3157c49989370362103442f8135007a083a629c9450436314a645c5cb002230d49bd896d0b4e20cc7f98c530b420f6c06d8005a4a62d4c106855f07de24cc7fb822701fe0014350c1b1007a2bf409f86a1182f15547b04a2b9a2a09f22e5c5cb169a2a8a2e5cb4d0b560f3c64588330eca3fcc62289090e462eec0a886bf06d2172a4b6caef173a01545f348d5973a209602a8aee8e4321c45c3405587ca347a008c0550022293220ac7db082a4192212c2b3076e1092008c96d0021082635f8c408023082402a80110e4206d4569420980aa235410484cb0a864e1c57c947b13fd0826008805511aa1c8439e8209036a28aa104c3e315f106d637683ed03ee0f641b4847b060e44bc15a8209228a07840da82fd104a48cc011833705520ca2515c05511aa004439e8af9178a16444cac35d18551c8602a87211559263e7f787b48e430154390898511aa03bc4ff8db116fd1c86390896d8e56235602a88c9969a2f72091c3c10b220f8c2d38c3902464fea390c0110e7a2d3400880550dda2be45ee8aad07c6358c9fd8bc503220ad22f7ca2b131e4db450645338a66149c387424d92da20ca010c1bb004101de126829c80ab4df402a8077143505b60bf816d0e41097607a926e80ef01dc02a825d09b71cac522425d80221ca41f4904714264b5c51880c3184e1dfc4018a310ce64c7203bc05500ee09744c28a451326345c518425d80ee01540088a450b2216a49a98833107a28c47f987e327765044336835b182e284c460943d147d01de02a801107d21cc48238591142621c42f78a3080ab097403b80550855097612e8055132a01dc67080bf130a341c26d83e311a9136e2c884db1191341e6818fb90efe200c6684d038e562a8a670c98518431cac5b9499580ee097402a892c92731ca4944476b84da0a621a8c26d269a0d440c889390ed501de1ff807704ba26144198ff319d101de2c885a900ee09744c28011106220cc41e8fef1fe61f8c4a286ed21322dcca088fdb06b606449a68b1292ff0fb4862432d932a030c4d4425d865a097402a897f08550cb612e832d00aa10ac3958011043620cc26dc4630b2207d47f987ff16e619cc5cf87a925ee1afc260841f09b630845f1425d84ba0ffa36bc0f51a0509764198ff30dae0cb40088ce904370fb40fb83db0546) (q (ReplayFast.packedGroup 6 0x21f61ae901502391eee3dd8358905720ac9bb4861887a2fc240fc0970fcf19749c547e188c61c823d9c0ff012e059c0f2441b87de42d20bbc2a302ee38a2044c0db129a106c0d2808882ef0f6c50f80db041a05dc0b28ade8f3305c4107473f8e7e1e1a3b7c55126aa05d43f381e8852709b418a8ca506e20a4a3b3c08b00450a4e08281010526008a0bbc0970269059e0b38177004508ce1b8926e846308c411987d28e83439c6684397879e0f34503404d8b02013215fc4630ce60bec05f8cd1243a201c1cb87b3057d1cfe26187a88e43164c9a744798f9e0d7a130c46308f1075632b827c824f1674130408381064a1452a408394aa020c0ea812714891b5e13e861f87da09b41b9826b2725049e52681270c3e1b2650d86bb806e28a230fc99308c60f0c0fa83e30b2e03e43da8db90f0e1e2c50987a90e920f6c26084b10876292430f843d016200ac80e85990a8e0bfc29a41d583aa2932354c6570cfe1aba0eac1d514891a0e3638c0a8cf70f3c63d41d594aa020c0ea8a29146e264c17c86830cf625e4509467b8b361974397858107b61efc33d852f25461cec66f8f068d0733344c941d594aa020c093ca29097a25cc33c867f0cda197439783c306e609ac38887170d7e151c2a6872714a6294466f81d4810729540418a4d024e29122e5c39f0552346a093ca310b96049c17d8992824f172c4c980bf19a21ff44038fef0ece1ed4093894b143517a69e8946c8b9729342e58a308883110422345cb8ce612f439785c30a9a337c79594051e9d14661ec8c6f02d613d620682128107020c5268a3714621f644c94083949a295451b8a3109ea12f439787bf148a19cc0418a1289eb28c433992cb19ae153466f84630f321e1a221c37306a10b4691f82d088832d441fb443f941229040b08a3887ef18e489582ec878b28c44388a128287050c05f80bd140d050e4c180c3131100260a1800886530bd41f08cc485af06b47f2425da85a49240df40d787920d7406b424d849a2a4c0ae8aa8849b05640ad8bc0834710fc220874082a700140d1872b17ba30d40a941a382a607dc002801103462fdc2d58831106620f47f78ff30fc650fc6208af90d7e0fbc12683d906d20c1c0d49307219a0cdc5bf832918b21a0c5d2424d800a054c5e28ad306ba00cc1468389196227fc16b82fb16fd068e0028bdd02a61cc48d8873102a60f54008800517ee2be402a836f234e2e920a9c1530e56054c0028aad024616ac419883d0eca1f8c6228af9178a41245bf8c59174a00dc59f4153800a232208ec35d077a0fda002c0050e560014008811d03460974221937b18420934002811d03460974221815319462f8c00888c318420f6418383691266118c1e286bf173e4a3c43e80b1102a25f410643c587b243344ab823b081a2534109855f0d750936126892c82a70044002811d03460974221937b0b4230845dd83c509ea24b405f85a510661eb412980370ce6054a27ac005023a068c12e844318420044461828d1b0a2f8a146c933126e03fc14688c504860e7406a840d06324baa221c921000909760d1811d000a004461a825d1842230c21583d919460da45f18195288a16944b0883110660f7c1f2881b1fe62e748098b9f0db61afc905907b260e09e4875425d8022001408e81a3186a230ca228c2108562eec0ca8673171a2f8c2c28b310cba0dcc2d2896104ba20c441983df07ca3fbc40d8ff3173a2e7c1a8826d0d7e1b6c879829b0a32274c6038d1c84bb06542d2896110620f947f78b9d04ba31220d1c11d000a00445a6937b0345093612685a484c709ac38841a398422a8ca318c2682a72e746189350823b054c002801104c64dec46181a3088604745dd44738d8e4eba221c2d708861dbc496444387b6036c929820d17c60544363945c83470044002815304c6230c9bd8aa318662eec0d48aa30d7e1b545f181a30986301216bc3ef07b607e468541a987ae07e41f78369060e4c1c86683371b56369c194826b0351098e39492dc82a7004400294450e5216840a98263198e10ac0ca85a512c220c41f28fef173a4ae410d892c84c72f9c1f388cc82a751140a98263198e2a8c61984251775098e663842b173a06541f2896082a7331c5f340d787c230e2032c463238100e64a38a9502ba2aba002c15301ae00140088119005616ac41e87e310663fcc2c68c2900ca07dc16b83ed04c60c1c1ec914519d2110c1ad8c8b00720aa44bf808505fa0cda131c2d702a6035c0028011023200ac2d5883d0fc630a4131847306ba132601b8b2488e7035c0028011023200ac61485ab107a1f8c0a9826305ae110e1c4839985f6110a131cad104c62b8a16bc15301ae00142d5883d0fc620cc7f98cdb1589098e1ae82fb0711054e06b80050022046401585ab10663fcc4189043185201940a982631b423382131cac1194a1b5c9c8415380ca0f6c06b80050022046401585ab107a1f8c419881302a6328c66d8b1b02ae2ea20a9c0d7000a16ac41e87e302a60d7451d415381ae001408c85ab107a1f8c1c482f9163616841b984bf1e3902de65d8032800b019406b8011000a054c05b82630b1a169c41888331fde3fcca1f8cf105ae33a2131c30714062e1c2c782d728f2098a16bc107089a24cc689855f0ad606c4304838a84c70efc4a48aff07f20d6c5a48d0111ed) (ReplayFast.packedGroup 6 0xb49eb410f8206043c5dd836f021e040c86f8bba80e301c49b84225873e48320dcc24f280d043e0dc86e90802040c0dc8aaf021e27e47f08b72821f10040878aa28373040c0dc8225080229140a980c5154508960dc8103067e1ca44e8822486ef03ec6758c6a844b040c5228153020606e419f892d15462a2463588370ec62cc44668c3104490cfe2008a4502a6100455189f9067e1a040738dc716610cfe2d588370ec630c4544822582522f520dcc103044a0ddc39489d1148a1ca44e88153067e30841e781b886f71afc1bd41b98e52274425d81b886f70da438841b98b1e1ca41bd88c303722ae45f141b98b3a07e40dc871d08ce41c21bdc58f0e5216944188833106e206c3b287fb123651341028be30162054436a8bd5087a460420f845908b619140e18b310a360dfc9044377844a040c1bb81530802163c5fa8be30daa0bae25d8583079e163c2d38831106620dc82187651fe60b7c3fd8c2312121c945f380b102a219b45ea849f247a10f4230841f08b212bc3228d94844b040c11284fb044a0bac200892c86ef100452242eb9fc20894394858f0b4a20cc3b289d116e6308c3408dcd16610896112815306f6054c1ff82eb14990896112837686f710044c643778b1e27e41e885a706c7266c41942258b1e3f841ff88330eca3fcc1b1837719861a042008b311b8608921bbcb73079e2fd461189090e4a1c8c1f583d106f62e0c05881510cda1afc86b837686c728c4522868106c650f227dc72902a6274452243f38daa06a2112c3cf0fda20cc7f987230d7e1d94484815128ea29ec5f14103844a040c5c8422b882e3642112c72b07e608ac081822509f6163c54c8bc501124d4c5b34089881e2d4c50f81650ac6022227dc225020608ac0f983f30b1e4df45e28bcd164a118c04b93210c4e212c39090f11796154443284fb177d0fce3958225045617340818a9907e6040c112822b0b9a0c241ee884105ea052458248418b1e0ca61f08e18861312ec06f9357152908ae08183090e5608ac08183e126fa2a645e68fe70b1a0f0c5b382f5212908ae081822b0613054c51f422b8e56040c184822b07820f842c78a3f179a16ac419883718721d947f987fb040e3f7462093bb016205440e486bf0cda48f45df841f19950c2608180130457163c51f8bf5179506de06f86812846363a081c329044a040c3748153146d040e11286e9044a0ca408180c51519040e194822509761cac08183ff10661d947ee8ba902b628da081c72b07820ffc41987651fe6081c05886cb02061b2c2c183ef0e564eec33682e1126e06dc115410387821cac1ff88330eca081c0588ff30b06040c6d088a6829b0c240b7814d1081233e21691e48f67091c6c746e987de0c1c9bc8367034e42d449987b28d9706c418443298e560ca219fc3d70d0212ec961947f0d5e0a9c328868e86530ca42d586cb106506e62ce86d50a8625bc26586e90e1e06e4833853486531cac1128329067e109e803933101aa0324213433f8652233c19f858f15062dfc0f983ff08c6212c41987c50eca3fcc7ee8c4109ba35345c148cf844a0ca419f858f150612ec46f88330eca2c4c4b68fc4867f0f0c4674329844a0cfc1ec862902a628c40a9832914990cfe11283c3067e233c541433f87860cfc0a98a311a7e293219fc8cf146212ec467858f17ea2e0c36a858316260dfc19f88df10661d947f98fdd1f8a4eec1f7830702a202c4336908320fe0b8449b8571036225ca467c2f5124d08ee01d90ee844b089411d8b91119e2abe1eb838103f20fbc1838c1b1b4e36ac13548cf8e5627943f4802b0b1a32445ad91c726da2a32112c8cf1986089455789ee958b1b9c93c4225958a08ec4678381044a0f5c66183f3125a26944ee87ec958b233c5578cc2844b05cc9988c6f01c2033c2af82a1044a498c0f24aaf87c20be443548cf919e1cac1f9941715530f841e18dc8901331ac40484b48d971b2c0d449578daa481a466c247120508ee11d8a37119e264a11dcaa913ca2aa45c8872b02a616841b483070fd223342d588330eca204c7f993bb188219b435f81a916b62c6c7dc9083151a328c1ec8d790b0e255c11d8ba9260e038c23484c302a241cc2504aa9919e27bc1f0872b078616843f488cd0b1a16ac41990951fe60bd462086bf035227624b8c4bb12e12a5625d80df0d0238c46c74a93a202010c6264a5ba5b23de2078c13d026a12ec0784a418976037409d4a3b812e069c12fc1e502ca05c44b24149806e0dcc1f781f9012e3ffc0d393210ada0794024896504be17540a44a3989760dcc32e91e1050e1c4250ac4bb01ba4d5a504c54519911ee625d87b8857b0f247f982bc940715441ba81ea93131eac23845f187de17c224ec49d20fe10b444f498398e61c3a4bec04b086924ae006892a92f3051c8604973829e253411546378c6e0782168d40505a10e9e1d383ad06e20d3a130c7ff04c108de0f0823727b91b8613a86e0884f0a842b0855f044e08941d28103129a109c0a7496d81624d5a4b1c3f720bd252e080938092930c340b492ea919312ec464494785ea2c6249fc26d020e14844998d130f3a06c41548023012604d409e8045274d24de20b88a691930fbc4998223119204ea490d10523a204d2488c097200123260d88416918b187c0f048a7893a127c21784690045)))) (q (q (ReplayFast.packedGroup 6 0x2bc51c814d004604146a4806901e1066e1898055018a05bc4268c210e562134681859117c6518c62a416f80b60c4c02a884d085603161898055018a16440b7812307c630ac9b293fb06b603d40c8819b238a48ec6a4836083370c1c9d28a7882df03142c8816f062601542d388311036066c65191c501330f640fb8be306d206d404c83ed04aa2f9c154819506c217fc13c86db0ca5066e062859102de0c4c02a819b16e62a8c04c936d05d627e20cdcaa317ea2f8a062c05b018a47140b58ca31af22bec1ff805b15a20f640fb831300aa20c4419881b1fe6513c35f83ed060e0da40da825515fe0aa40cd8022818b05bc02d8aef14ca2b442c785a726da20cc4db87651fe612ec06293ba833709e498a86530322095a080ca65136e3ee456840cd8336292a057c2a9020211a406680ae85fb1cac5ea427f909a136a087c10f0b490956183897f010a0cda0b7c313109a01520a1c15309b5016e02d8729062601541f8879b0b4200dc129409988f61b4c36682fd120a096413e920c80b70c4c02a805b03f20aca02dc36900b609fc18980550daa168404c81072842163c36784bf0285026618980550132344c183831300aa48d401b805b0d9611ec13f8099194610142c681530daa0fc40fc816f00460aa44a582e90d160d343f586970d3641f41ab85a7052204e4419897f01621d941dd8207141a4d4c503416f84aa1d5c17482ef069a05ba04cc05b04fe054c18980550daa0c1c6518037246a03bc04c93d3132505be185827c829b160c267816f029a1814285427f86d20c4c02a805b0daa0fc4183847b0d96060c16c8ff70ad2250c1f88319055211a49c082e90d160d34710880104b209fc34d88ce8307160c21781830b9a142c26682588c0b2a1c27c833a8b9b10bc0c192052479050e0a981428473054c11c8a30880b054c00885cd141d016e1898055006e016a11cc15326a6293202dc05b02a628a202dc31300aa016c0d7c1071191016e1898055006e016c11c85a1182d016e11c831300aa24d4426805b01423c5c6f985ab10661d9441281af00fe287417d8a2084730c4c02a87b30626015449a830706d2101432b86f50d2e1a7435186fd056a18140d8920d047209fc9028e210ac24be2202c31300aa1fa449a831300aa213420280a1005616342d388330eca20943e78fab21de4fda202c5a1080920964dc89c5132e31544c344058aaa10123e7c02b0b1a16842d388330eca0c4c02a884d0aaa11040d7840513451ece18383f103f20f6448687a7a28a0bf23c2c703067501de04980768c0b0eb41cf86048eaf0eb41cf90cc8c0b1814489409981324f3c8464715838a2a422f7c3f103f20a8c63683d7145601720a1c0ef0bde050c71c44058d4616ac22080a11eae20cc79e8deb08aa1d940d7ca23164e2cd48c88a6e83371c54507405b87e210146bc82d924761d5a02acfeb03361cac0cd8055000a05ec3c2805b07c2163462e8c2b05ea0d6c4c98a29146206bc2ba8a128f0b01541afc1031435066e5228055800a05ec08181b70856015441283e102a616343c28ca30b5620cc41e8ff30fc6066c340835f203e267452b4785904a0f840a9858d0b5620cc41e876510261f8c0cd8fe70f0a0d7c530478587ae46440ab8a568337066c41245cd8b9a054c38ac871145d1aae0488766800b3fac002450d8cba1c6216fc6ab0d5a09ce328825884070b7c3d340c599323c2a002c17b02060314286802b04e61c54101800518fa2b344108abc800b001450b4715820605ec062850d04e600ac57a85cd0e2a2df44108b3a8e2b1cac3eb45cd82a6292a139c27315d51436062817b02061434395850d160600442e689850d83208456045cd9a56066a286c6c100221c5421587850a1a17344108dac8f0b26144968c6518411c560d98aee8d832f7439581b315f1173684d91470479146e1e7859110724fec2d3880d00110d7e59b835b035d09ce5f382038e5606ca062c0c502f606de4cc909a818b040c215817b020603140158aeb04e62aa2062c103018a255c0a88c8f15de163c2d388330eca3f7453240c5820605ec57780c5040612ec69581b70335080e4c28202818b03141af437d897606da1afcaef130a4fcc554427385ea2af43d98acc840726dc5328fe315a105ee5c8805984e64b3c139838b02f62e7428d8203105a016454642038702330c3f6830700b220cc7f98c410d7e30fc6238a68835f0f5c4ee88de82f709cc28d81af02f6154460c8a8711fe0df42e441af8a3609cc5ce85cd035e2ea45ad827303822eb40ccc3e3078616440fa87ed220630ac9fd8831106606647f9835f18824eec3e786c10562080a2e6c51b0b932e74a3d89e48a37040c56c437d8c4e025c1a6837c835f0e042a586ed035e36b404b865d0e2a4c82286c54b0b9101661eb83e30b22169c59b8c5f1065002602c8009040909ce1398b9089f713ec95c42739fd609cc1c5c72b173909ce51b810304e62b645ce8123151909ce0a98fe715b216440a98ca30b4e20cc7f983d9173a0f8c9fd81911a3e35e4183836907864eec62091030cda1afc19b82731c56185421b427386d2328c2c389bb005621742868273071513ee3c28c6a821f20347dc4103969a043c0818b9c88b309d43294401916a46fa093c04b024d00b614d802d23fd0f4687d946c867f10f47db424f852a) (ReplayFast.packedGroup 6 0x8cc06289cd24ca275450483ca820302cc119858f02010f2e3f6802a8467002411980f526c908ce059815f046615121e2c0b315a106860d08948846702cc40f8ac082bf002407a815f078a16441f1821f1fde1f6c5418dff1349057e00483c50b2203d41f1821f1fde1f6c0af8a8318b22a320afc81f14f1002605982330012057c0eec9f926de2dca0afc99f03ba2972004c0b3046600240af8ad080130f2c21782330b9a070426684d90b220f042d4880d00111736a3d80c5132110be1e5936f016608cc4db43cb95060f144ad8233134908f6563936f135d08ce119823d0133259c04c430d83662e7211ec233047a2dcc25d80b31f3e16a44198765085d08f6551823384660c34059823d016617fc2fb423d8b1e173411e8a5884670c343028233099a0f2a119c30d0466181605983c50bef2b442c785a910661d946138af88a3703f4748430d861a146c2fb85ff8366164423c817a8bef146c18685cd83662a322a2c58f15a20ca456c430d8a3615142c884bb0619151628d823387c608cc9fd451b8976163c1e2830da6d60c32285c375035607aa282cb57213513362c88479970a16a2119c191046629e2217ccbf289910169a58afa878b02cc532430d997e3f12182c0c51531086610c904c81670c140598405061a00aa05cc55102ea161488785050da25022059c305016605d42a883c4816710bc05c80b30b1a101406289d916fe2d9c232c6410b5110be54180b98b1a02e49b680b3080a16a44198765184e27fa05cc0b30b1a4d4c55640b3a59e11e42c6842f0b5220dc3fd88331fe61d9441881f308ca0c142c1846d018a15446168c23040a02c405980b9120e1c8c33d866d0bee130410c87c5083e198433a885316ce0554361891516f21cdc0d184fd08b511e65418465a59e11920a6c58d0e2605342d14465885e16349b68aa305f616349b6886b072e113601b8a78885f10141828583134a1fb42a888330cf615a47ff4411928605a40f44405860a10062a882ea879b118c947430d8a8a0c32175c01f05d50d9e39e8bcc85d70dd4175432f865e1c62186c4cb10550c161868367079a040c1828b8317520f2417b858f11f621445f1430d860a0c3450043cd86ce0db67ff81a706ea0db42af81712792083a1e2c37527790c1618683c5060a0f344e5865f17ba27e45b9933f17390f361e2830d005616343a283cb818a2d9c4fd8bc4860b0c3418283c5061a130c2c68745018a27bc5b382bf17890f161b3858f27820db43a2810286db3ffc0d386ee861b0d9c0cf8fff12660fbc1ba855f147642d41ce830d09e9067e2268d13020e157c2b581a5033e1034304879900450d9e1e2836d06ce4dbc5c1436786da0d9c50043c595660db61b68367018a259c93289ef1f722d9a1ddc58f0e890e5e1f08a8c86db163c2d388331fe603149878a9886cf007c0818397078e3ffc0d383ef0b160d9c1b685a710661d94102815103ca025c20042eb87de0baa1b3cfff0b160e5c00f836717522e0c5f1832985ea0ca21cbcab306cf007c1b3934b02050d9e1b38381a6fa2ad21b3c01f02060d8645887ec8617007c0814305a6fa00aa175c1a7122207b485a8091061a2592158c30d129909fe20f91ae8417105c1054261920a19aa12bc69b129509561308832818b095c13f825506260314002810300b216342d3883d0fc6316457741018b4e20cc3b2810084ff095418980c502062b4212bd2cf00b5095618980c503660162118c8b713a900261f18591082a325c7f781f5043e08c400440c5818a051402d419ba6a627fa0b7d35317b9057ea3d89d8828b05cc1ec81f7060e0fb43d38d42818b03140a28ad1028a2a0c0a2831300b60704001805b254a2dca001c3e3079e16440fa85a726ca4fec41987651fe61d3c102820700121c8c392815f014a17dc26e80030f52214c23284630ce90516062814514ca05140cd82550822016c1c088710796031441987651fe65134a1b816f0e4a02c40a886bf0cda0cec12b8af884ab016c9528145018a2bba0cdc145033603144db41458626016c0e081f50b22169c41888331fde3fcc12a83cd289e1c949528aa307c6440c6158fdb05621f4c35a8145060a11e212ac5910b4e20cc7f9876500b60f2ca269437184e02c40a8944f0e4a1afc3368c9922060954952838106762f7412bc4bb103e48e212ac3cb0b22169c41987651fe61c9464c9103033621344fc423da6a6297a0cdc19b047a51ec4268b72847b4dbc0cd884d03bb51ec551419b818a29949b780c515a1060e17d910282df41aca278a5882cf33b49fc8ac8829b1afca0c40c580b60c1c0d381dd06ce457c7ff93790ad204240b381e903ca053c4a1803f1b51026611e8bdc80b7016c189842500a9016e02d809902a60c4c13f805480b7016c04c815319460f14526405b8132054c008805b06260154426816e81330c4c02a884d0132136c189805500b6213404c814d194613640628a1a829b0c4c02a805b109a053404c816f943629445228a53033228c20a6c09906260154426805b036a0e5c50d85910b4e20cc3b28ff30e4a284c5228a3107c6326484a40c5948a22cc50983e30a3502be3958be281330314057872b0626015402d884d19464714215859101321d1c41a85a4815f0c4c02a884d018a1ca40b7859103361b546818c2106d211ec0c1810f125a)) (q (ReplayFast.packedGroup 6 0x222c0489123044604dc01e831881231eac528402f8976037c3408d8f152a0a3c09f401b803630d400d8153000629345098871198e28c200dc00302a600bc522800302a6293400d89fb1461006e00181530036016c51f821b099a284a017c0030036054c0d98a3680372d34048802f078a00bc146801a805f00bc048c1530006286a02ec3bf07fd00be0018153012200bc02d8a3e805f00bc001801102a603342c68238805f000c02e86850792054c509801102a6163c2d488311066293452988b320861d947f98463112a081c102872520d612bc052802f02aa19bc33886c303450246001815306be000c0a983ff146e29140f28a128037000c0a9835f0036000c0a98a4d0006054c2c7874526a628b200dc00300aa004420780db16a60f6c2af8003055a16841f782270d42438a001d2cf0122002410b80030036164418685a91066409c1eb831e842f00240488293071d024604882b108090246004801b042e101406f86810976024483f8627101611a449244058006006c2c8830d0b5220c44198fef0eca0e3c84d8232871f006c2c8830d0b5220cc7f98765001215441e7906b0e4a242461186bf0cda05440588b748007006c18685910b52087c0e083e3077e000a158c37d001102462c180df0d022a5483f85710ed9006e0048091003e0a4c1588ae708c6163c18681f315ca101457487450a12006c1c78ada880b00240488293003e0ac41868d4d15b60ffc41987651fe649ac6cc906b10ca054435f840885270a4c1f342b181220c34004801f0b1e16a441982b1204e0f5c2028ae285630c343b28fdd02a23fcc004855124d641ac4328cbc83cb0f841df409181220024189830b0d810246048858f15de0bac2a88be30e8a0c2a048c30d0b1e024426e8ae281230c341ba9379034e169c41987651fba05440f2809701220ac420d44dd997616a41dfc3c710664ccc41e43bb8b6a186a186c00909ba05dc29e83bb077e0c321ddc53d0012137482a882d01120efc56d83bb15d114f600484dd011220b406d9055115604d407a936515c6163c3a28afa89bb002453c80971042189c16183870e961974184912b086a2544553401b8b46108400d8833244213743ca45098b46108449e43e78d02363c1f380df23d113ce2c1893685a3490c16844a78b2e31c2217d43318610f9e54a87b88797175c30f43c5803e341a1dfc73107cd0c961f183ca8637007c374423d8b224ada118c17b171d087e157800883d7070402d405586260152002c31300090166189805882a707040a9419ba03a129a0c9c1fb0a7905be9ab84f327cd04061e381610131002696780088167244463b819102a2516204cc5911811019607c81928013019404c8009016603140808b6b158e2d740fa85910b5220c44198ff307924c3c3918b6d0d7e154488784c1261504064fd8065013202cc573859102dd01960cd85910b5203141e1819b0b220404032823d07c600244188833107a3fbc7f987e31fb6087c485819101ea0d6c0f581750aa2310435f831d063614244e98eac83d74c3c11881ea847b0314a3d89cc83d72c349378b5480cb318c0048101033607ac0328591047a1d140af8b80847b0024080819b03d601940af8361170501960628b63018a16440fa815f00ca2d820f5c0c5020202640048b5f16fa0d840af8b7a83370f14080c9fb0201006e210819b1066168c2ac85570035066e3ff88130ab504060808099001207ac04c80b315f208f45f98591261e066c440423d818a2f120f5c1751896453c0238aa48337201446f419986b649ba080c101016602644ad8d1715f104060599445020202640cd41018202057c00441018166511404c810103324d4c5fb4199a6a607040cc8bf2820302cca228099018a04042d4415f86ea1dba080c8331fe64264620832515b902660808b730012040406280b301320ffc41b87fb10663fcc4fc8aef17764c3ca278be30d7e05d42a886630a122f54015841f06ea03e421e874d08b60644859410187fe20c47f7815f020202cc3da8ad082bf040404c89d8820304044ad815e83330d840cc415f81320f940808099001203141f18591077e27bc1b08a0102ea15440d9936512c2279461c80f503220d6c91d89c90eba07aa080c0c50166002404c810115c6057c2c7823c87cb318c015423d85f60efc05980c50b522bec419883d02ea15447f987e30e460e2435f831b14b5057e06283bb15c504061df80b3018a163c4d683bb136a05d42d48833107a3fcc3f1872318b21afc4d589a708120e1c32e826d13a60a5204cc0090fde0404059858f0c520e7c53981652782037406284bb142a026407a8adf17762aec5f1930f10ee3fbc58a821e811718a41cf8a7302ca4f0406e8adf011504060048629073e29cc0b293c101ba04041f1808b01ea20e2045d1230046022c09a41018166002450a8ac08133448c3b381368013040404c8009020207740af4009820208f418680c50012163c1f28c2d097604142c185a9034220cc3a1893687cb0314080815f063f2f8c9a58bba847b0404059858f02be031456d8ac7047a0f1c25d85a910661d947f9944d0e4a0c7c058866d13010f2e1f28b9c846705ec9328b9682bf2a8c080c00901ea057c080859107c6087c7f7841502be04042c8800901ea0f8c10f8fef0fb6429c1ad87870eca3f740a8883128f6) (q (ReplayFast.packedGroup 6 0x8b612a85a484334c746288c6a840b163452940b9817224e405782050b4208b4635883504a61dd432e84db02ba00bc49682fd1ada01fc1ad81cd032209b4106d26f1502307a102c0b9127202bc116820d040a0bf4017892d18d620cc3ff8219085600c45238c2108fe0a4a10cc02f125a0bf4635883110363fbc2c7838719f60f7c1a88c630db64aac015420592720812106cd030b1e316a05cc02f041a161410c892d0172136c17e807f061200ac2658543061a16745cc8dea861b136c17e802f125a01fc21580f91bd639f45de946c8613086411680b909b60c24017892d09f600dc21540b9843208342c2822d061a0f6c6e7821b019e02e410284cf04de2c82186c551045a0c4c39485c70613081410cc22d19020836395802f061a330c1948d030432083426d4219805e24b42a88309005e24b41168cc3130a1a0417e8441087a31ac7c58833106e1d943fd87891b3202c4090815108b6107c10c4329a5ae08b2185c30b1a050c3649c8d03005e24b4185cc2111ba3ee2182c0bf12d10ac66688bea845b0ac449c822d09b6054c7f3802f0562330c49c820d1a0508b6395822d127200bc1588cc30b1a3f9c5ee9055015e1b1c26185a51066204c270842105f908b649c822d1a060c14184cbdd11ba36fa182c939005e0ac466186810b4208b43948a8905fa202434287b104a50ac649c838b1272308449c82b109b608b417b8939045a0bf415cc07f06ed0ac6395822d12720ac45ee8c650b9e4f3457742b1927208b417b82b1005e0ae45778893015e1b1c18280b1051d0c162c3821323060e6c0a8937328ba00aa15cca0b04590ac6116893918423f8468142938e562f72147d19f26d231aa119c677050e44c43f5422d805e24b461a8233045a00bc125c58f18662692119c02f11de24b2116c02f1325086e2c293de842f01a40df420d8b1a30ca0d7c4472576177c4ba4059a20a4a1c107402f927200bc02c8729118606bc00884bb040a19748f086ad009e081e33e86d683cb219470041af80b2318c461402f8e52016400281af03ca004401784bb040a19741b991e10d5a093c31d853a840b168412941e58e522eac0d7c0591185057e1ce944880b32d3402c408b887e068c6274073a0c249f4039822280b3016402d808b02931cac5dd408b8b1a022c68180591866136a02cc72b05fa06bc0af84bb029210ac28781b700b211046ce415f8116340c0a4842b0b1a2f740d78d4d03ca309c61085a5084a057a0f2c765106616342d241af8116340c0a4842b177605dc05785510b1a06bc28782fd0882428a0d7cc371739052604581af03ca168418483dd04a60c240a441af835e0796189830a835f2eec200808b1a0602bc0b084c317ba07cc2c684630275068e0ac815d153905de261868282bf20c44198fef0eca426c1198a848287449c8308073026904ee36391f28117022c09d81432652136c0af828d08560c940ca896082bf022c09d805502864ca425d850f0b42155417e850f0e5205dc19f414382a604ec3948ca909b504ee39592cf0b4204ec50a825282774b3c17e813b0626328c21380af085607d40a1413b82be4b3c17e8bdd0a1e02bc2618421027622ac06d83db026a083407a815109c621a41dd413ba59e0bf40578bbb034610ac0fa813b1841068e5ee85fd011202bc61084c3033f108436388d282ef111c95d85df0ba61b6205bc4630e421ff464d40a581724d52045c08b016e1ca4255850f0b42136c22082fd087a1e5c78d83872211022e04580b7014a1ca4255842b09b607d417e8bbb1946471c057814397ba118c2c684c308422eec99880b10f29022e05b87290956136c0458729095602dc26d81771842029421581f50276057c057413b97ba118c2c684c30ce61f0c4a040b78e5602dc39484ab03d62eea05bc1530e5212ac2d0831302aa094a052c7290956067c06681428123024405b80a503d6006c0d1932902762eea0d1c091016e02942c685a710663fcc3b281eb003612ec09d8bbb15321cc45fa83cf184641ac483802f17961afc3368b6711d60ae44bd413b8b1a169c4188fef03d650fc57140a5803602dc081858d0b4e20cc3b28107097634e405b801b020603340528304816f0f24048822f0626006c25d858d0b4e20cc41e8ff30fc61c9433681a301ba4ca409d80b71b9e07940d78b7283cb0c4c2d881b382aa2b0205bc58d0b4e20f43f180b711a906be2f089808277006c066828d027600cc1f08ba883470f24048858d0b4e20cc7f987250cda0c4c00d84bb000616840d181370e624784214413799de04da0d1c3c90b1a169c4198ff30e4a19b400d84bb03461cc47b08ce70145068e048858d0b4e20f43f18cef089a2a8c1cb80328277006c994828d17c504de55185b114c902465a6800300b628fc0018a450122000c02d801b026e04ec0cdca2902ab373c32e826d06e60a5412789d31c5504ee001805b00360d8450d8a51146e04ec3eb8a308277037425d86811b1e2a548f38d2707b64eac12586e30cba14041d682a72386066c11688a525a504de048858d0006286c23c8a12814b041c65283e68123006c25d8091014903360838a40814b006c0d7858d000602940668a45146e0ca450940cd800628c2052c00300b6006c25d80df0d0229ac09d82e10dc625340d882268123006c314839f073629cc0a880dd0006) (ReplayFast.packedGroup 6 0x29147f38a3105f6018202ec007000a0fa41ea90d7145100c62c8800700b600bc11c8c750409001e00380af0b1a0014017800900620a8c1ed81f70b5220cc7f9805d15de0e4480f866d0d7e40740678c890596040c8068ae282070014017800900620f6c05781f706c22bec04c81750c2a1022003c10f000e016a06bc0cf01330a8c1f6876104fa0262003c02f28f6001a04cc2a307da1d84815827b19060a14165405d805e0e0c004400783ea02bc01780f907fe1d34418800708c622fc5ee4007a08616343e28511000d016e017805d0006001402d819b003501764c98005005e002402e81f7056627ba02ec0af000a00bc00482a307b60d8450080118b0a05d410d8551019e0fb40d08b2122c6142a002cb4d00ba02640088005020600bc6778a8c80bb035c04c815300220014081802f173a2eb41ae805d1312330c4f283ff085e50ba06bc02f012202640a98011000a040c5ce89e5077a0d742d58833107a1f1c3f1803307120e3421789030642349a04cc011013202bc519937d000902be01780090006330a04cc099015e00bc0028011020628dc54683ff10661d946cc8151034e2e8421e83930aa20dd45018b931f2d026604c80af802202bc0a68a36815f00440028103005e0d845d44099802200140818ba902ee2a3202ec011000a040c01789a1175101560d3864c8023001408180110132017402a83eb005e33bc2d5883701f61d8c0578a8305ee04a455340af805e070418985a125e610a202ec0990022054c01780551fce40ec05880fb051e2f1c17b807f16f1015604c8119000a040c1e4801100ba330c217805505722f5202ec099000a040c1e48011005e16342d580d7106220cc41b89531512410c7f987630ff61c8c3928bd50d861b1403f82b9087a12d49f6812522b61a1c02e4099800a040c01780110132092c0488cef0701026661a8011000a040c04c828d005e27e42c780d6813300bc0028103002226840a981c114022f8c1f087350c5229cc42e866d01220e6c715812717f500460178099002202bc5098203132605ec661936f146105ee05780110132284c1018993005e16340bd936d146105ee057817b040b331c5224203800a040c017934b14a2160c0dbc0910406294a0bdc0af000a040c017809914264d2c52883e1077e05ec3f68a5282f7004c00240afa59e00140818099015e0f840bd83c900a905ee01780030012330c4d283bf0fd902be0028103005e000c0048cc306c2163410f801108da0f2404c8aa313f2254c5f181f30aa2160c54483ff10663fcc33d87230e4a130436186c50f5219845ea86751012017642986890e710046002810307920264017801b002206dc015858d015e05ec02a800502060264017801b002200ac2c681b7015e05ec1f0805d134902be0028731015d06de017801b0022284c5268993040a11920bdc02f00362a8ca0d936b0f1102660028103005e0f240bd814d013206dc10880910f5611c4529421180aa264a0dbc02f148a3f9c994903b1462264c05882f707fe4da48cf4099800a05ec0a68103005e006c0088993040a026424d8a4482f70014081802f02f6043c528930f11062d343f18a4518b23f9c518417b800a040c017801b002200ac2c6836114a2280404c88fb17c5026601783e1042101562c783e1005e179a002c09915b2026401780050006015450d8ae30b1e05ec532936b188905ee04c858f005e0014001805515c6286c05c80d715dd05ce0178090813306dc0bd802f000a000c51b83c902e602645464173836e00bc0bd8005000628dc2c880b9064a26545ce4005800a2b640028173043201545328251805e339450d417382e6001410c8a1b05262b4417b82b915e108660178009198605cc00287ed107a1f8c66d92cf15dd05ce00289b6829b00bc10c400584a200140a6817b005e2a346778a36829b282c128800500aa00bc4c989a513de0f2404cc159013100161288005005e002466182fd061600bc5468173079e1544398838502990c2e50582fd836e2792128c005036e094417e89e5061600ac017817b146e2d6c60e87530c5a2e743a683df0a860f540c890d715850c2e0bd802f146e06542d893fb173a0f7c1ea90d716350bf600281b704a2330c4f284fb146d0a4e7f3815284a300bc58b85c88413023c2854173805e51ec5ce4005841205cc0178991134a03141eb800506c61fb20b9c173041300bc505817b17520d844d08cc3001228da0b9c173005e28040878055132626844f74173802200ac0178251140200241b087ed07b627bc41981731fe622fc6a1820913f109460178153146e22dc4c9422d8b2251e44854219a0aa00220a4cd2b0711043e0178fe7001100460178011130a002205cc02f2652006a057c02f25ba0022017c93906160a4c05c8149005e043c215810307e207e44968729015e0f5c1518c6d11ea3454681827d017a086412840af9272163c05c8149005e016c1858d4d015e24b41498c21017e08b417e430b927202e40a4802f00b6043c2158103125a24d4523830a843319b410c410f865224e405c8149021e0cfa194c0b90652282c0bd433f884a3082087c329127202e40a4805b0b22043c0a28d02865324e4017892c861b0d743f187cb26460472184c2750dd60d52131c37304c5095626183fd0426054407184e500e220441aa881b0a29))))) (q (q (q (ReplayFast.packedGroup 6 0x2ecc2a9850f07b60a8c82a8bb505a22ec42208122824f2f144b48bbe81ef004401793390206049c008872f19a615a42a985c3096e02942c585810952143c1ba80f7025204dc57d83e317da2fcc1828b82826f130c8518b79057e2faa094ca01098627f44ec819f13fd049e08180110e5e334c2b485530b8612dc052858b0b0212a401781270b8e2aec0948bd717a62db4032c74100c904a626186c7025204dc0cf8b28826f21645e8412983ea2dac5b4846324b60192093c9f3139e26bc4fa89f1016f19cc0fa80b6820700442a9802f07b6090413781028247108421e8f9c82070fb41ba81ab124607b2066c59b20ad0046017882300c200bc08180111b9e03348844011800600bc0308103015e1ca41ba8bf90022094c136865d049e3032008c00306da2c042ca81f50022118c3da873f17f9040e001802f06da018408180af1602373c066895b0006373c5884103805e0db403080af0246040c4ad812580062e22091c3ed03ee0f6c1518761018a043a008c2a307b60042087c0031695040e0018acf1afa2bda080c3870a1903de2238633035d03362c3837504de0c54136865d2716038c14a824f0eba274c91d80ad094103169c8826d0a6e09f2017c0c5269200bc5c892cf018a16049a4802f177612a4062802f269227bc4658ae2814f000c05340c5800600bc04880a7015d02460018bce80e345fc113803187363462017c02f111e000c5d78003005e069c9bc8fff272a157c2b5858b0122224c01886db050e2ff426186c700e243740b184a102a2107c5f884e7087a1eba038c00311262ff47ff858b0abe0dd40d380710ea20e74430825480633ffc2af837526f2069c1f780308123000c0178091015e2fe43ec8b888173000c5fe40919ffe157c9bc939506ea069c7f3852f035a01c4033805503da1bac37b86f9097e14ea018c05506a601c41ce90dd042500be01780910aa61cbc66985c3022615a425b80a511a202e457d8af1153600c457c40b999a615a405288d10aa626d406289b11f5e26ca048c02f00bb000c580402f8172154402e8003175e02e42a88091005e01763978cd30b8615a425b80a4805f000c2a881750b0a0f8c2ca81f5079202bc07b8d3705f2016c65c872906b61e1c3c587ad0f6e442402e865d17121c6438b893b21ee00bc3688bf90d0a02c41358233044a085205cc0b9019a154c0898a9b1cf903360018baf0122232c05cc59503ea02bc2a980c501722784261930f10ee1f1439784630b8612dc4ef40c58aa61ca42e18a01096e044c60e89ff11a200c44fe40b9815e154c39781130a3502be0018a048123024496680910e5e154c66985c3022615a42c584b7014a234406280cd01722f8c36380af169e2e5461d83cc817312dc46880c50b020f6c1fe8151017103364ed89f113e627d421080fd1d11031608989af15ca2b9c5748867006102e608981f5180227cc4fa8463098604ea057cc5717b90246967806180062fa202ec3db043615440ba81a1041206b202dc2f907c2343c65c403188423a22017c7ad0575006e23184ae80131bb465340078aa2006a002c39b044d000e001802f000a10940624003969a00c40028003005e02440048366800700bc0188007000600240178bbb147e048c5714031969a0024002802f13de2eeca3d84c915c5001e00480071531006e1ba805a801300bc004803100ba33bc017801b0b06000c0db405d806200bc0048003000a0174677802f0006294452981010e7a286a018c02f0012001c0028173156a1cf42c78a650b4e20c43768fef006229e2004cb4d0011016e0d388e908210026017800900b602bc05c8cc3005601849be947b04a102e6002802f19de1fb45228b850d9102be0178cef1325016e02d8009005e02bc3f6883306ea154401783931e3d002600383c91546002450980cd020602e2066c007000a00bc6618137006e0332004c00507da00bc00480cd04da4e443f985370d162312066c00714f1016e0038005005e264408780cd015e04940bb831f28f62bec01b805a819b043c02e858f019904960878005005e002405783d3117a1fb2087c007005e2acc4d08361015e284a066ccc3015e001c01785a710661d946228d9924ca00649b68a2c817300bc4d28a830306299202ec02f19de0172030c007005e0774551405d82ee294202dc00714f205dc5a24007800e054c030800500ba033403080b9000e07ac02d910b021e00140178ae30b220f8c9b293fb187203d40c88199164901860308007000a016c0f584c880c3016c00381eb15c60184002800700b607ac08781531b9e00bc4ad8b66821f001c02d81eb186a2eea030c00700b607ac4f7405b800a001c0a98061019a373c02d810386ba001401785ab107a1f8c1c48399066901860308005000e054c08181eb0365040e002800702a6373c030805b06ba00bc56889b705f60522030c02f000e016c1ae83bd04590176149800680b700144a28005000e07ac01789a117c601744fc81531b9e0f242c381c100b6255426583ff106620d47f987750e461afc2a191fb17aa140c0a8807f13a6074c1ad88f080b7001400381eb005e01744fc83c90b5620cc41a8ff30eea2f54391807f00b62bbc01b8b3080b7065402d81d080bb054c0aa8b3080b70c740e6403187da110a003c0070062286c35d80048063001c02d803100ba) (ReplayFast.packedGroup 6 0xf0c98484a90fa200444fe857d17d62a9c5f6857903e610262618783081110761998bd517de03ac98480eb0aa600444fe8aa707072bc41c183c107c603ac3978db917d615fc473856b0f6a1e1c3b28c231f7202c46ba8b7887070f041f180eb096e36e45f54333a59a03aa065c59b03821e84553815b07060d6c1f78933044e3fdc0d880ff004610ac2cd84bd01960ccc20e84f688574c445bb4383870607042cd84bd0e5e1efc1998f2706d213da1c1c59b0e524a8c5bc8bed26124b94041815b154d055e4728b7880b70f8c23683c325ca104401580830f7a1e1c40989fd02ae016c5d08361808a2ce20abc3db06ba2ce45df8ca302ae2fb2196c56126750c8622385df0bba0c820b3c167065a26ca190d061002a005c6de42b986c2020a141c2830e2a0c8211ec9a7138a26f419489be833306dc0cc8d8d033508162b585be83bb02dc1ae81b6833f067c0ee820502c208f20cfc2b90706067a214c6510dd61a3413d8642883710ac1f18429131e1f6c20d8032885310ac1f184288857029c04844299252047220dc2fb024a442432e87b501f21ca42cb81190f0e1e2c3b28749188a06947f384bf02de4d7c3564411a5ca0192204c5930f25101623184a6880310d45c5843287ff118c3e18b9e87ef06446c543c7878e07ac1e0819e878f0ef41e381aa87d303e407d824e87cb04ec174420b8d5209f449740f781ee02da0ffc685190903460e081ff02b203420aac15504150f7e0538dbf03d50e06053838087bb0fdc22543cd879a020a1ead05d20bd0f4e0c484ed253d0f360c4895e8793053448c43bf8302027a188c64f062206fa1ddc3ed25d10e9e0d9819910e2060a1ccc3ed0f75068e1cc88848117022c0d18a8e873312cc0258ff4872f0a5c1a3829c872345d42df438f9f263e542298dfc871b01841f081488717197405043898ca2195c0a6438584620be40f5417984220be40bc438382b6080a0bdc25502f50e060f581ab269608e21bbc77b09110db627c897886c73b241b18dee86cf303c18a436383863a9a1b0cea31bd6070c762435f8e024a8a19fc5632325062e26584d303150cd61b2830707de07e41eb81a91b56369c366826b08b2253a15fc37f0e2d05c624b859b0b0218040b8894d1805055619a81251506055415f85470a9a2b340bb8aca857f055439792cb0b8626a425b80ef02ce38ea0aac72f062607040aa854d0afa4a8c94d92cb0b8615a425b802b032a3b140c0850722021bca0aaca83062607040c48b8302b21cbc93287790efa206c3ba88151d46151c5bc82bf0b2a065426181550a2d0afe1898b0f0b8a0dcc5b7835d057d0cd65418335067e04942a3854d06be2d340f98b6f16da1f442398b6b0fc220421afc54d02b20d7474d87071d521b1c5c14351897a273a19fc335062607040c4854d02490cd65418159062607047518189024a166c451432986ba057463f43258afe1fda190c2831bb60724749431f896e1aba18acc931822070c65940c5818a1b9c46d430b87da09b40d3939f24de0e9c18781092656196413e430587b229f217ec6070c1a1aba17bc44721e22d02160c1731a62242215fc1c103fe4c0215dc595032a24c2001c0031aa10ae60018ab08527000c4a340838006020a147c0030c9109be00193e484ab000c686425180062862127c00315ad092e0018a348483000c396423d8006293a11cc00317c108ce0018ba6845b000c5f2422580062ffa10fc00314c5086e0018ae08433000c57642158006290a108c00317b5082e0018b648413000c5e14205800628f2101c003179107ae0018bb883cb000c52a41dd800628420e8c00316e107360018a268397000c5a341b780062c8a0d9c003162106be0018abe8357000c55041a580062ada0cfc003152d066e0018b428333000c53b418380062cf20bdc003138d05e60018ba282eb000c545417380062e6a0b7c00317f103ae0018bf0815304242f94045808a4e441f687f30d162314028c67f2739011665280a9008a07dc1ed816900a20262022cca504da01141608d81015204b497e4045994a02a49c882a307da05a41658051008a09f4075937515bd05a6336867f000202620b1cd531829055627184530399054e13e890505dd053638d871d03c102ee05d8a67017e29c205dc0bb017a2c2a09dc39b23a904de08c80648167018400180b326122f3c55b8bff02ee2ff2059c003261202cc5a580030aa231dc4888151032204ec0a693e5026e08f4a2c414d8aa231dc0bc81691222025c0a681a5129a082a09bc003026e2bda09dc003155604de25d813a81674c242a8813705d602ca0a6c0030aa205345f840b380064f94059805c829b025c48893210cba49f40f240b386ea154411e80b30122094c438850502923c7c00183930f0e2c440e580f5024d05260018bae827731dc0b78910826f000c9848ab68197032c09f4031802200ac9bb803126e504a63948c66824f165c65b4123815603b2081c48d248503de0018d20814b02940018b58816f000c59740a5800627dc4eb82f513c5019600883e4805f32b40f04011802205140174011805e004499c80110aa61a4c00880f70b02019408184a90e5e334c2b4858b014a02dc57183e3178a2d9c05f8126816f27ac4e689ad13d202dc4f64065802203dc2c0802f13ce2ecc0918b5d09522b6c0328bb08247)) (q (ReplayFast.packedGroup 6 0x4b54026857a800f4b3c00382f900c1001e0a492bf06ea032c08c80ad026e01540d3800703da06340f44055a6f2042408580cb034e197c1f892cf06ea03dc0398e2f00aa10a437c86f7050a1a9c325887521d910ae2898de6884b01f432e829d2462109479783611e7d10961b683771e51108e0e98e068843120c235441d8b3241c2205c54b1089102600584368807153497f42658b2609920e6c07f03990ffe2c08011259200aa1efc1c1014201fc6e843bd8e321c5c1de86ac879718e4a1d43c58276413a1dfc5bf0d3616f21dec6b70c6d0e667ab8f3d06b63cb21cac1d31cf10e4602084330afa4e32102c56304090e3e14282cc80431174010438388be00821bbc45700410db622a802086c3114c010435b88a20082186c3bd0619063e183818e86a334a41ef41d186a20742004c3ed001105c615185ca8117022c21f416582ca05c2054c0a91a690ce69bc8c52847704b411d41d983b20db2199c5e507950cb629684d480ab226c02a4329877a21f2128c58110f600f442f421f843609446b1821e837b06f4082827907310a4e14981b2803b24ac00e8186864f48c406143238dca134218fc599072101fe03f80208617130c1ff42ff87b60b3a17bc0c324be1ab2169cb0b05f62ca215dc093011a008a15cc069077d0ac60f7895f0105079e0f382b8822f0e3c010401d803a005c08b427fa24e0bda105c57109a60a9401141dd8c1a42aa0e9c43d004106a6151867f02d20424252419787e241741ea8441222a44ea045c1c10115063e1b4945082ab07740e6412b8312053a083ce0b004103ee17e8436803f2d3400f40f992a2008200fd2a1020e232449f83c5003e17bc075c253074d007e950893f003e041c464808303ba344c1e28a9301d602449d181a481d724fc1f881071fee157c2b4873d1a264a8400f83c506d223241a28a93010614846cd853105460aa4490840302aa0c646d9869901d604cc6ac40eb804204d402385e31c01032e1b8830a8187243c01040b59c020082056c0a7015d016e2108020809b02b448040218196013401080eb00b62e844fe85990a8e0f8417c872f1b462fac3ec80fb08c62de43e08aa707b610443ad8a4902262bc40fa87b50b2e129c7f7878f0aba309493b86890d0e1f6c27e80b1016a04745df86cf17d625740758bed0ff2131c26284231d0d0136026802101d6016c5d0850f0b32151c1f084bd0e5e4c243c88a49154e209c5df8b3928ce197415f404d809a0084075872f2612016c5d08a490b32151c2dd82f507861e445f68b7916722a9c8c891e10cba1e0c33682ff1106260a026c4bd01d5008602d80eb00c603e40268aa717d6309c3bf880300420ac44fe402181f201345538c270efe200c43887290ce6030c8698783004203ac02d859903ea12f46b78bed0b2e118c9b18792809b013402d402180b62bc40108b3881f3065c57880eb00b616640c787290a8e239c5f5850f03ea06a407c87b50b2e118c3c5878f02561d24258843b28ce14d20c7cb790352065c57881d3177e082c553805b01d6218c0c787870f69082e1f1811900ca236452441d385460a441eb81d3154e07dc4bf41d387ae065c57881a905a61ed20d4c19713fa2de457881a901d64b9455383e300b610945df8d6318c629220d4c0eb00b616643948547097a082c19685df0dca4edc4398538832f065c5bc80eb0352166c1b0893510aa218a0d4c0eb0b361ca402d854711ce0d820cbc0eb092a2de2026c04d01d5055e031802a81e71a0418f40bd86ca18aa02dc0bd154e03cc02d8ca3177d016e07580bd154e03cc2a6805b1b062bc202dc33314922fbc0d48bd506ba16c4394833314922fbca1f8fef0fb60f8c07580bd154e03cc2a685c3259612dc4fe8beb00b6055a095c0eb098215a43c988e717d503ce05e8aa7066629245f780eb17da06a45ea83c302562efc0ae822f0d8e11cc5c6835d06521ca4408881710322bc43df88030eee1f2c18684b7039e074c193832317d6065c2fd8e25072a03cc237872082572fbc1998a49017a2a9c5f681a917aa0f0c26180eb0b020f64183836902fa2bc40fa8595287e1e1c4098ff30f5211840958151236e0ce491886bf0e4e1384336846f17d612dc24c412b81d61cbc1f1819508161b6c63486bf02562ce20d4c0bd154e22ec07540bd817a032e5a68bd4817b0f3c1998a4917de03ac06589fd057606a45df815906ba31143bc877f0efa3fbc40187c9102a50fc2398af117da166c42a8beb056202f4079931d0e3e30f419341a9879e09fc5f691690ef21df47f78815287e456457886bf0e3e06a45bc8d6906b509fe0f980eb0afa15341c1859b0b2621545f59135017a118c3bc877f0f8a200c260827f01e50aee4fe8a4905762bc452489fd06ee2efc59c8291066a2de47f1803717410dde1e7815906ee0d6e5d0803716710b4e4cd878685770f3c1f1943f190e16c4169878706b62efc81b8b788197032c07584bd105d032e5f78333149210740f980eb0e5212f415d8af10b3635046b780cb17d62fb42048908883b03ac20e8729097a0aec57892a11a822e844488bea857703ac1f18595032a0aeca2b945917da2efc0a8857d0a9a0cb4471441d81d621c45f5857f0972107436e890702b621dc5f68fef0a9a50fc86a8af0883b03ac25c866d0e5e478459c433397de0ccc20e8bd501d6) (q (ReplayFast.packedGroup 6 0xaa008c0ad015e0044015807100ba02e404881a500c2106c044865d051e04a4079408984a64d2a038c061015e04dc044401180e20044030808980ba02bc20d80f280e302440d281770171019e03383f505a5019e0f680670ebe0d846f040679f021e5c7c64031835e07d40334005800a043a012c26b06b100163e8802500e210442cd85810062059443d83fd01aa0324150800480e30094044813700e203040574071804a04dc05785fd084e0de466a8067836e060c0cd81b30396164c363830a804b043c0be8083004a043c03f811900ce126c02c8de0804b0fdc01280c7021d009601283f7010602bc2cd858100ce046c0708047008601c4110872f0b7e112438680f884433c146f081c91d31046e057889d07ed00964e483f701b60304012832b045100961fb80db004a01f406a80c10192046c195917e823716041fe84910442046a060c01f018100961fb802501b6007c06380c185260302063c0d51139009605788af015e019c2c083f709364414924942d1376377c69a83f102e20b649dc802505aa0f5407c8de90d3e031c6f743f787ee272421083f700ce020c24d805900fe3782210c49b07ee02bc02c84bf1e150fde087859b0b0249fc43d8c03073603fc248803d26050cae097885680e316042cd807080cf019c034832b217a21ea033c59b22fe089c033839b1e250f9e2c290d909e9030624d80b6811301941ed9253081e2d4c06d80890abe0304156831707cb0fbc9be85f1001e00f40258afd027e1a7c2aa807301690f8e2bf917287af153438c431d863a38421e7c3cf1f05078e0f18fa887730ee47d0431d863a3e8a0d4c1a91f150f3e6fb83611f110f0639485b711710ee67dd83611c1d0e3e25e9311111a23445fb8bfb00b63caa1a8c65d03d10d3e5ef86c7176d0c9e4be84ff0567174c159801520bd0c967c98dfd06ee3e6218ec3611f790c3e386878483bf0d8476c40dd897229cc06e81de85e74aec8be927d05e50bf67df8e1306c23e9217bc3771c1d0b8e85d802685a737cc79c83611e910b0e70e8fc906c23eca160ce1b1f5a0ddc7ea42b79c363eb41b08fc685671754216846a813b02746f44255a486222409f424f9e363c641ad8f20846708e402d8210817b024405e810e840f189c101d12b020d07b67c38f8d06c237ea0f4cf3b1e560d6c7a641e39c2e0d847e141df8afe170419f85c305c24104025840283b70a8c1f6900d1a1104ae80c812b057507560ea81e501e6286c2cd83250105075639781e4835703cc50d81e501061cbc6a040f383ca1cbc0d58a31169a29141f181e5010607544c98cfb0f0e1d9434081db1b9e1a0425b947d01e618bc986883a83b7079404184b70afe284c61185c10162235a0eac083035628c40f2857f0972037c340947f01e6127c31784670d1e25c41f341ab94522d3452281ab146e0bd414f81e5010612dc4bb868505c506ae0f28083096e1cbc4bb91e10cca081a0d4cdf906c23e120cccf911f0a0d6c7c5417b873645320abd0e10141042605b841b035d00be142802e81c7044c1f48e7281532cc417d8b1280b3075408781ab02f604640ef805905461254536815b12361df43e488150152038c1eb8b1d08e600ac0dd81da81c70a8c1f781f903320ee2054c3cf05460fbc181839d060e0c3c58e86c703524cf202cc1ab03be2c1c02c8a6d1f721df440a81d502b6043c0bd811901522c7418387e908f60da401592350986138c825805b05a612dc08440a983563ee43be881503aa043c08c878d08e6055c169405983be2c1c0ea810f035605ec08c817d0b022c749be87e501520164015800f171a19cc15b80e305a5077e17d8b1302f607e4159810f02f607540d5849514f22c941e082a302320d741fb91910efa2054239802b03b7151c0cb915083ab001c514419987de0e8c38d81988357043c0bd80070b3606ac5a28013023200ac2a680a1088201fc21141ab810621545124199835232220bdcb3105f22c6a0bac2df03aa05d20bcc6bd03c105d617b86ad05fa09f20b9cdb305460f920b0ce891d160d6c74640d383a600aa062ce691cb60d6c7304035a59e000e08c80ad018a0e140018007006a029412a817b02a204dc0d58161047205cc08c8137035608647fd8371034228240f7802b012a32e43c3876506a2034c108400382f605440038119015a04dc0628255070a029401a82f9000605d4127816104663fec1b881a1141207a40f7802b0322025464f87870eca34a4069817882f7001c062817b031b0be40a4417b826e086416081aa818b018417d8125018a043a090c27d118d00d696780348217004401540358aa600d207bcfa71f820d8470a40ab8156108204ecf4d06ee3caa047d0f1064d00d604e808f006a0e1c9cc854b0aa21d2c32e82c321e210dc2128de51bda0d6c6f3409d8232023c01a87e70149023e2a98119015a04dc2a585510056023c0cd86c7036d023e08c80ad033100d62a9803503c6076c08c80f702f60a8c08c83ed1246458c717839d013a0d3c1a9803b007e18fc1c740358232152c015808f20c2074c2a98119015a04dc0f181df03823a7c78d8551006a3ca40858f4907ea06ac11c816103d500d689292311e8a3ba401a9074821702b40f181df0aa21bfc74f8f1b1e8a0c7426f82028213074c79d4007a57e001a02acdeb024238ea026c57d0996) (ReplayFast.packedGroup 6 0x144078804701f201ce34c82ed05de09ec1d6839f07662b1432b83c880a300dc25d803500362d3425e82a90f3a03aa01bc03507da2d3403983ad05ca01dc02880370c7a4b4a03bc4bd003612ec32e80ea80e7041401a83ed169a006c25e84bb07aa014434c88c701d5014609884bb006e09b40444037806a2d3400d84bd097603aa01ac585006a04bc67f820e806b00d41f683bb05d20bbc3ce868b00a200dc265813501aa03243108243115101462c2813326aa083c0bf809e806f007c25e859f0b0a07dc1f38135074602ac436840c806b16140fb801f097612f41cf83b505520aac2358037026604bc06a83fd07ce05b413c8699006a0bcc2cf84ed09fe02d201bc39f27b500d60de86210a5201ea019c80f00164a0c1b480328037006c25e810e80670c1c1d0869f0c6a0e2409d8d5d1c5e29d200dc0350d36171401a86990d2a12ec25e801b012e4c84313882110ca44ac31d80b50a9600cc09a82e701660a9c17f40339042036c059401b806a1a6434a801b006644ac25d8073006a1a641b9829c806704cc48e401b806a1a5464486990d3612f425d885b003600cc0988133011a024c8bd817304160e8402882cd086a148c1458037054e19a416782a5073a0f6c1cc85430b12147c09540378faa00da019c0350d3200ca00dc85b097600d434c869b0d2a12f48be8077003602260398296803712f40d280350976020c34c86950d0a04c40998173071a0224030801b0412086c2028230811312f4002407781b6494c1248051059a1554044828b091d00d601a865d00ee04cc02884bb012610d41578131023202dc7848f3f1c6e3d0c73c82dd06d6106477d82811dd102de05b835b1aee3cca05bcf65095a39fa052cec11d8e0d6c75f4077806a01dc32e80f880ef12ec1b9874b10ca1cec1a1829c80e7219407c4035a25600d41b99396806b00d40998051089617742ef9127252a1dcc895885b06e600de14a841327621c4201ad12b097a00d409883dd05b6052201ad12b0d4600ce1b9829a802702e402d816e801f066c02d8182800b2d340098061000a003c09282f50291003e002803300c2004c0078035015e0a340d28125029222440b74035814e024403080350066020c002838d002604743ee87ad024a052449d816e800b00cc0098037000a03aa019c033006e043a038d0b70c4900ce0098125006602bc1c68061006a02b402488e50fbe1d8c05281d5029201fc82940338026003c56284bb00661ca412982df23c20dcc32e8a390cfa238436a82f08067003c25d8ac5021e0dcc32e8033060e1b2c03b9083129a105c279802322460a1c37082588067003c14681a5071a01840098035024a00cc17a81ab104e0242019c2311ac6092a009c035001e2b141f98071015e007c14680730106004c33c82850cfe018413581a5071a02441ae8159016e24241b9823704ea1df403e83550eea33ca009c035001e01c4057807301060a340d2801f071a0fcc00980c10cba0184048801b82b224243bc876520861f7401987290d4e1a14112816f0b26074c00d40c1810601840d2838d012202de0ac89090eca1f74884803280e70fcc56284bb0b061a0406f8a9501ca45cc24e837306320c22038c03502320184007801300560fcc1f780b702aa00dc03981d31e120be40388384816f0464007801300560fbc03981d31e360dcc05081cd1bcd00d6007855105d6004c01580af0aa200d41ba81d3021e09fc7c5407186ba092a024c1d506ba0242007cb4d00920304038823903d608540078729045e031a007c0c1001e01240cf8071047207ac3638215002206940f9937d045a09945c684630cda084425d91e1016d031e9be822c80e30044024800f034a03040638253035602e4048837306ba1b1c81a8071060625ac11240c7801e0a3c024cfeb0092043a044c555086e02d2024d37d06ca0fbc02490e500220c1c00780c121e2197403b85550446089c4a685690ada053c19a80c7020e08ec0448398818f12ec098941f016901260d880c100220d940dd865d00ee253402481430aaa2324a0f8398809300440608365037619740d883072106003c1f78417009200340c38dc508721554039839880930d9418c865d00ed003e1f780050936004419c893301fe003c28c86b10362047a007c00506e6126c008833901fe24cc9be80050182197400781b106320aec14e822b0aaa0124158400f8936004449983ef044e15a42af800f041e4614206400f893600441f78227000a197419c937d001e024c0968131028607a4044d2ff05c24242007c0050182126c32e801101124df41f780c70536003c8788d23072e274c2aa80b4818f126c00883ef044e157c4998339000a10344a682130092057c32e839681830fbc0d39373018e0304002810b012e0dc412f40c78636474c00840c1969a02cc0084089867203fc49980db07b62d4c207855f07c901c6038815d07de0d7423988190eee03340e7407186ba36340d280050a1e070426c83730aaa3c7a008c0ad0122018405c807103ca0cc48848071002207940ae86c7015e00dc1b9838d031a02241868303103225ac239802a8113063405c81d50d8e05741944071815a02e40488089071a02b40578137034a0f1c01a92650eca1f74060807107f503060578137034a02241c080718e522eac03840898022032c087407182ee)))) (q (q (ReplayFast.packedGroup 6 0x24e2e1800281231704001408f8b7e000a046c5b9000502262d98002810f160400140858afe000a03dc553000501e67c283771bf101de319912b222a0bb2039c54d00050196399800280c3174c21b405d86da3852022c0030ada159401b85bf0aee0edc2b983c0806f00dc022806100ba000c2a9854d0312151c25b8389097a22248938019195632741ad8ca080bb000c0308045006e154c2a68189010a0ed408c84b70106184c1648c9500ba0932030c00300c2154c25b808300fe304a030c003008a00dc2a9854d031212f400c8c9480bb355c6214045800600dc04283b1067a12f40224049810a0ec43868703066d011600185530a9a493400191530a8e12dc1c4922700b900de00183b50aca084c1fe80372692328c0b58547020612dc1c484bd0092011492493b300bb418407c404980064d240508ce318260ddc67a404586fe0b140eb4043808a000a01bc0030a9a000c2b283fd0b72003c1ff82ad0a8e418400185650426040c1fe80430b72003c1ff90e3055a454c01b80f8808b12dc041403787560ec437c870d06a5009600182910e5234f200fc0030b020f6c1fe800325ca0f6c032805d0092007c15181f7006e0d1c1a0827b010a0534022854d004a1c1c386831700e50116001849525ca0194875802b21e235aa01bc003092a0124972806500ba43ac02283db1e26007c15183ed04f600dc03083b106a6053432b871d21e20a4405a872903e21c6201bc003003e4b94032827b07da1254024805d21d60f6c151854d004a0c5c01b83b1010a05341a986570de201ce0b48616806f000c97283db00ca07dc0ed80e1006d018643c81ad006d017613c801e8093000c1ed858107fa000c00f92e500ca0124005807900ea0ab40c58541107d012600182d709a6051c37680030b32151c29c404584da007a016d2ed00050096001854d07b6009402580e71659007e00183db0b02007c1fe402580061534168401f800600b400183ed25ca01941ed81f7004a007c0018025006a15340fb83db1982035c01bcfe5000500d63978002804b000c397800325ca07dc03283db004a076c2a680350b02084ca3080cf0da20262012c003006a0fb497280650b0215cc2b680250a9a0d7c28140258e3a0ec41b98087055a438c01283590ba6195c37d86ed209602d201acfe703ee0a8c1f683db0ec200d414282a307b60dcc8eb82ca806b174c21a402d81c23f9200fc1db21c60802008cdeb1e7a0d8479640058dce4e4a001c10f0022000c00280ae802343840304005805a0012004c1d31db500160f28003015e007c0a480050e52003c087826d06e6197419991e1052a1ab4307827c800b043c0f2801f02920fb4002805d0b2e0f0c0088003015e09b401b8125008a0c1c1b290e5032208743c38fef0cba00247f98415053600d40d28c07060901161e1800500ba0794008804907f2321c3ed82251fde049c07a8d4e806f001402e8011000602bc02282a3194a037c07a9019024e012447c401f800a01741e18003015e426c3c38ff3021e00dc0928073003e024405e8575034901ce00180af001e1ca48f086a90cba19b433c8c7304c500de84d878b0f6e000c057800f01fa004417a87d721ee1ca40ff402d812e00b42a58036805b003c04b865d0c4e00b49904037801e19741034035806e0492016c2030aa2023a009c0410069000e5a68061014e0244002805d0006004c09b81a50f6a1e1c7f787db04a62302009c00503aa000c0844011800a09ba001c00500c2029c00983c7034a0044394826f005a000c1c383fb0fb61f747f787b51e0a0e4c10d402d83aa106c10f401380c2046403281d50836001402e4011800a046400980ad03aa19740088ac506e600b438c87170da21bac0398905024101ce08c811307d2018473a841b00e500b61b981190022197400981d50a8601fc015802d02260fa46e99127072900b6136802d0419004e32e8119002215441c381010e2e330435f86d5026e06941e380770cda1c9c4408781121205440f78095252a0e6421a848b002501de08c80110aa20e1c66081190022154432e8387204209dc001800501c501ce1ae80050435014678f81c71d89013e26187f0806b011c09f4031a49a454a00dc9c300b62712009c04f0779003e25e800f034a12ec00d812511da05ba007cb4d001e12f4030400f802612f40078148802712f425d801b002612f425d801b07c204940b78091053e0bd43398cd5057a1e1c002909b00b9004e6518e230026049417a8f06803f0f841ae88fc801f007c00d84bd09762d3401a800f103e318c12983a7028a00c2007c4bd0036003c0924037a13205ba007c119097a12ec00d801f169a00d4007803700a219cc0b7405182de004c05c808325ee201c401878310fe46444a081a5012201740da8b1f044900de0e88211046608e410c867308c611dc0fa87fd10061c8443f822d128242645cf86ed03d61ca41bd400f897600d45a6801b097a1a7c35190870cba060c129800f138206ca01ac3ed006e01cc01b805107ba0fb4562842902a6175401a81a100ee095c3554035806e01441ee842907da2b140a984bd006a2d3400d84bb01d6007c04181a5023209b43ce8d4f01260dcc0bd83ad11ee06e4603809102b2034474b8e991d4a39bc1ae830080ef15441ba832e80a300dc01a83ed003612ec09a944712c6) (q (ReplayFast.packedGroup 6 0x23404f807300de048202bc07b001e0e2a023c07b0006015c02383510141011e02b809f008e301c04b8136808f3c7402b8f0b0006437c03d807303d23a8438491f900c23d5418780bd008d018e5dd8b8d17cd018601d865d06ad015e02b800301861be407b870305fa1acc38481170d22019c03140578006030c38481e30e060bf438f8026808f0fd4045401382823b62001c091013e01ec039800300be004c0238095010622241414047806e02240578181086e10cc2eb848100ad004e0018037011202bc0468091013e01cc1f782270172018424080b28007004c04b80a7008e01cc00140a780e61c2405390868007000c020809707de089c066923100361dac87d4003a5fe10cc07280eb0005011e009807301c60952012c047009602f2009c013006a009403d810d0082012c6aa81d4821b00d403980fa804b027c03d818100e65074918809f00f6006c01291ff0531004e0398013006a03ea021c235008502460fd81f900e648c404f807b0122060410b81bf283a10cc03a8299012a006a048c07b112e15bc1d48567075e01cc08683530df21bdc31f811d04d2024418a8042823b002c13c843725fe10cc2ea868f012a1a9208aced503be3772088c9c50d8e26f2031c0f703c60c7431182410dbe221a02ec1331bd900960c0834d1ffa1c4200dc09f00f6059402e801b023a020a00dc07302ca04f402e80bd004a01ec031836f005645c41b48235023a006c6eb405d82ca45c408883cb00c60d2402e802500e601ec1b7802b068a0da4383813d2462011c07584370bda174c2ea868f05aa075411e807f1e9a3bac6eb861d0c8e21244239069022a08fc1338df480c701cc03d8165027a45c403181d4823b00d4079808501c6127c0c0811c822301ec01a811080c7018c6f4411180e60594352811d0926044209ed23103b218641ec818e816715ec037c6b9065a1c4202ec05d1fa100960b2917100e604fc02384370bae42e4921813d004a01bc2ed84850166011c07d4165889207a200dc07f138a26fc00d804f132d05766ee8edd06ee3b520a5c0af1bd1048e04c81f7229e2bcc2bd8047024505061b68edc8223060404b809081fb003c1e740d38a263812068d0850d59029e042809080c73a840e48f1c804f029c0138063077203448438085283a011c17080fd01a6024207ec0631f99034e38480a681a3018c0398fcc814f018c0138e0f1f9e0db47dd4063804e018c06880d280bf00dc04480af244e012c27c848d09020b1c09085d700be052c05384d681a73d041b68f6281a3009c06882b700f6034401382b7011a0b0c0318095010601fc00780d30e1a197467e89be81a71c3486f40d19eb202e63038073012a10c2031c0631c3502ae04480af0af605546db85d70861018e00780271c12027c0694061811202bc2198431001a175c2ea8db708d6048202fc04b0296217c6b0402799ee009c20f805f05820184057808d0112018c6178095013e0324190406386ee3d8a030c05f004e0bdc7e7405f9eb2027c98b402780c2009c031805f1faa33dc0ae8fce80bf018c030802700be33dc98b90670016507408884810171018e03080271f62018c98b4061804e017c67b8f3100a722b405b805301fe0034005905f1132174c21884ef01f9017e6dd8d7b0c0e1112013c0271c06386c04f8168804f3cc40138f5900be22b467b815d01a213e475a81c308923b7a02fc02719ee149c02f815d1e9d017e913836280a70c9c848402780a63f3401390f11efe49f495d88ad16a23b8c7b5848d1d1e017c1718e6a804f014c7e68db519ee02dc0138099099615ec24082b3086a00340058898804f213c8958f7f020639ac05b850f1b6a33dc04284810af614a42958f6b1dc6017c3d187a50ee21d6463080271d723a3c02580612229014e67b816502ba02ac0b4850f015a149429392311ed63b7c77594552256014c2fa8f7b00be1e7c3d190690ee20914630819d06263ad40a085f882d301cc068d06102d2111a055c0a70156034483081698ba610220b2c0830156102a0aec089015e12040aa81210a3a4184223801727e9017602e8fc08287050c53f415980d646620aac099015e13ac0904153a256112c14b414f9d4a3a7c1ad8e9c829b02dc04c84cb024105266f58f5706ee3cb2096c1d302590486090857b011e00de1d18036828f1c0c32b8178828b0d9c0414143801a199a09bcc07007a0fbc0d8876880f301e47c841358302079a099cdeb06da3cf2098c0b701322e62097d16703dd04b67a08f4902571c7c7a2412983c209f41304127806a024a001c3e3000504961eb800282430f04001411f871e000a06ec0dd00050476201800282370efc00141198722000a088c41d000501360268002821f0944001406380c6000a084d0410005041e1028002820b22840014101863e000a07fc401000503f60d1800281eb0f4c00140f3867e000a078c8d1000503ae44e800281cf1efc00140e58be6000a071c7d1000503866a0800281bf1d6c00140db8222000a06bd47300050356599800281a3256400140cfa4fe000a066cfd70005032e94d800281934a8c00140c7a57e000a060d2e5000502f643d80028173444c00140b78b32000a059c5af000502be2d68002815b150400140ab8a9e000a053c5490005027e2a38002813315f400140978b36000a04ac4b70005) (ReplayFast.packedGroup 6 0x5405b80ff01961ca41488193030a3234077801b1ab20f7c4dc4015915a0052014c0090006009e00793d10096008400280950106079c4af8181068a0d2468280b7020a0404047856500a5008e04a80050d46421c040919500e6032c09a40178cba0084004809510ca09c40a98003002b04cc7ab40098042001400785e90142000c32e8015004e0f740118d4f0042001400785e907ba005c16a8095010600ac0ca80090136176401f81811c5a3b3c2e88ee0801301a40044027800a003c050865d006a02540144017800a0254041800f0332010400b809b005601a46674015800a003c050865d006a000c01085e907ba025400a8027033200a64448041086a1b440144015800a003c050865d006a000c01085e907ba0254309839910ca1d543d882cd0029009e0078021004e2b4400789b7001e025400293b30142197401a8003004217a41ee82fb15ce118c05f9431018a1afc444802986e60492013c087000a0284151801f07b60dfc12381d710de01c2011c0030cba0582010c00f183a003c08980031cf9005e44480ad0261002e2ef88730645001e34f8078800b000c005800f18c600ac0058021012a00148cb808108f9001601092cf0cba3c34002800b00421a6434f8c63001e042c04a802702c6001c0138c630016003c085809502c6008498b86990d3e27fc063901b002d001e00380a920360f12002c0210cba002c01086a3020e1a6434f800f00460dd49678f0d1376180c166813b0ca200cc002802e804f318c01093170021008e631800b00424c5c007810b012a058c008402198c600d401083750e2e1c6495d812f016900861ba80350016025438c802100824bba010cc63224e0e6200ec0350cba1c5c22780b510ca0a7200dc0bb0a7d005e0e98d7f1c6e11d47a04015812a059c06d40138006024a005c1270007027c005801500061c343858013013a01b4068401380061c3400b800b80f6075403980030e1a1c2c00a80130016012c07d401383ba1aba005c0151d420054001870b0e1a1abc03992ff0036002c00a80030df61c3404f801d004200e4830801280370054001870d06e6006a010c073004a4bfa009c0290026070c069401d80e648c400187071611004e0098ddc802f07a400ac09f00f601cc0578089006e0054893809520c2002c19081fd03ee07ec0a2924d0045005600780030e1a01ec00a801701f2225c02f4017800601ec03980a106fe008200ac00f013e00ac03980030e1a005407c8103017a01ec1b4837303a6010c74f4015800601ec1b980a08007005404a807b03aa027c00b93170e121c0c00a800321be01ec039801d004e03740708181213a00c415c82fd03c6015c32b837d04b61c7c19d80631655009e00e803b00ea01ec04f834b0006005c98b8709005a078c38182fd0df2005438f802704e6038c188403b8006027c00b93170e12007437c8703002a01cc018803b000a42e4042865104e63f64400403b8006005c01686f90e06005486f8073074a0fb401d90b9002e1be400a8085000619441398fd9028d00ee710898b0d0226ec1e740318cba005a016c017002a000c04f807b00d247fc05090b703020fbc144865b0caa0424002889e80430ab48a9401d802e1c2400a8003003a03cc084401d802e007437c807b007605641aa401d813e005c98b87090e060054001807b00e6045408b82fd03c6071c01080dd1aaa062438f814b003a00c4000802c80630e8c024401d802e000c3848703002a037403d80730312038437c8109027215c400e8d2d02e900b600a80d90006005c38480dd03c61c0c17e808500f601cc6b0857b0e3e121c01340218006027c00b9317022e04540e386f901ee10ac01540178006008403d816503aa005c0ae40218006027c89381e8802f0c940e38de8802b005c04f8015257643c41aa40178892005600a80471d8600c437c8015008e01ec0418017004200b401e804f06aa000c384809f0056015c03d807301d20a243fa830f0072245c7574057822e078c1fa80fc809f01cc0ca8afb009e299201ec047007900b604f802d00e62fec02d8bf6805b01ec0418195008e00f4039802d15f500860188709002a01ec041809f00e6039c02b819515f60084016c05b15f100860188709002a039c039807b0106027c02b819515f61be40238003098619141aa815f00c2138c40b87fb00421fd40164021822e03dc0e38513004101860a8802c802f00c438486f90e06191400a804700f6020c86f809f00e6005c0738057032a2bec573815f0986016c030881708e6138c63c8ada80c31fec4018061135e01fc1c140618182033c56380b108c623ca02bc11f0055005e0238017007b025c251401780f6020c86f8073007a065457d8a5d02b6005a01ec0310df21c0c023807b0106437c04f8073153e2f645ef835502be016c0ad891b0efa205432e84e9069e4c1c15a924d101d00c600a800303d1005e0ca8afb14ba2b9c261891b00b61f3200ac04700f6020c001805701f2093c00a814f038a029200ac00f00f602840399153006200f400a801700d60ab4030810e80af003c04f802b011a01ec00187030d3e1974050802705a6074c09540478006027c023800f011a00ac02b80f90e061a7c096406190b603b202bc08d001e027c03d91ff014200340c081f900ae018484586670f61018601b8089015e))) (q (ReplayFast.packedGroup 4 0x14e46b081e6802b000404b925f287245e2008c3a3008900360018001012e002404a86a3011e041c04c90870022005c08086310d3e003c34c8001012e195c32e800d0029005e00092152422210a00ac00501424edc0d4802f137500460018005001e00ac98b865d0142108a004c001001e002400183eb00ca101c1d1879b012e07e4002808f020e026407a801902ae3762004c00107d60194203839f012a003c06a80d7014600140048699242a0d149a183d121f646540018010801300041f58065080e0e8c1cf879b012a003c40e80d501ae00140048449002a055c07c401580020fac03284070746035406b81f9012a02ac0a18ad50d4d0026077809703f2023c083856101ea002402a8df880130f4408c8197073100065a680030002002401080150d3201dc008401580060522006c0b700061a6403b86570ca24edc0944001800207dc0048021012a0014007802501e2388c21a801f0baa003400b84f1002a02dc0a6801b2112033a00dc3a30736003c04a808702e207dc08d857b123e0bba00ac009000202540068025232a005200bc02501fe02f412e81e6801b0254078800f006e02bc91384eb024500060048095002e19b480b85eb00020034013866702a9005e0078005012a219400480210106005c0118029086610d404c80730baa) (q (ReplayFast.packedGroup 3 0x14400e89c88003000404b80110012001404a8083000e01fc03e81f9001e00d4064810701ea0f3400c81e700161c143088eb706ee3ac2005c0351d76044432e8eb70e1e0db42278eb2800f001c004c003000200d406f40078006025400680070012449c4568148801302540078007005600340018001012e002404c8035011d002600a8422800f003400180090002025c04a80350192001c005801591120e62005c0090006003402e8007806a000404b80c9000a003c00881f9012a002c00a801700a614cc353844f0c160afc050800700b2272200bc0110002025c0fc8095000a003c4218829211e18f41e890fb009a) (ReplayFast.packedGroup 0 0xd40098003001e02540038001000a020c03f807d06d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35480 : (runProg 6 (evenMask 217) (s35480,get4 s35480 0) p35480).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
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
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h16 h20 h39 h40 h44 h46 h62 h63 h80 h88 h91 h100 h103 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s35480 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3674,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z692 u16 16),(R (R Z4888 u63 63) u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5886,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2532 49),(R Z6841 u44 44),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z162 u20 20),Z3878,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1018,Z5096,Z1018,Z1018⟩,⟨Z1951,(R Z6142 u44 44),Z1951,Z1951⟩,⟨(R u120 Z2776 120),(R (R Z7078 u16 16) u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z329,Z4320,Z329,Z329⟩,⟨(R (R Z1226 u20 20) u56 56),(R (R Z5306 u63 63) u127 127),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z2182,(R (R Z6340 u16 16) u80 80),Z2182,Z2182⟩,⟨(R u124 Z3091 124),(R (R Z7421 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z504,(R (R Z4708 u63 63) u127 127),Z504,Z504⟩,⟨(R u124 Z1455 124),Z5488,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2359 109),Z6560,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3456,(R Z7634 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3721,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z767,(R Z4941 u20 20),Z767,Z767⟩,⟨Z1723,Z5996,Z1723,Z1723⟩,⟨(R u49 Z2579 49),Z6887,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z192 u100 100),Z4032,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1065,Z5143,Z1065,Z1065⟩,⟨Z1975,Z6200,Z1975,Z1975⟩,⟨(R u120 Z2880 120),(R (R (R Z7194 u16 16) u40 40) u80 80),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z365,Z4385,Z365,Z365⟩,⟨Z1328,(R Z5346 u20 20),Z1328,Z1328⟩,⟨Z2220,Z6390,Z2220,Z2220⟩,⟨(R u62 (R Z3180 u61 61) 62),(R (R Z7438 u16 16) u80 80),(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4758 u100 100),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u93 Z1487 93),(R (R (R Z5550 u63 63) u100 100) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2435,(R Z6606 u40 40),Z2435,Z2435⟩,⟨Z3501,(R Z7743 u40 40),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3767,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z905 u20 20),Z5005,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u39 Z1783 39),(R (R Z6042 u16 16) u80 80),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2617 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z265,Z4156,Z265,Z265⟩,⟨Z1138,(R (R (R Z5207 u20 20) u63 63) u127 127),Z1138,Z1138⟩,⟨Z2083,(R Z6264 u40 40),Z2083,Z2083⟩,⟨(R u62 Z2952 62),(R (R Z7298 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z406,(R (R Z4467 u63 63) u127 127),Z406,Z406⟩,⟨(R u91 Z1388 91),(R Z5397 u20 20),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2269,Z6436,Z2269,Z2269⟩,⟨Z3325,(R (R Z7456 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z565,(R (R Z4789 u20 20) u100 100),Z565,Z565⟩,⟨(R u29 Z1503 29),Z5618,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2485 u80 80),Z6662,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3550,(R Z7774 u40 40),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3842,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z936,Z5066,Z936,Z936⟩,⟨Z1871,Z6082,Z1871,Z1871⟩,⟨(R u49 Z2687 49),(R Z7002 u44 44),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z290,(R Z4254 u20 20),Z290,Z290⟩,⟨Z1169,Z5242,Z1169,Z1169⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R Z6310 u16 16) u80 80),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R (R Z3023 u27 27) u60 60),(R Z7377 u44 44),(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨Z478,(R (R (R Z4588 u63 63) u100 100) u127 127),Z478,Z478⟩,⟨(R (R Z1439 u20 20) u60 60),Z5436,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2314 109),(R Z6502 u40 40),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3393,(R (R (R Z7473 u16 16) u44 44) u80 80),Z3393,Z3393⟩⟩,⟨⟨Z607,Z4819,Z607,Z607⟩,⟨(R u29 Z1555 29),Z5733,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2513 113),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3680,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z714,Z4910,Z714,Z714⟩,⟨(R (R Z1657 u80 80) u88 88),Z5958,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2552 113),Z6851,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3954,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1025,Z5109,Z1025,Z1025⟩,⟨Z1961,Z6150,Z1961,Z1961⟩,⟨(R u39 Z2806 39),(R Z7130 u44 44),(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨Z340,Z4334,Z340,Z340⟩,⟨(R u93 Z1286 93),(R (R Z5317 u20 20) u100 100),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2186,(R (R Z6346 u16 16) u80 80),Z2186,Z2186⟩,⟨(R u124 Z3095 124),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z508,Z4736,Z508,Z508⟩,⟨(R u29 Z1468 29),(R (R Z5502 u63 63) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2381 u126 126),(R Z6572 u40 40),(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3463,(R (R Z7652 u40 40) u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3738,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z774 u80 80),(R (R (R Z4951 u20 20) u63 63) u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1736,(R Z6004 u44 44),Z1736,Z1736⟩,⟨(R u49 Z2589 49),Z6896,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4072,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1082 93),Z5158,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 Z1994 39),Z6210,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R Z7199 u16 16) u80 80),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R (R Z4417 u63 63) u127 127),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1341,(R Z5364 u20 20),Z1341,Z1341⟩,⟨Z2229,Z6410,Z2229,Z2229⟩,⟨Z3264,(R (R Z7444 u16 16) u80 80),Z3264,Z3264⟩⟩,⟨⟨Z545,Z4769,Z545,Z545⟩,⟨(R u93 Z1491 93),(R (R Z5571 u63 63) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u46 46),(R Z6616 u40 40),(R (R (R Z2459 u16 16) u40 40) u46 46),(R (R (R Z2459 u16 16) u40 40) u46 46)⟩,⟨Z3525,(R Z7747 u40 40),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3794,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z921,(R (R (R Z5020 u63 63) u100 100) u127 127),Z921,Z921⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z6054 u88 88),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R (R Z2651 u20 20) u56 56),Z6954,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z275,(R (R Z4188 u63 63) u127 127),Z275,Z275⟩,⟨(R Z1142 u88 88),Z5213,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 Z2095 45),Z6278,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R Z2970 u60 60),(R (R Z7302 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4520,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u91 Z1396 91),(R (R (R Z5407 u20 20) u63 63) u127 127),(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨Z2275,(R Z6460 u88 88),Z2275,Z2275⟩,⟨Z3335,(R (R Z7460 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z579,(R (R (R Z4798 u20 20) u63 63) u127 127),Z579,Z579⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5633,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2493 49),Z6680,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3566,Z7790,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3854,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z959 u20 20),(R Z5074 u20 20),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u109 Z1906 109),Z6102,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2719 113),(R Z7016 u44 44),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z294,(R (R Z4274 u20 20) u100 100),Z294,Z294⟩,⟨(R Z1195 u88 88),Z5261,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z2162 u44 44) u46 46),(R (R (R Z6318 u16 16) u40 40) u80 80),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u124 Z3033 124),(R (R Z7402 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z489,Z4603,Z489,Z489⟩,⟨(R u124 (R u91 Z1443 91) 124),(R Z5454 u100 100),(R u124 (R u91 Z1443 91) 124),(R u124 (R u91 Z1443 91) 124)⟩,⟨(R u109 Z2318 109),Z6534,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3413,(R (R Z7478 u16 16) u80 80),Z3413,Z3413⟩⟩,⟨⟨(R Z614 u80 80),(R Z4828 u100 100),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1581 93),(R (R Z5746 u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2518 113),(R (R (R Z6785 u16 16) u40 40) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z720 u80 80),Z4916,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5970 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2556 113),(R Z6859 u40 40),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z178,Z3991,Z178,Z178⟩,⟨Z1035,(R Z5117 u100 100),Z1035,Z1035⟩,⟨Z1966,(R (R Z6173 u16 16) u80 80),Z1966,Z1966⟩,⟨(R u120 Z2867 120),(R Z7157 u44 44),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z349 u103 103),Z4351,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1299 93),(R Z5322 u20 20),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2204,Z6358,Z2204,Z2204⟩,⟨(R u124 Z3100 124),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z512,Z4744,Z512,Z512⟩,⟨(R u29 Z1475 29),(R (R Z5520 u63 63) u127 127),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2386 45),Z6580,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3488,(R (R Z7667 u44 44) u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3758,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4965 u63 63) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1759 u100 100),Z6014,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2603 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z247,Z4104,Z247,Z247⟩,⟨Z1099,Z5173,Z1099,Z1099⟩,⟨(R (R u39 Z1999 39) u40 40),Z6222,(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,⟨Z2893,(R Z7250 u44 44),Z2893,Z2893⟩⟩,⟨⟨Z386,Z4427,Z386,Z386⟩,⟨Z1350,(R (R (R Z5372 u20 20) u63 63) u127 127),Z1350,Z1350⟩,⟨Z2233,(R Z6418 u40 40),Z2233,Z2233⟩,⟨(R u124 (R u120 Z3308 120) 124),(R (R Z7448 u16 16) u80 80),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4774 u100 100),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u93 Z1495 93),(R Z5598 u100 100),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2469,(R Z6630 u44 44),Z2469,Z2469⟩,⟨Z3533,Z7754,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3800,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z926,(R (R Z5041 u63 63) u127 127),Z926,Z926⟩,⟨Z1821,Z6064,Z1821,Z1821⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6966,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z282,Z4203,Z282,Z282⟩,⟨Z1146,(R (R Z5221 u63 63) u127 127),Z1146,Z1146⟩,⟨(R u109 Z2121 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2986 124),(R (R Z7336 u44 44) u88 88),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z459,Z4535,Z459,Z459⟩,⟨(R u91 Z1408 91),(R Z5421 u100 100),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u124 Z2284 124),(R Z6470 u88 88),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3351,(R (R (R Z7464 u16 16) u40 40) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4803 u100 100),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1527 93),(R Z5708 u100 100),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2505 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3585,(R Z7806 u40 40),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z969,(R Z5079 u20 20),Z969,Z969⟩,⟨Z1931,Z6118,Z1931,Z1931⟩,⟨(R u62 Z2751 62),(R (R Z7069 u16 16) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z298,(R Z4296 u20 20),Z298,Z298⟩,⟨(R Z1199 u88 88),(R (R (R Z5276 u63 63) u100 100) u127 127),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2171,(R (R (R Z6324 u16 16) u44 44) u80 80),Z2171,Z2171⟩,⟨(R u124 Z3081 124),(R (R Z7406 u16 16) u80 80),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z496,Z4655,Z496,Z496⟩,⟨(R u91 Z1447 91),Z5459,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u109 Z2322 109),(R Z6542 u44 44),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3427,(R (R Z7485 u16 16) u80 80),Z3427,Z3427⟩⟩,⟨⟨Z618,(R Z4849 u100 100),Z618,Z618⟩,⟨(R u93 Z1593 93),(R (R (R Z5782 u63 63) u100 100) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2524 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3715,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z745 u16 16),Z4932,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5982 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2575,(R Z6863 u44 44),Z2575,Z2575⟩⟩,⟨⟨Z188,(R Z4012 u100 100),Z188,Z188⟩,⟨Z1039,(R (R Z5126 u63 63) u127 127),Z1039,Z1039⟩,⟨Z1971,Z6182,Z1971,Z1971⟩,⟨(R u120 Z2872 120),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z353,(R (R Z4368 u63 63) u127 127),Z353,Z353⟩,⟨Z1321,(R Z5335 u20 20),Z1321,Z1321⟩,⟨(R Z2212 u44 44),(R Z6374 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z3104 124),(R (R Z7434 u16 16) u80 80),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z525,Z4753,Z525,Z525⟩,⟨(R (R u29 Z1483 29) u61 61),Z5536,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2409 109),Z6598,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3495,(R Z7706 u40 40),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4980,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1763,Z6024,Z1763,Z1763⟩,⟨(R u113 Z2613 113),(R (R (R Z6938 u16 16) u40 40) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z258,Z4136,Z258,Z258⟩,⟨Z1114,(R Z5193 u20 20),Z1114,Z1114⟩,⟨Z2071,Z6254,Z2071,Z2071⟩,⟨(R u113 Z2927 113),(R Z7273 u44 44),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z402 u88 88),Z4449,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1356,(R (R (R (R Z5381 u20 20) u63 63) u100 100) u127 127),Z1356,Z1356⟩,⟨Z2238,Z6428,Z2238,Z2238⟩,⟨Z3318,(R (R Z7452 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z556,(R Z4784 u20 20),Z556,Z556⟩,⟨(R u93 Z1499 93),Z5603,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2478,Z6654,Z2478,Z2478⟩,⟨Z3542,(R Z7770 u40 40),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3816,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z931,Z5058,Z931,Z931⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z6076 u44 44),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u120 Z2667 120),Z6987,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z286,Z4227,Z286,Z286⟩,⟨Z1154,(R (R Z5234 u63 63) u127 127),Z1154,Z1154⟩,⟨Z2136,(R (R (R Z6304 u16 16) u80 80) u88 88),Z2136,Z2136⟩,⟨(R Z2997 u126 126),(R Z7362 u40 40),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z471,(R Z4556 u100 100),Z471,Z471⟩,⟨(R u91 Z1412 91),Z5426,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u45 Z2303 45),Z6494,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3357,(R (R (R Z7469 u16 16) u44 44) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z595,(R (R Z4812 u63 63) u127 127),Z595,Z595⟩,⟨(R u93 Z1532 93),Z5719,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2509 113),(R Z6757 u44 44),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3874,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z979 91),(R (R (R Z5087 u20 20) u63 63) u127 127),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z1946 u40 40) u46 46),Z6134,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u120 Z2764 120),(R (R Z7073 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u39 Z309 39),Z4314,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1209,(R (R Z5284 u63 63) u127 127),Z1209,Z1209⟩,⟨Z2177,(R (R Z6332 u16 16) u80 80),Z2177,Z2177⟩,⟨(R u124 Z3086 124),(R (R Z7413 u16 16) u80 80),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z500,(R (R Z4691 u63 63) u127 127),Z500,Z500⟩,⟨Z1451,(R (R (R Z5472 u63 63) u100 100) u127 127),Z1451,Z1451⟩,⟨(R u109 Z2326 109),Z6550,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3451,(R (R Z7505 u44 44) u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4858 u63 63) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1629 u16 16),(R (R Z5810 u63 63) u127 127),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2528 49),(R (R Z6822 u44 44) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3675,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z693 u16 16) u46 46),(R (R Z4893 u63 63) u127 127),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R Z1654 u88 88),(R (R Z5894 u16 16) u80 80),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2549 113),Z6843,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3879,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1019,(R (R Z5101 u63 63) u127 127),Z1019,Z1019⟩,⟨Z1954,(R Z6144 u44 44),Z1954,Z1954⟩,⟨(R Z2785 u126 126),(R (R Z7080 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z331,Z4327,Z331,Z331⟩,⟨Z1254,(R Z5313 u20 20),Z1254,Z1254⟩,⟨Z2183,(R (R Z6341 u16 16) u80 80),Z2183,Z2183⟩,⟨(R u124 Z3092 124),(R (R Z7422 u16 16) u80 80),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z505,Z4733,Z505,Z505⟩,⟨(R u124 Z1457 124),(R (R Z5493 u63 63) u127 127),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2360 109),Z6562,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3458,(R (R Z7644 u40 40) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z771 u80 80),(R (R Z4942 u20 20) u100 100),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1729,(R Z5998 u40 40),Z1729,Z1729⟩,⟨(R u49 Z2586 49),Z6891,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z193 u100 100),(R (R Z4047 u63 63) u127 127),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R u93 Z1070 93),(R (R Z5147 u63 63) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1976,(R Z6202 u40 40),Z1976,Z1976⟩,⟨(R u120 Z2883 120),(R (R (R Z7195 u16 16) u44 44) u80 80),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R Z374 u16 16),Z4387,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1330,(R Z5347 u20 20),Z1330,Z1330⟩,⟨Z2222,Z6392,Z2222,Z2222⟩,⟨(R u62 (R (R Z3181 u46 46) u61 61) 62),(R (R Z7439 u16 16) u80 80),(R u62 (R (R Z3181 u46 46) u61 61) 62),(R u62 (R (R Z3181 u46 46) u61 61) 62)⟩⟩,⟨⟨Z542,Z4761,Z542,Z542⟩,⟨(R u93 Z1488 93),Z5554,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u46 46),(R Z6608 u40 40),(R (R (R Z2456 u40 40) u44 44) u46 46),(R (R (R Z2456 u40 40) u44 44) u46 46)⟩,⟨Z3503,(R Z7744 u40 40),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3773,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z906 u20 20),Z5007,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1785,(R (R Z6044 u16 16) u80 80),Z1785,Z1785⟩,⟨Z2626,Z6946,Z2626,Z2626⟩⟩,⟨⟨Z267,Z4164,Z267,Z267⟩,⟨Z1139,Z5208,Z1139,Z1139⟩,⟨(R u45 Z2084 45),Z6270,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u62 Z2953 62),(R (R (R Z7299 u16 16) u40 40) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4468 u63 63) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u91 Z1391 91),(R Z5398 u20 20),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u124 Z2271 124),(R Z6452 u88 88),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3328,(R (R Z7457 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z567,(R Z4790 u20 20),Z567,Z567⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5620,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R Z2486 u80 80),Z6666,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3553,(R Z7775 u40 40),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3847,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z955,Z5068,Z955,Z955⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6086,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2688 49),Z7004,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z291,(R Z4256 u20 20),Z291,Z291⟩,⟨Z1172,(R (R Z5246 u63 63) u127 127),Z1172,Z1172⟩,⟨(R (R Z2158 u44 44) u46 46),(R (R Z6312 u16 16) u80 80),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R (R Z3025 u27 27) u63 63),(R Z7378 u44 44),(R (R Z3025 u27 27) u63 63),(R (R Z3025 u27 27) u63 63)⟩⟩,⟨⟨Z483,Z4595,Z483,Z483⟩,⟨(R u91 Z1440 91),Z5437,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u109 Z2315 109),(R Z6504 u40 40),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3395,(R (R Z7474 u16 16) u80 80),Z3395,Z3395⟩⟩,⟨⟨Z611,Z4821,Z611,Z611⟩,⟨(R u29 Z1556 29),(R (R Z5737 u63 63) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2514 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3682,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z715,(R Z4911 u100 100),Z715,Z715⟩,⟨(R (R Z1658 u80 80) u88 88),Z5960,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2553 113),(R (R Z6856 u40 40) u44 44),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z172,(R (R Z3970 u63 63) u127 127),Z172,Z172⟩,⟨Z1029,Z5110,Z1029,Z1029⟩,⟨Z1962,Z6154,Z1962,Z1962⟩,⟨(R u120 Z2817 120),(R Z7138 u44 44),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z343,Z4336,Z343,Z343⟩,⟨(R u93 Z1287 93),(R Z5318 u20 20),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2187,(R (R Z6348 u16 16) u80 80),Z2187,Z2187⟩,⟨(R u124 Z3097 124),(R (R (R (R Z7426 u16 16) u40 40) u80 80) u88 88),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z509,Z4738,Z509,Z509⟩,⟨(R u29 Z1469 29),(R Z5511 u100 100),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2382,(R Z6574 u44 44),Z2382,Z2382⟩,⟨Z3464,(R (R Z7653 u44 44) u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3739,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z776,Z4957,Z776,Z776⟩,⟨Z1737,Z6008,Z1737,Z1737⟩,⟨(R u49 Z2590 49),Z6922,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4080,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1083 93),Z5160,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z1995 39),Z6212,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u120 (R Z2890 u88 88) 120),(R (R Z7200 u16 16) u80 80),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R (R Z4418 u63 63) u127 127),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1343,(R Z5366 u20 20),Z1343,Z1343⟩,⟨Z2230,Z6412,Z2230,Z2230⟩,⟨(R u62 Z3280 62),(R (R (R Z7445 u16 16) u40 40) u80 80),(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩,⟨⟨(R u91 Z546 91),Z4770,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u93 Z1492 93),Z5572,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u44 44) u46 46),(R Z6618 u40 40),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u46 46),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u46 46)⟩,⟨Z3527,(R Z7748 u44 44),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3795,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z922,Z5023,Z922,Z922⟩,⟨(R (R Z1814 u100 100) u103 103),Z6058,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6961,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z276,Z4194,Z276,Z276⟩,⟨(R Z1143 u88 88),Z5215,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2110 109),Z6280,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2975 124),(R (R Z7305 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4527,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1400 91),(R (R (R Z5411 u20 20) u63 63) u127 127),(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u124 Z2278 124),(R (R Z6462 u40 40) u88 88),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3337,(R (R (R (R Z7461 u16 16) u40 40) u44 44) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R Z586 u16 16),Z4799,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1508 29),(R (R Z5637 u63 63) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2495 49),Z6692,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3570,(R (R Z7797 u40 40) u44 44),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3855,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z960 u20 20) u27 27),(R Z5075 u20 20),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨(R Z1920 u103 103),Z6106,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2731,(R Z7017 u44 44),Z2731,Z2731⟩⟩,⟨⟨Z295,(R (R Z4276 u20 20) u100 100),Z295,Z295⟩,⟨(R Z1196 u88 88),Z5262,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2164,(R (R (R Z6320 u16 16) u40 40) u80 80),Z2164,Z2164⟩,⟨(R u124 (R u91 Z3034 91) 124),(R (R (R Z7403 u16 16) u40 40) u80 80),(R u124 (R u91 Z3034 91) 124),(R u124 (R u91 Z3034 91) 124)⟩⟩,⟨⟨Z491,Z4604,Z491,Z491⟩,⟨(R u91 Z1444 91),Z5455,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u109 Z2319 109),Z6536,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3417,(R (R Z7481 u16 16) u80 80),Z3417,Z3417⟩⟩,⟨⟨Z615,Z4829,Z615,Z615⟩,⟨(R u93 Z1582 93),(R (R (R Z5760 u63 63) u100 100) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2521 113),(R (R (R Z6786 u16 16) u44 44) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z721 u80 80),(R (R Z4920 u63 63) u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5972 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2557 113),(R Z6860 u40 40),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z179,Z3999,Z179,Z179⟩,⟨(R Z1036 u88 88),Z5118,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1967,(R (R Z6174 u16 16) u80 80),Z1967,Z1967⟩,⟨(R u120 Z2868 120),(R (R Z7173 u16 16) u80 80),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R Z350 u103 103),Z4352,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1307,(R (R (R Z5326 u20 20) u63 63) u127 127),Z1307,Z1307⟩,⟨Z2209,Z6362,Z2209,Z2209⟩,⟨(R u124 Z3101 124),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z513,(R (R Z4750 u63 63) u127 127),Z513,Z513⟩,⟨(R u29 Z1477 29),(R Z5532 u100 100),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6582,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3489,(R Z7689 u40 40),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3759,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4973,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1760 u100 100),Z6016,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2604 113),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z249,(R (R Z4117 u63 63) u127 127),Z249,Z249⟩,⟨Z1107,(R (R Z5177 u63 63) u127 127),Z1107,Z1107⟩,⟨(R (R u39 Z2001 39) u40 40),(R (R Z6234 u16 16) u80 80),(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨(R u49 Z2895 49),(R Z7258 u44 44),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z392,(R Z4432 u100 100),Z392,Z392⟩,⟨Z1353,(R (R Z5373 u20 20) u100 100),Z1353,Z1353⟩,⟨Z2235,(R Z6420 u40 40),Z2235,Z2235⟩,⟨(R u124 Z3309 124),(R (R Z7449 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z551,Z4775,Z551,Z551⟩,⟨(R u93 Z1496 93),Z5599,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2472,(R Z6632 u44 44),Z2472,Z2472⟩,⟨Z3534,Z7762,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3810,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z927,(R (R Z5046 u63 63) u127 127),Z927,Z927⟩,⟨Z1822,Z6066,Z1822,Z1822⟩,⟨(R u120 Z2661 120),(R (R Z6974 u40 40) u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z283,Z4211,Z283,Z283⟩,⟨(R Z1147 u88 88),Z5224,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2122 109),(R (R Z6300 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2987 124),(R Z7345 u40 40),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z460,(R (R Z4549 u63 63) u127 127),Z460,Z460⟩,⟨(R u91 Z1409 91),Z5422,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u124 Z2287 124),(R Z6472 u88 88),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3352,(R (R (R Z7466 u16 16) u40 40) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4804,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u93 Z1528 93),(R Z5710 u100 100),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2506 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3589,(R Z7807 u40 40),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3866,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z970 91),(R Z5081 u20 20),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1934,(R Z6122 u88 88),Z1934,Z1934⟩,⟨(R u62 Z2754 62),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z299,(R (R (R Z4310 u20 20) u63 63) u127 127),Z299,Z299⟩,⟨Z1200,Z5278,Z1200,Z1200⟩,⟨Z2173,(R (R Z6326 u16 16) u80 80),Z2173,Z2173⟩,⟨(R u124 Z3082 124),(R (R Z7409 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z497,Z4656,Z497,Z497⟩,⟨(R u124 (R u91 Z1448 91) 124),(R (R Z5463 u63 63) u127 127),(R u124 (R u91 Z1448 91) 124),(R u124 (R u91 Z1448 91) 124)⟩,⟨(R u109 Z2323 109),(R Z6544 u44 44),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3430,(R (R Z7486 u16 16) u80 80),Z3430,Z3430⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4850,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1606,(R (R Z5801 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u49 Z2525 49),(R (R Z6792 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3716,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z746 u16 16),(R (R Z4936 u63 63) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5990,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2576 49),(R Z6864 u44 44),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z189 u100 100),Z4015,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1040 u88 88),(R Z5138 u100 100),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1972,Z6194,Z1972,Z1972⟩,⟨(R u120 Z2874 120),(R (R Z7191 u16 16) u80 80),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z354,Z4378,Z354,Z354⟩,⟨Z1322,(R (R (R Z5339 u20 20) u63 63) u127 127),Z1322,Z1322⟩,⟨(R Z2214 u44 44),Z6378,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7435 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z533 u27 27),Z4754,(R Z533 u27 27),(R Z533 u27 27)⟩,⟨(R u93 Z1484 93),Z5537,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2412 109),Z6600,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3496,(R Z7733 u40 40),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4981 u100 100),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1765,Z6030,Z1765,Z1765⟩,⟨(R u113 Z2614 113),(R (R (R Z6939 u16 16) u44 44) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z261,Z4147,Z261,Z261⟩,⟨Z1116,(R Z5197 u20 20),Z1116,Z1116⟩,⟨(R u120 Z2072 120),Z6256,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u113 Z2933 113),(R Z7275 u44 44),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4451,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1357,(R Z5384 u20 20),Z1357,Z1357⟩,⟨Z2239,Z6430,Z2239,Z2239⟩,⟨Z3319,(R (R (R Z7453 u16 16) u40 40) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u91 Z557 91),(R Z4785 u20 20),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1500,(R (R Z5607 u63 63) u127 127),Z1500,Z1500⟩,⟨Z2482,Z6656,Z2482,Z2482⟩,⟨Z3545,(R Z7771 u40 40),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3817,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z932,Z5060,Z932,Z932⟩,⟨(R (R Z1840 u40 40) u44 44),Z6078,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u124 Z2669 124),(R Z6994 u44 44),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z287,Z4235,Z287,Z287⟩,⟨Z1155,Z5236,Z1155,Z1155⟩,⟨Z2144,(R (R Z6306 u16 16) u80 80),Z2144,Z2144⟩,⟨Z2999,(R Z7363 u44 44),Z2999,Z2999⟩⟩,⟨⟨Z472,(R Z4564 u100 100),Z472,Z472⟩,⟨Z1413,(R (R Z5430 u63 63) u127 127),Z1413,Z1413⟩,⟨(R u45 Z2306 45),Z6496,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3359,(R (R (R Z7470 u16 16) u44 44) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z600,Z4815,Z600,Z600⟩,⟨(R u93 Z1534 93),Z5720,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2510 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3614⟩⟩,⟨⟨⟨Z139,Z3875,Z139,Z139⟩,⟨(R u91 Z980 91),Z5089,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1948 u40 40) u46 46),Z6136,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨Z2770,(R (R (R Z7074 u16 16) u40 40) u80 80),Z2770,Z2770⟩⟩,⟨⟨(R u39 Z310 39),Z4315,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1215,(R (R Z5297 u63 63) u127 127),Z1215,Z1215⟩,⟨Z2178,(R (R Z6334 u16 16) u80 80),Z2178,Z2178⟩,⟨(R u124 Z3088 124),(R (R Z7414 u16 16) u80 80),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z501,(R (R Z4692 u63 63) u127 127),Z501,Z501⟩,⟨(R u124 Z1452 124),Z5474,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2328 109),Z6552,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3452,(R Z7607 u40 40),Z3452,Z3452⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4859 u100 100),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1630 u16 16),(R (R Z5842 u63 63) u127 127),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2529 49),(R Z6828 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3677,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z694 u16 16) u46 46),(R (R Z4897 u63 63) u127 127),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R Z1655 u80 80),Z5942,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2550 113),(R Z6848 u40 40),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3881,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1023,Z5104,Z1023,Z1023⟩,⟨Z1957,Z6146,Z1957,Z1957⟩,⟨Z2787,(R (R Z7081 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z332,Z4328,Z332,Z332⟩,⟨(R Z1278 u27 27),(R Z5314 u20 20),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2184,(R (R Z6342 u16 16) u80 80),Z2184,Z2184⟩,⟨(R u124 Z3093 124),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z506,Z4734,Z506,Z506⟩,⟨(R u124 Z1458 124),Z5494,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2362 109),Z6564,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3460,(R (R Z7645 u44 44) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z35,Z3735,Z35,Z35⟩,⟨(R Z772 u80 80),(R Z4945 u20 20),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1730,(R Z6000 u40 40),Z1730,Z1730⟩,⟨(R u49 Z2587 49),Z6892,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4048 u63 63) u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1076 93),(R Z5150 u100 100),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z1989 39),(R Z6204 u40 40),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u120 Z2887 120),(R (R Z7196 u16 16) u80 80),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4388,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1332,(R (R (R Z5351 u20 20) u63 63) u127 127),Z1332,Z1332⟩,⟨Z2223,Z6398,Z2223,Z2223⟩,⟨(R u62 (R (R Z3182 u46 46) u61 61) 62),(R (R Z7442 u16 16) u80 80),(R u62 (R (R Z3182 u46 46) u61 61) 62),(R u62 (R (R Z3182 u46 46) u61 61) 62)⟩⟩,⟨⟨Z543,(R (R Z4767 u63 63) u127 127),Z543,Z543⟩,⟨(R u93 Z1489 93),(R (R Z5558 u63 63) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R (R (R Z2457 u16 16) u40 40) u44 44) u46 46),(R Z6610 u40 40),(R (R (R (R Z2457 u16 16) u40 40) u44 44) u46 46),(R (R (R (R Z2457 u16 16) u40 40) u44 44) u46 46)⟩,⟨Z3505,(R Z7745 u40 40),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3774,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z907 u20 20),(R (R Z5011 u63 63) u127 127),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1789,Z6046,Z1789,Z1789⟩,⟨Z2628,Z6950,Z2628,Z2628⟩⟩,⟨⟨Z268,Z4168,Z268,Z268⟩,⟨Z1140,Z5209,Z1140,Z1140⟩,⟨(R u45 Z2089 45),Z6272,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u62 Z2964 62),(R (R (R Z7300 u16 16) u44 44) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4516 u100 100),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u91 Z1394 91),(R (R (R Z5402 u20 20) u63 63) u127 127),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2272,(R Z6454 u88 88),Z2272,Z2272⟩,⟨Z3331,(R (R Z7458 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z568,(R Z4792 u20 20),Z568,Z568⟩,⟨(R u29 Z1505 29),(R (R Z5624 u63 63) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2487 u80 80),Z6674,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3555,(R Z7776 u44 44),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z113,Z3850,Z113,Z113⟩,⟨(R (R Z957 u20 20) u27 27),(R (R Z5072 u63 63) u127 127),(R (R Z957 u20 20) u27 27),(R (R Z957 u20 20) u27 27)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6090,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u113 Z2708 113),Z7008,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z292,(R Z4258 u20 20),Z292,Z292⟩,⟨Z1186,(R Z5258 u100 100),Z1186,Z1186⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R Z6314 u16 16) u80 80),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u124 Z3028 124),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z486,Z4599,Z486,Z486⟩,⟨(R u91 Z1441 91),Z5438,(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R u109 Z2316 109),(R Z6508 u44 44),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3397,(R (R Z7475 u16 16) u80 80),Z3397,Z3397⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4825 u63 63) u127 127),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1567 29),Z5738,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2515 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3684,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z718 u80 80),Z4912,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1659,Z5962,Z1659,Z1659⟩,⟨(R u113 Z2554 113),(R Z6857 u40 40),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z173,Z3975,Z173,Z173⟩,⟨Z1030,(R (R Z5114 u63 63) u127 127),Z1030,Z1030⟩,⟨Z1963,Z6156,Z1963,Z1963⟩,⟨(R u120 Z2820 120),(R Z7152 u44 44),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z347,Z4343,Z347,Z347⟩,⟨(R u93 (R u91 Z1292 91) 93),(R Z5320 u20 20),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2188,Z6350,Z2188,Z2188⟩,⟨(R u124 Z3098 124),(R (R (R (R Z7427 u16 16) u44 44) u80 80) u88 88),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z510,Z4740,Z510,Z510⟩,⟨(R u29 Z1473 29),Z5512,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2383 45),(R Z6576 u44 44),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3465,(R Z7659 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3741,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4959,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1755,Z6010,Z1755,Z1755⟩,⟨(R u49 Z2591 49),(R Z6925 u44 44),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4084 u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1091,(R (R Z5164 u63 63) u127 127),Z1091,Z1091⟩,⟨(R u39 Z1996 39),Z6214,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u120 (R Z2891 u88 88) 120),(R Z7208 u44 44),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z380,(R (R Z4419 u63 63) u127 127),Z380,Z380⟩,⟨Z1347,(R Z5367 u20 20),Z1347,Z1347⟩,⟨Z2231,Z6414,Z2231,Z2231⟩,⟨(R (R (R Z3289 u56 56) u60 60) u63 63),(R (R (R Z7446 u16 16) u44 44) u80 80),(R (R (R Z3289 u56 56) u60 60) u63 63),(R (R (R Z3289 u56 56) u60 60) u63 63)⟩⟩,⟨⟨Z547,Z4771,Z547,Z547⟩,⟨(R u93 Z1493 93),(R (R Z5576 u63 63) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2466,(R Z6620 u40 40),Z2466,Z2466⟩,⟨Z3528,(R Z7749 u44 44),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3797,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z923,(R (R Z5028 u63 63) u127 127),Z923,Z923⟩,⟨(R Z1815 u100 100),Z6060,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6962,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z277,Z4195,Z277,Z277⟩,⟨(R Z1144 u88 88),Z5216,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2115 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2976 124),(R (R Z7306 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4528,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1406 91),Z5418,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R u124 Z2280 124),(R (R Z6464 u40 40) u88 88),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3339,(R (R (R Z7462 u16 16) u40 40) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4800,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5642 u63 63) u127 127),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2500 49),Z6694,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3581,(R (R Z7798 u40 40) u44 44),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3856,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z967 91),(R Z5077 u20 20),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1924,(R (R Z6110 u16 16) u80 80),Z1924,Z1924⟩,⟨Z2734,Z7030,Z2734,Z2734⟩⟩,⟨⟨Z296,(R Z4288 u20 20),Z296,Z296⟩,⟨(R Z1197 u88 88),Z5263,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2166,(R (R (R Z6321 u16 16) u44 44) u80 80),Z2166,Z2166⟩,⟨(R u124 (R u91 Z3035 91) 124),(R (R (R Z7404 u16 16) u44 44) u80 80),(R u124 (R u91 Z3035 91) 124),(R u124 (R u91 Z3035 91) 124)⟩⟩,⟨⟨Z492,(R (R Z4619 u63 63) u127 127),Z492,Z492⟩,⟨(R u91 Z1445 91),Z5457,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u109 Z2320 109),(R Z6538 u40 40),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3422,(R (R Z7482 u16 16) u80 80),Z3422,Z3422⟩⟩,⟨⟨(R Z616 u80 80),Z4831,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 (R u91 Z1590 91) 93),(R (R (R Z5773 u63 63) u100 100) u127 127),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨Z2522,(R (R Z6787 u16 16) u80 80),Z2522,Z2522⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3710,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z722,Z4922,Z722,Z722⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5974,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2558 113),(R Z6861 u40 40),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z181,Z4007,Z181,Z181⟩,⟨(R Z1037 u88 88),Z5121,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1968,(R (R Z6176 u16 16) u80 80),Z1968,Z1968⟩,⟨(R u120 Z2869 120),(R Z7180 u40 40),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4365 u63 63) u127 127),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1309,(R Z5329 u20 20),Z1309,Z1309⟩,⟨(R Z2210 u44 44),Z6366,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 Z3102 124),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z519,Z4751,Z519,Z519⟩,⟨(R u29 Z1478 29),Z5533,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2395 45),Z6586,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3491,(R Z7697 u40 40),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3760,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4974,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1761 u100 100),Z6020,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2605 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z251,(R (R Z4119 u63 63) u127 127),Z251,Z251⟩,⟨Z1108,(R (R Z5182 u63 63) u127 127),Z1108,Z1108⟩,⟨(R (R u39 Z2002 39) u40 40),Z6238,(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,⟨(R u49 Z2902 49),(R Z7267 u40 40),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4435,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1354,(R (R Z5375 u20 20) u100 100),Z1354,Z1354⟩,⟨Z2236,(R Z6424 u44 44),Z2236,Z2236⟩,⟨(R u120 Z3310 120),(R (R Z7450 u16 16) u80 80),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u91 Z554 91),Z4777,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u93 Z1497 93),Z5601,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2473,(R Z6636 u44 44),Z2473,Z2473⟩,⟨Z3536,Z7767,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3811,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z929,(R (R Z5050 u63 63) u127 127),Z929,Z929⟩,⟨Z1828,(R Z6070 u40 40),Z1828,Z1828⟩,⟨(R u124 Z2663 124),Z6982,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z284,Z4212,Z284,Z284⟩,⟨Z1148,Z5229,Z1148,Z1148⟩,⟨(R u109 Z2128 109),(R (R (R Z6301 u16 16) u80 80) u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z2988 124),(R Z7354 u40 40),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z465,(R (R Z4551 u63 63) u127 127),Z465,Z465⟩,⟨(R u91 Z1410 91),Z5424,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R Z2290 u100 100),(R Z6474 u88 88),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3353,(R (R (R Z7467 u16 16) u40 40) u80 80),Z3353,Z3353⟩⟩,⟨⟨Z593,Z4806,Z593,Z593⟩,⟨(R u93 Z1529 93),(R (R (R Z5716 u63 63) u100 100) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2507 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3591,(R Z7818 u44 44),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3868,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u91 Z971 91),(R Z5082 u20 20),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1943,Z6128,Z1943,Z1943⟩,⟨(R Z2757 u56 56),(R (R Z7071 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z300,(R (R (R Z4312 u20 20) u63 63) u127 127),Z300,Z300⟩,⟨Z1203,Z5279,Z1203,Z1203⟩,⟨Z2175,(R (R Z6328 u16 16) u80 80),Z2175,Z2175⟩,⟨(R u124 Z3083 124),(R (R Z7410 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z498,(R (R Z4671 u63 63) u127 127),Z498,Z498⟩,⟨(R u124 (R u91 Z1449 91) 124),(R Z5464 u100 100),(R u124 (R u91 Z1449 91) 124),(R u124 (R u91 Z1449 91) 124)⟩,⟨(R u109 Z2324 109),Z6546,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3434,(R (R Z7487 u16 16) u80 80),Z3434,Z3434⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4852,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1624,Z5802,Z1624,Z1624⟩,⟨(R u49 Z2526 49),Z6815,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3718,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z747 u16 16),(R Z4937 u20 20),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5992,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2577 49),Z6877,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z190 u100 100),Z4023,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1041 u88 88),Z5141,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1973,Z6196,Z1973,Z1973⟩,⟨(R u120 Z2877 120),(R (R Z7192 u16 16) u80 80),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z356,Z4380,Z356,Z356⟩,⟨Z1323,(R Z5341 u20 20),Z1323,Z1323⟩,⟨Z2217,Z6382,Z2217,Z2217⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7436 u16 16) u40 40) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z536 u27 27),Z4755,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u93 Z1485 93),(R (R Z5541 u63 63) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2421 109),(R (R Z6602 u40 40) u44 44),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3498,(R Z7734 u44 44),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3764,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z883,Z4986,Z883,Z883⟩,⟨(R u39 Z1770 39),Z6034,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2615 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z262,Z4148,Z262,Z262⟩,⟨Z1117,(R Z5202 u20 20),Z1117,Z1117⟩,⟨(R u120 Z2076 120),Z6258,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z2942,(R (R Z7296 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4452,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1358,(R Z5385 u20 20),Z1358,Z1358⟩,⟨Z2240,Z6432,Z2240,Z2240⟩,⟨Z3320,(R (R (R Z7454 u16 16) u44 44) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u91 Z558 91),(R Z4786 u20 20),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u29 Z1501 29),(R Z5610 u100 100),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2483 u80 80),Z6658,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3546,(R Z7772 u40 40),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3823,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z933,Z5062,Z933,Z933⟩,⟨(R Z1842 u44 44),Z6080,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u124 (R u120 Z2672 120) 124),Z6996,(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨Z288,(R (R Z4251 u63 63) u127 127),Z288,Z288⟩,⟨Z1158,Z5238,Z1158,Z1158⟩,⟨Z2146,(R (R Z6308 u16 16) u80 80),Z2146,Z2146⟩,⟨(R (R Z3020 u60 60) u63 63),(R Z7371 u40 40),(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩,⟨⟨Z475,(R (R (R Z4585 u63 63) u100 100) u127 127),Z475,Z475⟩,⟨Z1425,Z5432,Z1425,Z1425⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),Z6498,(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3373,(R (R (R Z7471 u16 16) u44 44) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z605,(R Z4816 u100 100),Z605,Z605⟩,⟨(R Z1552 u126 126),(R (R Z5724 u63 63) u127 127),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2511 113),(R Z6771 u40 40),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3615⟩⟩,⟨⟨⟨Z141,Z3876,Z141,Z141⟩,⟨Z985,(R Z5092 u100 100),Z985,Z985⟩,⟨(R Z1949 u46 46),(R Z6138 u40 40),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u120 Z2772 120),(R (R (R Z7075 u16 16) u44 44) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u39 Z320 39),Z4316,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R (R Z1223 u20 20) u56 56),Z5298,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z2179,(R (R Z6336 u16 16) u80 80),Z2179,Z2179⟩,⟨(R u124 Z3089 124),(R (R Z7417 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z502,(R (R Z4706 u63 63) u127 127),Z502,Z502⟩,⟨Z1453,Z5475,Z1453,Z1453⟩,⟨(R u109 Z2356 109),Z6554,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3454,(R Z7611 u40 40),Z3454,Z3454⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4867 u63 63) u100 100) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1631 u16 16),(R (R Z5846 u63 63) u127 127),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u49 Z2530 49),(R Z6831 u40 40),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3679,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z695 u16 16) u46 46),Z4906,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5954,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2551 113),(R Z6849 u44 44),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3887,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1024,(R Z5105 u100 100),Z1024,Z1024⟩,⟨Z1960,Z6148,Z1960,Z1960⟩,⟨(R u39 Z2803 39),(R Z7108 u88 88),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z334,(R Z4332 u100 100),Z334,Z334⟩,⟨(R u93 (R u91 Z1281 91) 93),(R Z5316 u20 20),(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2185,(R (R Z6344 u16 16) u80 80),Z2185,Z2185⟩,⟨(R u124 Z3094 124),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z507,(R Z4735 u20 20),Z507,Z507⟩,⟨(R u124 Z1459 124),(R (R Z5498 u63 63) u127 127),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 Z2364 109),(R Z6570 u40 40),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3462,(R Z7651 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3737,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z773 u80 80),(R Z4947 u20 20),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1735,(R Z6002 u44 44),Z1735,Z1735⟩,⟨(R u49 Z2588 49),(R Z6894 u44 44),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4064,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1077 93),(R (R (R Z5156 u63 63) u100 100) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u39 Z1990 39),(R Z6206 u44 44),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R Z7197 u16 16) u80 80),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z4403,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1333,(R (R Z5363 u20 20) u100 100),Z1333,Z1333⟩,⟨Z2224,(R Z6402 u88 88),Z2224,Z2224⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R (R Z7443 u16 16) u80 80),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4768 u20 20),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u93 Z1490 93),Z5567,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u46 46),(R Z6614 u40 40),(R (R (R Z2458 u16 16) u44 44) u46 46),(R (R (R Z2458 u16 16) u44 44) u46 46)⟩,⟨Z3506,(R Z7746 u40 40),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3793,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z920,(R Z5014 u100 100),Z920,Z920⟩,⟨(R (R Z1812 u100 100) u103 103),Z6050,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z6951 u40 40),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z270,(R (R Z4187 u63 63) u127 127),Z270,Z270⟩,⟨Z1141,Z5211,Z1141,Z1141⟩,⟨(R u45 Z2090 45),Z6276,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u62 Z2965 62),(R (R Z7301 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u65 Z434 65),Z4519,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1395 91),(R Z5403 u20 20),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u124 Z2274 124),(R Z6458 u88 88),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3333,(R (R Z7459 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z573,(R Z4794 u20 20),Z573,Z573⟩,⟨(R u29 Z1506 29),Z5632,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2490 49),Z6678,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3564,(R Z7777 u44 44),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3852,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z958 u20 20) u27 27),(R Z5073 u20 20),(R (R Z958 u20 20) u27 27),(R (R Z958 u20 20) u27 27)⟩,⟨(R u109 Z1905 109),Z6094,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2713 113),(R Z7011 u40 40),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z293,(R Z4260 u20 20),Z293,Z293⟩,⟨Z1193,Z5259,Z1193,Z1193⟩,⟨(R Z2161 u46 46),(R (R Z6316 u16 16) u80 80),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 (R u91 Z3029 91) 124),(R (R Z7401 u16 16) u80 80),(R u124 (R u91 Z3029 91) 124),(R u124 (R u91 Z3029 91) 124)⟩⟩,⟨⟨Z488,Z4602,Z488,Z488⟩,⟨(R u91 Z1442 91),(R (R Z5442 u63 63) u127 127),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u109 Z2317 109),Z6524,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3399,(R (R Z7477 u16 16) u80 80),Z3399,Z3399⟩⟩,⟨⟨(R Z613 u80 80),Z4827,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R (R Z5742 u63 63) u127 127),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u113 Z2516 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3688,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z719 u80 80),Z4915,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5966,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2555 113),(R Z6858 u40 40),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z175,Z3983,Z175,Z175⟩,⟨Z1031,Z5116,Z1031,Z1031⟩,⟨Z1965,Z6170,Z1965,Z1965⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7153 u44 44),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z348 u103 103),Z4350,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 (R u91 Z1293 91) 93),(R Z5321 u20 20),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2189,(R Z6354 u88 88),Z2189,Z2189⟩,⟨(R u124 Z3099 124),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z511,Z4742,Z511,Z511⟩,⟨(R u29 Z1474 29),Z5516,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6578,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3467,(R (R Z7662 u40 40) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4960,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1756,Z6012,Z1756,Z1756⟩,⟨(R u113 Z2602 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z244,Z4088,Z244,Z244⟩,⟨Z1095,Z5172,Z1095,Z1095⟩,⟨(R (R u39 Z1998 39) u40 40),Z6218,(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,⟨(R u120 (R Z2892 u88 88) 120),(R Z7240 u40 40),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z383,(R (R Z4420 u63 63) u127 127),Z383,Z383⟩,⟨Z1348,(R Z5368 u20 20),Z1348,Z1348⟩,⟨Z2232,Z6416,Z2232,Z2232⟩,⟨(R u124 (R u120 Z3307 120) 124),(R (R Z7447 u16 16) u80 80),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨(R u91 Z548 91),Z4773,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u93 Z1494 93),(R (R Z5580 u63 63) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2467,(R Z6622 u40 40),Z2467,Z2467⟩,⟨Z3531,(R Z7753 u44 44),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z88,Z3799,Z88,Z88⟩,⟨Z924,Z5037,Z924,Z924⟩,⟨(R Z1817 u103 103),Z6062,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R Z6964 u44 44),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z281,Z4196,Z281,Z281⟩,⟨(R Z1145 u88 88),Z5217,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2116 109),(R (R Z6296 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2982,(R Z7313 u44 44),Z2982,Z2982⟩⟩,⟨⟨Z455,Z4532,Z455,Z455⟩,⟨(R u91 Z1407 91),Z5420,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨Z2281,(R (R Z6468 u44 44) u88 88),Z2281,Z2281⟩,⟨Z3340,(R (R (R Z7463 u16 16) u40 40) u80 80),Z3340,Z3340⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4802,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5646 u63 63) u127 127),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2503 49),Z6696,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3582,(R Z7803 u40 40),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3857,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z968,(R (R Z5078 u20 20) u100 100),Z968,Z968⟩,⟨Z1930,Z6114,Z1930,Z1930⟩,⟨(R u62 Z2742 62),(R (R Z7038 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z297,(R Z4292 u20 20),Z297,Z297⟩,⟨(R Z1198 u88 88),(R (R Z5267 u63 63) u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2170,(R (R (R Z6322 u16 16) u44 44) u80 80),Z2170,Z2170⟩,⟨(R u124 Z3080 124),(R (R Z7405 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z495,(R (R Z4620 u63 63) u127 127),Z495,Z495⟩,⟨(R u124 (R u91 Z1446 91) 124),Z5458,(R u124 (R u91 Z1446 91) 124),(R u124 (R u91 Z1446 91) 124)⟩,⟨(R u109 Z2321 109),(R Z6540 u40 40),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3424,(R (R Z7484 u16 16) u80 80),Z3424,Z3424⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4837 u63 63) u127 127),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R (R (R Z5778 u63 63) u100 100) u127 127),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u49 Z2523 49),(R (R Z6788 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3712,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z724,Z4931,Z724,Z724⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5980,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2574,(R Z6862 u40 40),Z2574,Z2574⟩⟩,⟨⟨Z184,(R Z4010 u100 100),Z184,Z184⟩,⟨(R Z1038 u88 88),Z5122,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1969,Z6178,Z1969,Z1969⟩,⟨(R u120 Z2871 120),(R (R Z7189 u16 16) u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4367 u63 63) u127 127),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1316,(R (R Z5330 u20 20) u100 100),Z1316,Z1316⟩,⟨(R Z2211 u44 44),Z6368,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 Z3103 124),(R (R (R Z7433 u16 16) u80 80) u88 88),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z521,(R Z4752 u20 20),Z521,Z521⟩,⟨(R u29 Z1480 29),Z5535,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6590,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3493,(R Z7698 u44 44),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3761,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4978 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1762 u100 100),Z6022,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2612 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z256,(R (R Z4120 u63 63) u127 127),Z256,Z256⟩,⟨Z1111,(R (R Z5186 u63 63) u127 127),Z1111,Z1111⟩,⟨(R u120 Z2070 120),Z6242,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u113 Z2921 113),(R Z7272 u44 44),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z401 u80 80),Z4436,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1355,(R (R Z5376 u20 20) u100 100),Z1355,Z1355⟩,⟨Z2237,Z6426,Z2237,Z2237⟩,⟨Z3317,(R (R Z7451 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4783 u63 63) u127 127),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u93 Z1498 93),Z5602,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2475,(R Z6640 u44 44),Z2475,Z2475⟩,⟨Z3540,(R (R Z7769 u40 40) u44 44),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3813,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z930,(R Z5057 u20 20),Z930,Z930⟩,⟨Z1834,(R Z6074 u44 44),Z1834,Z1834⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6983,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z285,Z4219,Z285,Z285⟩,⟨Z1151,Z5230,Z1151,Z1151⟩,⟨Z2133,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2133,Z2133⟩,⟨Z2992,Z7357,Z2992,Z2992⟩⟩,⟨⟨Z470,(R (R Z4552 u63 63) u127 127),Z470,Z470⟩,⟨(R u91 Z1411 91),Z5425,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u45 Z2302 45),(R Z6478 u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3355,(R (R (R Z7468 u16 16) u44 44) u80 80),Z3355,Z3355⟩⟩,⟨⟨Z594,Z4808,Z594,Z594⟩,⟨(R u93 Z1531 93),Z5718,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2508 113),(R Z6756 u40 40),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3873,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z972,(R Z5083 u20 20),Z972,Z972⟩,⟨(R (R Z1945 u40 40) u46 46),Z6130,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u120 Z2763 120),(R (R Z7072 u16 16) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z308,Z4313,Z308,Z308⟩,⟨Z1204,Z5280,Z1204,Z1204⟩,⟨Z2176,(R (R Z6330 u16 16) u80 80),Z2176,Z2176⟩,⟨(R u124 Z3084 124),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z499,(R (R Z4672 u63 63) u127 127),Z499,Z499⟩,⟨Z1450,(R Z5466 u100 100),Z1450,Z1450⟩,⟨(R u109 Z2325 109),Z6548,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3439,(R (R Z7488 u16 16) u80 80),Z3439,Z3439⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4854,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1627 u16 16),(R (R Z5806 u63 63) u127 127),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2527 49),(R (R Z6821 u40 40) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3719,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z748 u16 16),(R Z4939 u20 20),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1712,Z5994,Z1712,Z1712⟩,⟨(R u49 Z2578 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z191 u100 100),Z4027,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u29 Z1044 29),Z5142,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1974,Z6198,Z1974,Z1974⟩,⟨(R u120 Z2878 120),(R (R Z7193 u16 16) u80 80),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z359,(R Z4384 u100 100),Z359,Z359⟩,⟨Z1327,(R Z5345 u20 20),Z1327,Z1327⟩,⟨Z2219,Z6386,Z2219,Z2219⟩,⟨(R u62 Z3169 62),(R (R (R Z7437 u16 16) u44 44) u80 80),(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨Z539,Z4757,Z539,Z539⟩,⟨(R u93 Z1486 93),(R Z5542 u100 100),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R Z6604 u40 40) u44 44),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3500,(R Z7742 u40 40),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3765,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z904 u20 20),(R (R Z4990 u63 63) u127 127),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u39 Z1782 39),Z6038,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2616 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z263,(R Z4152 u100 100),Z263,Z263⟩,⟨Z1119,(R Z5203 u20 20),Z1119,Z1119⟩,⟨(R (R Z2078 u100 100) u103 103),(R Z6262 u40 40),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨Z2946,(R (R Z7297 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z4465 u63 63) u127 127),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1359,(R (R (R Z5389 u20 20) u63 63) u127 127),Z1359,Z1359⟩,⟨Z2241,Z6434,Z2241,Z2241⟩,⟨Z3323,(R (R Z7455 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z560,(R Z4788 u20 20),Z560,Z560⟩,⟨(R u29 Z1502 29),(R (R (R Z5616 u63 63) u100 100) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2484 u80 80),Z6660,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3547,(R Z7773 u40 40),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3830,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z934,Z5064,Z934,Z934⟩,⟨(R (R Z1844 u40 40) u44 44),Z6081,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u49 Z2682 49),Z7000,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z289,(R (R Z4252 u63 63) u127 127),Z289,Z289⟩,⟨Z1167,Z5240,Z1167,Z1167⟩,⟨Z2156,(R (R Z6309 u16 16) u80 80),Z2156,Z2156⟩,⟨(R (R (R Z3021 u27 27) u60 60) u63 63),(R Z7372 u40 40),(R (R (R Z3021 u27 27) u60 60) u63 63),(R (R (R Z3021 u27 27) u60 60) u63 63)⟩⟩,⟨⟨Z477,(R (R (R Z4587 u63 63) u100 100) u127 127),Z477,Z477⟩,⟨(R (R (R Z1437 u20 20) u27 27) u60 60),Z5434,(R (R (R Z1437 u20 20) u27 27) u60 60),(R (R (R Z1437 u20 20) u27 27) u60 60)⟩,⟨(R u109 Z2313 109),Z6500,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3375,(R (R (R Z7472 u16 16) u44 44) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z606,Z4817,Z606,Z606⟩,⟨Z1553,Z5732,Z1553,Z1553⟩,⟨(R u113 Z2512 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3617⟩⟩,⟨⟨⟨Z159,Z3877,Z159,Z159⟩,⟨Z1017,Z5093,Z1017,Z1017⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z6140 u40 40),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u120 Z2773 120),(R (R Z7076 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z328,Z4319,Z328,Z328⟩,⟨(R (R Z1224 u20 20) u56 56),(R (R Z5302 u63 63) u127 127),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2180,(R (R Z6337 u16 16) u80 80),Z2180,Z2180⟩,⟨(R u124 Z3090 124),(R (R Z7419 u16 16) u80 80),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z503,(R (R Z4707 u63 63) u127 127),Z503,Z503⟩,⟨(R u124 Z1454 124),(R (R Z5480 u63 63) u127 127),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2357 109),Z6556,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3455,(R Z7613 u44 44),Z3455,Z3455⟩⟩,⟨⟨Z671,(R (R Z4875 u63 63) u127 127),Z671,Z671⟩,⟨(R Z1632 u16 16),(R (R Z5856 u63 63) u127 127),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u49 Z2531 49),(R Z6840 u40 40),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3672⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35480 ok35480)
