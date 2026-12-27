import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s32780 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 1153040261929697302) (lf 57349)) (node (lf 96218610196615) (lf 8855392004271011168284) (lf 96218610196615) (lf 96218610196615)) (node (lf 48933166948361) (lf 116560312827956) (lf 48933166948361) (lf 48933166948361)) (node (lf 1080992019110232232) (lf 1130522264866586662) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 4899020805) (lf 13087522846) (lf 1044953867785797680) (lf 4899020805)) (node (lf 103365704237196) (lf 109961766567966) (lf 103365704237196) (lf 103365704237196)) (node (lf 8929188018558074372242) (lf 116561655005256) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2007157) (lf 1130534363923857512) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 1135014321366990912) (lf 14161207443) (lf 14161207443)) (node (lf 3691307031) (lf 109962437656616) (lf 3691307031) (lf 3691307031)) (node (lf 1827037) (lf 1130512367248523272) (lf 1827037) (lf 1827037)) (node (lf 9408965512754617893054) (lf 74774039003144) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1279038238836817932) (lf 6198817663272125448220) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1564735) (lf 117659287601196) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 747682760227078164) (lf 1990887) (lf 1990887)) (node (lf 3178801) (lf 972855590743736334) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597575) (lf 3506557) (lf 90167201628196) (lf 1597575)) (node (lf 57727112241189) (lf 6715371534432717832222) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663051) (lf 7527136373262611120182) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 10402758704) (lf 1957999) (lf 1957999))) (node (node (lf 13624270987) (lf 918841537910636588) (lf 1071965570347876420) (lf 13624270987)) (node (lf 131403384971407) (lf 8855446048566051340318) (lf 131403384971407) (lf 131403384971407)) (node (lf 990910679573217428) (lf 9298167931624653324364) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2023543) (lf 140754334695542) (lf 2023543) (lf 2023543))) (node (node (lf 117110136348821) (lf 1144024269602144328) (lf 117110136348821) (lf 117110136348821)) (node (lf 450613) (lf 117659019165736) (lf 450613) (lf 450613)) (node (lf 15101305037) (lf 1130484879725854732) (lf 15101305037) (lf 15101305037)) (node (lf 3162371) (lf 140746616045576) (lf 3162371) (lf 3162371))) (node (node (lf 8191210140077751713934) (lf 7084306414808068325404) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325167) (lf 8855301942174068244526) (lf 17114325167) (lf 17114325167)) (node (lf 7315693637) (lf 1130537656821645332) (lf 7315693637) (lf 7315693637)) (node (lf 3227973) (lf 675621315213967380) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630814725) (lf 918841536836894748) (lf 8781623046772594769956) (lf 4630814725)) (node (lf 7046766601) (lf 94568603549726) (lf 7046766601) (lf 7046766601)) (node (lf 13758972044) (lf 9371909859828724056118) (lf 13758972044) (lf 13758972044)) (node (lf 9372026984762366017710) (lf 130852286480452) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 13758734477) (lf 963877534318641198) (lf 140750776795206) (lf 13758734477)) (node (lf 62126769446953) (lf 8264916056523206393896) (lf 62126769446953) (lf 62126769446953)) (node (lf 135804250415303) (lf 123159664394326) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144050111280365750) (lf 675614715459846152) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 118209782145171) (lf 1008922877850550356) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548459) (lf 7379508371979579588652) (lf 1548459) (lf 1548459)) (node (lf 6376054815) (lf 1130531059214909452) (lf 6376054815) (lf 6376054815)) (node (lf 3178765) (lf 76973062258700) (lf 3178765) (lf 3178765))) (node (node (lf 1351843) (lf 95667980976156) (lf 1351843) (lf 1351843)) (node (lf 55531042086981) (lf 8855401021365870575662) (lf 55531042086981) (lf 55531042086981)) (node (lf 7986798663) (lf 137998776500246) (lf 7986798663) (lf 7986798663)) (node (lf 3539285) (lf 8560181044298291658772) (lf 3539285) (lf 3539285)))) (node (node (node (lf 2617434119) (lf 878307491057238046) (lf 8560262118987189125158) (lf 2617434119)) (node (lf 11745452171) (lf 98966650126366) (lf 11745452171) (lf 11745452171)) (node (lf 794697) (lf 116561118134336) (lf 794697) (lf 794697)) (node (lf 141303419363561) (lf 1130537660177088582) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 96217938911371) (lf 963877534855512118) (lf 96217938911371) (lf 96217938911371)) (node (lf 7852171301) (lf 7379517376979811090472) (lf 7852171301) (lf 7852171301)) (node (lf 5973401673) (lf 137998641618964) (lf 5973401673) (lf 5973401673)) (node (lf 1153060609606975708) (lf 7305658325498614562824) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 729111) (lf 1080987066810892384) (lf 729111) (lf 729111)) (node (lf 8389140541) (lf 9298023798844391161900) (lf 8389140541) (lf 8389140541)) (node (lf 17248821469) (lf 137998239137806) (lf 17248821469) (lf 17248821469)) (node (lf 3490079) (lf 6125057700878335901710) (lf 3490079) (lf 3490079))) (node (node (lf 125906229502117) (lf 7896071240443822080028) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575395639430) (lf 100067638165556) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282160193960349040680) (lf 1130522264732368932) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3539297) (lf 8781397859094644441110) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 548871) (lf 3162487) (lf 140747555569686) (lf 548871)) (node (lf 100617059360903) (lf 117658213859356) (lf 100617059360903) (lf 100617059360903)) (node (lf 7047028745) (lf 117659824472116) (lf 7047028745) (lf 7047028745)) (node (lf 16040943787) (lf 1071947981182058534) (lf 16040943787) (lf 16040943787))) (node (node (lf 11342520453) (lf 774711505823563816) (lf 1108004263508508720) (lf 11342520453)) (node (lf 26941189316623) (lf 8855355976573503766558) (lf 26941189316623) (lf 26941189316623)) (node (lf 48933972254741) (lf 131954818023496) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664576213) (lf 130852286480492) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 29139004465171) (lf 918844288233209928) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424633159703) (lf 8265060171711282511912) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810587) (lf 1130531058946473992) (lf 1810587) (lf 1810587)) (node (lf 141304358904033) (lf 8560181037701221892104) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 12684861589) (lf 7084261378811794538524) (lf 12684861589) (lf 12684861589)) (node (lf 4228309023) (lf 9371954890327439704108) (lf 4228309023) (lf 4228309023)) (node (lf 1925315) (lf 81368424079380) (lf 1925315) (lf 1925315)) (node (lf 3277107) (lf 140747018371086) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1335443) (lf 3408255) (lf 891802890871013412) (lf 1335443)) (node (lf 2751782921) (lf 8855193846986918133790) (lf 2751782921) (lf 2751782921)) (node (lf 13758980235) (lf 9371846809433940754486) (lf 13758980235) (lf 13758980235)) (node (lf 8523735147) (lf 138005219033136) (lf 8523735147) (lf 8523735147))) (node (node (lf 24740957888523) (lf 1008913530458210348) (lf 1071975465952673860) (lf 24740957888523)) (node (lf 1071952929991475342) (lf 131951999451166) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1098999269854716052) (lf 9372026965513663807564) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 69826975162455) (lf 7969633025762309292040) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 954862087519248530) (lf 963882483530252364) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4362510377) (lf 9298167911833444024360) (lf 4362510377) (lf 4362510377)) (node (lf 16980353237) (lf 1130493675819008012) (lf 16980353237) (lf 16980353237)) (node (lf 3293443) (lf 1153002877862707212) (lf 3293443) (lf 3293443))) (node (node (lf 1581215) (lf 92369446043676) (lf 1581215) (lf 1581215)) (node (lf 1441187619047702576) (lf 7896107279136445759534) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6778560549) (lf 1130493676490096662) (lf 6778560549) (lf 6778560549)) (node (lf 3162439) (lf 9002749779680795328532) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000375941) (lf 1008892084880957468) (lf 1107975676206350372) (lf 10000375941)) (node (lf 128104447385737) (lf 8264925058224903012382) (lf 128104447385737) (lf 128104447385737)) (node (lf 909387) (lf 131953610063926) (lf 909387) (lf 909387)) (node (lf 1144045712696983726) (lf 17180426267) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7527046286980775231620) (lf 900818892459933748) (lf 1153049062452035672) (lf 7527046286980775231620)) (node (lf 11216124835161333661736) (lf 9371720700947792756776) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 122609976533143) (lf 138552827412566) (lf 122609976533143) (lf 122609976533143)) (node (lf 9372058511608756486326) (lf 1153003977105915912) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 118209782145159) (lf 14227767363) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564843) (lf 98967589650476) (lf 1564843) (lf 1564843)) (node (lf 15101321431) (lf 1130534357749841932) (lf 15101321431) (lf 15101321431)) (node (lf 3244303) (lf 891789699281633292) (lf 3244303) (lf 3244303))) (node (node (lf 1351717) (lf 8264952078723155656732) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 123156980039726) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577798375) (lf 140754333909014) (lf 16577798375) (lf 16577798375)) (node (lf 3539287) (lf 9002983966861419020308) (lf 3539287) (lf 3539287)))) (node (node (node (lf 10134560903) (lf 918821190502998046) (lf 1107976775717978150) (lf 10134560903)) (node (lf 1417261) (lf 7527091324072197799966) (lf 1417261) (lf 1417261)) (node (lf 7583932489) (lf 8855401031261475225664) (lf 7583932489) (lf 7583932489)) (node (lf 140753663541480) (lf 1130531064315183192) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1171597) (lf 1135007169977540662) (lf 1171597) (lf 1171597)) (node (lf 134702322573477) (lf 100066832859176) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709622509781) (lf 1130481580922486792) (lf 123709622509781) (lf 123709622509781)) (node (lf 1139548161054572732) (lf 8781397851398063046664) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 729097) (lf 15033983072) (lf 729097) (lf 729097)) (node (lf 8389107757) (lf 109962706092076) (lf 8389107757) (lf 8389107757)) (node (lf 942181) (lf 1130531059349127182) (lf 942181) (lf 942181)) (node (lf 3227941) (lf 7969732108252646506510) (lf 3227941) (lf 3227941))) (node (node (lf 8412490009117514285188) (lf 9298023790048298139676) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259987013) (lf 9371810779537410097204) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282160193960214593576) (lf 137999716024356) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3309923) (lf 1071939182068629526) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 8560036937906308562980) (lf 1106053)) (node (lf 8486322024707362447522) (lf 131951865233436) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 128106595147913) (lf 123157382692916) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792478765) (lf 140754334040102) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 900812293645844612) (lf 11275624488) (lf 140753058463792) (lf 900812293645844612)) (node (lf 34637770711055) (lf 8855392005370522796062) (lf 34637770711055) (lf 34637770711055)) (node (lf 12544182333624451366932) (lf 8265096220299510841420) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 139104664461493) (lf 135250333057132) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5704687637) (lf 1080973874818842696) (lf 5704687637) (lf 5704687637)) (node (lf 135801968320663) (lf 9371864816135868874792) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826971) (lf 1130534357481406472) (lf 1826971) (lf 1826971)) (node (lf 141304224686273) (lf 1153030365385375752) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 10551816850382935736334) (lf 7895918118056491204636) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8523341855) (lf 139649520484396) (lf 8523341855) (lf 8523341855)) (node (lf 1597603) (lf 1130512368053829652) (lf 1597603) (lf 1597603)) (node (lf 3350935) (lf 8560262105793049591822) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 878288799225069596) (lf 7969885242734605287460) (lf 872488965)) (node (lf 26940786647049) (lf 6420241643651337650206) (lf 26940786647049) (lf 26940786647049)) (node (lf 5167996997) (lf 9298077847537477845046) (lf 5167996997) (lf 5167996997)) (node (lf 140203907735787) (lf 138001997414468) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9887797121270128132100) (lf 1135001675037114412) (lf 135247849947204) (lf 9887797121270128132100)) (node (lf 35737416622125) (lf 139648580960286) (lf 35737416622125) (lf 35737416622125)) (node (lf 65426915254295) (lf 117661971955796) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204310421719) (lf 666607516205088776) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 2080563219) (lf 13690830883) (lf 2080563219) (lf 2080563219)) (node (lf 516157) (lf 9372026945722454507560) (lf 516157) (lf 516157)) (node (lf 16980353181) (lf 137998104920076) (lf 16980353181) (lf 16980353181)) (node (lf 3449251) (lf 7969732107153134878732) (lf 3449251) (lf 3449251))) (node (node (lf 1843357) (lf 7895981168451274506268) (lf 1843357) (lf 1843357)) (node (lf 565315) (lf 8855355985369596788782) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 82467935707158) (lf 1892455) (lf 1892455)) (node (lf 3178833) (lf 1098959680723877908) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1105927) (lf 10469531676) (lf 1071947978161651750) (lf 1105927)) (node (lf 1044928033423917192) (lf 6715425577628246376478) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 778255) (lf 8265042170506912530496) (lf 778255) (lf 778255)) (node (lf 62129856946225) (lf 972886381565771846) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 2080497671) (lf 1008905283517022260) (lf 1153056759033544792) (lf 2080497671)) (node (lf 12148170899) (lf 7895990182247599030312) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571222) (lf 9372026976508780085344) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072827) (lf 7305649318299359805448) (lf 2072827) (lf 2072827))) (node (node (lf 963870385950048390) (lf 1080981565829988419) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1466523) (lf 8855256905078282829868) (lf 1466523) (lf 1466523)) (node (lf 14967038111) (lf 140747891376140) (lf 14967038111) (lf 14967038111)) (node (lf 3391773) (lf 1107962482066817036) (lf 3391773) (lf 3391773))) (node (node (lf 88255274414894044026257412) (lf 7084369465202851627036) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5839069255) (lf 9372026949020989390894) (lf 5839069255) (lf 5839069255)) (node (lf 16040911047) (lf 137999715532836) (lf 16040911047) (lf 16040911047)) (node (lf 3490139) (lf 1107966880113328148) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11208351879) (lf 963857187447791646) (lf 127550328700976) (lf 11208351879)) (node (lf 59926672416781) (lf 100066161770526) (lf 59926672416781) (lf 59926672416781)) (node (lf 5839167571) (lf 9298167925027583557696) (lf 5839167571) (lf 5839167571)) (node (lf 7852679219) (lf 1130538760896692312) (lf 7852679219) (lf 7852679219))) (node (node (lf 1204243) (lf 918841539252813888) (lf 1204243) (lf 1204243)) (node (lf 134702322458773) (lf 8265006128515753967656) (lf 134702322458773) (lf 134702322458773)) (node (lf 1008925627905638600) (lf 747682759421771784) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 14093884496544365527102) (lf 972852292208689160) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 253979) (lf 16912769148) (lf 253979) (lf 253979)) (node (lf 12953559197) (lf 8855355984270085161004) (lf 12953559197) (lf 12953559197)) (node (lf 942147) (lf 1130534357884059662) (lf 942147) (lf 942147)) (node (lf 3211559) (lf 9002749776382260445198) (lf 3211559) (lf 3211559))) (node (node (lf 30239724216359) (lf 7822338307344378200092) (lf 30239724216359) (lf 30239724216359)) (node (lf 4899528713) (lf 9371846808334429126708) (lf 4899528713) (lf 4899528713)) (node (lf 132506789388489) (lf 1130538757407031332) (lf 132506789388489) (lf 132506789388489)) (node (lf 3228009) (lf 1044917583901917206) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1597573) (lf 3391869) (lf 90164517273636) (lf 1597573)) (node (lf 1384489) (lf 9372080982320913285148) (lf 1384489) (lf 1384489)) (node (lf 127556839325832) (lf 9372026952319524274228) (lf 127556839325832) (lf 127556839325832)) (node (lf 68726792429613) (lf 138001997414448) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9597722763) (lf 1144021519011135528) (lf 140753461166128) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 8265105202209998159902) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134704470319253) (lf 117661435084876) (lf 134704470319253) (lf 134704470319253)) (node (lf 1135041812513980596) (lf 1130537662861443182) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 117108525670547) (lf 13423370312) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107986125593821334) (lf 116559507521576) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2056395) (lf 140754333794312) (lf 2056395) (lf 2056395)) (node (lf 1157564759124345024) (lf 1153040260990173192) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 86441664369572064459407374) (lf 9297870667660967264284) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819292335) (lf 7379517380278345973806) (lf 12819292335) (lf 12819292335)) (node (lf 7852597349) (lf 1130531059751780372) (lf 7852597349) (lf 7852597349)) (node (lf 3522881) (lf 1107963581578444814) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483134469) (lf 864776894858919964) (lf 9076689887159191650340) (lf 2483134469)) (node (lf 57727112224777) (lf 7822194193255813709854) (lf 57727112224777) (lf 57727112224777)) (node (lf 7315496973) (lf 9371900852629469298742) (lf 7315496973) (lf 7315496973)) (node (lf 140203907735727) (lf 127553751547972) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11610988677) (lf 900815587818102830) (lf 8781623065464292442182) (lf 11610988677)) (node (lf 62126769446959) (lf 7379472340983537303592) (lf 62126769446959) (lf 62126769446959)) (node (lf 103366625961301253300994070) (lf 9372026969911710318676) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140204310323383) (lf 8781316786604770230280) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 47832447049751) (lf 1135019269370642508) (lf 47832447049751) (lf 47832447049751)) (node (lf 1007679) (lf 7527055302971760164908) (lf 1007679) (lf 1007679)) (node (lf 8523620447) (lf 1130512367516958732) (lf 8523620447) (lf 8523620447)) (node (lf 3211529) (lf 972854491231944716) (lf 3211529) (lf 3211529))) (node (node (lf 303139) (lf 9371720694350722990108) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 8265096203806836424750) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 1130522263792844822) (lf 7047274535) (lf 7047274535)) (node (lf 3293523) (lf 1044916484390289428) (lf 3293523) (lf 3293523)))) (node (node (node (lf 4764803079) (lf 810737553727979550) (lf 972868784883269670) (lf 4764803079)) (node (lf 3154485291) (lf 7822230222052832739358) (lf 3154485291) (lf 3154485291)) (node (lf 12322920488879004368910) (lf 8265060184905422045248) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 7584194665) (lf 108862053908550) (lf 7584194665) (lf 7584194665))) (node (node (lf 11745222795) (lf 1135006070465912884) (lf 1153052362060709992) (lf 11745222795)) (node (lf 8929043885775664726162) (lf 7379508369780556333096) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1777753) (lf 138554572243056) (lf 1777753) (lf 1777753)) (node (lf 2072701) (lf 8781388844198808289288) (lf 2072701) (lf 2072701))) (node (node (lf 188437) (lf 1135024762163740739) (lf 188437) (lf 188437)) (node (lf 2056347) (lf 7527136367765052981292) (lf 2056347) (lf 2056347)) (node (lf 193520556818520) (lf 738675560569667598) (lf 193520556818520) (lf 193520556818520)) (node (lf 3522845) (lf 6124994650483552600078) (lf 3522845) (lf 3522845))) (node (node (lf 99517145063557) (lf 100066027552796) (lf 99517145063557) (lf 99517145063557)) (node (lf 1035945575462789314) (lf 7084369478396991160372) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15503777959) (lf 891802896575283236) (lf 15503777959) (lf 15503777959)) (node (lf 3408225) (lf 738672809508896790) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13356032135) (lf 1080971123556745246) (lf 972886377069330480) (lf 13356032135)) (node (lf 90673421238057828838834188) (lf 8855301933377975222302) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14295916691) (lf 139650862661696) (lf 14295916691) (lf 14295916691)) (node (lf 16577880275) (lf 140754334449752) (lf 16577880275) (lf 16577880275))) (node (node (lf 10134659219) (lf 12886237248) (lf 10134659219) (lf 10134659219)) (node (lf 1098977826827436180) (lf 7822320299542938452008) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123159866671304) (lf 74771354312712) (lf 123159866671304) (lf 123159866671304)) (node (lf 9445881521099734106334) (lf 140746615554056) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1269899) (lf 17046683715) (lf 1269899) (lf 1269899)) (node (lf 16980091061) (lf 8265096202707324796972) (lf 16980091061) (lf 16980091061)) (node (lf 1990885) (lf 698140415546802196) (lf 1990885) (lf 1990885)) (node (lf 3326247) (lf 1153012773601722382) (lf 3326247) (lf 3326247))) (node (node (lf 88859811120685952419553314) (lf 112160655638556) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 5973286981) (lf 8855355988668131672116) (lf 5973286981) (lf 5973286981)) (node (lf 1080992019110461640) (lf 137999849750566) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3195245) (lf 1153030366324899862) (lf 3195245) (lf 3195245)))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 1153049058022850582) (lf 155653)) (node (lf 127005338443943) (lf 116558702215196) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729259970569) (lf 9298113875234985246772) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080992018976014504) (lf 1130531060959739942) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 9740205152082650513412) (lf 1134993975838007326) (lf 118754504278064) (lf 9740205152082650513412)) (node (lf 846771849111306380) (lf 9298059819944828796958) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1744981) (lf 117661166649416) (lf 1744981) (lf 1744981)) (node (lf 68727329415253) (lf 1130537662458789992) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 7748434236364146507923) (lf 1144019866924638272) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7986405415) (lf 9298059825442386935848) (lf 7986405415) (lf 7986405415)) (node (lf 1810643) (lf 972862740790706184) (lf 1810643) (lf 1810643)) (node (lf 141304359002353) (lf 1071931485487398920) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1279055281468424212) (lf 6346391615862070296604) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 4362592303) (lf 8855446056262632734764) (lf 4362592303) (lf 4362592303)) (node (lf 1892547) (lf 1130494775867523092) (lf 1892547) (lf 1892547)) (node (lf 3211569) (lf 1044913185855406094) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1204363) (lf 3539325) (lf 1071946878650023972) (lf 1204363)) (node (lf 3288670247) (lf 7084306415907579953182) (lf 3288670247) (lf 3288670247)) (node (lf 630859) (lf 8265006136212335362102) (lf 630859) (lf 630859)) (node (lf 8523751535) (lf 16845209648) (lf 8523751535) (lf 8523751535))) (node (node (lf 13624500363) (lf 963864884029186092) (lf 140750776483908) (lf 13624500363)) (node (lf 131403384938639) (lf 123155906297886) (lf 131403384938639) (lf 131403384938639)) (node (lf 9003002018649834406036) (lf 9371954907919625748556) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 69826975260759) (lf 7305541231908302716936) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 117110136283269) (lf 954875276826345539) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362526761) (lf 9298122875837170237480) (lf 4362526761) (lf 4362526761)) (node (lf 16980386013) (lf 698140415009931276) (lf 16980386013) (lf 16980386013)) (node (lf 3187075) (lf 6051171644292049518604) (lf 3187075) (lf 3187075))) (node (node (lf 1302685) (lf 7379454319987958022172) (lf 1302685) (lf 1302685)) (node (lf 17114325151) (lf 105564793733166) (lf 17114325151) (lf 17114325151)) (node (lf 7315693605) (lf 140747891441684) (lf 7315693605) (lf 7315693605)) (node (lf 3260741) (lf 1153003977911222292) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9463472261) (lf 954848888547205148) (lf 9002983975657512042532) (lf 9463472261)) (node (lf 92919941079177) (lf 9297933719155262193694) (lf 92919941079177) (lf 92919941079177)) (node (lf 120960038027404) (lf 123157516910646) (lf 120960038027404) (lf 120960038027404)) (node (lf 1080995317913796782) (lf 138004682096708) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 112710479093893) (lf 1080971124630487086) (lf 1153052359779008582) (lf 112710479093893)) (node (lf 11216124826914795126824) (lf 8855211866882985787432) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 119311441649815) (lf 131955757547606) (lf 119311441649815) (lf 119311441649815)) (node (lf 1144050111280234678) (lf 7305586267904576503816) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 100615985488007) (lf 1080980466318344259) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548443) (lf 7527082324569524437036) (lf 1548443) (lf 1548443)) (node (lf 1040479) (lf 85221547278348) (lf 1040479) (lf 1040479)) (node (lf 3244301) (lf 140746884153356) (lf 3244301) (lf 3244301))) (node (node (lf 1368227) (lf 9371729701549977747484) (lf 1368227) (lf 1368227)) (node (lf 46734412128261) (lf 117659421818926) (lf 46734412128261) (lf 46734412128261)) (node (lf 7986798631) (lf 1130534358420930582) (lf 7986798631) (lf 7986798631)) (node (lf 3359063) (lf 9002902902068126203924) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4764917767) (lf 900809546275553310) (lf 8781623047872106397734) (lf 4764917767)) (node (lf 15772016811) (lf 9297969747952281223198) (lf 15772016811) (lf 15772016811)) (node (lf 925769) (lf 9298113881832055013440) (lf 925769) (lf 925769)) (node (lf 140753663541480) (lf 1130538759688732742) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 96217938911367) (lf 12215148598) (lf 96217938911367) (lf 96217938911367)) (node (lf 7852171285) (lf 7527091329569755938856) (lf 7852171285) (lf 7852171285)) (node (lf 6510288981) (lf 138005084799003) (lf 6510288981) (lf 6510288981)) (node (lf 1153060609606975676) (lf 7969741112153366380552) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 172041) (lf 1080987068958376032) (lf 172041) (lf 172041)) (node (lf 4094074909) (lf 7527172396562072010796) (lf 4094074909) (lf 4094074909)) (node (lf 17248821465) (lf 137998239301646) (lf 17248821465) (lf 17248821465)) (node (lf 3522847) (lf 738668407435853838) (lf 3522847) (lf 3522847))) (node (node (lf 125906229436549) (lf 8265006121918684200988) (lf 125906229436549) (lf 125906229436549)) (node (lf 1646665) (lf 7527136372163099492404) (lf 1646665) (lf 1646665)) (node (lf 108807456308923179341512744) (lf 1044925283906158628) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3162467) (lf 891795194289455126) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 155659) (lf 3252619) (lf 747687701318516772) (lf 155659)) (node (lf 127005875364007) (lf 9371909845535072895004) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745161) (lf 9298122882434240004148) (lf 57730333745161) (lf 57730333745161)) (node (lf 15772246187) (lf 1130534359494672422) (lf 15772246187) (lf 15772246187))) (node (node (lf 13490004101) (lf 900827139132686376) (lf 140751984590896) (lf 13490004101)) (node (lf 61026184060967) (lf 112160789856286) (lf 61026184060967) (lf 61026184060967)) (node (lf 64327403610133) (lf 9372026963314640552008) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104664576181) (lf 138004682096748) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1946329093) (lf 954873077803057219) (lf 1946329093) (lf 1946329093)) (node (lf 100617327796375) (lf 8855355982071061905448) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827027) (lf 85221278842888) (lf 1827027) (lf 1827027)) (node (lf 141304358904001) (lf 891787500258377736) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 14832345237) (lf 7379409283991684235292) (lf 14832345237) (lf 14832345237)) (node (lf 8523341879) (lf 131952938975276) (lf 8523341879) (lf 8523341879)) (node (lf 1925283) (lf 85222083821588) (lf 1925283) (lf 1925283)) (node (lf 3359035) (lf 7969885230639977381902) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597587) (lf 3506559) (lf 972867685371641892) (lf 1597587)) (node (lf 7046766631) (lf 92369580261406) (lf 7046766631) (lf 7046766631)) (node (lf 15772246155) (lf 8265060179407863906358) (lf 15772246155) (lf 15772246155)) (node (lf 69826438324271) (lf 17181925424) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 24740957888517) (lf 1080971124496269356) (lf 140751984590916) (lf 24740957888517)) (node (lf 1071961176664260750) (lf 9298239963929923944478) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1761367) (lf 138552156323916) (lf 1761367) (lf 1761367)) (node (lf 69826975162423) (lf 1152999579059339272) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 954862087049461892) (lf 1008918477656555596) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 532533) (lf 9371954888128416448552) (lf 532533) (lf 532533)) (node (lf 14832803997) (lf 747682759690207244) (lf 14832803997) (lf 14832803997)) (node (lf 3326211) (lf 1153003977374351372) (lf 3326211) (lf 3326211))) (node (node (lf 1843359) (lf 9371702679952213475356) (lf 1843359) (lf 1843359)) (node (lf 17248559295) (lf 8855337970971087274030) (lf 17248559295) (lf 17248559295)) (node (lf 16443580645) (lf 1130494776001740822) (lf 16443580645) (lf 16443580645)) (node (lf 3211591) (lf 747678906567671828) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074117765) (lf 1080949679992627228) (lf 891803990382477350) (lf 11074117765)) (node (lf 92919873962120) (lf 8855220868584682405918) (lf 92919873962120) (lf 92919873962120)) (node (lf 614415) (lf 9298239977124063477814) (lf 614415) (lf 614415)) (node (lf 1974385) (lf 17181139012) (lf 1974385) (lf 1974385))) (node (node (lf 1171471) (lf 918833285130780707) (lf 1071975465952837720) (lf 1171471)) (node (lf 1466419) (lf 6715398561528040243240) (lf 1466419) (lf 1466419)) (node (lf 135804116066455) (lf 139652339056726) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056315) (lf 6125057697579801018376) (lf 2056315) (lf 2056315))) (node (node (lf 819742003734659206) (lf 14228676692) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564827) (lf 9297969755648862617644) (lf 1564827) (lf 1564827)) (node (lf 17114603743) (lf 1098963530625744908) (lf 17114603743) (lf 17114603743)) (node (lf 3326231) (lf 1153030365653811212) (lf 3326231) (lf 3326231))) (node (node (lf 29140078370853) (lf 8855247889082935050268) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115941660810297348) (lf 9298167915131978907694) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257863) (lf 747687708499165220) (lf 15638257863) (lf 15638257863)) (node (lf 3359067) (lf 1153040261795479572) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11208302727) (lf 918841536971112478) (lf 1153052357631524902) (lf 11208302727)) (node (lf 59926403964941) (lf 7822239229252087496734) (lf 59926403964941) (lf 59926403964941)) (node (lf 7584096329) (lf 117660629778496) (lf 7584096329) (lf 7584096329)) (node (lf 17181843688) (lf 138003205685336) (lf 17181843688) (lf 17181843688))) (node (node (lf 1171593) (lf 1135014320695902262) (lf 1171593) (lf 1171593)) (node (lf 134702322573461) (lf 9297978760649094119464) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311441764553) (lf 698139315229851656) (lf 119311441764553) (lf 119311441764553)) (node (lf 2089087) (lf 1153012773199069192) (lf 2089087) (lf 2089087))) (node (node (lf 1261056275651919880) (lf 16107044931) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 8389107741) (lf 9371846803936382615596) (lf 8389107741) (lf 8389107741)) (node (lf 827459) (lf 85221681496078) (lf 827459) (lf 827459)) (node (lf 3309861) (lf 8560027918612425900046) (lf 3309861) (lf 3309861))) (node (node (lf 8412526037914533249156) (lf 109961632350236) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 40136939708425) (lf 7822320306140008218676) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789404873) (lf 1071946881670430756) (lf 132506789404873) (lf 132506789404873)) (node (lf 3342691) (lf 1107967979624464406) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 747687705345048612) (lf 1138821)) (node (lf 8486285992611741450374) (lf 9372026939125384740892) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128107668906121) (lf 9298167918430513791028) (lf 128107668906121) (lf 128107668906121)) (node (lf 68727060930637) (lf 10402431024) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1138699) (lf 11274838056) (lf 130849266565168) (lf 1138699)) (node (lf 61026049777679) (lf 116558836432926) (lf 61026049777679) (lf 61026049777679)) (node (lf 12544308436063486623764) (lf 8855392030659290234956) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 139104664330421) (lf 135248185573484) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 29139004465157) (lf 13422362659) (lf 29139004465157) (lf 29139004465157)) (node (lf 855784546461073558) (lf 7896161319033439420456) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1728715) (lf 1130537656016338952) (lf 1728715) (lf 1728715)) (node (lf 141304224555201) (lf 8560262102494514708488) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 10551960965571011592206) (lf 8264852999531353325596) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575607) (lf 9372080991117006307372) (lf 12953575607) (lf 12953575607)) (node (lf 8929278100447367282850) (lf 972862741596012564) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375425) (lf 8781623034677966864398) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483101701) (lf 756694358065217564) (lf 8560181053094384680996) (lf 2483101701)) (node (lf 57727649128485) (lf 7084324430306089467934) (lf 57727649128485) (lf 57727649128485)) (node (lf 5167996941) (lf 8855392018564662329398) (lf 5167996941) (lf 5167996941)) (node (lf 132507192090799) (lf 118753161936923) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11610988683) (lf 1144021519279570988) (lf 17180753988) (lf 11610988683)) (node (lf 62125695688749) (lf 6420241649148895789096) (lf 62125695688749) (lf 62125695688749)) (node (lf 65426781003799) (lf 123159530176596) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204310421687) (lf 7305577260705321746440) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 3691241495) (lf 13690830915) (lf 3691241495) (lf 3691241495)) (node (lf 499739) (lf 138549740404776) (lf 499739) (lf 499739)) (node (lf 1826911) (lf 85221546950668) (lf 1826911) (lf 1826911)) (node (lf 3514795) (lf 1153011673955860492) (lf 3514795) (lf 3514795))) (node (node (lf 15101075613) (lf 8264916049926136627228) (lf 15101075613) (lf 15101075613)) (node (lf 581699) (lf 112161863598126) (lf 581699) (lf 581699)) (node (lf 7449944167) (lf 85222218039318) (lf 7449944167) (lf 7449944167)) (node (lf 3211601) (lf 140747420860436) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1006706695) (lf 13087506460) (lf 1107976775717486630) (lf 1006706695)) (node (lf 127554691580040) (lf 7084360459103108497438) (lf 127554691580040) (lf 127554691580040)) (node (lf 909327) (lf 109964048269376) (lf 909327) (lf 909327)) (node (lf 7584211049) (lf 1130522267014070342) (lf 7584211049) (lf 7584211049))) (node (node (lf 3154370575) (lf 12080930868) (lf 1071984262045859944) (lf 3154370575)) (node (lf 16308936883) (lf 95668786282536) (lf 16308936883) (lf 16308936883)) (node (lf 9076770979996205891734) (lf 138553498501216) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2089211) (lf 7969732104954111623176) (lf 2089211) (lf 2089211))) (node (node (lf 963870386419851398) (lf 1080981571400237142) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 2056371) (lf 100067101294636) (lf 2056371) (lf 2056371)) (node (lf 17114587295) (lf 140754333827084) (lf 17114587295) (lf 17114587295)) (node (lf 3440925) (lf 6051198666989325418510) (lf 3440925) (lf 3440925))) (node (node (lf 99517413531813) (lf 7379517370382741323804) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217821732469624815622) (lf 138550143057966) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911015) (lf 90170355908644) (lf 16040911015) (lf 16040911015)) (node (lf 3539291) (lf 140747421351956) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13355835527) (lf 963877533244899358) (lf 7248314416) (lf 13355835527)) (node (lf 59926403915789) (lf 9297978755151535980574) (lf 59926403915789) (lf 59926403915789)) (node (lf 102158438002440724053245970) (lf 131954281152576) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986896979) (lf 140751984590875) (lf 7986896979) (lf 7986896979))) (node (node (lf 1543675923) (lf 963877535526600768) (lf 1543675923) (lf 1543675923)) (node (lf 846776247694688404) (lf 105564391079976) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 123159866687700) (lf 1130494775062216712) (lf 123159866687700) (lf 123159866687700)) (node (lf 115457101795695841518534718) (lf 1044909887320358920) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1286299) (lf 16912449603) (lf 1286299) (lf 1286299)) (node (lf 16980123837) (lf 112161729380396) (lf 16980123837) (lf 16980123837)) (node (lf 106994141370981130044981282) (lf 1130537656418992142) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227943) (lf 9076536752677232869390) (lf 3227943) (lf 3227943))) (node (node (lf 30239724199943) (lf 7896125283639350624284) (lf 30239724199943) (lf 30239724199943)) (node (lf 57730333745223) (lf 7822338320538517733428) (lf 57730333745223) (lf 57730333745223)) (node (lf 132506789388457) (lf 140748495478820) (lf 132506789388457) (lf 132506789388457)) (node (lf 3309929) (lf 82470620397590) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 891802890870849572) (lf 1138823)) (node (lf 26940786663461) (lf 6346436652957855711262) (lf 26940786663461) (lf 26940786663461)) (node (lf 1044953874296258696) (lf 138550545711156) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 68726792233005) (lf 138003205521456) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11476770955) (lf 864785697394393132) (lf 972886377069330500) (lf 11476770955)) (node (lf 91277957943849737030778894) (lf 117658348077086) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 134704738771093) (lf 9371909871923351961676) (lf 134704738771093) (lf 134704738771093)) (node (lf 1135041812513849524) (lf 1130538762373087342) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 117110136283283) (lf 1135017070347386952) (lf 117110136283283) (lf 117110136283283)) (node (lf 1107989974220062870) (lf 9298113868637915480104) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1663131) (lf 698136016963354636) (lf 1663131) (lf 1663131)) (node (lf 1157564759124213952) (lf 8781695088973470040072) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 10671546511) (lf 9371657643955939688476) (lf 10671546511) (lf 10671546511)) (node (lf 12819292319) (lf 7896026214343152943150) (lf 12819292319) (lf 12819292319)) (node (lf 7047258181) (lf 85222084149268) (lf 7047258181) (lf 7047258181)) (node (lf 3547567) (lf 1153052356020912142) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 878307490923020316) (lf 1153030367264423972) (lf 4630618117)) (node (lf 3288670217) (lf 7895981169550786134046) (lf 3288670217) (lf 3288670217)) (node (lf 59928551661581) (lf 8265105215404137693238) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203773485231) (lf 138004279394372) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 13758472325) (lf 900827139535339566) (lf 1153040265150922822) (lf 13758472325)) (node (lf 35737416605737) (lf 7527046293573482151976) (lf 35737416605737) (lf 35737416605737)) (node (lf 103367511432038939215151126) (lf 138552693194836) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204310192311) (lf 9002677715489687502856) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 84023517546408279781031942) (lf 1144026463994478659) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 94905178124558540946620442) (lf 7895990184446622285868) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510338079) (lf 972862741059141644) (lf 6510338079) (lf 6510338079)) (node (lf 3227913) (lf 140746883989516) (lf 3227913) (lf 3227913))) (node (node (lf 319523) (lf 6715398554930970476572) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 8855392014166615818286) (lf 1663171) (lf 1663171)) (node (lf 7986864231) (lf 1044920335768289302) (lf 7986864231) (lf 7986864231)) (node (lf 3342675) (lf 81371108769812) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1543626759) (lf 810734798842003486) (lf 1044926379994939430) (lf 1543626759)) (node (lf 11745468587) (lf 7896017198347805163550) (lf 11745468587) (lf 11745468587)) (node (lf 630857) (lf 112163071557696) (lf 630857) (lf 630857)) (node (lf 62129722695729) (lf 138001997725766) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10671480967) (lf 1144013269854871604) (lf 1108016358136594540) (lf 10671480967)) (node (lf 1482805) (lf 8264952085320225423400) (lf 1482805) (lf 1482805)) (node (lf 53332287348821) (lf 139654083887216) (lf 53332287348821) (lf 53332287348821)) (node (lf 14020088513050675347516) (lf 1153011673687425032) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5972877333) (lf 1135024766928781398) (lf 5972877333) (lf 5972877333)) (node (lf 9224227824150015983770) (lf 7896071249239915102252) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321433) (lf 1130493675953225742) (lf 15101321433) (lf 15101321433)) (node (lf 3359007) (lf 675618012652552206) (lf 3359007) (lf 3359007))) (node (node (lf 125906229469349) (lf 9297978754052024352796) (lf 125906229469349) (lf 125906229469349)) (node (lf 963880284776317062) (lf 7527091336166825705524) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1908841) (lf 891802894427799588) (lf 1908841) (lf 1908841)) (node (lf 3440993) (lf 747680004737122326) (lf 3440993) (lf 3440993)))) (node (node (node (lf 7305658333200028598407) (lf 10603487262) (lf 108858899480624) (lf 7305658333200028598407)) (node (lf 846771849111306380) (lf 105563719991326) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16309215443) (lf 7822338331533634011208) (lf 16309215443) (lf 16309215443)) (node (lf 16577880243) (lf 127553751580776) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013707411) (lf 12885450816) (lf 12013707411) (lf 12013707411)) (node (lf 9002857884217955877012) (lf 7896107275837910876200) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778323) (lf 85221278515208) (lf 778323) (lf 778323)) (node (lf 9445881521099734106302) (lf 891787497708224520) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1286173) (lf 17047249022) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 116559775957036) (lf 12684992669) (lf 12684992669)) (node (lf 1876163) (lf 1130485979774369812) (lf 1876163) (lf 1876163)) (node (lf 3457325) (lf 972855590743572494) (lf 3457325) (lf 3457325))) (node (node (lf 88859811084653856798556166) (lf 9298077833243826683932) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047028805) (lf 112162266251316) (lf 7047028805) (lf 7047028805)) (node (lf 1080992019110461608) (lf 91269867536422) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3244397) (lf 8560262110191096102934) (lf 3244397) (lf 3244397)))))) (node (node (node (node (node (lf 548869) (lf 3178869) (lf 1071939182069121046) (lf 548869)) (node (lf 100616656707719) (lf 9371900838335818137628) (lf 100616656707719) (lf 100616656707719)) (node (lf 7047159881) (lf 9371900851529957670964) (lf 7047159881) (lf 7047159881)) (node (lf 7449976939) (lf 91269867864102) (lf 7449976939) (lf 7449976939))) (node (node (lf 11342520455) (lf 1144001175226966046) (lf 1071975465952673840) (lf 11342520455)) (node (lf 103365704188044) (lf 9371846796239801221150) (lf 103365704188044) (lf 103365704188044)) (node (lf 46734814781461) (lf 8855446071655795523656) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727329169461) (lf 1130538761970434152) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1220629) (lf 1144021520621748288) (lf 1220629) (lf 1220629)) (node (lf 7986405399) (lf 9371846801737359360040) (lf 7986405399) (lf 7986405399)) (node (lf 1810635) (lf 1130522262853320712) (lf 1810635) (lf 1810635)) (node (lf 141304359002337) (lf 140746615717896) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1279055281468424204) (lf 6420178592157042720796) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 4362592287) (lf 123156845821996) (lf 4362592287) (lf 4362592287)) (node (lf 1892515) (lf 85222083657748) (lf 1892515) (lf 1892515)) (node (lf 3244337) (lf 78072573886478) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335435) (lf 3359103) (lf 1107975676205858852) (lf 1335435)) (node (lf 26940786663433) (lf 7379454321087469649950) (lf 26940786663433) (lf 26940786663433)) (node (lf 5167996939) (lf 105565330604086) (lf 5167996939) (lf 5167996939)) (node (lf 69826572574767) (lf 138004682096688) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7453250302387237781643) (lf 1008900880973791267) (lf 1044953867785797700) (lf 7453250302387237781643)) (node (lf 855780147877691534) (lf 9298167906335885885470) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1098997070630109332) (lf 131955086458956) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 69826975260727) (lf 639585918440816648) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 810733704834072708) (lf 954875284275494988) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 532535) (lf 8855446054063609479208) (lf 532535) (lf 532535)) (node (lf 15101304989) (lf 1130485979237498892) (lf 15101304989) (lf 15101304989)) (node (lf 3195139) (lf 1152999579327774732) (lf 3195139) (lf 3195139))) (node (node (lf 12953313437) (lf 8264898035527627112476) (lf 12953313437) (lf 12953313437)) (node (lf 9371810785588483047582) (lf 9371810776238875213870) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7852564549) (lf 140754333892628) (lf 7852564549) (lf 7852564549)) (node (lf 3293509) (lf 738671705970737172) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10000343173) (lf 963856087936163868) (lf 8781695104366632828964) (lf 10000343173)) (node (lf 128104447402149) (lf 6641611579735509680158) (lf 128104447402149) (lf 128104447402149)) (node (lf 120960038027404) (lf 9298167919530025418806) (lf 120960038027404) (lf 120960038027404)) (node (lf 1144046262788374702) (lf 138005084799044) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 112711552835717) (lf 11678277678) (lf 1153056757825585222) (lf 112711552835717)) (node (lf 11216124835161333678124) (lf 94569274638376) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 135804250415255) (lf 9298239994716249522262) (lf 135804250415255) (lf 135804250415255)) (node (lf 1112522164304265398) (lf 7969669054559328321544) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 118208171532423) (lf 1080980471888609364) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056381) (lf 8264952087519248678956) (lf 2056381) (lf 2056381)) (node (lf 778271) (lf 137998105411596) (lf 778271) (lf 778271)) (node (lf 3293453) (lf 7969885229540465754124) (lf 3293453) (lf 3293453))) (node (node (lf 1400995) (lf 7084360458003596869660) (lf 1400995) (lf 1400995)) (node (lf 97926681115943860034904130) (lf 9371909855430677545006) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6912794663) (lf 1130537656955863062) (lf 6912794663) (lf 6912794663)) (node (lf 3408215) (lf 1153030366190682132) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4765048839) (lf 900806791725080606) (lf 9002983976757023670310) (lf 4765048839)) (node (lf 15771984011) (lf 9371756724247253647390) (lf 15771984011) (lf 15771984011)) (node (lf 925793) (lf 9371900858127027437632) (lf 925793) (lf 925793)) (node (lf 16175186152) (lf 140750777180230) (lf 16175186152) (lf 16175186152))) (node (node (lf 783713206178758790) (lf 12214362166) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64324987297813) (lf 7896026211044618059816) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973385289) (lf 698134917183275016) (lf 5973385289) (lf 5973385289)) (node (lf 9445872513900345000124) (lf 8560036922513145774088) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 5972860937) (lf 15033720928) (lf 5972860937) (lf 5972860937)) (node (lf 8389107765) (lf 7822320301741961707564) (lf 8389107765) (lf 8389107765)) (node (lf 1153045214564942040) (lf 1130512367651176462) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3178789) (lf 738668408778031118) (lf 3178789) (lf 3178789))) (node (node (lf 6641602578041397330052) (lf 8855301932278463594524) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4899528773) (lf 8265006135112823734324) (lf 4899528773) (lf 4899528773)) (node (lf 13282128667113555558440) (lf 1130531060825522212) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3195235) (lf 972859988790083606) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 548883) (lf 3277175) (lf 7305658340891777351716) (lf 548883)) (node (lf 127005338427527) (lf 8855446047466539712540) (lf 127005338427527) (lf 127005338427527)) (node (lf 128107668906183) (lf 9371909858729212428340) (lf 128107668906183) (lf 128107668906183)) (node (lf 1126030764498567338) (lf 1130537658029604902) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 110512261111941) (lf 954870334661230632) (lf 127550597431344) (lf 110512261111941)) (node (lf 61026184060943) (lf 9298077834343338311710) (lf 61026184060943) (lf 61026184060943)) (node (lf 64327135043605) (lf 138551887888456) (lf 64327135043605) (lf 64327135043605)) (node (lf 134706483601589) (lf 138005084799084) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 3557007381) (lf 963880277192015939) (lf 3557007381) (lf 3557007381)) (node (lf 135801968418967) (lf 112161460944936) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827019) (lf 137997836976136) (lf 1827019) (lf 1827019)) (node (lf 141304358772929) (lf 8781541966586139164680) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 8117414155484147122316) (lf 7526983236581629083676) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228243487) (lf 9298239971626505338924) (lf 4228243487) (lf 4228243487)) (node (lf 1990851) (lf 137998641954836) (lf 1990851) (lf 1990851)) (node (lf 3391803) (lf 8560181040999756775438) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 3539327) (lf 1044925280483311652) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 9297915704756752678942) (lf 57727112241161) (lf 57727112241161)) (node (lf 1053954476615417994) (lf 8855355989767643299894) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 69826438291503) (lf 108856349327387) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 42334217805837) (lf 11543085091) (lf 1071984262045827140) (lf 42334217805837)) (node (lf 1071961176664227982) (lf 9372026940224896368670) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426915254343) (lf 139651667968076) (lf 65426915254343) (lf 65426915254343)) (node (lf 69826975031351) (lf 5534689829625983565832) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 954862087519248516) (lf 1008918479804039244) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 434217) (lf 131952670539816) (lf 434217) (lf 434217)) (node (lf 16980353229) (lf 1130494775330652172) (lf 16980353229) (lf 16980353229)) (node (lf 3350935) (lf 738667307924226060) (lf 3350935) (lf 3350935))) (node (node (lf 15101075615) (lf 6715389547731715719196) (lf 15101075615) (lf 15101075615)) (node (lf 17248559293) (lf 109962840309806) (lf 17248559293) (lf 17248559293)) (node (lf 15638241445) (lf 85222217875478) (lf 15638241445) (lf 15638241445)) (node (lf 3293511) (lf 81368424251412) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074183301) (lf 1080971123422527516) (lf 972868784883105830) (lf 11074183301)) (node (lf 127554691580068) (lf 95668115193886) (lf 127554691580068) (lf 127554691580068)) (node (lf 909383) (lf 138550679928886) (lf 909383) (lf 909383)) (node (lf 62129856946281) (lf 17180876868) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 25840603750411) (lf 918833285130903604) (lf 1108004263508672600) (lf 25840603750411)) (node (lf 92487031301390908245950482) (lf 7084333443002902364200) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076798002144061571270) (lf 131956428636256) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1024123) (lf 738665108900970504) (lf 1024123) (lf 1024123))) (node (node (lf 963857191810515078) (lf 1144030862041055299) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 2056383) (lf 7822239236948668891180) (lf 2056383) (lf 2056383)) (node (lf 15101321375) (lf 1130537656284774412) (lf 15101321375) (lf 15101321375)) (node (lf 3424537) (lf 972854492574449676) (lf 3424537) (lf 3424537))) (node (node (lf 88255274378863047984037892) (lf 98966515908636) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115943859833552900) (lf 9371954891426951331886) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257831) (lf 1130494776941264932) (lf 15638257831) (lf 15638257831)) (node (lf 3391835) (lf 9003056024455457079316) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13355786375) (lf 954849988058832926) (lf 108856349327408) (lf 13355786375)) (node (lf 26941055082509) (lf 8264961087021922041886) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513271053890715720) (lf 9371909865326282195008) (lf 1513271053890715720) (lf 1513271053890715720)) (node (lf 1990771) (lf 1071975466825269336) (lf 1990771) (lf 1990771))) (node (node (lf 1155209) (lf 1144014369366499382) (lf 1155209) (lf 1155209)) (node (lf 103915996881045) (lf 7379562412976084877352) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709622509769) (lf 738675560167014408) (lf 123709622509769) (lf 123709622509769)) (node (lf 14093884496544902529118) (lf 74771354484744) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1269787) (lf 16107724912) (lf 1269787) (lf 1269787)) (node (lf 12953559221) (lf 7822338316140471222316) (lf 12953559221) (lf 12953559221)) (node (lf 876647) (lf 137998239629326) (lf 876647) (lf 876647)) (node (lf 3326245) (lf 738668411462385678) (lf 3326245) (lf 3326245))) (node (node (lf 8412526040113556504708) (lf 9298059818845317169180) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973286983) (lf 109963242962996) (lf 5973286983) (lf 5973286983)) (node (lf 132506789404841) (lf 1130534359360454692) (lf 132506789404841) (lf 132506789404841)) (node (lf 3178857) (lf 140747555078166) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 8781397866791225835556) (lf 1204357)) (node (lf 8486322021408760414342) (lf 138548935098396) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 127557845983430) (lf 9371954894725486215220) (lf 127557845983430) (lf 127557845983430)) (node (lf 68727060930605) (lf 16844881968) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1006739467) (lf 13087604776) (lf 135247849947184) (lf 1006739467)) (node (lf 91276186993368266130636814) (lf 9298113863140357341214) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 134704738771155) (lf 116561923440716) (lf 134704738771155) (lf 134704738771155)) (node (lf 134705544077493) (lf 138005219033196) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 46732801187861) (lf 13423108168) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107989974220161190) (lf 8265096200508301541416) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2056403) (lf 1130538755527983112) (lf 2056403) (lf 2056403)) (node (lf 141303419248833) (lf 972852293551194120) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 10551960982613777399830) (lf 8855148809891132719132) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575599) (lf 7527082325669036064814) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 1130522263658627092) (lf 1876069) (lf 1876069)) (node (lf 3408193) (lf 1153040261392826382) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630585349) (lf 774708756574732316) (lf 891802893421166628) (lf 4630585349)) (node (lf 2751766537) (lf 7379472335485979164702) (lf 2751766537) (lf 2751766537)) (node (lf 7315497029) (lf 116560447045686) (lf 7315497029) (lf 7315497029)) (node (lf 140203907735783) (lf 118757658394692) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 13758472331) (lf 878307492130979886) (lf 8560262136579375169606) (lf 13758472331)) (node (lf 35737416622121) (lf 6641602578033813061672) (lf 35737416622121) (lf 35737416622121)) (node (lf 65426780905495) (lf 131955623329876) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805995245751) (lf 7969660047360073564168) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 5838725143) (lf 13691805772) (lf 5838725143) (lf 5838725143)) (node (lf 516139) (lf 139649252048936) (lf 516139) (lf 516139)) (node (lf 6510338135) (lf 137998105083916) (lf 6510338135) (lf 6510338135)) (node (lf 3547567) (lf 76970377740300) (lf 3547567) (lf 3547567))) (node (node (lf 1843393) (lf 94568469331996) (lf 1843393) (lf 1843393)) (node (lf 614467) (lf 9298077843139431333934) (lf 614467) (lf 614467)) (node (lf 7986815079) (lf 137998776172566) (lf 7986815079) (lf 7986815079)) (node (lf 3244369) (lf 891794094777991188) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1543577607) (lf 1144000075715338268) (lf 140748628820006) (lf 1543577607)) (node (lf 127554691563656) (lf 7379508364282998194206) (lf 127554691563656) (lf 127554691563656)) (node (lf 7449698319) (lf 9371846814931498893376) (lf 7449698319) (lf 7449698319)) (node (lf 62129856913457) (lf 1044943975603830854) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9961448981879698046982) (lf 12080144436) (lf 1108013059601694824) (lf 9961448981879698046982)) (node (lf 12282388627) (lf 6715425583125804515368) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061472918) (lf 139653010145376) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056435) (lf 8560027915313891016712) (lf 2056435) (lf 2056435))) (node (node (lf 7896026205551422750854) (lf 14362001475) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1400987) (lf 9297978762848117375020) (lf 1400987) (lf 1400987)) (node (lf 1144037465621446814) (lf 1130484879860072462) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3473693) (lf 1153002877996924942) (lf 3473693) (lf 3473693))) (node (node (lf 95119098552453) (lf 7527091322972686172188) (lf 95119098552453) (lf 95119098552453)) (node (lf 127008023060679) (lf 139649654702126) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781959) (lf 137999715696676) (lf 16577781959) (lf 16577781959)) (node (lf 3318163) (lf 738672805482364950) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208417415) (lf 1008893184392585246) (lf 130849266237488) (lf 11208417415)) (node (lf 90673421238059478307651620) (lf 7527136360068471586846) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430150867) (lf 9372026958916594040896) (lf 14430150867) (lf 14430150867)) (node (lf 16577896691) (lf 140751985139800) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422724115) (lf 1080971125838446656) (lf 3422724115) (lf 3422724115)) (node (lf 1098981675319574692) (lf 9371810772940340330536) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 119311374647496) (lf 85221278351368) (lf 119311374647496) (lf 119311374647496)) (node (lf 141304358953199) (lf 74774038839304) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1302683) (lf 16913031292) (lf 1302683) (lf 1302683)) (node (lf 12685058221) (lf 9298077842039919706156) (lf 12685058221) (lf 12685058221)) (node (lf 1892581) (lf 1130538755930636302) (lf 1892581) (lf 1892581)) (node (lf 3260711) (lf 1153011674090078222) (lf 3260711) (lf 3260711))) (node (node (lf 56628540203047) (lf 8265060165114212745244) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166964745) (lf 7896125296833490157620) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108474212521) (lf 140754334023716) (lf 128108474212521) (lf 128108474212521)) (node (lf 3342697) (lf 140747555242006) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1204359) (lf 3441021) (lf 972867685371478052) (lf 1204359)) (node (lf 2751782949) (lf 6420223629252828135454) (lf 2751782949) (lf 2751782949)) (node (lf 1044953874296258696) (lf 139650057355316) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 110016824881924623630630988) (lf 127553751547952) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 13624254603) (lf 878307491996762156) (lf 1044943972181000260) (lf 13624254603)) (node (lf 96218744414351) (lf 9298122870339612098590) (lf 96218744414351) (lf 96218744414351)) (node (lf 134705007206549) (lf 8855446073854818779212) (lf 134705007206549) (lf 134705007206549)) (node (lf 1103514964915290292) (lf 140754334629998) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 99516339626117) (lf 1144024267454660680) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653868811560468630) (lf 8265105207707556298792) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956932425629850) (lf 1130481581190922252) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1157564758318907584) (lf 1153049057083326472) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 12819095703) (lf 6420223628153316507676) (lf 12819095703) (lf 12819095703)) (node (lf 17114325175) (lf 8264961095818015064110) (lf 17114325175) (lf 17114325175)) (node (lf 7047258149) (lf 137998642282516) (lf 7047258149) (lf 7047258149)) (node (lf 3178821) (lf 675621311187435540) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483200005) (lf 900805692213452828) (lf 8560262117887677497380) (lf 2483200005)) (node (lf 7046832169) (lf 8264916051025648255006) (lf 7046832169) (lf 7046832169)) (node (lf 14765629642) (lf 8855401025763917086774) (lf 14765629642) (lf 14765629642)) (node (lf 140203773452463) (lf 10402758724) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11611119757) (lf 918841538044854318) (lf 1153049061244076102) (lf 11611119757)) (node (lf 62125695672361) (lf 7822194198753371848744) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311441748167) (lf 139652204838996) (lf 119311441748167) (lf 119311441748167)) (node (lf 135805189939383) (lf 1153002877594271752) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 100615985488019) (lf 1144026468625399884) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564861) (lf 8264925065921484406828) (lf 1564861) (lf 1564861)) (node (lf 778327) (lf 1130522263121756172) (lf 778327) (lf 778327)) (node (lf 3293449) (lf 891789696731480076) (lf 3293449) (lf 3293449))) (node (node (lf 352291) (lf 7527055294175667142684) (lf 352291) (lf 352291)) (node (lf 1728707) (lf 116559910174766) (lf 1728707) (lf 1728707)) (node (lf 7449927751) (lf 1130531059885998102) (lf 7449927751) (lf 7449927751)) (node (lf 3391829) (lf 1098959680724041748) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2617368583) (lf 819741998096760862) (lf 7969885243834116915238) (lf 2617368583)) (node (lf 11611234443) (lf 8264952079822667284510) (lf 11611234443) (lf 11611234443)) (node (lf 794701) (lf 9371864829330008408128) (lf 794701) (lf 794701)) (node (lf 7584194609) (lf 1071965573368102982) (lf 7584194609) (lf 7584194609))) (node (node (lf 11745222791) (lf 900827140072210486) (lf 1108019656671527020) (lf 11745222791)) (node (lf 64324987412517) (lf 98967321215016) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973401685) (lf 139654889193596) (lf 5973401685) (lf 5973401685)) (node (lf 1711436586065756220) (lf 747672308155727880) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 188425) (lf 1144031961552699459) (lf 188425) (lf 188425)) (node (lf 4362575917) (lf 8265006130714777223212) (lf 4362575917) (lf 4362575917)) (node (lf 17248821471) (lf 747682759824424974) (lf 17248821471) (lf 17248821471)) (node (lf 3408159) (lf 8781325797102559870990) (lf 3408159) (lf 3408159))) (node (node (lf 125905424130181) (lf 9371765730346996776988) (lf 125905424130181) (lf 125905424130181)) (node (lf 1035937878814244998) (lf 7896026217641687826484) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 62129453998121) (lf 1130512369127571492) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490145) (lf 747680006079299606) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1122313) (lf 10940039198) (lf 1107994367903711280) (lf 1122313)) (node (lf 103365704237220) (lf 7822320294045380313118) (lf 103365704237220) (lf 103365704237220)) (node (lf 14430134419) (lf 8855355999663247949896) (lf 14430134419) (lf 14430134419)) (node (lf 16309182643) (lf 138004279427176) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161191059) (lf 13087801408) (lf 14161191059) (lf 14161191059)) (node (lf 1098981675319459988) (lf 8265042157312772997160) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 680011) (lf 137997836648456) (lf 680011) (lf 680011)) (node (lf 9445881521099733975230) (lf 972852292208853000) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 33537050976269) (lf 1144052852273938499) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980091053) (lf 9298113870836938735660) (lf 16980091053) (lf 16980091053)) (node (lf 1876131) (lf 738675560972320788) (lf 1876131) (lf 1876131)) (node (lf 3359023) (lf 140747018207246) (lf 3359023) (lf 3359023))) (node (node (lf 88859811120682653817520134) (lf 9371864809538799108124) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4899512329) (lf 9298077846437966217268) (lf 4899512329) (lf 4899512329)) (node (lf 8855486620552901755048) (lf 137999849914406) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3309933) (lf 972859990132588566) (lf 3309933) (lf 3309933)))))) (node (node (node (node (node (lf 90119) (lf 3277173) (lf 1107967979624955926) (lf 90119)) (node (lf 127005875314855) (lf 8855401011470265925660) (lf 127005875314855) (lf 127005875314855)) (node (lf 5973286921) (lf 8265105214304626065460) (lf 5973286921) (lf 5973286921)) (node (lf 16040943819) (lf 137999850242086) (lf 16040943819) (lf 16040943819))) (node (node (lf 13490004103) (lf 1144021518340046878) (lf 1098997064119550000) (lf 13490004103)) (node (lf 1433647) (lf 7896125284738862252062) (lf 1433647) (lf 1433647)) (node (lf 64327403610181) (lf 123158724870216) (lf 64327403610181) (lf 64327403610181)) (node (lf 13724904574675183108148) (lf 140754334580840) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1946329107) (lf 918844280247222339) (lf 1946329107) (lf 1946329107)) (node (lf 65424633258007) (lf 7896125290236420390952) (lf 65424633258007) (lf 65424633258007)) (node (lf 2056413) (lf 1044920334828765192) (lf 2056413) (lf 2056413)) (node (lf 141304359002305) (lf 7969885227341442498568) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 10537312397) (lf 6641539521041959993372) (lf 10537312397) (lf 10537312397)) (node (lf 8523358271) (lf 9298167914032467279916) (lf 8523358271) (lf 8523358271)) (node (lf 1990891) (lf 137998641790996) (lf 1990891) (lf 1990891)) (node (lf 3326257) (lf 1071934784022282254) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1597579) (lf 3383707) (lf 140748494602276) (lf 1597579)) (node (lf 57727649128487) (lf 7527028273677414498334) (lf 57727649128487) (lf 57727649128487)) (node (lf 15772262603) (lf 109963377180726) (lf 15772262603) (lf 15772262603)) (node (lf 7584210991) (lf 138005084799024) (lf 7584210991) (lf 7584210991))) (node (node (lf 1155085) (lf 1008900885470511148) (lf 118754504278084) (lf 1155085)) (node (lf 1071961176664260774) (lf 9371954882630858309662) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1098999269653364884) (lf 9298239989218691383372) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 65428660084791) (lf 7305550239107557474312) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 954848892909928580) (lf 963882476215304259) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 450601) (lf 123156577386536) (lf 450601) (lf 450601)) (node (lf 14832804045) (lf 738675560435449868) (lf 14832804045) (lf 14832804045)) (node (lf 3219847) (lf 666609715228344332) (lf 3219847) (lf 3219847))) (node (node (lf 15100797085) (lf 8855193845887406506012) (lf 15100797085) (lf 15100797085)) (node (lf 1581121) (lf 7822320302841473335342) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 738675561106538518) (lf 7852564517) (lf 7852564517)) (node (lf 3342661) (lf 7305649324896429572116) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074084997) (lf 963877533110681628) (lf 1153049058962374692) (lf 11074084997)) (node (lf 128104447402121) (lf 7527055295275178770462) (lf 128104447402121) (lf 128104447402121)) (node (lf 14765629580) (lf 9371954895824997842998) (lf 14765629580) (lf 14765629580)) (node (lf 1144046262788341934) (lf 138005219033156) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 112711552966797) (lf 1144021519413788718) (lf 8781695132953935151192) (lf 112711552966797)) (node (lf 11216124835161333678120) (lf 9297933724652820332584) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 118211661586583) (lf 9372026971011221946454) (lf 118211661586583) (lf 118211661586583)) (node (lf 1144050110474928310) (lf 675614718144200712) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 118209782210711) (lf 14227767331) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564851) (lf 8855247897879028072492) (lf 1564851) (lf 1564851)) (node (lf 8523603999) (lf 1071941932861472780) (lf 8523603999) (lf 8523603999)) (node (lf 3162383) (lf 8560181039900245147660) (lf 3162383) (lf 3162383))) (node (node (lf 1466531) (lf 7527082315773431414812) (lf 1466531) (lf 1466531)) (node (lf 97926090784102505085681668) (lf 8855446057362144362542) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040927463) (lf 1130538756467507222) (lf 16040927463) (lf 16040927463)) (node (lf 3424599) (lf 8781623037976501747732) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9597689991) (lf 900827138461597726) (lf 1153049059096592422) (lf 9597689991)) (node (lf 8633859947400709554314) (lf 7379517371482252951582) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6510190665) (lf 8265105220901695832128) (lf 6510190665) (lf 6510190665)) (node (lf 17181843694) (lf 140754334302278) (lf 17181843694) (lf 17181843694))) (node (node (lf 9597722761) (lf 13087719478) (lf 9597722761) (lf 9597722761)) (node (lf 99517816152213) (lf 8855256902879259574312) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288969) (lf 1130480481410842632) (lf 6510288969) (lf 6510288969)) (node (lf 1153060609606779068) (lf 747672312182259720) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 729109) (lf 15033172035) (lf 729109) (lf 729109)) (node (lf 4094009373) (lf 8265042159511796252716) (lf 4094009373) (lf 4094009373)) (node (lf 843877) (lf 1130522263255973902) (lf 843877) (lf 843877)) (node (lf 3195173) (lf 7305649321597894688782) (lf 3195173) (lf 3195173))) (node (node (lf 8412526040113757855906) (lf 105563585773596) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 48933166964805) (lf 105565196386356) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282160193960348811304) (lf 90170356236324) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3260771) (lf 82470620233750) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342711) (lf 7969741127546529169444) (lf 77978150488493595035746308)) (node (lf 6715398561535624495238) (lf 123155772080156) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 119310502125705) (lf 8855446060660679245876) (lf 119310502125705) (lf 119310502125705)) (node (lf 68726792478797) (lf 1130538757541249062) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 13490266249) (lf 1080956277062172707) (lf 1071984262045827120) (lf 13490266249)) (node (lf 25841409253391) (lf 9371864810638310735902) (lf 25841409253391) (lf 25841409253391)) (node (lf 12544308436063486623812) (lf 139651399532616) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 139104664461525) (lf 135247849947163) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5704491029) (lf 963880284506996808) (lf 5704491029) (lf 5704491029)) (node (lf 135802505322647) (lf 9298077839840896450600) (lf 135802505322647) (lf 135802505322647)) (node (lf 2056415) (lf 1071941932593037320) (lf 2056415) (lf 2056415)) (node (lf 141304224686305) (lf 9076689871766028861448) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1302559) (lf 7822131141761518780444) (lf 1302559) (lf 1302559)) (node (lf 8523341871) (lf 138550008840236) (lf 8523341871) (lf 8523341871)) (node (lf 1990819) (lf 891797948303196180) (lf 1990819) (lf 1990819)) (node (lf 3506491) (lf 1153030365788028942) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1089541) (lf 711654507528044572) (lf 140748494766116) (lf 1089541)) (node (lf 3288670245) (lf 9371702681051725103134) (lf 3288670245) (lf 3288670245)) (node (lf 1679437) (lf 112162400469046) (lf 1679437) (lf 1679437)) (node (lf 8523735087) (lf 108862053597252) (lf 8523735087) (lf 8523735087))) (node (node (lf 9887797112474035109892) (lf 11544059948) (lf 140753058463812) (lf 9887797112474035109892)) (node (lf 26941189365801) (lf 138549069316126) (lf 26941189365801) (lf 26941189365801)) (node (lf 48934106488855) (lf 8855401042256591503444) (lf 48934106488855) (lf 48934106488855)) (node (lf 13798700558169410289718) (lf 666607514862911496) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1237015) (lf 1080976073842098252) (lf 1237015) (lf 1237015)) (node (lf 532521) (lf 9298239969427482083368) (lf 532521) (lf 532521)) (node (lf 14832738461) (lf 85221546786828) (lf 14832738461) (lf 14832738461)) (node (lf 3416479) (lf 7305649320498383061004) (lf 3416479) (lf 3416479))) (node (node (lf 1581213) (lf 7527046286976412385308) (lf 1581213) (lf 1581213)) (node (lf 140750441922748) (lf 9371846805035894243374) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443547813) (lf 137998776008726) (lf 16443547813) (lf 16443547813)) (node (lf 3359055) (lf 972858889278455828) (lf 3359055) (lf 3359055)))) (node (node (node (lf 738671712145571973) (lf 10940022812) (lf 1044926379994775590) (lf 738671712145571973)) (node (lf 1044928033423917192) (lf 9371729702649489375262) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 581647) (lf 139650191573046) (lf 581647) (lf 581647)) (node (lf 7584211053) (lf 17181925444) (lf 7584211053) (lf 7584211053))) (node (node (lf 2080497675) (lf 963869282075697204) (lf 1153052360986968152) (lf 2080497675)) (node (lf 12282405043) (lf 7379481348182792060968) (lf 12282405043) (lf 12282405043)) (node (lf 8191327264458147414166) (lf 9298240000213807661152) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1040507) (lf 738665110243147784) (lf 1040507) (lf 1040507))) (node (node (lf 963870386419851410) (lf 1144030866671910996) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1466539) (lf 8264961094718503436332) (lf 1466539) (lf 1466539)) (node (lf 17114587351) (lf 1107970729880502284) (lf 17114587351) (lf 17114587351)) (node (lf 3375389) (lf 1153040261258608652) (lf 3375389) (lf 3375389))) (node (node (lf 88255274414891845003001860) (lf 9371756723147742019612) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 131953073193006) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 90170355744804) (lf 16577847527) (lf 16577847527)) (node (lf 3440987) (lf 1153049057888632852) (lf 3440987) (lf 3440987)))) (node (node (node (lf 10134610055) (lf 954870333990141982) (lf 118753161936944) (lf 10134610055)) (node (lf 59926672416805) (lf 8855256897381701435422) (lf 59926672416805) (lf 59926672416805)) (node (lf 1728595) (lf 123158187999296) (lf 1728595) (lf 1728595)) (node (lf 7986913395) (lf 1130534362850115672) (lf 7986913395) (lf 7986913395))) (node (node (lf 9530605704) (lf 900827140743299136) (lf 9530605704) (lf 9530605704)) (node (lf 134702859460757) (lf 7527136365566029725736) (lf 134702859460757) (lf 134702859460757)) (node (lf 123709622493385) (lf 1130493675550572552) (lf 123709622493385) (lf 123709622493385)) (node (lf 14093884496544902398014) (lf 891787497708060680) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 237595) (lf 1135039060579942512) (lf 237595) (lf 237595)) (node (lf 12953559213) (lf 8265060173910305767468) (lf 12953559213) (lf 12953559213)) (node (lf 843843) (lf 1071941932995690510) (lf 843843) (lf 843843)) (node (lf 3162407) (lf 8781388847497343172622) (lf 3162407) (lf 3162407))) (node (node (lf 1368103) (lf 9371846795140289593372) (lf 1368103) (lf 1368103)) (node (lf 7047028807) (lf 9298059832039456702516) (lf 7047028807) (lf 7047028807)) (node (lf 128108608430249) (lf 1130537657895387172) (lf 128108608430249) (lf 128108608430249)) (node (lf 3211625) (lf 891795194289618966) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1335429) (lf 3375485) (lf 1153012775078117412) (lf 1335429)) (node (lf 8486322024707295297670) (lf 139648446742556) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118760746303624) (lf 131953475846196) (lf 118760746303624) (lf 118760746303624)) (node (lf 62129722466349) (lf 108862053597232) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5033271307) (lf 1134999476013858856) (lf 17180753968) (lf 5033271307)) (node (lf 91277957943850287122169894) (lf 9371900839435329765406) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119311307530389) (lf 8855401037858544992332) (lf 119311307530389) (lf 119311307530389)) (node (lf 1135041812513980628) (lf 17181925484) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 99516339626131) (lf 13422362691) (lf 99516339626131) (lf 99516339626131)) (node (lf 1107989974220161174) (lf 8855392010868080934952) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1728667) (lf 140747891343368) (lf 1728667) (lf 1728667)) (node (lf 1157564759124345056) (lf 8781623031379431981064) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 10551960982613777399822) (lf 86871887822876) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114341567) (lf 98967723868206) (lf 17114341567) (lf 17114341567)) (node (lf 7315726437) (lf 1044920335634071572) (lf 7315726437) (lf 7315726437)) (node (lf 3506497) (lf 1153049057485979662) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409392645) (lf 819740898585133084) (lf 8781541981979301953572) (lf 1409392645)) (node (lf 7046766629) (lf 7527046288075924013086) (lf 7046766629) (lf 7046766629)) (node (lf 5167947789) (lf 9298113876334496874550) (lf 5167947789) (lf 5167947789)) (node (lf 132507192058031) (lf 138003205521476) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 112710479093899) (lf 900815593925050414) (lf 972886378411655238) (lf 112710479093899)) (node (lf 62125695688745) (lf 7084324435803647606824) (lf 62125695688745) (lf 62125695688745)) (node (lf 103367511432038939215151174) (lf 9298239993616737894484) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204310323415) (lf 666607518889443336) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 5838921751) (lf 1135019264605519939) (lf 5838921751) (lf 5838921751)) (node (lf 516123) (lf 9372080988917983051816) (lf 516123) (lf 516123)) (node (lf 794719) (lf 891797947766325260) (lf 794719) (lf 794719)) (node (lf 3178761) (lf 891789696731316236) (lf 3178761) (lf 3178761))) (node (node (lf 123158188507292) (lf 9297933718055750565916) (lf 123158188507292) (lf 123158188507292)) (node (lf 680003) (lf 9371864819434403758126) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 1130512368188047382) (lf 7047274567) (lf 7047274567)) (node (lf 3342673) (lf 972858889278619668) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2617319431) (lf 1144021518205829148) (lf 891803990382641190) (lf 2617319431)) (node (lf 1400875) (lf 7527082316872943042590) (lf 1400875) (lf 1400875)) (node (lf 7449665551) (lf 7896125303430559924288) (lf 7449665551) (lf 7449665551)) (node (lf 7584210993) (lf 1130531063107223622) (lf 7584210993) (lf 7584210993))) (node (node (lf 10671480971) (lf 1135006073083625524) (lf 140753058496616) (lf 10671480971)) (node (lf 16308953267) (lf 7084360464600666636328) (lf 16308953267) (lf 16308953267)) (node (lf 9076798001593970114710) (lf 9372081019704308629600) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056427) (lf 738665112927502344) (lf 2056427) (lf 2056427))) (node (node (lf 1543675913) (lf 14362894422) (lf 1543675913) (lf 1543675913)) (node (lf 2056363) (lf 9371765739143089799212) (lf 2056363) (lf 2056363)) (node (lf 1843297) (lf 1130485979371716622) (lf 1843297) (lf 1843297)) (node (lf 3490077) (lf 6051207674188580175886) (lf 3490077) (lf 3490077))) (node (node (lf 125905692598437) (lf 8264961085922410414108) (lf 125905692598437) (lf 125905692598437)) (node (lf 118210990497927) (lf 9372080992216517935150) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781927) (lf 891802890870751259) (lf 16577781927) (lf 16577781927)) (node (lf 3375457) (lf 7305649325995941199894) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13355901063) (lf 1080950779504255006) (lf 17180426288) (lf 13355901063)) (node (lf 90673421238059478307651596) (lf 7822284265248361283614) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16309199059) (lf 138551351017536) (lf 16309199059) (lf 16309199059)) (node (lf 16443662547) (lf 140751984877656) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570207763) (lf 12885426211) (lf 5570207763) (lf 5570207763)) (node (lf 1098981675319574676) (lf 7527172394363048755240) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 123159866687688) (lf 137997836484616) (lf 123159866687688) (lf 123159866687688)) (node (lf 141304358887647) (lf 1071931485487235080) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1269907) (lf 17046986878) (lf 1269907) (lf 1269907)) (node (lf 12685058205) (lf 9371864818334892130348) (lf 12685058205) (lf 12685058205)) (node (lf 1925349) (lf 140754333843470) (lf 1925349) (lf 1925349)) (node (lf 3309863) (lf 7969741115451901263886) (lf 3309863) (lf 3309863))) (node (node (lf 88858040197222780681601030) (lf 8855355975473992138780) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729259986953) (lf 8265060178308352278580) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789159081) (lf 91269867372582) (lf 132506789159081) (lf 132506789159081)) (node (lf 3178861) (lf 8560181045397803286550) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1335431) (lf 3473789) (lf 1044925280483147812) (lf 1335431)) (node (lf 22542605918217) (lf 6641584558137745408030) (lf 22542605918217) (lf 22542605918217)) (node (lf 127557845983368) (lf 9372080995515052818484) (lf 127557845983368) (lf 127557845983368)) (node (lf 110016382146554406048989228) (lf 138004279394352) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11476787339) (lf 918828892922937388) (lf 108858899480644) (lf 11476787339)) (node (lf 131403384971431) (lf 9371909846634584522782) (lf 131403384971431) (lf 131403384971431)) (node (lf 1098999269854716114) (lf 123158993305676) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1135041811574325428) (lf 140754334679156) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 117108525670533) (lf 1144024264971190339) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362526773) (lf 8855401018067335692328) (lf 4362526773) (lf 4362526773)) (node (lf 15101305045) (lf 698139315498287116) (lf 15101305045) (lf 15101305045)) (node (lf 1157563658807279808) (lf 1107960283043561480) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 14966579351) (lf 6715371533333206204444) (lf 14966579351) (lf 14966579351)) (node (lf 12819226783) (lf 100067235512366) (lf 12819226783) (lf 12819226783)) (node (lf 7852630117) (lf 1071941933398343700) (lf 7852630117) (lf 7852630117)) (node (lf 3195205) (lf 7969669061156398088212) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630683653) (lf 900827138327379996) (lf 972867686713983012) (lf 4630683653)) (node (lf 57727649128457) (lf 8855211861385427648542) (lf 57727649128457) (lf 57727649128457)) (node (lf 120960038027404) (lf 117659958689846) (lf 120960038027404) (lf 120960038027404)) (node (lf 1144046262788374758) (lf 16845209668) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 13758603405) (lf 963865983540813870) (lf 1107994367904022598) (lf 13758603405)) (node (lf 62126769446957) (lf 7895981175048344272936) (lf 62126769446957) (lf 62126769446957)) (node (lf 122610110881991) (lf 9372081013107238862932) (lf 122610110881991) (lf 122610110881991)) (node (lf 1144050111280365782) (lf 675614714117668872) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 118208171532435) (lf 963886874261880899) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548467) (lf 95669054717996) (lf 1548467) (lf 1548467)) (node (lf 8523604055) (lf 1044920335097200652) (lf 8523604055) (lf 8523604055)) (node (lf 3326217) (lf 972854491232108556) (lf 3326217) (lf 3326217))) (node (node (lf 417827) (lf 8264925057125391384604) (lf 417827) (lf 417827)) (node (lf 46734412161093) (lf 9371900848231422787630) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927719) (lf 85222218366998) (lf 7449927719) (lf 7449927719)) (node (lf 3424597) (lf 140747421024276) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4764852231) (lf 864777994370547742) (lf 1153030367398641702) (lf 4764852231)) (node (lf 15772000427) (lf 8855247890182446678046) (lf 15772000427) (lf 15772000427)) (node (lf 925773) (lf 8265096213702441074752) (lf 925773) (lf 925773)) (node (lf 7584161841) (lf 1130534361642156102) (lf 7584161841) (lf 7584161841))) (node (node (lf 11745353871) (lf 963870381587324982) (lf 11745353871) (lf 11745353871)) (node (lf 3557072917) (lf 7084369471799921393704) (lf 3557072917) (lf 3557072917)) (node (lf 6510288983) (lf 85221278965768) (lf 6510288983) (lf 6510288983)) (node (lf 1711436586065690684) (lf 747672309497905160) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 5972877321) (lf 1144031966183538774) (lf 5972877321) (lf 5972877321)) (node (lf 4362575901) (lf 105564659515436) (lf 4362575901) (lf 4362575901)) (node (lf 15101305049) (lf 1130494775464869902) (lf 15101305049) (lf 15101305049)) (node (lf 3440927) (lf 1153003977508569102) (lf 3440927) (lf 3440927))) (node (node (lf 99517413499013) (lf 7527136358968959959068) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486466154191170060422) (lf 8264961099116549947444) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282160193960349040712) (lf 972867689868099620) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3514795) (lf 747680008763654166) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4899020807) (lf 10603749406) (lf 140750776483888) (lf 4899020807)) (node (lf 95119165653132) (lf 8855337962174994251806) (lf 95119165653132) (lf 95119165653132)) (node (lf 16309182611) (lf 112163608428616) (lf 16309182611) (lf 16309182611)) (node (lf 9224480056519836713138) (lf 1071984265065775208) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013723795) (lf 1135012667535679552) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 8855337967672552390696) (lf 1499191) (lf 1499191)) (node (lf 12765696389844098957338) (lf 891797947497889800) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 9445881521099197104318) (lf 1044909887320522760) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10478020865789331144716) (lf 1144052856904466556) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 16980091037) (lf 8855401020266358947884) (lf 16980091037) (lf 16980091037)) (node (lf 1925351) (lf 1130493676355878932) (lf 1925351) (lf 1925351)) (node (lf 3506479) (lf 891790796243107854) (lf 3506479) (lf 3506479))) (node (node (lf 100617059377319) (lf 8265096193911231774748) (lf 100617059377319) (lf 100617059377319)) (node (lf 57730333745221) (lf 8265096207105371308084) (lf 57730333745221) (lf 57730333745221)) (node (lf 1049465172316979368) (lf 1130512369261789222) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3342701) (lf 8781623039076013375510) (lf 3342701) (lf 3342701)))))))
set_option maxRecDepth 524288 in
private def p32780 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dc8f343dd8b960ee41ee524f877201dc26583de87bb0f8c1ee47f9902a1fe2926c2470121492e0c7814c8e8f204c3a3524984e2168421d9228a35346a4161524780460392922c0450121490e0cd814c8f17209c3c5833aa4830f8c048523f8cea1afa91cc4af24711d2e3c8874aa47b161c3215239876608a42e2923924770c0490851378772172c20883dc8953070c89b44a5894a140c254522b80ca48aa91cd20507a548de2bb8642a46b17242fd52338a26143426651a9a3521dba918c341054948be18286aea45b0c040fe522ba41248148dec1bb237948a6302861ea44f105c30051e78b960ee420691e6a44b130c8e9430987660c248fa9211240b48143d65175877217242069174a447066c8e947e5902a1f942b9421583860852910c6af100b2014404c8131011487e01180c8a43b06ec02b91bd8b8646f290dc3b1006a0f2a90cc4ab05fe054290bc7510eb94856131835aa36346c43cf5213806a1352908c1bb0b8a07f2907c1ff0c89483614380e4a417061c024918ca4130ecc2e084ad07a5481e2b184f68f5744e43d552058faa1dda901c50d087948062c38640a3ff173c36485870c9147f614581fa89ab0ec42d28487079506260c4869e89a7134c28584d4a3f701e48aa51f988ea13428fbc489079547d62e084b507a547ce0cf91d2a3e31f5439e51ef80d2024218dc5d500da0f7a18cc319068e0c6a8f6c5ab0bfd00f60dc803ca3d71a5c169869aa3d306ec14481fb01aa1d263b9880b0e91479e26183dea3cb0054008814aa3c700440a643d987720f6217ec07307b90be617e833f05f147860b886cf0a720e4437790ef032944de03c9136a3bf13041ec41538a0e14041ce86fc829f054c00e814e86530ca440f51dd8382012c0f251db870a14ec245481f865e2f9a34fc0f902491a6e34f85790d35200e40f877b90061dea8ecc5b70bc9475e188824ca3ab0e6418951d381f205328e8c47f0a391fd63c887f4a39f0bac09241cd837200e413981cca39b19d48e251cb81f204aa8e4c12105ed1b1e36986d10e351b0e36185810d8d206619d8819102d085e0e185d7042d471e1ca914aa38b173c37a86c0a3871b0435f8311099d470623b867ea37f071412e802ca37b0c0c0fe51bb803e164a8dcc3b300ca0f4a403c801100d46de167835aa36b070c2e98592a367191c39b476781061d9c8d8c8150e7146be3f8878590161e128d6c5e303f646ae32387eca353204c3c051a788120fbc6804da185be36828d2c48f103a1efe40887bea347164c36a86790a3946862e385fa9033209c3c5472f90321cbc8cfc7d90ab146761d883c8a337204c3d4519986062b828cbc1b903991b6e36686da8cef1b5433b51958762166c1fd83c8a3271d0c3b446778cee147201ec2df0b3a00f40e751918b360ffc2f2518f8d261b928c6c0f9024d462e2a983a30dfd122e2458558a313149c21f51878da6153c35d86fca30b05c41c48133032945b60b8838d01a6065a3afc38322d91c9e34786890b251b9e1b4861b0dbd122e1d487dd0fbe1e5a0c1c3970dfd04b6398875e825305bc2ac848b030502be29686e6801704a400a812c8007002c0018437015d1c9600787270e49460e303842c87c301dc1f05181904a1f5a3a6c8110e990f861dc84cb0baa0f828bfc3a10e0145f62d682450bf945ee32a85b30bcd45e61ce86faa2ef126c279517589820f7a8b9c5ab0bf544be0048001225d45c616b835aa2df0b3c18a516d86c20ea28b5c8130fd945a607c81508e031b4c380516788ea14728b2c25b04f535be6b88d6f0a39458e8b087ee8f4b1f543d25161902a1d9a8afc6750d8945762e5915a8edb03e402682f102551cb6396876c814b05e4052512f8b36179489383ca8eb744bc3ad43db87720f6a8adc3b907b945561dc9154a2b30754016514da29a1d6a8abc621055545562ec83dca2a7175c10a515181fe052a8a7c0f90295453641387d6823f047c08c802ca297096c15551498a4e12828a3c3b907c145161dc85d907c1450e23a84a6a2831e843a1c80b0e851ebe41387ae8ff7202c3fd513f8cea1a5a89ec52306f244ee36886e6a27320543cf51378bb2085289ac0090002168430f83c90ff6202c3d051338fae1f0e41387c2a2631d443ec512f904e205a398c7310f8d44b63d287d50ed544ae2968444a2530dbc88846fb8da61bea893c79f102a1fba892c25b054d448e2e485f88c07126428e46018c0215d430151218b02161c31f511f8aea15dc31f511d8e66208288dc0a7222144661c88a66a22f048c254510386ce440a88ac6cf0a86188c3765113838a071c1ad511184b60a02874c6cf0c4643a2887c341054d4436368837d0dd11b7636686dca2171e543a8c81b0ea144260e9837504f5441e1dd83bd0a39441608286810945440e30a86dea2030b3c87fc25b06ea0d6a87ec16f03051f8e87b87948f331d94323c8130edd1916322857f0c8d1cd639a87988e471c8c3f185728efb209c3be50fb81f200b287cc475094543de40d8818a1e31b3c87850f58f2643ce413875aa1e315140b8862307221bc40cb90ef90561d863ef8760904b209c41250ed814e0a02875c37504f943a61c385430de21d5e1d48825104e1e4a399c7330ead439e0b7835f030543960b8853b070a0652871c42708794386232845d1949437e30683550a39) (ReplayFast.packedGroup 6 0xd3c18e400397ca0114001844f1ea6059c148cf69240e3dd2147c4372339000e5f2801500d20534148800321be0114021802f1ece3cbc8148fa7012a10dc80d81ab051e0f1c3d0874301621d261389034851f120c24484f1206105f617f828f1ece3cbc80d817d20190a46034800321be463c903829088a3113c81d4291a0760f94817428fa01a088c80d417d812a0174144874881eb3d9c1f28f6480072f94021802f002a01a493e923b24f605340a882ff0006454c07a8f6b1ece3c8c7b285b7240203de89c8f630fde197c11e927281eb113c8198f2f205240e490085b52272445c8fa87ef0bcd000e0c78045008600bc0018f6b1ece3c8c7b28f6124021e743239211044e3d8a001c44f089611448198dd71bb63cbc8148fa7201a02541d89201037601743ce87a1001e1d1c3a180f701ea000c06a817d051e0a443c7527fa0664034113901aa4fb02245f2527b80d20f6a93cd12724e546ae8d59272a05b10141fc902ca4eb017414485b903f549ce2cd85e2a4cf17441ef51e99ed60fec7b24be5a3d22f92924d205242147a6903806907b632142278f74a3af158c8134c8589ee158c81d4be5a3ae01a41ed809101da0864123924917ca49b42278f6f1ec63da47b085c51eda059c8f480f923a605440d582ff24221ddc3d683d309be3dd43308c849edb19747b64be587b62f92924cbe507da113c7b44be59ece403480d8f2f00ba0a2404a8be501f2474c0a8818f05fe1d2606a874903ed475e034809100d249cc933806907b648ec93991d701da08642278f631ed63c8c7a9865f0b6e00dc2f387ef22723d94900c4372329475e07682191f4e445c7979201006e49d48eb9249029d49d681990390b6a179c3f79139232a40a2939d23b00d20f6c126927323a61f9c0d59275089e3da47b99277895a320a93ad031190e137c641527397ca113c7b481671ea52f9681881671f4d2f7e5f2832517bd499e8e99249835613da91dd23b07de0f94816523b80d20f6c81983fb205148e62cc85e8a40310dc81451f5a03608f481951e9889e3d4a8e7d1210d7d470e89087c69edf113c2268f6ea023470c80f82232021470e115823d201546462e98212a31f463c81883e52055463e1fc83ed2051445e80d865f2065440e2ec83dea1bf172c1ef4827a20e499a40dc5d72385204e033915a901b01748f4479f8b721e7a3f5c5970fd5202e2e792009003019491c47e98dae437a3f3c07523211f7e32892488613019418447dd876647d23eac06524750ca61d383288fa703ec8e746e78d9a1b9a3e8c6d1231d1f3e2939116832305c40c8419782e2065a0e8c1b903a1073e0dc81ce830b05bc0c2417f82de05fa0c0c16f03010f161d883c4878f0ec41e343cd87620f320ccc171033106560b88194832705c40c941f7837607da1e9c3b307a507ee0dd81fa83f306ec0fc46f38d9e1bca377c6cf0ddd1bb636786ec8f371b3488146df8d9a1b7a378c6cf0de11d8e3cd87628eb31e6c3ac478d8fbe1e323c8c7df0fb91cae3c8872a8f0f1e443c3473f8f221cfa390c7d50e411ca63ea87288f5b1f543d647458faa1d123c4c81b0f110cee40d833a8f73209c3dc42cd90020b323e6c80110191ed640587b4801f204c00745738fd215ca3e5c7e70ae513fe3e984fe8f771f3c27f47b98f9613fa3c6c7d109fd1e263e684fe88e71eec23947218f7211ca19dc78d06750b363c482cc801f1c8400747298e52003a395c72b001d49c62e883d8a423019490842fd87720bf28e0c6d5238107362d181cca3070eec8c140af8da202ba8b6c54522d900f611b803c83071b4c0c1517d8b9a45f2081c177020519fe36a867e84cf071413346f98da61be237ec6d30df91bfe36986fe8427070c109421183860842216c3bb085906360b9818c83db07040f641eb838207aa0f3c1c103cd07a60e081e8841f070c107460d8dae1832372c6d10dc91b8e36886e28dc31b4437043df87720f7a16cc1c705b112061de848083cb07040f241a182ea0682374c6d10dd149be1b586dca2a701d48a9524f8baa493a8c3c39d230d462e369918aa21b14b4886526d80be01947b05261869e0d2418a449d854619121ffc4750999062617781888317062c24e918c8797035c01642eb87fe0f2a0fec5b9037649b40fe428585d60d6a13fc27f06820a12916c64d0bbd1e3e27f833b0f1e1f4290cc06d22b51e7e113879ea3ef01b48b5c5d122b50c6e20783b909820c6a187c30f033a052a3b7c5b70ede45ac8ec5101873244023c7c7df0f1d464607c9190a35b0b6c09547eb847a1faa3d4c22b24591dbe0dd83b30ede1ea40fe921907a546461888150902b10a422147c78b9e49823cfc1bb051619548d644bba356178a1e5c03f2322449c8fb43c9807e0ecc3f787ed102a204c3cf87a907920f2c1e984850a7a108c27f87c7097549b68d585e4a2a7070c1889152a4d7107c8ad51df8baa477a934c7d90f7b206c3de51f78762166c8fb51fd876647f2933c6770a3a04042405201a4021afa932c3b10795498e0dd81fca45b06ec2dc922ca4c31bd435f525f830e04928fec4af07a520460dd91fc8f8f1f1c40887cea4bb01cc8a3525b8b32476292cc48309e5495e3f9873d8faa1cf4041525580f24512929d12723b11fd639f87f50bc549463fa873e8fd7196c2f147798ef215cc3c887eaa3cf)) (q (ReplayFast.packedGroup 6 0x45568aa90be85db01ac8249095045e470c12390d507de47643f79161039e00e4176516380820fa40e7916323b1473e0be83e3081e42fc85891d900823d967b287eea38705f4922840f082642fc22390d4963f01ac0be90951d2a3a44023824323fa435411e81e583ca42fc048844787c642c43d182ed9ea2039c8fa41e58486011c035840f0bb212a48f78213059e0e6418b417da12a3a5474890cd02fa412402391cf00da470c93690d52162197c2239069095207942ec8213059e0e6488081e90b5e4374243823d16322cb4252866505da2c7a0f2c44720d2425493690d5239e197c92091c300da05f4824804703ca07ac134857504260a1c8d7c23d0f670b0c8d785e8888f473c93f926d21aa49043d98446a4ff473c03691c302fa412493dc047012149e61ba9110a4db3dcc8e7525381821102920d1cf00da470c0be9049008e49028e1c17d2092433412490d5080a42548e7806d011e05f4824824921aa44dc1219069043217a43f6864724ea470a925c06b012147f6124804700d640d28fac44f1f3147ce2d681e8a39f42fc22791c381d63e628d6d1610fde178a0bed0b1008216a4866909501d603b47cc8f5107f209b421b809502f946460768f50a28301042d4914105be45163d3872d039d45062449264a26f19547b847b387c6425420890b121aa089c3d95117a2b642fa822c5c7250d40d62e685ad2053085410981eb220207a27b9c06d226d3dc68b590da9ed742fc7b3c06d22b93d968b081ce9eaf0c641808ae49ea7437424d812a8f6716e40738f510316197c84a4447a162111c7cc87b321293c8e0209265039e120c8d647b38b724112223c227212911062208505088d1ec637a91c28f47166c929903c879703e41e591d286170a8c8c8418ba4f240f207bc39b062d03d603191fc80071ecc07a8f57000605847b440038f66000c7b284131ed60f8c0768f23207a3d8c89c865f047a1fbc2f440f58f661ec47b38d5b1ab203d4035800307c649ec8a980ed1ee63c8c2e080f71ed212b481485cd042608547b282ff07320c2c01d808b0f463dc40b38f530316062458f47a38cde135435787cd0f4540a63d980f524f6454c7b987b11ece000c07b8f69095a3d8c7b5823d164103de8a98f730b8203b479183e308263dac7b280f720791ece22787b2831701ac0e1804501f247cc8e9817503460aac34f834106ae098417a802d0776062a3d9c7b301da000c20883e320523cbc21b901b1fae40d23d9c44f0f6540de1c983aea06715643c487d8a01b0b3c1794f6d8bae084a163c325058d1ece07a806b00060f8c3d985d3228e40cc80d911723ea17a43f88785011e03b41098f2f050e1d241614f6185ae470258fc29f06b5180e13185928317062c30188268f67451481b47b181ea01ac8a245e78c12026c1334291a24e177a07ac0f51ec2000c8068f670b8a3d8c1f185e71ed2104c7b582911ec9179e07a8f61000649ec8068f6724da3d8c7b685e71ed63dbc58f85c51eca0f8c0768f23007610dc23687b30f6244e48cd83c709ba0f4a58fcf750cc2088c58f45e787c63db47b782270b8a179c3f68f750b8a191c8cd926303f6482417f82871ee61bd48ff502d8b9e473a806cf6307c610447b58f650b720a46113865f24e61fbc89c903d01da3c8a07ac44f01ea403403682909faf168404a803b04e205f60589141233903d6001808701ea40b481484132062406c144805d03760f8c076817d02c23f5a7d3c4df198505f67978437007602541d8817d1f4e12241e3879d0e8e003c92580d482fb474c07c818f02fa054258fc4df163d40b61f1927e81eb0f8c20880ed00da4a8c81680f4a54701b480f90191e5a16e480f903d22721fbc2cd85df0ca64a3481152a18aae06da94fc49f02554a7688f91a0a4ff49fc94e502d844e40b294ed01b205a40ca8cac43523294a6e2d59234a5330e741ad52978a461b8294ac75121cd4a4e2cb86590bbd4a3e03491d2a51b17448a347a980c21ea2944c7b90e9d492e078924aa4f7023c00151ab8a3e1282822d2750cbe46aa816d2750cbe191c93d5015830e002a3eac52108790a4622991470ba2405207ac453228e17448224003800603d4148806b0faa3d5c9448091008a40b2944c219048e3dac7b1865f0bd21fbc89c80ed1e4640f47b247d580060a443ea806b2206113c94452018236040a8f4c5990bc940f601d9200901b19d43e347d580d6440c81e429181ea000c406928f1ec60a447b08f57044647a40b0928c852340e47b38f610b8a3d5c03082190faa1ddc3d683d3095e0a42947c44f251d4a462d29264a51f000c40690391fae4a2681d92072511299e09b813514cd203607a8003101a3d5c7b08f6b1ec6089c91d8f67049a2bec8f484af251b06ac27b8f68a517498c90283d2901b03d4001923b049a40f4076844f2066403480d8f2f24fe16e404a8afb026a20328f4cafb026a2892642c28903f503d664291e9207203d2816c1591ea53216816923b089e3212944c16120614a1e33085f8a50b172491f4c7b891a31ea3d5c03b0b6e48043d583d2a5071284940c513087d40f62278fd68f6b1ed43d0502da31e01b486f902d20560fec81e527d857e43a293dc7ed0bd317a42b385e6a06f114c2279036a47701b41ed503980da437a6edc5530341375e21480a497cb37646ee851c8f1f) (ReplayFast.packedGroup 6 0x8bc2f04447882240e21e4c5ab2515055602085a7225a135201ed0db212a12fc39c916122723dc47e880f9088e4a940aa92410ede0f2401e8f1f21aa3d440248f22888f111c0aa44bfa54a49048c14155a09212fc74890071f3242fc3928f6b048a41a42e292410ede0f2401e8f1f21620fac95381550e6d43ee03790faa3db17140fd5007a00e42528c1c76f254d401e01e8f1f07921dbc1f190b1006a401c82485a921aa47b47a850d58ece1782803d0b1230642fc01e8f1f006a1c947b583e30ede0f247488245254e41a439b85c502ab191c8cd812b03f6498c1e99007050e0bfc25581548edf1c9401e8f1f00aa0164803876f217d1c9601e8f1f0e4a016486a47258e4a43568c190be8e4b00f478f927f007a3c7c86a83f70b6e4a9c39b864723361c941e94155833601bc9238154a44701bc921472589563a4401e8f1f255a1c94803816324463f42956c3c91d2201c40379069200e04dc90851839d2201cc8c184bea517171c33085faa3db03a47484f9980e645aa7b5c4bf007a3c7c7cc8f6b07c645ac8f64f6b9f3212fc7b590bf230717448a3918325593dae01e8f1f25163daa948c48d25214a2e25f8f991d220c2c83490db01f2171401e8f1f00ae0f24748819b2486453c8fac4ab05fe4a2a39ec73d0eed3e66748806f21b50c2e038830a9d234abc952803d1e3e3e6402990b1006a020c39c913923ea436c748856724ca4674241920b086e3d42748d2a5007a3c7c7cc8053216200d404187370c8e3a448348c8521294abe7489069007a08a478f523da4a217928fec581247947d601e8f6b1e3d473e02581e8a1bb16b48d050cd8986451a748c03d1e3e473c01e8f1f212a08ec7489049006647d486a8f9900a647f439c91610b4e43740b48163219a3f4424d90b1241616a42f08f509e4742c474ac5a91e453a4601e8f1f23ea435474a8e91048a436c9578740a567012c07752b1809a16bc17881eaa3eb00f425f85d323ea42fc03c85db228e456c20f91838986436a264c4c9228d12f62ce85e0813b12f404e9182a55f01347b552a38f0a0b0a3fac5b707ee00cc2ce87f4a35b182413350db8e4a401a58fc5870aee1a7232ac59d0b6619548d685e0806300c40298082897f12fc9518f5121b62c7c86a85b30792194c0c590b0a55b433401e81691e3d4aae0188082a55300c42d986530feb1fd404144bf963e435401e84091e3d12f625f84bd0a394a9e1e4803d01063c7a8a2c049030e482c34f848305b645149325241807a49fc78f4b1fa1b62c7c22690be963f00f478f8b1f00aa1dbc8034b1f963e00f478f92a524fe4902952c03d1e3e0ff48585241a12a436c9208073079200f478f80830e721cdc89c8647102241a495292a31ea14a96952804d20920a3c85852a59d2a3a44858828f209240d61229034902316fc40852a381d249069208f98a50f12ac8a3527f806a42c22d3c2e10b4d49b62d585f8a483114c86d51fd807a3c7c041816902ba433480391e723db0fc485f51cf82ba401a8e1c07722b9169e2d381ce851f16a414751b3884e18328c8c2cf062d455693291378f4e1cfc0414f71807a058c78f4f6b82c63f427a9c07322b92c7e58f8fd09d27020c8d981fa9d1f10342ff4b1f807a3c7c0ab8165200e479c866476f807a3c7c8f3816921991d0603a90348e4b00f40ae8f1e884b176410943c9807a3c7c11d909482fb197c1f785e281e3003c3a080b0807b05f401e906901e2435420983c90b8a3daa1e4c4250791178601c826d232d10962129049088f16a4858442581e2435484a803d20d2088c0be824903ca401c18c830115d10f2607890d5212a00f483482230792401c18c830102561dc48b08425209209245744425a16200f48349095044605f402082ed039e465c7e882db05c209b486e8f51093640521e4c0f121aa425401e9069044605f48f390bf00ca03ac7cc8c850ee2458485881e520920bb40208fd1039e011407c82db05c23d4a176c03f05be073a0f2c413008e09248f7412b80c20c0493140f1a12a00f4834822302fa16e407890bf00da103c89b81e50bc21fb4323812b00c2401c172c4c3247507962cd90b0825716e40fd828b1ee103c6858803d20d201942dc9095044605f426c8e8f1d26166c1f491d903fa0c0480383c900d21dbc07c8fd0807b05f484a82e521aa08f401e840f088e42fa01ed09505ca435411e81e502fa13647478e93163e090c82481b90b3a00f417082df21ba3f44022849b216204ac02080f101f2401c21282ed217d10961d885b707d2018c8ec87ef0fda44e4392919b233a499421283d308e214f424991178f7e1eea176d0b100d6425417290d5047a44dc1fd85e90fde44e481e9190807b0b9486a8b1f048641242ce806b007a0bb47e8403d963e090c824909505ca435411e859d00d600f48b087ef22aa197c2f085b7222d45562d885d30bc2195486d4b1f83ca01ac9228fd1163e0b8c16f90dd2092011c2d781ea963f01ac84a82e521aa08f404880472162455482442e583ca01ac0be90951d2a3a44209824723fa1734922904923da3f4411790dd05ca2b720f2c17d163e079486a8413048e17348f641e582fa42c416d806b212a08f48aa9049008e090c0f251558b3601ac8b191cf22a92c7e16d806b212a437458f904905f208bc2d391c3048e43548e782ed85da))) (q (q (ReplayFast.packedGroup 6 0x7343b487fb0872187a2dec72d06860d54140920d19d6382498d85090a22146c28b87e9005e349c67285a30462465c3b286471a3616f46958057102116f630286511a4e168c0178231232e45843f787650372005c00c834306a2372c69f85cd1a660ec42de87230cda164c2d585f31a960bd41708b468b7b16ec2de8d4f1a6e45d498f4dcb8b66178c2018d329a370d0c1aa828102f205d468d8ab28e5b0d0c1aa8281241a33ac704931b0e5a349c6e582190466086c69f8d5d1a55372e2d186510c0a00bc95491968e5b142428d920d088a0d0c1aa828119d63824328860526361cb46e585a3039a4aa63b487fb2642187a6fdc28d0585372e6e98b398876022455d472d84321cb46e9843b16720a2c9968dca8e5b0864119821b0e5a10ec71c8d5d1bf51cb610d85a3043201143288605005e05cc4d7861f0ffe1cb499681d1021a3602704d31b0a3614246a38deb25521114720843b157608cc10d8e08a553168c6a38219039a1dac3d292a89b3f058c6cf52a99a8e00bc28d81730a121114720843b135e46741e683fd1a1e01140878d9e99d748341a183550502146c0b98509008e01342228ceb1c82351c6878d9f087609c44d792a903b24c660868b42a5532aec112823f1c13382473f8d5d8b9a084a675c5090a361114906804706860d541408ceb263205e40ba8271255210ec59c932d01ca3572996cb390a220d2c10985d70e0218bc5bb52a984e233ec9968dfb042617642e68e2f1c7201641fb8597047e4aa2996c28b044a2aca675c04d008e00bc0ec931919d633ec994c1631b15365e260831699d709c40b9843b0b421f7c59c89af16861ff414587a5233a0f3408a8d8119d609142018d969a370a340728d1aa6374ca498d8d42a65309b41388de69abb357414682891c11357628d85110a12145c6ae9323851635ba98ec17902ea0392906c34306aa0a0428d8509241a388469793230886373c139843926394c8e6978e2106860d54140851b02ee14240bc81c1264e00b42228e1304320ee421d85a10076385c9948909233a023c3d38cf50e7e4c8a994c3e907d638741248cf4a64f05dc0bc9328a41b48341a183550502146c0bb850902f24c9c13782711a4e070401684451a660ee42bd8d3703d24c8432e83e5125e2424995c08f0bee1062749c17902ea03941438e92a65307a40e0857b00594c9e1a1835505024834284851b088a4c8498ec17702f2227c450802c99e34c7410d823119e14c766e5822519d948360bb8179241a00b471e834306aa0a040e08de71a8609b428d8509088a10dc44f520d86860d54140931d1c0a350c0bc8175077238f472c803b0b8a01949938de704da16a410d9197241a1d92993ce050772396403285c51c7a00ec2bd817902ea07a410c93271cf6092468583eb01061cdc906c647190a07ec9068d6aa64f086470283b91cb238f42cd93270f4a40f2993c5c50fe605f2992c5db04a54c7628d81770a1205e40e1802d077215ec222931d1a8638f472c803b264a379c0f48219048609146858e7b080648f602c85b70b3648f404153259c7a09b421b88a0a6470164041531d8a12146c222931d0a12146c222826f11424c8621c84351a654c7e0b48d3aa63b15ec1dc931d04e210e4450531d82ee05cc6998d371a4e16840f48219048609146728d3f006a100c32d85b70bc61fbc89c92650906058c0938d1ea63709bc6935319808e013467281631a3d4c5e09a81928fa314a41bc87d0a62b08041019146a62702b40c253118c6e456a987c6d7261b181c28e530b838a070c1525309827e051401652fd8a5a11d427592fd093e438c393530788ea13ac250443185e210c2982c26105554c0e1dd843ca6031a2c3488592a5ff107c20b85cb228d4bf62f592fb87aa1052061c0c303194be6289850d09a14bde0cb914da29a156297ac1ff05514afe36692bea5b711c426e849289fb14c496d44318b5e07b2156c4fd08621242154c2ad06920aa2979c1ff06314bc638492e98c724ba295fd2bf0dbd0c7e5f6831f184d4bbe1cc81ff25db498415352eb8b5a07b2974c3a10dfd08462eb8210a5af11f4081429984b2034c14c481da5ae2072973c62525cb0e442a386f0a5c7153c0c1512d820a44b28abc0cb22ad4b8614c877f8ec21dfa96fc1ff054d4b761a0833d067e07fc15386f506294b6e1bf913aa5b3152c38052d78f7e124a96ac20923a91ca63948572a5a70e1c37752478a86491a968c3650d0a1b72967c52306fa1c1489d527f86fa49fa963c0b9258d4b362a28391248d4b2e0e982f2a593189437852c7816600b2962c1d304954b0e16782f6a583143422152bf8f1a208295ec6a1025e0c6295dc20506254ae63f186dea56f4a04251527f8a4649fa95ac5d304214abe31c83a1054e01c415552ad904a1bc2953c20901ba0a92952c7590f8149fe387913aa48f188c37841998a8a034c0cc524383a609f2920c1d305e9460e23a84cea25b1a0417b50db80e200b2401c0c1050109d630a879b100609d285fc3910dde42c68778196a12b18bc3785069821a43f2824c2810146182c2165039869e09f2803c0a702fd3f4664484e519690b7635686ee84f30b7413c4f71885a14727b5c49b0d353d4609786a1062d3c8e0ff82a483cf16b40f34f1f80ee0f6a748c5a90bc11dbe11781548e4b16b402381e8897f) (ReplayFast.packedGroup 6 0x15ec2be802c96db0fbc1fd8e2e96c712145a3d2a30ed12ce61f28e38958703ac152481385c22ad23ffd1b1078d1ff612586008163464c0584431809a10c23fac2450bf51e962cd85e48f0f3e6407745e18fde44e481e44bd80b21fd2242c23309790f7602c83d2858b05dc0b981d1809a049a0b6c5b50bc900c60ef827a800f001c70980071a5e3884906803104e605b46e74031800e4834018816d808e013467a81631b0900c6284851b088a001c6978e2108761684906802f06860d54140803119ea373c21d85a1046a073455d876b04aa1e948ce83e307d6457470b40319b9e05cc4d7802f008a3614086817303a21dac3d287fd0799001e906834306aa0a0428d8509000e350c2228e3d0062342c023931b02da022c72c843707ca2d8a0b6c007241a00c4685816d011645aa0b6c007241a00c468580471bce38f46a1802f07ba0b140b683fb1cf505b6003920d0062342c0238de71c7a350c1ee802f02d90f761aa834b0432086c1198e051cf61734109841110260aaa162ce910ed61e941474031800e483471e802f1a8600c46f3804d012d00c61188e910ed647c40188e7b058a396402c83eb010500c61188e910ed647c42018031010619546b580571d124c741518e04858b08c40b6ce910ed61e941ee828e812f058c6cd4007a41a0d0c1aa8281090a001c04b816d0116145c28480450942146c22285e104e21e1c21d8b6d0ffe364c162916b1b1d1ffe0b987fd821e26ba3c3c5170a12011425082711c6a4c845b184e516d905b604b834306aa0a049068485000e05b42f0473b812a02c2162c51b0a120f9c2228b6282db340c138834306aa0a0428d85090886197421c8b7101de0b140b6841e858b2d8c7cc83ed19fd025e1a183550502483424280070bc200bc28d85090e76110c077809719f505b63308d16812f09c421c8175146e05cc4d7865d19be05b40bc85a10f0e0f8c8ce87a10e861e140728287012e0b145b683a709de06da3c3cb631f320f9467f473b8bc2146c28484450f0e01146c5827126421cea3c3c5090a361114022804704e210ec39d8d7d0cba2dc4044808b15762d8c10d83e51b02363c2e9931104251cee0b989af008a011c1a1835105e64c622f0c51b0a123394023844526364c845b94007890a483401780070f0e34dc2e885e11a7e196c2cb823f0ffa1cec8b0915b0fde0f8c2f447fd847e196c2e8802f009a347c69984030b2e465489c87ef0bc605942da91471a7613046a745e1890a001c3c38d370ba2483428d8509088619742f0804d1a664c8468f915b228e10349838d3b091235443308c928bc3001c32e807d241a00bc98d8d270b4608c42f0873a8f0f001c906823b07e200bc02c80830e7244e40178cea8e774c6c8cb8d26800f4c8400345e18ed21e141618287263a03ba003c5e10a361424221800700fa12141a18355050203bc065827102ea28dc03e81790cba2dc4335873b16c6107c26c856316de151407292f70c720e445bb473b87c610247cc8e548bc3146c2848443000e09c403e834306aa0a041e7932107e210645b14007890a4834017873b0b4608c4003805907e24352003c07d005e001c1f180ef1f321e1a003c2310b4617843b4874304e24354003932101611e1e1a1827106aa0a0428d8509088a38bc21d8b728e7709c4906834306aa0a0428d85090e761e1c3fe804d088a2dcc21d93288ffb01f412547e9a26e46723c3c73b04e201f4242834306aa0a043c38cf11be6198432e8ac28f0f12141a183550502146c28485ad088a09c411d8abb251610ec725473b890a1cb40bc817505460392396c07d01dd19b621d8fd6890b19b411d84848b7b1ff43d2919c890b1cec672827119be0d0c1aa8281241a0d2c2de82ab0e5a1944017851b02da05cc2848175088a33ec2d087df08761ff43ff89af146e1d143d28787079a025e065828701620b1404b838506be15140cb875d0ea21e2424290fc8e770d541a585bd01d60aaa396c0eb1a1d19b61aa85bd050e48341a182810cda00bc39686510e7633940238d332636349c2d082c3232e45843c1473b8ca209c416187830ff245843ef81cd19f6011c6e9472d8a3614246a38d0f04e2111459c8e408cdb16f4143920d005e1cb498d866d0b46465c3b487850cba0b0a396c355069616f415382ab241a0d0c140851b0a1211140268287005e1cb43f486510e762d1c13882c30f061fe43ef9328968f34cc1f58b468e77194404187390e7644e43c282c304e233ae69985a1264246723f4c2871a8e3904138843b1576091473f865b08061eca396c72d00aa01640bb81751b3e1fa40a68ceb02c6363a675c0550fd2130c0b181691b251fa632886051a4636cc138843b22691cb602c83e3168e1fa43968e5c968f0f8c3968d368fd3194413882c30f061fe43ef8e2f0e5b176417e466da636349c6f5865105861e0c3fc87df1ba516f6675872d0b7a19b4676834306aa0a049068e090ca24c6c0bc8175168e095468d873b0f0a37ec3f44d2b8a764bda68dc02f0a36144428485171a36020c02c805502d22f946d391e71bbd346e0b4815d1bbe369c8f38dd307d637625a3c17902ea2acc14687e981ca3562336cced043233c411f82130b9a378a2dec72d19d616f410c8cf1046208cc10985cd1a0d16f62de834306aa0a049068ceb1c12181498d86510b46)) (q (ReplayFast.packedGroup 6 0xe449c0539f859e0c4a9c4c0a727114e768799372a6970dac9a55341a682395236dc8230db54e6e9cc823d1a114e6667b82411c3d4e5e34b82f4a72b17b42c953939bf208a467b5391a34217ec2e48700a6df4dbc77540c78a56031a9c7c5c90d814e36240851c827315041c882dd02724d42952d2a525b54e2e7758235202d4e263998e54a70f40040ae8f18a70b01a40a85383808609ea9c0c25b054a4494065862126fa347a9bfc06b0429085e12a824d00d6085a8a2c04122894df687792e4a577050c95d530787424c1a9bdc53f1ab14de61cf90fea6ef051c18b537589ca32ca8d4c52b23514dce2a39184a6e310e436f536f9db6088478e536d820a401a95bc527256d4dae16880f905e54da61b086dca6cf1aec3805365865e2c9a9b1c6a11c254d861af835d13654d7e28486e8a6bb1a8431086f2a6b70dd414182f2a6b3074c13f53078c7a18ec983535783b20bca84ac54321294d5625484d2a6a7384c9a8d0ef03293d467098f5103294a062819280a69f071c988534d8c72462a8abd2e522ae347a9a5c6df223a3952960c50125814d2636b825f06b54d1e3ca83a8a68b1a0473d534382ee0b4487f40e386d64d0487e40e181c60382061c11d01854d0688e926ea67f1dec3aa533d8d021b7299dce090eb9084e03a8212a673137465953378d2e0bda99ac117023a00b2999c54523094cc61928c42a65f442c1d4532d8a4e10f2994c3851bb24c9e87a83a8a3930ddc8e4532186ea0d3c173827aa46f15d491b531f814e395298ec34f06820d54301531b869e0d0417a40e181c200b298ccc3b026a29b298bc2d30cfd258e17a82f7115301340f448a7914e22a42c9496192c2258c2c953138c2a2dba988c2d100594c1e1ba90ff22260b4c2c952e18a4e435424f52c9a2da0e3497051758d7245d2945c2a725160aaa954c4270852099a951c3a10da61ae43598603a226180c1ad5291809647ca945c071042949d6169835aa48315e42ba86c48ed31fec3b4522d86b6444c12f8592a427008c0a8520d8cf2164a8f6c41f082a01b48a351df813e099a8ddc55307461c028d4c1210319460631e8592a2eb1acc2c95169a06a09fa8b1c25f236544de93781050d02129289ac385032d44b631d91b2a2330e6c1ad510f83a6367c17951038ec6369a86dc1390a82065286ac5130879031e1ba8121018e063285fc6130dbd41a60ed82548fcb07a4023841e85070d3c14146838d061f9207bc2cf01ed40e60e982549faf0dd40f0825b04f93c8e31986370b253a5611890d484eb0dac13a4dd3872a374a6bec3e91af90a4620582909a9717146a54cfb8b7233ea749c5a922c51e8e1f787a282fb16dc0be4741848a1d020c5c3fb03151eae1f787aa9ab30e3c9644b6d8b6635622ccc59902d92ce65b68b389d23150498b4e898a8e42fa73fc36320d139ee1ba92408cab08cc32a44bd847212f2147c039051d321602e8c848e430edc3904473876e11ca166c1bf059939661b393129c27151c70942dd87160b7272ac36b0309394603291ec9c8310049094e3d807e4a42264c5d1099138e611392749c6b0ee48ef47dd80c61f72392c2490e49388603c91029c3b0e4487988250a8e384c0ca86a11c2f04bc2684e1387221bba704c36b0ea243dc87e912d24dd38160878dfb86d643f26fbc1ff23a90b7629f82dc9be7152c1ce86fc9bd714842b24de78a7215626f1c2030c6e44926efc70b0305376e29a85589a7734f469d851c9bb3150409a81949ba7443c1d74dcf871644626e5c55923021bba6dfc3991e4536ce2a983a30df9369e21184fe9b3f0d3c19f92429b370a9c155809921b5364e1ba81d3207249026c7c349067a0a026c0c3a31bb535f62db859b23b200d43f787ed2272466c93284dd07b90a462cd8291242535ae89c91611d2935662cb922c9aa317242ff4d4f80d245a26a5c0f5240a04aa6a3c135026e29c2691c17702f2348a6a1c4c10d8512ee25d81fa83fb0c040fe4d3f9a7e39441fc8e2e9a7f0f941f68e349a6f01042d491969a6700848dd4d2f81d2001a693c51106961c1437f42ed8b520bb2691c1c1009600b268dc59b2339342e120823b1c3933c66788df71b9e087c67a4b39967239525bbc17702f22dda2c5c17702f216242c5802c99d703b4003472d808a049a04bcd1b1bce38f4284851b087a33ac6b5872d1a8605cc0bc8d2f1a160ff40298d271a4609a40648049012d34be1aa834302e605e4021827d0191349e68d82351bcd348e2d480410ecf1d9c8cb4d1b8e5a350c0bb81790382012c6938e051a66348c0168e3d0772396403285c51c42346c0738d0b006a08947494d1b8e5a350c0bc804b02ee348c0e0802d0772346c72c4d239a4601dc0368d2e9a6734dc6998d0a9a6f34fc0368d369a7f1cb46a1804b038205dc0bc802d077234de71e83e51cb134ce1fe8e3c9a4f349c03580751a5f36fc0ae8d0a9a4f1cb46a1804b038205dc0bc802d0772348e72c8ceb1a37113c6b54ceb8e5a03a46a1472d9a36342c3968d6b014e001c0378cea9a371cb46b580a71a351cb6053872d1a16113c72c806d000d1cb606580a70e59347e2a381969a37019c0034d0f8f6a4672681c04d264d33ee2cb822d0bc517862f085de99db0dac36f442580f21092675c15d1b7d339614591a91021337e138865b058520061fa880096ef) (q (ReplayFast.packedGroup 6 0x1a3433f54c9a92217faa63c07707bd53162ec8592a96b139c647426584ca1832840d4b52102090477854bba9723bf4a5d8f12a9870d9c87e52ada55a1f5aa5ec347067a0bd207ec0fd024d4e660e094bca09f413c9cc54c1869e0b3c9454b6186d62d829cdc01505a2046c9f251a986ee46a28a6c4792299470616991c0a23305d488c504f84764e6a772cee5209d52fe1af8184a97352e485283eb216952f60e2827ca9770fa478354b987ee100c84d472986c21ca2081c377266a4d3c08154b7872234aaa5ac23b047a3c4aa59c5ab0b5a0bd2a58d0f527ad52be1af835d136952b62718a04a7630dd49d854ab86f24c043744dcb8a72372aa54c30315d1529e80e904d043e3bc2772c23d0476088c77254a58a5a10f29c6c2d106a60b4c9c6500fa01e3b8c10d8ed2a01f08c4112900ea9230704a48404f83b2013aa51d4170191480605d802ca29b0b4490041938a7645340c954a1870a0ea2a4fc69505e952760148592a3831a348e0549b89be139c64154998d1a258aa4bc68d05ed4f3e34693cea45b0dd4916549588f61ac4268549398b62d7c72c89e6a923070c125548f868e0cf417d547b94f651ec515548d873a1acca2849b786be0d741b089b6a91714ec8a68194a91345d438052998da60b3c94c548789ce2c02a42c34f06820bea827d485209e090476e5485845208ac7795475a8ea31aa640c4e309ce3202a41c06f00e24e7aa40c37702e64c46889931106b5418e146828920c5421614990848b0316042ba8696a72f07040e393968fc70d843f19368a8ff138c54953978b1e15f49cb547d9e7209cc80e547b864629c2a3cc4e318c151de1c68d2aa8eb136c6304103831a00b42818102a5ef14ec1c292f6a8e73bc40b18faea8e30bdc33a9337a7a64cdaa37cfe51de2055c7d7546d89be138c658546b8a6a122a25bc535096d51a626f8c6aa427006c9095157904a43cc12d839922ad442e72c910b27ad519e1c38385154d51961c68dd8a3bb47742205463865a2c92a30c7511caa029c13f53198eb6376209bc1372631517e2d78698a8bb14ac250520da20e483428e42d98cf60b62a2dc16f02e2264a4ffc10d13fd51662a891f8a8670e64a19545785264152a22c3a726a75114608477983761de40fc51a38baa468a623c3890722311a989d0f7217d32761cc81ff0722151c6fb935306292e0e5c18ca1170e185c6674b839706184c9894b83993a2e0aa2ac37d015d0a86150875ca8a7075c13f53958be64e52050c0a1085919f633e847d05b150c61ca836f2861514616b8314a70307fc1cc9380a89f07fc1cc9124a89b43cc4129156a8974a1412949ff822227faa15d42b223a4b42a24c1c103860932a23c5f70cd551161958c6ea88719d43605367873a4d9aa20c5cb0b254f2e1cd93caa87f07fc6df82a927bf0d3c9ef543d873207fca1e87611056384c97286a10c424bb2a1ec3910a8e347c0ca80cb025e508e6df834f1bed0a861b59422813f0a8404f543b83fe4984979819b1b7d50e610482a4a86f0b541ad54358b5a07aaa19d0f3104a3d441a79156a863096c88d88290eba455aa17c5ab0bf6160434c542d8b5a09faa15c363022a43f288dc7512235455e1c89156a853011409250db8712436a88dd11b1ca9509e1c59246a84b1d4487e54238ea243dc87e82e324dd50862d58698a83f0e541d7541da4de506e41087331cfd1b6e1b586db1ca950661de849ea82f012c02482f2a82b310c66a86ad1981504e1c39246a30318ec8c054118022049aa07c3790dd150368c693e4a8170de400c930128130bdc02682f4a80f01141255405830e473aa01c3070e9d50062a3839103294ffe1bc86930a521ba268fc3911a3d4ff60919148888b149c2228513094d4dd69ba8c86a7f74cc463753f9a7562c9a9fbc5810bf54fd61158eea993b186c64e53f38b5a16ac17c4a99889e41fa09bc13702662a629f8c62127df032c15453ed89d611d48a441e383c60be29efc6f527bd4fae0e281c3054d4fa610492d500de0aa29f3c54f0e0142c697283910a8e42c29f2c2f327a607a29f1d11f03d14df69be9372a7c3080c15452158dae48529efc29f06294f7623a84eb274b149c24f4307904a4e94367838902e243cc4128d1f060e032c3c5825705554f1e9e382a8a7b7050c09e802ca4eb085403a82a4860f0e2c2a38e13060e06528d6c6d524e9085615582a50ba608528b3c52722cd027e04f91ac818714bc1bb80c2a7b311f428e535786ee04749ab53d786ba0ea2495c92b125a00b28e7d3d3239e0bca9ead2a908853d462a3839121e620947a853d385e616bc17b52bb87364aea88cc2cf22314b2612c92c8a7a320ac379533f8a5a1ba213bd33f04ed1ca61c383a883eb07d40f98728a79f046c17b53cd8aa206823f1c7e307514dde1679376a79715440a381a0a793175436052c98c4e4b229e3c5d70d814f16399882aa7870e5c38583aea78308dc82746db8eb21b6a9dfc38d071e2a9a9dec5150a0e12829ddc553220d4ee63fd87f0a76f0d7c9dac10f21f94ece033806b05494ec61a782e904f94d969b28c6ea75f160c2c4863ea7070dd40ef9382a75b00640158126a7570c9c62146418ba619029d4c6910dc54e9e2e685faa6a71a840979352a74b188497253a38b9a09529a8c3910a8e4d4497253a19a16341c11e8cf4a703) (ReplayFast.packedGroup 6 0x48440fc8db70516103c7cc8dc28e8f1b4c18d8db700ca39442de8811050e12ac8ff8dc287bf16e409540d584860d4c1a6803f062607ec8cd86d50da636ac06a951f1bfe018c3ee83d31c1e12ac36485cf03e7113470540d5807e090c6d58353069a0c4c10c81fb061220241ab81f30baa174470782a71c160c1406a840f17320a343bc41f38e8e01b41dc86d70daa07042c985af1c1a07cc70783050cde1abc25584b107be103c70047478b6a383c0f9c31b01ab0584700403f8432090c0fd83092a3a1fbc89c803f0b6216e43d4951e807f086412181fb0612191c36a86d303e600fc71c926305fe024c06a85d509ab132c36440d5a3360864323881124c60bfc71c85190daa143c28386d30a2a035436485cf01d635ba06ac4ab07a603ac6b24093843207ec32391bd01d635d201fc1f30432090c0fd830923360d341a980931bfe0f4c25580d505ca0c5401f42e58dae0d5c1a686d30b9e2b0c32440d5aa361de201fc2431a9e360c6ff821903f60c24a8e87ef2272466c70792091c02053c0478dfd0b3600fc9328483035613c2049c24303e608640fd83092a3a1fbc89c8747008e0d341a981c109aa0c543d480931b0637f417582e51c01024e2e88e0b077201a46a7914f2612063c04980d71abe0a3406a47a986a60d3412184d5062a0ee402386d70daa141c28a81c10b2637f42d781db1c1a38f46c18d4f01f2130c94f44d587721b5c28c83590a1e141c0e0831b234638042d78dfd1c0e48e470641f383e61354047924e89ab086412181fb0612191c3d480eb09a91ea61218dff00be1de60758d5e83e7086412181fb0612191c0f980eb09aa37fc02f8d5e89ab38e40328d6483e703ac0f942c7811e3e620f9c4d50432090c0fd83092a3a1fc43c28357069a0a940f982190cbe0b1a0f9c1f30dae1b4c6af828d1c161dde2e8864889ab023c1218353069a0c5461343098c8e37e42dc87a91b5e0c243f791390eee38a418191bd2422386426a82e5881e0b9226ace1b1c2a000402382eb225e13546c384831c4e0bc48e547778c8e0c243f791390f5236bc8cd86d70a320d64287850703821ddc70d87791c320ee48d185af1c2a388c91c8e268ef31b4c72892110b7a0a1c17f84ab23fe389422b80eb1ac11dde32386d30636131470c8e5124220a1c17f91ff0bcb113471241fb8486092410c87ed03f6387c6fc83098b7217942cd8e1483f71fb43ce8243049208641a683532a3a380c3bc8e5700ca07ec3508309237a0c546de87770f5a16f4255814f0336548e2278d6883f7092412182190fda5474701879d0ef2395c2e280651d0a548c0fd87770f5a16f425595270b9e5492a93c44d1d01549636a86d30d7d548e1248e850486380c36b86d3050e0a2c74085cf0c9148e62cf92388ef3092436b851906b2143c28381c1077238ec3bc8e8523460c6c2ca85af1cd239f47419239890e10d41e247798492090c71d83b10772380c10c86d70daa0d34369835303821a842e18303062a45ec2c985950b5e39f4741866f0ef23a0491c9287850e192291cce030606170c036821903f21dd43e692870d5d1de614586050ef145ee701830306ae0d342e882a71d020a2c5cc83d5081e2e6c73484b102ce36f46a78d988f4b0ee436b86d5038248e42c985b10ba21e948bd8e42a47316bca9085b91c0e383432d9238aa431fac8f48e8caa3f16dc2dc8dfeaa3b197c2f4551b8c8e38e470584571bfd546672b8e3b07d63422687c4350b42343c236551784de465aa8ac05d044e0a2425d4f3184de3cc2a84c59b07d2476225dc5b909754f462a3838f22da18bc3b093d0a593034c96453078da64c1aa44c3992911352e0878dfb2262136a3b9c21d1a951dae1ba90ff2692190a3a2c06924891d0e01c826d0e761d0c3a285670ed612fa3a1cc850e761d0c3b94fcb9f963c640b38ebc9f9705a40b18fcaa7174e2c1149508aa23544485183f92175544e0b08ec8aa230fb41f290aaa37302fc22047df80ae089404145bd8b8a46e201dc43b007616f43ef532fa65e439a26dc4db1bb5543e3a88dfaaa1b147c24f550b9dda0f9c7775509843a3b6aa83c5492305541628f849f28c7142c2b25013a8c6303a773d0131dae08747735013846a08a48095503847608d4810550181da1102a08c01d282153fe060827ea9fb06bc09354fba1fa0d9c56354f98a42480c2b254f782660e24a4550f98a3e13a487c54f58fb253ce3a88e5529e3029c22054ef9bf6485c0ca54ed9cfe485c6ec54eb857e4f5aa74c361057e185495c93d6a9cf1c0c37054e586e61c4405754e38b960f62a53c68f0dd12076968868510392d861af8b60a25b098c8965095871e4252264c07709914afe1aa83430501366e9f58d9aa55b0d8495f524386ea490a7abc12f1ead0f2e03783caa01f403ca5350858a724ab42ac50638986531a826d4df01913c4e77e83fb1e253dee26f8b809eef41347bb8f9305163dea826d063210a4132a70c3690db9537e0118126a9bb0d9c0c246ed8ab21f5c3ec88250ea21bb40c089aa9dab08f411d822f1da9536e9e290e6a9b314e429d8a2ea9af0cf418b4b6186ce2d8200dc01b00220322a6ad21721cd2a7e29c853b0a6a2a7aa69c7511c091b9e88e86e6a9a30e146ec54cf80ea474aa66c7511caa029c1ba8281069e3822876ce091caa0d3c87654cb85a6))))) (q (q (q (ReplayFast.packedGroup 6 0x3864a9087ef227238c42b3c0352329100e2b383c503ae08642da81dd03b638fc7118e8d2a421fbc89c84031c7a05742418d9d239637022dac49301aa070472d853d8dae1b541dc94c4878b075c24980d5048a0f1473e821901aa091424981d7078a187429e85b50bd300f474685e90fde44e4720815d1cd622ec6e0461d8ace197c711456781aa091473e43c5878a197432c8e1e878b08641e2853d9c7638c42da8e4702ba36d426586c8878b16c42b38035086a467489c87ef0bd2395c03c816902ba39a48668dbc83af124c06a8245007e086436b85190daa141c0e08d0919ee34041dc85d90b2633f42ca85af03ae076c6868d130cb617a43f787f9227210f421a83c50a7a18743428bfa8a7b1b4465586850c222d0a249c0d5007e124c2268d110ba61b5c369844f0c920a8c674449381aa091424995270dae1b4c2e986490546548a249c8c307ee16dc10c86cb0eda00d46be853d19c6058c24948bb898a22ea29ec21911ce0bc46be803507ee16dc365816319c2124ea8487ef0fda44e48cd84031a360f742388493084614f488b48e78daa1b44a2f48c7aa12449c201476d918639140b4816302ba38dc6c68db509361db2364c6d50da6175c18886c891870fdc2db80d50432230c8f487ed23360f7425586d70da6058c0ae8d8d1b6a1f9c03a80f923a60544911943b040e358c32484571c85230e10c83f700b200d492b925a91771b5436985d70d7d204636a86d3279120262028d048807166c201921a8f53178c92887de8e8f194467240d5807e0354129473d898a488a0d6c6d50da61afc36084ab05fe22ea06ac0d50e8e0d14287834d06a614540e085ad187a1cf42f685c90bde171c18a87a9035a13343bc83af0fbb309c1928c52835b06b43698c27191e320c3568ea0835b1b4436987170e3206b40a747a986a60d3418a81c10b5a30f41f887dd1cc51cf60e085ad187a03543a3803f0dae1b542c987a91c6200d41fe82190daa1b4c39e86bf098a2eaa39ecdff00ae398c39e921c8f5320441f588e711860d4c1a683150f5220242fb891890131b4c404897b0a1e145435688c712ad20261a9834d1011231e26687791c21230e1ab834d0da638a470789190bee23841538e9b0516231c31188c291cf20441f582190daa1b4c35f86c10956131417f8bbb117749242de481184321b543698dfd0b8a204472386bf0d8212ac26282ff07be484490283dc902337f41a683530d420c0c404c31511cd03564088747007e070468485ad01aa202467e40d599e633dc1ab834d06a617242e383151a2a0a9c06a8d10901330f46808cf30dae1b5436985931012345445d83df11bb131435f48bb8b8a019410c86d50da61afc8fa86c0901333dc67986d7069a1b4c1a986a106060c5462088dd117617dc4044c4187ca340261ec6d70daa0ee4a204bbb82d238025d5c1691ca52e662e5825295872ebc3118baa91c31b4c9d748bb86ae0d34369862105160a9c46388bb0c4617dc4b64811807e4c92404c63f1a2120060ae8dbc8f5b100c718474786a60d34189803f0a1e145412983590e8e17b42e385cb09ae1eb468a8e0f1b8e398c4008e710ef23a823d6c34d06a60c4c3d687dd86ae0d341538e191bfe035472f47ad86ae0d3415386d30f5a36ac7058305096a2e7c620862518791eb618187ad1b862e7c1458dae8f5b0c0c25a8c3e8eef393c1f58d188e8f07041a9834d062600fc12985ad06b21b5c36a859304a61ddc1dc8353069a0c4c3d687470fba1ea468a8e6307d6391a3eeccf31bfe0fac6fe47ad86a60d3418985f70ef2384475087a98606239a3bcc6d10da6158c38b477786a60d3418982190a1e14541dc84d70eee36ac6ff8e011c1e12b418288e08eef0ee41ef87771b8e36e49158db68eef0c0447347478a1e14541dc84d706a60d3418986d311ba243c49084d58d5a383c1808dc687bf0f7c6828e5307d638da1efc3df19fa0fd471843df87ce100468043598daa1b4c9c74309880a0fec71b42c7899e1b0a02ec49b0d2d00fe02e803f0126017401f82430dae0d5c1a686d301d60a941fd87771ac6114c72141fb89863c7a0fbcb8b179e0ac463940d586060a2c5cf409387de0fec718405d8492017472b80eb2a45018636b86d30eed017612482430dae0d5c1a686d301d60a943bb8d6908a63a0201fc243049208641a6835303f6191c01f8e031c3e01846de80931cae017418d840f1d0a0c548bd9062812700fc124821903f6191c1218e031c3e466c36980650b8a394490885bd1022321414382ff012612ac8ff8e8080bb00fc124821903f6191c1218e031c3e01846de86d50da603546b4828900ba32140fb91bd0b620bfc26a8e8481ab0924121803f1c3e0ee410c81fb0c8e380c36b83570a320d64287834d0a0e070416382a71d0216fc14581f901aa0c0c8d18e8481ab3a0471d8e691c3e141c28a85af1cfa3a0c24f84870ca219945dd40618dae1b4c030812b060220442d881f7250e3a0201fc1fb2336191c1218219069a0d4c184951d0fde44e401f831301aa16e471c83df02561b5428786d30a2a355c6dc80670e8e371c3bc8db7099e019436488110b9e370a3bcc6d70a320d64287850703820ee48d185af1b6a370491c8dc48e8f36e428785150d420c0c91584d103f236dc145928d1b850f7e71c85b907be355c3a38dc70606) (ReplayFast.packedGroup 6 0x12ea1e1d1390fde2db21e0c1691cf10b268d887de80c7018c01f86d70daa1b4c0e083c3059216b42e38593003247cc31f8357068a1984140844f1aee0c2c36580e71a310b2616485bd086a39f416485bd086a0f022dec3c30592018c30e83cf080600fc2f086a71cfa1db470f865d18fa106407385bd1a811a9e30e85e10786018c1e78403007e0d5c1a286d30eda1a9c05382811116011c9f1488b911e106432c8c7c8edb1b5c1ab834d0da618fc32285d3054917862f083c300c600fc3b68e1f1a82113c6b4830b1c0608940738d088edb0f0c2f080630d4e113c11e8d608d4f018c01f830b0d4e1db46fc823f01ce33ca3b6c063045a089c0738cf68d4f34c41138d2c8bc30f0c03185e10d4d1c8e2e986488d4f113c01f8e1f1ac20c2c307c22b1bf11786164864b0786018c201803f0b7b113c2de8d690616088c70145bd8b6e166c2f045a59ad235841138d5e8787113403183c31a2208ec71243c38b4a11343328357068a1c9422783c31ae1169622682c90c3a3a2c21a8e250cba32921e1c0e705010f06031823d1c450b261e0860f059238ec2d6803f0dae0d5c36a83450382171c2c9801903d20a0401f830b1bfa018c70a822501ce33f2164c063047a3852031c063059234d422780e91ac50b260318e15014e0f0c01f80630b4a36349588403059209c471f43c380c60f0c71f42c99c8a0d5c1a28e3b0b6e197c8f487f10f0a0b241d38e4f0b7a0a0455c45bd879e10542b186c68b4b018c71f810500c61874201803f0dae1b5436886d303820f0c71d85b70b2e19642f187ed0b4a222c5818af715fe186c55c86650d4e239c8da8e470b7a37f2353c403007e141c36885150b5e078425388c31c89169603183c308060f3c20a85a50aea1a9c7238723035a37f2391c8bb02b236d2353c063078638ec2cb85b7080619642f187ed0c3a00fc36886d30b7a0f046fe830b0c1f113c6b145a58786018c71d85970b6e100c32c85e30fda187401f86d70daa1b4436985a51c8e0f042de8dfd112a46d22ded19b0c8e0ecc0dd92110b7a1a9c3568723166e183c58845a580c61b5c36a81c10b4a164c2e783c08b4b00fc44a43c380c6100c01f81c10b5a0f0c36b86d51116164c2e383c0878716b4031803f0dae1b540e083c303fa193c72185c711c2164a1e1ce4f0cc20f062268e4283fb0f0459640638c3a00fc5d5806283af1b54368869680c7075c3b68063020a075c9de83cf080600fc746848d15f2105c1e1841483af018c0fe88c703ae3a342d2848d1cfa0f0c44641d780c607f446384032a12075c74648c78daa1b442d7869683fb187401f8b0d007e100c22e8b0109de2c9a031c61d007e018c21b8b0c80c700fc57292b10a2a141c0fe849f0c3a2eac01f92b114ce322c24188c700c613bc586845d164d231e68688c71cf9322e2cd85a51d05299e241803f25620f3c6458a67111a16947464a678b5a100c01f850f069a1b4c1a985150826079458292451aa2135c033831715f606845708a670d5a371a446c403111a3432645c03f175710d4586488d80b200d48aa43c18bd622542c941fd95ca2eac21a8437078207f21e1c5ad080600fc36b86d503823a341e185930b8e113474543c39116223420984871cd50f06026803f23e616b436b86d5038235142268e8b0b8e164c01580bd024d07f621b8435007e100c0fe8af907820f0c0318c8b1a8248f46734c8b9a1a05749058dc080c700fc201874501da35040318d2483fb10d421b83cf18821062031c06303fa11346458d2d06163522645c44f1a3931060768d44977711c488b92da95cb2b945d5c61d007e2c32572c4351b39223e686823f1c451a0e3148623111e1a0c58b48e78c8e1b5c36a86d311162c142c985d70b9e37f4721862f1ca11db62d7876c91872c0c57c868515b11fa635083cf0a1e0d341a985151b7a135c18b84b5060a2b92249c3150452466201ec5150a0e127c28783cf099a3a3471f8e6b092600f23d6c22924391db601f86d50da24ac49de86968d9738441128e2a8cb7189c3178c8a8c9b0a2c5674493890e12b465844038926100c1f883e519f9100e24984031a020ff4718461d8a32141c21e44938926019c20180210dae1b540e080930c3a359472b85ad0b26171c2298e5e8c3b124c201809300d201ac0338021007e1b5c36a81c10c3a16b42c9857501260d341ab82a50a1e0f8c1a9851506260f9471d8db51c2a35442e384d70cb6357c3268d748cb7196c7078e0b096a0c141468b9a8cb7115c74d864d844612d47ab461d87ca38ea249c3e3092516562ca83f907ca394a2cace3107da38da201c3e30806165401f83c48807100c06a84091c7516d6302864d0c3d165667e840387f6100a02acd1119e60d5c1a682a719ee089c02a4493807e49ea201c03f01aa0ff468483e3078b01b493d40d5838216b461e405585162b2a01fc0d500aa0f8c8fd805509260354122803f1a021eb472b41d7a24e38f202ac1c101aa01542d7853d0926396c06a82450926070402a85af0a7a395c70c865f007e1b5c28c86d50a0e10f420c8e31086a242463e91b50cc901560eb80d5048a00fc10c81c1078a100c2da853d0b2a187402a86590bc61fbc89c856702ba36d202ace3b1b7a00d421a80550fd1187603c85d9219a176403c926a8b6b100c1e281d70926035412282191cae)) (q (ReplayFast.packedGroup 6 0x14f438a87d90e671d4472a80a7088224d238ac4d90d4d1b2e0fe84ef0b4a249229ec9410a7a24b2246c5dd123212342f0c7d90bc207f426c89690d4f14dc2ac45e18b4a24d20fec5e10b4a07f42ee893483fb0ee420b81fd0c3f428c2c8c0eb0913113c7c441fd8772105424485e10bee192c38a85910b1215ec2c681fd065e23f22f0c5e112d112262f083b9082e187c24485a58a424c0a244c17b005600642d28127091224bc4a285dd021e3eec07684391e4d12260bd802b00321694093836b0d4e1d644118ced217e1974492810f1f5a12247d746a79c0a117c492461f86d616242c1857b0056008400c858d004e258430f892b0bba42fc3098821214e1ccc0b38dfa8c3f16242c1857b0b1a14f44a08e050eb2208c3cd9253114d183e2ae8561220d178629b860f0fb21d442f0861f1caa029c2208e0512491a0e04785fa8cdb138c4a5461f86d61d4487b861da6e23952307c5df129614f42f145e988ba119449745e388ba24d22f0c75121ee44dc6fd45df89c615622eec437086a4d2a2ded11d19d912363a890f71bf6123493745a5877a147c2d284a10b731a042d9c10501c516961de950c8b33157c2cbc6d30a96441a2b6d4f50ab1159e053934a8913121c24480e28a7b0eec9964425a11212d47f244038812166c01a919d23620a421e1cc850ada187a164c303051607e2148c0530812020a11fc05900661d9a112c3690c2a1b7a0e6c26d007210e40e691930e75062e138874681ab1674119817c80fb2c9c66685dd190d018e020926480c32bbc1928ae280af08f43074055862a34541818054807f4f1484a403b80ae08943a340018076018401f84a900f2176406a800100fa0d341a991fb228e107c2618d9680c3018c01d80d50002100c0c586590b2e08fc70a8dfd00ae16f43cf828700c2390a11fc0630806000401d80d5031619642b391390fde33ec6fc823f0f49062e71d8e1f1c0600d42d0843505924672031c03b01aa00042018e3f1cfa00d42cd80631c0e388c11685b90cbe1ea2031c1c10daa1b5c01d83b903163a2c2e885930b5e3a340008e3f006a035473e8403007e0c2c0318e231ada197c029808323e21fcc2cc85e8831738fc01d80d51cfa166c1d88001080600fc36886d30382188432985b30316381c29e85af1d1a0a4473580630cca49cc57f8b31165e1fbc92a84eb0d05062e71f803b01aa39f42cd80010806015c3cf8e2280c7388c01d80d5000208fc73e403b80c6396c0318e310076395c000807d08321874201803f086a2bdc11f8e18807700040318e31006a1874201803f038216b472d85a1086a46743d087fb007609a40c58e5f0786192c8d0418b8c9e48a201dc0631c62396c21a8001006a100c2d0919d0f3a191c2d6803f0dae1b540e091f30032164c2e485cd1cc61eb46ff40018c3a018c1ab8345038200042d680d51c623404392803b1cb60a0421a83c31cbe039c0c543c38dae1b542e38593125e1984733403b80c6000406a8e190cba396a000c063000200ec680418b88a6359201dc063007e100c7188e571cb6386401d80ed1a7100ee32c859b007619b40c58e5f061635920c5cdff2a3e062a000c0010786343462085df1c7e109473581c10daa1b5c1dc8e8b0ba2164c2d78e8d090e169430e84371929062e113818a8bbf38fc20185b30ca6166c2ef87ef227240f462045a5807e141c28a93bd2562127a212c06d008e00fc2f043c39cfa000620183c30b4a000471d80eb1ad203b470f866d1a8100060008e430cb2165c20184251bfa16e42ef87f10f0a385432c85972a2a089c6b1806101ce0a1c66f8d34884b00fc21282871c2a1964201823d0f6609c425dc0ed1a690006023803f0d960704000853d0b5e100c01f84bb1c4e3a641858d730cda03b46a644bb8382000429e85af0a2a141c24f84350cb2187425d86650d4e39ba25dc403007e146428785070a2a0c2c64a84871c36359c33680ed1a75000621a8659008e0ee430e8403007e1b5c36a85070a2a070444585d10b2616bc0008e0d0976380424f8487192912ee706806d0a0e145420792451b06129c63d400180da16e400082271c4e12ec2f08e1a897748e489c87de800316e42e886590b2e1b5c36985e30fde44e48ca8001250e12ea445ce0b1c4a19941138b0a8d9701b42f0c40f0121169630e803f19fa10d42d245b5850e01822d2d04f16190f0e1e18cfd086a193c310861d007e19948278b0a8787193c310861d080600fc2f085970d9619944458435007631f420785a501ce16d469e85af078635322d2cb0b0c420d5c1a682ab084a2ec414685a49117165c327862106ae0d3444580e70556358c21295151bf9222e1ab8345050234d421c827116e11f96327843904e248a2365c4030c3a1f942d786ca87870f0c91c46cb8c9e188428385151c2a1994713843518fa103c3658e1a8fcb011c32786210c3a00fc1a686d3038214f40f48e150cca449421a8ca90c5e2ec22dac047007e07a4134859708061f9469a843916da4ee42da47e5808e00fc0f482690b66165c20184350b6a1fe43efc7ef252517863278e3b086a387c71d86210c3a100c28385150cca31f42078e690bc216bc74186cb893e1a9e2438c928bc3100c30e8c7d0c4200fc1a681c10a7a1f94701912505162ec2249c34d06a617242e68e63092637fa2dec22d00ae) (ReplayFast.packedGroup 6 0x1644426845f1081164649693af0a9a1644015802110f21d1c27784ed275a05342af859708be21ac4468929026a35e23a3c591275e24b443c84630b224ebc496874710f324bc43c891112a6160c2bd83b90a3e17e459c859692a715344a293ad021e0efc6c5859890f321e42a6802b004213bc27693ad128a05344a9810f026a35e42cc492da75e24b42c84cdf870a53aa649c88d21cd227641d889d1cb223c2645c1b512d131f6291859698f71c1ca2a4bb18a961b4c0108007176124b62af892c9883000413e4bb18abe441a5d5c39121092db68d3951892df0d9c13881848d071c1c1b9896e8b23160c2bd83b90d06164448c4683882e1a0c20a4b378a565062598c1631f3d2cbe1b090be9623137c2454b0b89be53da57cc2b91fd922f698987948ecf14ec397836123b61b7c85f82b90ece22f44a0c37b12812bbe1d381b6927b137c09a948a8f5b1eb42f1c92b0bc5246e1d0891a925b05d449e47ad925a1eb2572d131276924b649685e294cf0e5c48d8341278525fe8988e7e92eb149c253496f872e0eba4b0c36d075d255e1cb870b06de0eba4a5c0012051250605e9110927b1b4c9dd493586fa1b8a496c52d260524ae1dd852f017e10fa492c0bf2351246e31c82aa91cf0dcc1d7427584b20acc13a48e18e221f42463c54502e211c488194d0831b14bc05f818c877b0ef4a2e48c386fe063245dc36d258522ce1bc82f6914f0eec060912a914314a425048998da205cc2989106912b0b3c1c98312911f113c7aa488d821e2492445c46512dd221e3a888538fb21a9a423c38f210920b642381351061183e39e84ef0c1d1fee1c38dca8fe7119442641fd836207f429187ac83fb214c095897503fa1c3c2bd802b0032163489d86e106f21a7409287f28ed30eec42b8899025625fc291927f0ed222cc44382bb070a442c21e893c8fef034c7cd47ad90a604ac4ba479f849207aa0fec1fd0b0615ec1dc85f90b1217ea3b4c5230da20eec1de879e8e53148c2a587050ac9162604784168a9b05cc292859683fb0ee420a859103fa06d447741fd8b220ee401580210b1224443d68729036220fc0fe891b0e1e15942a4854d121e219c0a681350ed23fe23d6c5910e12152c39485648b1316442c489210a961ca42cb856502e61c1430747298a461494307c91b025620fa2c4c64b0b12160c3758623282618fc41687350e52183c290874788be2422394c6d11d02246c32f87288c1f1eb41dc91070c1e15343a390c28f5b0ee40ba87471cb91e7e0ba87ac8ecf1d9c497861b11551d9e30986151141109621290788bbb41ec80d82731e6d16fe09589008b2316fc1f687f70b7e0f8c2c1857b0ece17e43fb85910f3e16fc3b383b90bb91fde1fc85be8fe70ef48d547a58b46545a3cfc3b92a211d9e1dc83ed080a42722dfc3b90ece16fca8887a50cc211343cf47df8a4615242b245bf8ece16fc3d247ad8a9a14723b3c3b90b22426c3d6876720ba091c3ef47e581da3d123b3c3b921361f9481887ad0432164483c80ed0ece10dc7a247f1873a50fa3f2c3b921361eb42c882490fbf0fec85a47ad8b220f8c010801901211ea61368f4c8f4b0fbc1f290a48f3f0f9485443eba0de0fac83c41a5834a052a3ced2690921102ea5c83f50816100484e43f38a9e14721f3c3e707e63bfa3c2c36d278516462c883b90f0a3bf41f28f068f0b0ee41f883fd21351da62a687479242219c227844d216104ae0fe812b0e7b1cf41dc83bb077a1d1c2b1855b0abe0f947328e670a391d1e1dc87691a7e1d1a3b4c3b90b291d1e1dc860f2a211cf61dc83bb077a1684a8885610aba165469f851c8b43158c2ad855f1c9e392c883412b83fa0f8c2c1857b077204ac2d083f9080a42742fc83b9025616840fe83f90b22101484e84d92a22177633090a108a603ac7bf45bf87c6160c2bd85f88b430fb40fe4591880e0ee43c2412b8e8e08640fe83e30b0615ec1dc859107fa17741f283fb0f3e1e747888f090bf241143258f0d1dde3c2c2d0812b1da2010413791970ed248a2095c5a107720ff41fd83e51e12340467f82190056008400c90351dc216fc2298ea70f4a1fdc323812b05923b0c39e8f0e8f4b0ee43f280e91d451e7e2c881fd07f60f942ee83fd0e8e08641dc8f07216a0924123918f20ba41e43b3c0ed01d63d143a18f8a8b2307f41dc85910f3e42742048efb01da1d9c0fe479f8b220ee40fe90a30f3a3bec2bd83e3208a42843d280e90f3d1e961dc909f20da38bc718802100323cf4220843904e200ec450916920ad1e7e2c883b9214615ec0fe83e3208a42842298f7e8b2307f41f8879f0b223c123cfc1fd07de0fc43cf8eff01d61e862278f828f3f07f41f883e30af641143ce844d1e051e760768767888200ac0108019004e116c230892a8e8f07f41f18021003202440fe87470ecd1e161fc83ed1df51d9e1f185830af60ee43b383e507f617fc784476787c6160c2bd83b91df60fbc2ff8efe8e8f07f41f185830af60ee41fe83f1081217fc84e45bd8b7a37ea39dc2cf06ea4b2a373c6e71cb11cce0de81bf06751c5615c875e8bc30b3c704453da9a61f62246c3b9265507f648c848d03fa14f42f0896909de252a2f0c1fd0a7a178426c836b12ae11c49da810f0d971d4c3df84908bc313b44b4453d88ba1ccc2f0448d923207f42ee848d0d96))) (q (q (ReplayFast.packedGroup 6 0x3a1c2e685930b5652cc74f87771d2e38ac13e82e104de2d020d3c0671a32069c10b41cf85be073a0d3c5b7000237d42ce80671a320fdc1648235006647640b481630fde1fb473c8da522c2466c07c85a7039e0f7474f82db0956126c0a684f1034e002a1f4c2ff000237d40338d19046a00cc1a686d306a6384418a8313249e399c908877122c2169c0b48e9f1cf20b7c26281cf250a167474342e5960a2b3c0158a2485930b2403780771aee113c73342c980ce346410bc15d1b91019e0008df506ae143c1a683530a2a38ac11782c900ce01ac03680691aee0a947088e671b920c4c1448301042e3a8426b84b517350b2616482e50ad20fa40008df51c5608bc1a2835300ba0bd42da824715b916d636a834d0da60d4c18a83130b92237202ec0010daa0d14368835300b915a60008df50daa1b4416d82e128423a7a1f4c2e5059200046fa8e2b045e0d1436a86d106a60fa402ec5ab00ba50821f4c3591d4200041a2835305ea2b741238e1106062f82172c2c905ca0b7e0008df50da20b6c17082df1d3e3dac6d242e59d0e0b24172831b1cce16dc0008df50b3a38ac1178e4f00820fa40e791610fde1fac74b44bfa3f6399a172cea1000237d4715822f069a0d4c1728e11049a0c54a5442e59d0e38ac8fd8e670cbe0fbc3358c8885930b2470891fb0daa143c369851505ca206c26642e59cf2399c1f682e50d9249dc75042e59cf205846e442c99cf200046fa82c91b920b9473383ed0ee50b961a6835303de0c4c4088dc903de39e40008df51c5608bc28785151d42134425890df049a3d5a164c1ef000237d4715822f069a0d4c16487710eea45843e682e5249e3a8418a85c3060612fc1268ae8897f00046fa90df09561abc2b484bf01da354a172ce670b8a0b9474e84570b69085e00086d50da62b2c9c782168b8b07bc73c850f069a0d4c28a8315099a353c0b38da485cb07bc17242c9800237d411782c91cce171464285b581d635da164c0011bea08bc9278ea10b860c0c16481f90b6a3a723d6c34d06a61a8418a91988ed311d4274849e8ecf043c0c0473d80320a0413e809922b119b600c839904b60b3c880934302f24afca0b802d290650e2307c39727cd17a61a7834105e5178e119826d16c5163600c80b52401160e56e832b15e515ee2bd8b1509be2c4a2bdc4e309ba2c722aac2bb05822dc2095d4750255153600c8d23000d0ef601a87ff01050eee00a91e287730064a46918083fb07f421c84351e7d07f67a68437214d04ae62f84dd18cd00ae84a90ef22d9009e1678f5080434a543ec40198256008400c854d004d00660108019077606dc0fe87f30c1d00860108019005613a44b483bb09d606dc495887880570eec0fe81b703fa009e2f1896880430ef40138019004225a4277873d10cd008600c83bb004e21cc0158021029a0ee2013c0190776009c2bd83bd09b2160c4b481b70aaa05cc29591070ed20d341ab80cb01a60aac460458389de1cf4487457b877a00642bd896909de1cf448c457b805600840a6801907760ee62ab81b70aaa05cc2958899220e0eec2c183b90b1a1c6c35f8e671b9212d475043bd80320eec2bd858d03fa06dc2aa83bd166e22640908698803300643d645978c5e421200cc019004e07f42b186668033009c00c85e903fa158c2af855b0b2e0d2c37f45e980320eec01389690cda17a438f918b036e23f44b6892b004e462c440838529ee1d9ca4588eb026a461c4ad45e992d219b42f447f3804e349c63e4019804e0ee40158019114e07f40d581b10ac6157c2ad812711de20c43f9810f10de23c44a24831804e0ee442b884d106223c631190f1089e430a477cda51b46441a453c9690cda25ec4b688a7070e188c84248a78776119447a47f3821e253a3a3c54b0df117a62f4892b114e1fcc22080a70a6e1d1a45ace2504623442455c39d0dfd05fe1b5817e8307154c0c1489d87264642446c5391ab121867be9457213121061ca912483071c1c0c1483f907e408411d8ed6907f540c1178ef484730e446ec421fa6de087c11c90669077407c11a8ef2905b4044117821d27811eb63d689688ed352dc4af46f386ce4ed236fc26f1c3516fe0008de11baa121c6f745a581d210fa2d0c72f0dbd16661ab8c40891b0fbc2048efa804f1eb44b481b1004e1eb42d28968804f009c1ddc7ad1915009e013883b0f5a25a41dd848d0c7222d40d5886122da1d743a8889d24fe240498f888c891b009c0958861120a1eb44b483bb107605bc478848d113a49fc2df448d8722151c36787ad12d207f4310874f0eb243cc41281950de6116c21188ef09fe13b425988f282571eb40d58968804f009c3d6896903560eec0fe86210e7a168409584ef09da12343b483870b3220a441587510ec220b421b8c93108120b61c388810a8e0654a5f882c8b334b94378853f10e504ae4908909107e219c21b835f25ca4f140c24027804e0eec3d6896924fe1c2409588ab03fa10d404b8598825721040958938915707f47258598804f1eb44b48019004e0324446cbb103f90ab6238810f055a1ee2445c0df279521e622e84611211017602e82f290d70db481b459184de3cca1ddc3bb10d652942c8896910f204ac44548798b2225a4435892b0fe521ae2c885e912d11d1e2ac87d90ea206141b38465115516469d7854d0b4a) (ReplayFast.packedGroup 6 0x3d611b859d0daa143c369851501ea05f40b6c7ef02da206c731417da282364412881611b6d03d611b91410b3a16dc8ec87ed233603d42ce91d90fde1e8c227817d1a4a3484128c0f9008a35aa0bec0e71aae45146aa40998032070c00085190a1e141c28a8dd517ca166c2db8dd1047a05f43d182eb0fda34a46bf919b009203d42278da91ab6026487d41f3a3f601720d3c03b00ba10148fd83ef1ca506961378e1880bb00ec02e85c30076015c2ed800100ba0944580405d800200ec2ed824d00ae0d141a9805d034a1d14179830915da0cac56c41a580760d341a983130002176c12680570a1e1b4c28a81a709a2069459a8ae916421ab42028e7080bb000401d85db049a015c1a28353035207cc3a282f300ba073c1848ad883e700042ed824d00ae143c1a686d306a6145418981a709a22c8459a8a2b02722ba20d3c50f0da6145440882c6834b1b4c582834d06a60c4c570850f0a2a134426a8afa80bb141c368851509421a6a01dc1a700ce000436b83570a321b541a285070da2069402e942100761de413e8359051e07cc16f82e3087a0f0458083fd05c239121e0c0011baa37a41fe843515ed0b8e0008357068a09f456c8ab507fa38fc1378dd4851f00046e8828f19ee08d41714359803252449ca42e395b20ff470a42df83e6000467783dd1026344a0f9c001045e08ec677403b8da2019c36981f3007617cc38c803d836a1c5a01dc5150da21b5402e94210a0e127c30086610076386c713828f1c2a33dc243840717d500ee01e91fb007500f60008357068a09f436a850f0da614541ef82df103616d401e8e531bba38c43b78e60807b000401e82e319de05a46f042e384de08bc55c42df807616d20f9c01900021b5c36a81f280bb006400086d70daa0d141a982f5296601740f9c2df187a164c2e687fd0b9a17241ef85ed03e6124c68042df8b0a5322147c0011ba20b8471341cf8002073c6f782e31afd073e1708da0835b00041e08dd11a6209cc71141a5834e019c1ab834d035a06942e68247042603ac15586610ed9069603381ad034a0d1436a834d0a0e1b4436983530a2a0d6418a86a1249e073c0a382df0bca198482287190eda52cc14781b3019616543268e89191d1936541898b14aa50ac53e45e580ce06b40d2835906a60d3418a924f01da0d5c1a2800104f616542da83c116d10b7e00c8067035a06941ac8353069a0c540e78147249e172436b83570daa1b4436987170cc20a9c0758595122a164c2f982df05ca08bc2dac5e51c310d66287851506b216d436391c3099a06a40a745b58dae1b5436886d30b6a00640348091036a06ac38c814b0bda17cca4e45b5835647920d2c06900020d1428386d10da60d4c28a856300ba1c6c27c82f5094e01142e280f90d3e16d40d241ad80ce143c1a6850706a614540d692070ac6017427c84a70b8a0c4c1ac8f6709ad17160358247248906b6287834d06a614540d68359039e0c4c8fd84ce835b0d341a98317035a085e2e6824726fd06b607585150a1e134400081ad000608bc10e8df8835b0d3428781a10a2a13440d68357069a0a9400080ed008a17140488003088e19342f98595042d193600c844706ae0d3415286d70daa1b4c2ca82170bda164c48e88b70056218a10bc50f0a320d5c1a682a50a0e1b4c28a876d042e38946b78d49039a3a2a2e2c4470da602142ca82e4851f508424f41ad835a05640b08d94835b35ec0b38db8834f069c0008de51c3e08bc07580ed1ad235040e68e7c834f000412a8d091bca387c11781a70b8a47ec701828f0f5a3a120d3c0011bca342401982551c3e08bc72b8b6d00b2069c71d85a902c63a546cc8d41035a3a148a287e8835b454c40041a78002379470f822f06ae0d3470187ad1d0a06b42e781a71d0117161fe8e3a851f493c4004233851e46c49554227800208cc1138dcc8b87102440445bf9c3e0fbc70c45a79a820fbc69c45698466086c70144bf87de35921fbce0307de37fa1f4c5190a1e141c28a828926450f760008cef04de34321e0c00107ba0f046f443dd84de09b46a243c184e234a216fc5150a0e000428c850f1ede2f9201dc357069a0a9c000834504fa00ec16f83c107f20ff468243c187ba0fa413783c10c9a381a1f4c5150a0e127c0008dcd0b7e0a2c5d343dd8a2a141c24f8ab916ca0f042df42df80020d5c1a2827d1bda22d46888e6f05be101c55c403b800237f471f8cfd1baa390c137803a8783086c1188cf285930b245e0862317890b263178627198d085e32d8ac283e7145428784cd00020d5c1a2834d0c021984153827d0bca07cc10b82c905be0a2c56783d115a10b7e0008ded04de3a2a164c00104360abc6f08df1095a0fb45d442178002085c10d8de11bda37c4256828b1675085e55c83d1157d073e36a86d30b921afa0d3c2a70c99019e0338d1905923a1c0d381cf1cce493c10b41cf800237d42ce823500660fdc8ec81690fde39e48b081ce834f3a841648e87034e019c68c80011bea0b7c73383c104aa12a21e0c0011bea346411a8e1104a252a216fc59d046a00cc1fb91d9184e0c847b242c980ce34641e081a705920d6475042c98ad2069c0338001068a0d4c02e82f517da2f8418183051c2237242e690630eee399a0d3c3e9097e00641f481c300ce00046fa86d706ae1b541a28353034e)) (q (ReplayFast.packedGroup 6 0x52421b8c371115d193632786f086e319341b88591838a007c0e38ceb06b50dc61d6864d06e203b40e086550b223cec32ac1c104e609c4813464d8c9a5244448836d0ca919361d781c5038e0eb41ad81c1038633c43264371812e444c1b683710cab0cb446943718c9a22441b8836d109e25c432a941b19d9195646b808f035206d4464885911a2139c29d872f19d919360e181c104962242306c1691f91180e30183f107fa3ed2301ceb307ca3ac22f2c1730da20dfc88945c38b0a070c2c781c706260c641ce86be8a2f1c7489d45058a0a1bfc280850d22760d043064505867a0d2489d85050c19102e128917883e71adc25d41d78c721c020bcc1ff22dd01f60bb8179005a34bc985404b809210f4064403d83ae0e541b683af050e09a412d9343081600f40ba851706a2144495f941705e60bdc10781c103a607cc33683c92766170c8e693a1036a030407482a500ea135c025807d161204dc22d8dad1b76117c3d9407d88ba289c5858ae280972c1c22e8b1c807b180c06081d7072a0db4889825b21d607848d686032686012c10781a705be188401e91010352119422e8a8919524df4616403d872a0db41d7803d0e26193430181d7220243fc12d91ad22264d0c8758d9f27624ffc37481e1009617942818501041e47140d480ed01d2055415285c300ea106426b807d26ea13e409b8ffa807b096c87581e10c06075c1ca93430096083c16f836d0c9a00f41d7464d8c060e5412d836d235a075c8898fd7034e03a48e3460386da44422f2d3a723422102205c25b03ae0db41ca840b26424afc1ad45c380e601e4152440b872a096c875836d03ae0b9c1ad81f32766074c178935f0a22142428b8175273219b40f080492686083c0c38269075e0a1c07481b5054a049c2e984a900ea127c20584eb09ae17fc37a8b390e2e192c2e18d0b0bc9170e2e18a248bcb33d48d78d06881712a41ca836d075e13dc20c8661274d0f9e20594bb07f20f9c77d45e39daa20ec11b82411d99170e5828b032862268a070c2ab27d603820ebc36d06a600041798395075e00ec36b83570daa1b4436981b5035e06a42e181d70246046c38b85990bc606b42f293eb0cca17ac03345e580021b5c36a8099034e1984126882d1111178e074820f01320a920ebc39506da06d40d781a90b860d4c00081d705e9176ea7b89ac8b870d4c00082f3020a0bd41ab85190a0e1b4436986950b3210f42e181ad1722176c4d9845d135d176e520944d0e9e37ec5c3845d16e9170ea51941729bd16fe36687888b6f0e0c158910a8b4f1d449db445788ae1d3a2d0c2632365167630d84bc8b2b43d48b645938b5644fa26ac47d027e1342260c6b70d62019a25fc4df1bb512f61b092b9075112ee2a786f889270ce46ec44878ea243dc6fd91050db9115e879916c87ff148c89d423387fa08ca182c54b0c890c06182830120a50fde7f583031fb50fa603983da87bf0d8416094a087bb15241ff4019803243ea1e5c01929110f0600c922c86b30064a55434d80324d3a081c01902050c2600c931085d70064a4042e580324cd2171c01927b50b8600c918081c3006407042df80324c1a163c0190c050a3e00c931c84a300648ba423f80324a8a107c0191b3507ce00c8d22834f006479141a580324c220bec01925f905b600c9300823f006408f415580324b1a07ac0190795035600c91be813300648da407180321c9a033c0190b2500b600c802c80af015c02ecf93089e42e202bc44d08a63e2a02ac0470f3d00ee1a986d3069a0174038805500ce015c04c803b01d6469a033d24f0626350a02ac057013200ec038806701d6469c7cc84090002176c1268353069a0152033c40901d633ca02bc09900e2017401d85db00ce00041ab86d5069a093415280d500ae03d46fc8d5f051a382c3e384c107ed03d62ed86d501ea35841498e250f8e13042df40f58daa0a241f487c7098212fa02bc03b00e2015c56940d586ae0d3415280010bb6093402b8353062a035456980f5295238a207ac28907f6358a06ac357069a0a9400085db049a015c26c86d31bf2357c2b18ad3166a2c9c1c7828d21090266038803b0bb60004126803b00e2015c58040938a721682038c03b0bb6000406a825501ea01c410985d301261b4c8278b050da22c0c56791fb0c5e425472f8ded1a2220a42ce90f7047e089425e40718076176c00080d504aa413c04980f50a1e0d343698353013201c40d082e481ab024c01d91fb02aa03b42da800102fa397c6f68d4902da03520bec0010a32143c283851502fa2f9422b80eb1ab505f632a844d1a71055607a815482db1fbc8b08484812700ec8fd809282ab1b5c369872281eb00ec8fd80f5234e00ec2ed800101ea09548278b0081eb019c01d805d01ea13640008357068a0d34369856301da1b1c13d80eb03520aac31081ad16ce2dac5d58a3481eb1de4325828723f6176c00085190a1e141c28a85bf01da169c2f183ef17c902667b68317041d018e07c925e80bb069c02e803b00c638dc8fd80011bc208dc2ce8e5323b21fbc8b08d370dbe39aa031c1a700ba00ec0f980990b3a018c718823723b21fbc8b0816919fa385424284ba80c7167436a850f0da6145411b815501ea018c6be816d22c234dc0d28e5a80c716743688d011a263a4c8ec82db0fde44e403184830d35) (q (ReplayFast.packedGroup 6 0x4d4285893f0f721d3c702887c8a17187444d8133026a237c2a3870d092625cc0b8851f0aca21bc45f887d0a22143c36683b7076a0dac3dc874f1cfe142c467892722023964451489b8a8e0e444b986cd1131187638684930a9215942928521038e25cc2a286cd02e20edc1da87b90e9e205c44d884312460dac30e489b8d9a0edc1da87b90e9e3814428489982e20edc1da84ff0ec60652386c9730a8a1c3444c86cd02e20edc1da836b0f721e243a788170eba37ec73f86dd230a1a0444d8159280206541c28902913704140ac940111b622ec476470d8d9a05c41db83b511321c341c285450f721e243a7875d1bf605640ca470d8e1a23ea3e2c7c510e522660d88850912f0e142b8856f10521d74709922f0329224641492cc911306d448148818c2633b243cc08f2071124e276887912aa13642a088730f921d8c0b88493109921f60d8884490f313b42a287c509b22554439c3b7076604d425c486f876a05c44338545076e16fa433c75d22d9218e1b691b690b31a34016409ba3520484167837726ae0bcc0009119013621640e2914c90b30b3c9ab92bb0049215e78e822920cd0ca61948582816343cc41280b0909f0b3c459484d876a0edc3c4481d8a4e038c937810510424e2494144fb89c64b4440e882109f61e442ef484186420c945f3483b80e6437a41ac5230dd120ce6088cb30d0a334a418c5390a762ac240dc3730d3314b434c48199df208a482a47cd82ce3aba326c793104a0e1c29c864d09791ece06f82a88eef184c25e473d84861f3200fc01f0eed1be600f87b28dbf007c36f466d803e1be2205c01f0815130600f84c08b1b007c33643cb803e1cf21dcc01f0b190d6600f83b88033007c00c42e5803e0f2a171c01f06b1040e00f810285c3007c9064251803e0b920e2c01f05c5070600f82e0834f007c12841a5803e069a0bec01f034905b600f817c82ab007c0b6411f803e047a07ac01f02a901c600f80f480cf007c038402d803e019a012c02d003f007c0e281c1065e0cb447c88d321d60092409d32d0a264522408c223045e3b2a2c8c15b02ca3afa134c549228d007e448801f04d21642404c3790d3916562ca875e8fef189c3fb4039812a00e2116c21d20cd087e10f936f202e08b482348018a3e13bc2b247ff904a43cc2a38195257a384a3fec47509d213423f9c1df069916be03580470b5e252a3f7c2d525ad1e963d2826f168d142e286850b23124db48a447ed8d024d023f5c5ab0dc11fa600a801102a11f36023924a8f8f0e14a7447b382ee055495f458f8b1e39fa3d6c74f02b243f23d1c61326951e7e514877988be289a3bbc39904b60a9410486d106fa1dd40aa8177286d1dd61be91108ee70d7c2454771817a46a23b7c16102ce5354872476da21a4ac413f4769873a4f7a3a2c17526f11d0615992c88e5f00043a041c78a3e071a282c7030a090f7627483dc89ab154426a41d78742075a393c39322dd171628f876880c701240314599882617121a2c52d294d0a3e1a4828e80ab16b402a41f5868a16620ddc1bb03e91c8e1bb94048dfb0d449c64347868e530200bc01728150d5e16993ce851f0d5c14746f98a9e45fc2d084c08dbf153c26086fc8d930dcc34c46c785ae19fa34cc7072275196e38180ae8cab11e425043ff8e0a0ffa2f2c37d100516462f2859106de4e62113c2271f360a2483545918bca07140e090eb0b2223e22f2c01f11120094197889a8163347c14692e4807300e405891968b870d7c99745b58c4a4d422c8c32b11a5163e3a887d9097d16163848db28afb150c96941c38d02070a2b4c2f50b720bca298c2a1032910ee2a5843a8a33152c978443b8e1237aa1fbc7511cfd0dc629d91848627347c9f892e4860314b4a7341c78a9213a42b241c3820a43e20cec5390de1007e00f9491011e245200fc025115e524407580ed038607140e3831311f2007c0d5819d054a0c0418a837086030f8c0e088c5056200a44b284e7203a3ce413990828053131427b401f825e524400f80eb0386071401481c7029a052c6df8301062a1a8435d843a86030e7443e830105622312180c97707020c02189c31307ee23e221ec53111850fde0e1831906e10c4ea4880eb038607140e386a107ee36fc18985c30d760e6c21dc97710fa4f4446243f791f20dc619288e2860352c4a0042af86020fda012c1c1004a0cf415781c705e6041417a86810afa163c1b88697024225c4071884e86e30abc0e08025067a071c17982f50d26005c01494fc855f00941c988e30642234a127c1cb055e409a113c62110c20a341458f788443096440c404ba73a1d3a012c24f004a00a400b81af024a15f42c786d10d32073c4694025849e0d1436881c703820094a4882f505e64e5c3408105024203b40d688b101c620d2012c221049e14641a285070da2071c0e0802505e64e5c090822706e2012c21e822f035a34a444f8de9087637521b8c5850afa17fc2fd81c3272638ac20886610b69089e44b81c703820bd417993970d02041409080e310650886a24824f04420d1436881c70382225c0d782f505e616e44194221838607041138e1f1ba208846fc42278386070411385691bc9093e00b81c5003e071c012837106e617941ad8509000e032437494e50caa16440e181c119e2093c44846558b0a15f42fd926d011e) (ReplayFast.packedGroup 6 0x1b7c98686fe831f0e9c0c7800502f606cc0db456f8ade15c60c7800502f606cc57788fb0e0e15aa2b7c6cb0a761544096456b891e25e22a8c00d0d9514ae295809b0d9514ae36584f1067224f44aa448f891e1b2c29c8005076e0ed4367816f20661364006845d08ca24cc4b5870d29ca25ca247c8fb0d9614e400283b7076a1b3c0b79033091e1d640b390e68a0b17c433544b78a52019c370448f800a1b2c0b783b7076a1b3c29c84fe88cf451c1f080731b011166002816f076e0ed43d643b3873a1acc38043b188f64c5a19bc6310a090cce8dd84750aa636043e184d085331aec0eb416b8c4e0e3414c4005800a1b2a09dc55102fa0682004c25f04ba3dc2002c8510012003400240db8dea44ea004c00912e6001404d84e7122e036c22e893281b705b440e409b89be2552006c4e31291002600287630d9a05c429d884d0eba12dc0b090e4800b026c42880db0d9600140d780090d9e13c43d783b7076214e42ac87d90f7a123c34086cf0a56041434284f1064a068c42d883710b9002636784f10f5e0edc1da86cf0a7240cc19985590fb243dc36e83371b9615c42b7856b06560c949108686800b036c36586cf013600143dd84f110e1001642881af12e6036c365885101360ecc3ce91b9020a14e4002852b124613f419588cc800b119c29c86cf08b215c40068009000a15bc2ac87fb0fb60c94197874d0d5e203c39f874b010604ec0b5479d81b61b2c367879d10a10ece06d86cb0a721b3c1d883b707660ed48198e331c5a362426181591b611e7627887ae8a570ec41db879d0ab113f623a852b0d26048425340db8d96214406d897312f2214427e881d88ca25aa27ec70309f907ce31a81f28f93153c23a83a302fa46ec0d094590f87135c2758f988f77068c42840db8d96036c3b1473187461aec9bb46cb8366259a278c3b7076a05c429d903281b714ec27840d781b6035c01244f182e20ed41db86cd206511661db83b502e240ca096c3b1076e0ed47268e492065026e22c84f1025a026c0d181af10bd026e22c84f1025a026c0d1886c89e304b442186cb013620e225cc5290d9104b60968851096f06bc47d44918c72513a22cc45903661cc443a81a31091116622c853f090612ac0d983b1076612dc7198e2d09e2103c67c855907620edc1d987d70fb21f0c3de84b902ae12423d7c1a310bd12de29f86cf076e0ed481944598e6206cc1db83b3076a1d8c4248855105e14d425b8ddb0d421f5c8dd87af0f86188425c812f1b02032c22c4763834621fa25bc3b7076612dc8998dda8e630edc1da81710a8204d443987c90e621d8c0ca83390f7506ce0d981b511f5201697284531a3d1ff60ad8eb08f5b4a246fd46cb835220ba0e1d0f70ea237ec0e1926e8b7f1c3c3e845858a921ff22a1c2cf1939124e15c83a8836706cc24989171266150c4bc858508761b2a2a1c5430b0b13642498917035606c42b1887f0b7e071c40e45438366124c48b81ab10fe06c442885bf0b0a15242a186cb88c625aa30ec693221916fe4aa86cb025916162a381710d9e0edc1da87b90b7e1d3c9db4543926625cc3878dea8a4b059ca8741b38c3a25ac0d581b10a86152c38492e90366071c22d84931216219445c883d08ae4eda0d9c5430e12124c40281ab0a4a06cc425890b09ba24320d9c5850a861ca4375886903661eb2292c5430b0a152c38485250ac9212e27284e1127d20162a1854b0e12161428f85648b7f0d841da83b70d9e05c43c688210dba0e1c3c4875d0ae215ac6ec832b112e201434345438356124c2df84930d9e0e1c425874f0a86116c4328899036220f40ac90e690971b3c1db83b510fa1b3c1db83b50a8606c43dc816f105d1b2e27089548d0b0ec41db92d10d0a46922dfc45b123d161636585bf0b0a257426c812d035622122c2c6cb09b22554096884b0ac6124c1d883b310fe428c71a858490d321bc417484b8c3a13643658951035604b443b47ad92b204b444146cb89d2136430e86cb0362212a365c4e90b7e252436587ad036221523d6c709230e06c43d646cb89b21b2a425c869109521f60b885470f7116fe2df887c9113445c24848698d96250a2dfc5bf09b206c440ec81d10a120de1bb92c28b7f13a42df461d836221f40c7842f0c3a214423484d909261b2c096890b09d22432096c54110e604b4a6847ad864a20da30ec86911121eb4325861c8f5b25cc39485450f5a1b3c4bc47ad86be0e140b883b7076a1ee43d68898911305c443483b7076a24dc2a2872912761b3c3c6882b259921a62498869092622243098463120d22260b883b7076a1514956486990ca11a44344493892621f60d5887e90df1b2c4364845828e1aeca2c481d92921b2e1d883b7021e1b2c9db470d8a16207204dc32f064a0cac449887f10a2235404d88e48a171a0497044938a16124c394870d12f11f16871802c8e1b124c285870d0a4615942a485be8e1b142c38785470d9e05c41db83b50f1222444b5461d88be212a2dfc9550a8e0e4436781351131142e30e850b0e1a124c4b981b30a3e15942a5895d026a14cc3668899070a22220d9c6cd02e20edc1da81b30b7e24fc4228e050e9e15143dc45bf929215040b883b7076a13742df87c483671b3429281b30aca14cc2a5895d120604d41c288988a1718744b986cd02e20edc1da85471136)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37410082a891df23bc06c80dd020523be15493050402040a3c7c1ff0f1e36fa476d1570e9d207e72c8b8a8b07160c196881e91d7509c51047a79456072c520477b89c632ea3abc133071214c23aac54f0ead1b6e32687a684ef06a44cb40ad9cb202b413b427986d2186c3668e59015a1d3c3aa86db0f161dec13c48e98ea21bca472ce7f16850016308800491c71a5425245258a4a438246fcb951cfe26f243cccad0a9e1c2c6ef886108c219ac2f88c7e8a4b11745d9845d10f2237c292845d195a153c3858ddf0a0a218246fc525035211740158a8a91bb1c2c8c348db89c62dea46cc4e31779235e2738bae8c17139c54045d380ea052a216c60b0859084e2e9821283c71a5409181e291ab022407748d38c26185c52148d1a2da266a467c4e3197123360aa93169193006c077460b8c160d6a462c623149d00860ac802090c31c2c4304329874e0ca2431c39310c516be1ae927c8487090c2d7434b84b636fa0bcc39902f101f61a5807c8b1b0dd42c6474384361d0a460c383070a291a292c45d0a4a21e62308c7e8a4b117429288b721c22a2c5d9916d21e61e4c390832f06562fec5b98b0d0bee21e245fc0d31a551b8e381833706f2055437146df864a2f6a292c6df08ba22dc45f81a311822ecc4fc8cab195a18bc84a90850a4a20a2461c36106be27ea45fc6df08ba22dc0d189f90a6e32ac29e8c95066622d236fc45d116e438436f88bf11830e0c1c38bb6917f0cac65688bf27fe2fea45fc8bf0c5e2eca45fc89321090a5614b845305291b961bc81550dc922e623289e4916f117462d46df8e06461c1d186de916b0c94617459d87061672459c2b915511dae1928a70823b05cc1ce86bb0a9e4d9c36982cf2532047408b876b01aa174c0a4881c9123074c8b78207112122c608785c2915f138c501459d85621672453c32516a5228e1928c488e430e0c15893d68dbf0cdc36f842b107115ce390857291431f5c412909518f110ae1bc93a884cb10ac132443d84a210f2199c1470d760cca44fd42d0cd5203e1b782cf10c64d2406a8149101e464240cc047008a17a49c1467d903208ec33e48978c4a211a448c8910c8521863188896844f089c430489b89ce2eb2439c8730bf522662f9802c912f0e5c36f489389c63252448c25f04f922162a786f509ad220e53f8a8510ff373c923406f80de45421f9c6d307e521f62718c3490ef11d4450487589c62c62439c3d50b92134a280c501240521c62a79366908b13ac422486f84ba0292420c8410c8521b6034806d2305211603383d50bde106a28ac47b0a291b1e8fd86c68fdf05043f746c797320f2a28ac6b50d8d0f2e129884504950b6606a83ca846f138c500422d86b6145416c84d0845708b41158237202d08b611690468f9b51cc0b487cc90d33bc40b08ebe90cb074c98d91088cfb088c77545158a2a19f41ad453d8a7a177a42fc50321a921768f2918c90b70dd488745d58baa172420e44bb898212ea42bc11b2291212e37a884a90ab1a549d2485188ea133403b91f8909b14b4171484ba2c61302424d3dd0b724fb214cc54f053121162d685f8908705dc9ec484184be0a02050c607014120e641c8841184920e64208838907b05240a0802490730cac5f04837864a3132417c325173d2086185881c86f70dec0b9835b2692096c324481d859e0c72407c6bd0d6a34ca395c72b10ad201e94084ce89f7044427d47dba61e458a33fc47b0cfd1f2e011847d1ee11f0e2718cbc84234ad4108860e8f7b0f5c20b47bb8bd209f23d7c4e3195d1eb6a368cc08f3b0694333478d89de105a07fc0ff0549046623c81188ecb51b4279908a837706ec5e047638a662a7c3abc70b25d11d363a890ec8e971d6c8b6472b84824fd237fc4ef25c11b2e1958c088d5f167c343c687100e15c2342c6d522e1003e0078764837742546634005800a06ea326c0050e55003e002800e8ae700142b94571800a1f2a2b7c1ff1b7e03ac129456b8a8a15aa070d16d178503161cf817506ea096c7eb9279235a07d406281a5268603822b5c389026615a608794ee8a17142c36e4551826630fa295c89d299e1c9a278c82526c5123e1ba81d3059e15a21dac38705721d5c6ac40ff81fe0ed2233c38708b30d7484a82b10ead0ede15c864d0e290ed603a8150819b016c06680378ea243dc01b40f1870a0ac4a58916c806f00141b58dfb030a42fc079803701e10ce6704809a83671d3c40b896f19d9046608c9148831f0d247a8409b8eba20a470994010d4204bc44e40278726009a006c52707724a0a002c09b036623ec00284d90ad6063c365800d108a0c94472412d8baa119a04dc6cb013600162b580050d9605bc1db83b50a6e40cc09686cd12e61c0c40e412d825a1b2a0c7c18f10fd06ce0c781a910fd063e00286cb0a7606cc247845909e2156436683390fae1f64a4590f30ea204bc0c788ff026a39fc8c2895911b223a427fc6bb113911662a881b308b21b344b94459836600140b783b5076e1b2c29d878d1042116427f868124de25ca22cc6cb0a7606cc082845912e513fe26c84a4891f06cc365853b091e00140b783b7076a25f4366836b08b213fc3c6884d09e204143ac88210fb213640c2926f014e4dc4340812912764adc4a641b38a5615bc2b8856b0a9e11d429486d10dc244ec347833d0686) (ReplayFast.packedGroup 6 0x33549bd8bc8876747f41d9466d8a5a503c896884d0d2218f43364927820a450a06dc68b01b607048b785a104160552480c19521e61e4ca7540db8a5a036c2d081a691fb1d044df48e59886436c66048df8e822ee2465c32b06ba49f460a478fa3721e3a18ec35b053e0c72461c74117911e3e30b8c9e8dc7442c507461788be3332215c3990f1d07ce38181f30dc5054e19b87030c2e10ac0a944f189e223f245bcaa100562f1a0c7c34f031d1c061be825b04fa44441d086d326860784107863d0c760b7c28482e284270e748b7919104261c02449c37d003e22260749110892713041d841bf870a124a0dec1bd037e1e2a1ffc37907fd11be2a381710d9e11bc70e44a38a3e128a432c0f504fd121e1b5848681fb502407e45b983a6442443285b90bd102c61c3874f0ea202c49a3484f834e37ca1f4c3e907b11efe38187be8dd3115c72c46e584be0552357c37d0b561ba21dac35f0a8e0ed21f4c3e90ba247ec15446ab883e172c20b46a983a6081c962824d01da1724930910881cb004407246a3825e1612186c30d047d19ee6d9867b0d89060e0c1845d112606a4183845d0306326426f8c2f29ee2a2a304c18308ba0c1c35181a30352182435486ab17c51aa62c7832b13bd1a8e0c1830708ba326426f8a8b0d460c8461746a3a9ee2f6a25cc791097d060e25c81a30305185e38183370dca15d435744b988ba2a2c22e83070972326449e838518b518263548c56897306bc0c1c09308ba0c1c30b84b9109e27e464c84bf0fb21d440c190e7276e0414351418398b61b4c1bc91190e0e060c6d98609085710ac0d348219042271c08889f0904304340878bf28973185c2ab84b9036e024c383886a8973185c049845d0972271c19589df0ea70dcc38390368d5f18d420544b988ba0c1c25c8753097e1f5c3ec90f30ea239fc357475398ae008454344b98c2e024c22e8307193212fc3ec8751120239fc49e8331276a12e45f9461788ba27e4183845d0126326425f8753109e185c65587d910421f6487b8b730f36329230bc45d1956213c0498753060e117430b8c99097e1f8439a87d9104222dc5b98721125a2eca427c30708ba326425f87d90ea223923a9c61725411abe5f194d11201185e0d4830708ba024c64c84bf0fb243dc30b82cf0d5e1d4c4fd898d044a1dbc4d7803d13791d4e167836d097e1f6422e8e0919551abe1b684bf0fb21abc70489f7131a1c2ca0f876f13791abe6538a8d0e16507c3b78bb48c2f0c1c22e8093193212fc3ec90f70ea21f5c8798901127a1dbc748833111be032c53386af0ea639fc0c28bfd014e089489486168ea711744fc46af93f239fc5fc46ad89be0e2c3568dca81270c1c22e86af1936024c25f87d721e61d4c62e94d103462a3a3a9c1af01251abe049845d0ea624240d18a8a8d530cac5fa409388ba27e4183845d1112024c64c84bf0fb21d448738105064a4edc4728c2f0d47213c64a409393f2326465688c3097e0c943ec87511cfe4edc87b84df070e1fec842832f0d461aa40498cab185e2c3449386dd059e4d145b9409391962ff404986dd0c0a1aba493c3870a72122c6f380930fb21d444b7488988ba22240d48c5a9247098401248898ea61174656890915151d4e183845d193110ce024904c855b0ab43b3843708662222156c74f055a1d4a3dfd18b0c6a18c46d98935124612dc33a89290d3919ee8c58631269a36cc1d181750da619d433d893506b6099c8ef8926855b1efc0b782ac925f4f4c0d3492d8aa6037c31c81d71b020aa497a915292570e8c07f8d80925316ac335482190425182493d2131b0124663a8891892471c0c49a83371b66462c2e7815492431b4c1d0934304b60dd448d92af01b21be407a8031061120860e98820923f048c08d81c501ae3602410c6d306ea446412e839d059e05d49a481e103be069c0e291bb1042360248ec76f14f5246673f89e6922f034ca3b4637817a074c88485e904ba094404282052589005e31b9423002e07122b8cb3f02f22b12166c2cd0ae12456368858c9223068c4e6490f8d4205e2486c89d0e4e0eec03a91d327c9213e349884e85bb0b74538490b810e03ba484c3911279239e1c9871111cd241e0d48c78916b1d343ec476f871a24f236fc62f149906ce3c981b327ad1aae19586de8a4b188c9a843078d56068c183845d116a4384355845d0a4a250414c8cad16e60c1c1c3845d0a4a2a2ca19879306564f5c5fd82bb0a862c32183c307116d008629d83850ede1564010948a920b0c944ea46ab8a4a117418386ab01be4f2c449c8b518b521e602983bc8d574a84183d0e1035e117443c81a90d56149422e8307072a2a2c617890529ee2384449490593f223945fd8c2f06c6500a355c6ab10d6117448246ab83521c44292845d120e0c1e1ca8a8b1212240c47282db16e632ac1b4893113f230bc37983070266205c8f08ced29c21aac352859f0c221a1a484c9f9286232aa483c711120a0db416789f919560ce4545490595162394481c74f100b43cc41288049203263473f8a5691cb27e473f8bfa8c2f23944d740ad8c2e0afc056446f88de1ee247fc1d904a90cd604780ee815b0d748858335015918de31b93e08c3728fc30d8aaa91fb20948799401062604bc9aa48fb873246da47cc62125dd23d61c38ab091e7036406e802491e3)) (q (ReplayFast.packedGroup 6 0x2dea054c0a907061dcc26a82b1056a0b3c56292bb125202ae09e914c815313647bd87210e1a1e5c25c8cc8800b1b8c39885370706135446d82b104b21c842e187930efa0a5427187210f2a1d44a5f80a901561e4c12c82b106be05bc1c18cbb186a1b343f184bd020e1e2c2cf867100091b8e199842709b214dc26ac3830ee60ac445344278aa61b4c0ba91670852109c23a885509821f2442884d5001b048c00643b7876e1b8c388d25303051b8e37187108f1f119450947118e220e0c5c893ff056222c465e46e38ea6068c23389b4876f0edc37187118346285a371c183076e1c441c18cdd0f1e1f044018ccb19b614dc26f86e2900721242308c8e8f830e0c3e082b919721ffe29b853c8f83170c087846519711eee09d817d09ae11f406b43b78e221d4c0d18183142a0edc508878f86ea0e9c2ab880304be1e3c32485c70e3619aa3c7c71b0ccd1c460d189b70e22060c4da83830562119c50c87e30a6e122c34084d925c252b2388c9b703061c445c88753870618bc37d47118e421e5c3c883830562170c08784bf08ce332c66e8cbd0a6e2124a5a848a8df742140ce816729b51b96349933e8dc70ae43b946a98e1618e46e94199871a0662331c28f054d18d6150916c8c2f0e143af87930f2a43cc0cb80cd032900de067805b006d1646789842187f210142038efe81cb01dc0a6401380260392103c08b010e009200bc4210352005c103842106fa03048888c7b17922a8c0158cd4890312040b381691d7112067e381631e2d108600b820701824d4c9ac936485cb12046604207884206a4103415fa8de16447ce815f1d5d081e9b2801708420b949fd81a3040d108600b861708420b949fc81af06fa074c9ac87bb0172198c16886348cc74d640e98e7b24861a2c348825f005a03b49d192c48c6b4ffc0934617a7f61086210868315460b9400b837d122a06bc4358617059e4ffc31a86910e22230c3688a0f0cc6077c95886a9164e2f2415b8ccc8d530e4c6668cd5196623f40878cc11b0a1fbc40746638726005c13f866301da1d3c2f18f511655198e00b827f014e03b43b385e3162918d616788bb281246340938895113a00747b64617859e1aa492186e51cf5081e921825f06924ffc9ac81d30172216c98d918d02aa081c9cf4421836e0b9400b863726c90b966088753002e224c3c7801726a60df41c982e50e220eba172d353035210841728c0e88434d4c0d786630c6a39fc3a7882508422a845248aa7277e491a210d353035e198c31a86170cc6108230bce7f0e9e20949728617116d19ee00881248cc71a0c9a9463593ea117c5064517a092147222cd3390f59110e04782528843334422f8ca2852f0ae414b42e588be2fda0c7d16d05724c9a00bcb8505ca005ca7293fb0cc61b3c172851706f2005c99f868127fe14b4a7286d108b2317c31a81a3031e278c633816f06ce043c29f92db17761f042108759200e110a31ac2e5002e539437d44598a2e0de400b933f0d0214b49ff86d108b2068c0c78a0f196618d4660445985ca005ca7284588cc70b9428b8379002e196c66a46358de6043c952418fa2324f2c07480df27a9012e879818f0ffe347c10280cb0772375c0124017970a145c172801711c206a4388886b035e18d4551804b188518d628b82e50c6a07cc66a46358a2e005c1728711035e21ac0d488e11546283c49a921711c9005e00b8c6e82a71c0c0a98634802f4fec33180170df6145c1bc82e50da2068c88c8c9f141e396433d93cb013e199a33dc7590a2e1f44659816f0d9e330429f84711b4d198e33193fa8c6b0de48c581f30c6a19ea00bd3fb0df6239c17281a302ea145c1bc86d1059e0e6c88c86e31792037c90a8261002e4d92371c38705621b8c64f48e785ca1c0c66a46fb98de11649fd404b8096283a22cc51708b2198c9b28aa30a862f2222cc66305ca145c0a9946708b1198e172851702a6335219bc703066e196c25b833d0c6a1bec2e486628a5314a437086670d1e1a240d248cb81b24c1228bc8e70a2e232c5a2404b809624d246fd2172801145e46f82e50a2e53944738c2b035229b41b987111266275c72c874f283e43cc8b68b9c926706bc28bc8e717be239c195851691cf0b94473935288570e4487988251a3e5004065812f25ea4d74215492987721102172c2e51999230e16794b30bf64e9c2e48726886310c412546178c46189c5e642e58c2e06a41724617970a2a8c30b88c3188e24a462193730ec220ac92348df86423042461c2e51186237c0d7892928664ffc3a78a0f0de632ca494c61719a9237e17288c3126606bc04d875111bd23f611c90ef1251237e47e86f327fe237a49ac6f31cb23242499c6171265230e30b88c318223354a1e832d164d24ce3a08bcc926304d49a846178d06185c9fd40db8a5a036ca0748cb86422d3a3c7cc110ea70c8462146178ea60b961728c6e8a2f0c8461142e5999a0b945c243b38d264f72172d3311262185c3c78c9f07664d84172927d19a90b961cd81750aa651141bc82cf242a14b4a07884d0d2218f4172448189c2321a1d9c617193e14b41d983a70a2e232c1d9c9310aa6185c64f852d02ea1b44a22837925324aa428e83b31266051c09e93ff090124ce954852d0b4a3602498c78f15dd230e4618aa28a2f0de428b40db86f20e8434880da9253) (ReplayFast.packedGroup 6 0x1b2629d94f708d614f46768b4d0c2a30ca235cc4908d6274a1d9c53b0ab21f643a894f7186e2d5437989da832f06bc0cb83b3122e1364183802b22da1194509875d119e11d436443b38766245a30ec61d09810ece1d985c3805633721d9c30709820ecc01594b4898300ac3e14197860e06bc3b980c1257e034c2e1854f060e0e341b68d2b09b2065c23a85270fb613020cbc53b071a065c3ae8d2b08ca1cc22e1c3070a9e0e343b684750a4e1f6c26084d9117d130623a854f10aa13042e1860e8edb0c1c40d876c8ee70c1c40d838d0ee611d429387910f2e034c29d81971a561d7426c848713691e5e3c8830710361dcc293847501a60e3429d81971a561d7426c90f7090e08945084791860e206c3c8846517191e46183881b0e8233623b9c38d0eda1dcc46d88be8ee7034c1b482590d9a0e3429d817106da065c695875d06761d041658e09046d1db61c680d31a561194388475f8c5e189c55644fd89fa2652094c0bd004e0014183812929ca06bc3c28ab1155e265c29c853d1526212430586df108d1c0e3ff8a92876f06bc4cb41f3912e2ac2094c465155103c61128a2c817b060c07883b7017a009c0f987030ebe04a46648361122e136407082b58eba43dc2854129999245b42ca8129056a03049ac8b208ebf0e342ab89250f5a22fa381c3790cb6494c3af41f398d603c601383b701e207ca094c9b70a761d74879875121ee1e4c3eb8721171e4da44da812916f503c692980f1124a45b487987930e4200844da40f18e0603c446d475f80561d4e8b690f30f261c845c841f3876e009c0f986e5805631e20f9c3b7017a009c0f986e5124a149c23a891709b245b43ae8c77090e279a1dbc0bd004e00141db8a9a8d3b0de432d43b78d3a29ec3a99253076d192632485c70cd50edea3f8383148214dc5578369076d1d4e53d93ff03e651fc55892531bce1f8439a874d8e422902398c74d046d1c462718cb689fb260c1128998817b001401380bd2541122e0609358817b13f424580bd023b119466140bd817a46a41bb8307031a1c44232853b06ee00ac8b690f30fae15643e1811d11451c4605e91a90dcb0e34388448b89fa1b943988183071a14ec492946d08ca2dfc158848b06ba2e02398cb5b0e8231a2372c7310a760c1c492916d21e61e4c3eb87210dc91cc61c68307124a1c46a3c88be8e07034c97b46e591b6156227eca9b09fa1b944598a7a8dcb0c1c492947f14f61c443af8aae89fb0ddc183818d017e13f49ac876c89fb13f437282b9056228fa372ca79056628ca27ec4fd28fe1c0c37287118f2e1e44353470388ca29e2372c38327ae2902364c527090d1a6635286868bc322d42ac452f99be2cfa057d4e50305009e0138b968153059c0b094ee80970e440254027800a14bc0578183035e539452689c101522f4c29d8bd50a7a009c3718bbc804f14eca7b8559173e009c3eb40a9830606bc4e085e11136236405485270d9221245e945e1830606bc4e08a4d0a760db4a7b85590d322e7c3ec85e117a51a661b686988a5f00140c1852f17451b8e26c870c8a5f1b8c1bb80bf031a14bc49288d9149a4bdc19780cb15a603bc042881504a11b8e526802113811a7649292a08153137c5e14005835202a40028ba2815306a4054800517cd19c60b1815d1f4504b676481591d79035e096928d237502a6054800501ad18263798b8e81af1c440d480d702a7119463940d78346060c0a981a90c12035ca3489e70d4e1f64a798c7682fb144c4ba40d78aa61b4c0ba91670852035c00a80111251035e0be80d68c1318244f48c6316c214dc321cae50bbd18264f385370a7a318206bcd81229a035a26ac1db293d0cce2ab84f91902422a054c005015206a40d189e68153001419981830a6e06a4054947911421562199c005066512f63798b9287471d4472a8dfb014e04142224333830606a4483838f0c5e421463b84d90e1a51e2002c00506662e5a180c70306010cce00283330c110c066d9852d06020cdc33a869d0fd619aa199c00507460ccc2f281a307061efc19b89cd1692300429b82b109c61dca199c4bd000a0ccc26a45e588ca305a26ac3830a6e302426f87730562494c5a44333800a0e8c1998c1b0ffe3002199c005066613522e1c6430ba2133226ac3a710710e8e1d184bd800a24421dbc2b109150e8e00287531839051e273855881530de437240058306068c00289c1000a02a40a340f781ee15620a3c35f178612fc07bc7d90ea253c40c240a9800a02a4057c465179d02a600280a90e6220ba054c0050152051c5ea80af0ff61a8407b40af91b2226c424816d17a502a64178005876e060c00280a902a6068c1c180c1221a1a4c9ac80af28da14dc1d1877309730cbc4d443a385720ad459640afa21a03049ac84bd0d220de405781530aa60e8c42584b9237512f6060876c897303041bc935b03be1794420825d0ba21eea054c183000a068ca57815301520e0c23283a703ee3e9ca358cc2815300140d181530e6202a4213c465142102a6054838308ca14b41d38cb503ee1a4c49385c2852b0c9461a40a98706043c2e1832505620ae45a840058e22060c00280a90a6e068c1c189b7136a28241588b10815300141c181a3136e26d429b82b1091613642718427140500161c180050a6e02a4a3687730ab20ac43ec8b8f29a6))) (q (q (ReplayFast.packedGroup 6 0x94a09dc0df073e4f340a2813f0276067e1dc826682a3022447f412d8ce204b207bd4b312c5035e10b8249097d031610a819f069e5022055d4dd1caa2df2006c00d0305014654c8f7c801b0b6c05b82dd01ae054407b84df00a212d405580df02860ee4133800d0389014616d80b701be0b740d080d702a2014407b85350956155c06284f683430764a1140c58a4e127c23b868d094e04148e086a10af202ac06281a301be4d341cf88a907c206842869189014e03b41dc820900f60aa42068621043e1bb21f0d153097d035e07b84ab28da05442ab84f305b602dc16e80d707c212d6a80938687c3037c1f084da81af03dc0a882db016e0e7c3f080d685bb01440a882db016e037c9a680f70956155c36182dd2382127ca4d84f708970fa426d42dd89561b0c29a855709e651b47ca8e731cee43442ac87d709b60b7422591470f7201dc259900081af12ac40e925501ad127e282879c877b011c959419f924608520a8c1510305040e10a834f04c21c8c081417d869e473a0bac34f09aa0a3a0a8c2db016e037c07b84ab0aae014416d80b70d221cbc0d4871a80a30b6c05b80df00a103fe0bc81ff205a0aa2028c2db016e0e7c02881a10a02060a06bc4ab0aae13cca3684b480a30b6c05b84bd01fe187410c80f70956076406b85d10da6462c6d9863b0c7a1b14346818309561b1433c92410906067c2ab8175085e149c170817d01f2353c0a88051093e13dc1f18745077a19743dfc8a318e50ef679083bd216517460c180d701ee12ac16d80b701fe155c25e85d109be1f022e8c52703b21b0c8e084f7011e174420c90e30ee317bc2fa802c8e8b3df477c887920ed035e07b84ab0aae12f4279946d0e8a035c26d41d983fe36fc0a1813d04c207640124745897a03dc25582db016e51b42ab84f30f8103fe0d182db016e037c07f8d81097a36cc16d80b7231618ec07b84ab0f7e18f43698745073e454c152834104c21f243b881828f931f2448f892e8f934904a4c86c481ff0b6c05b80df03060b6c05b80ff0f9112d680090bb096a43423e4c39f0a02068207fc0ff03051d96a0481e310b103fe16d80b7073e03fc1a082a500ea1f6c10a40ff8fc20b6c05b80f70956174425e81a90f921dc4183839f0fd2484c07f939b27ca00949c2810500ea19f41548773223e4a745b0896321fa126c3ac95110836208c3b24771860e0e7c3b887e182861f6e09e89288f9312f407b84ab05b602dc2ab87d109e651b425587c18ba2136a25ec4bd03051eb60e084770f591efe1a782cf125512f616d80b70352155c38e84bd0e3d07660ec94070bd11eee1a782d303820a9a3d7c6d30da21c5a3d6c7b1299607023cbc2030bde094a3c8d4b327211dce23289a68ee31fa4a0680ff869e03fa3b6cee50952106207bc1a901ed1d9658189a315fe1e6c55c473189d64fb411287308c131f643a88e050c111d362328b168e63046c01242e985d2503a30ec36d283d04764d4811d021e2c6208ec9a921fa0d9c56240f783060b6c05b811d01be068c062861d0d2214dc50485c316c203da397c0df0aa624b448d863903ae36041a7834105521f9c2eb915f05ed1a461bc933f0d221a2c0d285a1055219942e681548c3b037c1cf93cd2796051409f83b904ce03bc09d8089008e01142f482148ba3037c1cf92550f660a94890911f0ba20a3a183c3750182444208ec11d05b602dc06f839f060e4f340a2813f125100c612d83750061179e2328fa689b73e5422790ba897f4c6c15244bd8a5a503c89686910d1605540e091bb0bae1eca06bc07701ad0b76229844f219e174485d426784c2375a112c47527f907ce1838cdd0e621f0a05ecb311d8902de05e84bd004e001405b40c793322a543798a42816f1dbc0c1836d03e60894a7282dd059e02dc0638266816f0b741678183044a53940f9836d095602dc133c4bf155e04863ec8e09132d02de3c282cf06da05cc8d481210186472405b900d0002218c2f382670afe48fc44e87270e5e199216ec183044a53943c281af097e2abc3eb87d929e6209416e899a844b136c11281f30aae4ffc2f0c71710d5136e1128a710d5a2ac2112c1f309b612fc3ec8183044a031ca798996844b12fc3ec90f71552089452044db83e62abc1dbc7070fa107ce0c1836d03e6539425f87d90bc2136c16783b7155d17863c281f38bc2137c0f98aa889b7136c54b86ad14d5136e26d87d7104a0b7455845e18c3a17821dbce09076d18760d78a931a96265a2f0c18310362aba2b6c771036d12f605e8027000a12f2260c377031912f63b78183097e1f8439a92530e9a247222ed1b9030504a62ab946d09e63f9205ec129000a009c05e845d0f0a2a7c05784bd030606bc260802b141512f60d780af153a264425e81828983170c48b44bd8b8615b222ec027000a02f409484bd08ba130454d8465192e33140d78a070b8614ec1b685e089832a6c0c18c7b0c3a0b242328847198d12f60028027017a04a454d8183097a130448b84d908ca1ebc3868cc48b87155c26c87ad0e1a3322260c4c108ca2dfa260c38d09823e9c45f44c1856613042ab8ccb112e4ffc3d644c18aae1c1c3e88764897b06bc50387411361065e65f84bd143104a601380bd02520c1c0d781970f0a5394260891709ce170c0158c8f0e63212450b44c18982245a0cbc197004d) (ReplayFast.packedGroup 6 0x1c7c0d786a70fb21d441b683a10f5e1eec09f80cb01ba03ac0748d2f06b6027c960917f28e2041409480c71a560cc41c490fd13b1031e3a8800d073e182413880c71476260c6a58a38827f0b6c05b80ff0742040c3dd800d028a155c0a7807b0e3e06bc35387d921ee0db427982a90c7a04fc2fc83350b12029c8a3839f28220bdc34080ab023b0ecca7b94e1135902ae3a88767015501ee1d083790e0e12f40db8173018602fc47781c1235a098404f843d066a0fa403d410385b602dc07f8557028a13cc00681030e3e06bc08e84a92a020ba208ec00d05b602dc07f8557028a040c38f81af06da13cc08e8575030203ac92e82e9a44e420420e85a48303051407f855705b602dc00681030e3e0db40d7811d074213cc15482a50dee0d3c3c893d3030250442d292452101047600682db016e0e842ab84f30f76258c2c085fb2a0242048f685a482070e843d7852d0e0e12f40db80c3017e047408180d901ba0a741754103817e030c0a7810300d603ba08ec17306f20e843dd940f06b61a2c13081c1087a037415440ff8aae1c5c296871d035e0b6c05b8395028a003408e82e903fe05e49cf80ff07764634075944b11750ba6167836d281e1a2c12a86bf041622541dd940c84ab0b3c1b6890c82ab0eec9f2411d8aae1c5c25e82db016e047412a815501d6023c10b90450551055612a811d028a1b0c2ab8717097a1c740d782db016e0db407e85f9208a080c15480e9088103f625e852d094e1e5c2d0802d02aa0b4c46680fd05ed095608e81450d86155c38b84bd0a5a1c7416d80b7072a0db43d7950102a209541298201040601f417488cb08fd04762ab8717097a0b6c05b814509e60474300929d274e0aa406e80eb25fd04760a285570e3a06bc0068a9f09e60f542ac87d90ea2047223fc15104a600941a6830904064854147847f11990e7e87b875109fa39542c341458aae1ebc16d80b7028a19b438f836d092621c427f8769028205241cf88fa89270b6c05b81450aae19b438f84b5035e0db42a787af001a13c424984f9099a17e4a5993f305a22174a08915d0772201a266c4b5035e0db42a7866d02a21744075808501da4864133834d004a11f426684cf10ba51c2249c4f105b602dc0a285570cda1c7c25a87af011e17442fa84930d230d3c16981c1236600b2304c6790b7a161e2328aaa892713c416d80b70aae1ebc0a2866d0e3e023c2e885f5096a06bc1b6854f07420b142c386b108f6124c34086910c121342348c4f105b602dc2ab87af028a19b438f808f0ba217d41d0836d096a0b142c384930d021ac4307847b035e10344428609888204bc05386090a76522c2ac833107121f643a890f7030a1b744ed4609801a182433cc4651329182600686088ce318549a546098d4e1f643048e0915290b1634b82c7266e0b1417a45d186da0e840a8906904a6080403e85d105a60d340e088ca8ba312d41d082c706b61ac414f860e89e30b6c05b81450aae19b438f81af001a13c427c860107aa16962d2853b0ab21f6487b85778d920eca278c4f10aae0b6c05b81450cda1c7c0d7836d0aee52cc9f982d1282224a22bbc4f105b602dc0a2866d03020b442bb84408b4b1194514457781da0ee41eb8418830315e42ab871f035e0db40069337020a110405380ed0eda1dcc0c087510eb21f6441185590a7603c2278c2db016e00342ab81450cda1c7c1b683a1035e01bc25a854f2722068430781c108f6134427884f883430e8437a86b1034113c616d80b7001a0db41d0806f0a9e19b4307863b03820b4c23d849309a2135c340840f08821db48e78773020a038c1d98a2c896b18f435b860e828b155c38b871d05b602dc3d78145076312f4296940f0d160ec435e87c487630b3c1ca836d0e4e2274105820902820b1c1cfc3b9000d05160a285570e2e12f429682db016e0ec41cf91230bf241142e685cb055248cc2d2439f8aae1c740d7814507620e7ca8085570e2e12f416d80b70e3a054429681af072a0db43d7800d0d8e094c12a83e70402080c03e82e9119616841a6802502aa00b417b847d0cfe217426786a10a6615643eb88251106384ca7b8c28873f003416d80b70c020e7c1ead50121010e7ea6c8b190ab21f5c3ec88250ea20e7c27889ab0de62b221d8c1450aae1c5c25e852d0e3a06bc16d80b706da00341ea808f0f2e129c2d08155005a0ec416986a105ea107c12293ef09690ba689082e9058d12fea808ee4828b155c27c87170a5a0b6c05b8145011e1e5c25385a105c512d625a8a931d1253dc61c44b5896a14ec7448d2b0ab20e243ec89dd11d22d5a25ac5370ab21f5c4128ab1222a2aa2253c08f0f2e129a0a2c55709f21c5c296871d06da0b6c05b84b5118605142d082e304161af439344bd8aea15dc42644b58aae13e41eac2db016e00342ab871d06da0e540d7806f0e2e14b425a940f0b421a2c0aa94a50a0211041ea851301d24f1c26b44b58aae1c5c296929d028b05141ea84a7a1c618fa037d1e5281a0d3c0379274893f070430743e187420b3c3f8929903fe05e49cf8261003251c2094c55709e604a40ae8ef081e328a40788a1a873f28bc4758a2885bb51fc3e184e326a204cc61a421f859e23ec00082f480f70214100807a842b0e1c37d41d9a84a1f620cfc19f00490686147928a828b540420c413faa02)) (q (ReplayFast.packedGroup 6 0x82496a93e900d2198477282531355031e027836d27860b6c05b839500de02d406394f7189d031e29d85590fae209487987d929ee05c41c8944d28024b947098257026227642dd90f724de19bc87b86cd06d633b493787330f16167c30282cc818714ec2ac87d90fae0db406182cf0f0a50cc7048a16818714eca7b80c30a7a30d2061d4f713b102d6037800d016a137ca3f860b132e212454d40b580de013c16d80b706da003406180c7059e02d43b181210ab102d616d80b7001a02ac167836d0a6e15643ec90f71c12260ca7086811176502408d883d0169031e027836d278601bc061848305b6003429b85590fb243dc5388ab1148221ec4cb838b29c233b48428dcb0c3218442dd869881870034381899680df06bc027836d2786030c02794e505b602dc06380ab01ae036c26f806f1991036e167853b072a0db42ac87d70fb250cc3a88a191726530ca6e8105014e4b0c80693d30d1a00040d293e9000e0b1c1058895055204bc065819281af14ec06b85df1975035e3eb87d928661d440cb40c78186013ca7280c7142a035c06d84df0b85036ea7280da81af0b6c05b94e50156036c037c4d901ae01bc39882070f79036ea7b8c4c81af139c64640c78ef60eca061c04f29ca003455740b5a5aa009204fc75d06e101ee00692a0809f013c0c1406f88f2215a027c2db016e013c2ab800d00de249430e81b680df013c16d80b7015600342ab806f00f606dc0b98377018602fc0c6825104120374167855712160aa427c8c810076112c1cc92150156461c41e863f0d7a0c7203dc39912c101be16d80b70156155c006806f036e0ddc0c68251017e0b6c05b80dd009e0034485833300f60214077407b9902155c27c8601219251ec11e94f715d101be16d80b7072a0db41d7804f80de24942ab87af001a0b6c05b81b7009e027c03d82cf072a0db405a81ff02f24e7c3f884d5061a031606e8d2e816b0b3c1ca836d01564e6c12a86f50d661ae49f483b9000e00940f182c680f7155c03d806e813f0b3c1b680ab00f621c427f84b50c761d9441e404f8aae00340378925036e0b6c05b839506da02ac02784d9013e526c0a7807b229a081c2208417083e03a492a82a505520d3ca5987ac813f1ebc23a807b10aa027c07e80fe8157098406c8429016a0292027c06f124a003416d80b70aae06dc1ca80db029e453403d80c5009e1eb40f180ab04020a8c0cf404f919623c41dc80250246022402740c58aae00340378925036e036c03d83b701e21a5406284f70c02129408283d5018d031603780f10d2a15d400680db05b602dc2ab8925036e0db41ca814f00f614dc1db914d018a040c9f9810501ae53dc2328c4881af035c8cf40c581d6021c06241038aae003449281b705b602dc1ca836d08321db492a925d018e03bc152810502f903c62ab800d00de24940db82db016e0db41ca80db029e01ec1db914d0f5a232c08184f70c0203c44b187cf0f760d1c106834c81e30034492868107aa14dc3b985590fae1f6487990f701e249bc59190db15d5040e4658207023a106408192550f76258a08ec5012721040e20f841922ee49543dd91cf0881036e2ab800d00de24940db82db016e0e541b685270f5e11d403d84b501b603fc07e857903c61354055817506a20804184842907e503f625a80fd0bf103fe25a839506da05442e880eb010a03b403e8267061200941ab817481fb12d41ca93dd09d64fb43468441044a046c0e0828f041d036e16d80b70aae00340378925036e0db403d84b50cda149c04f869527ba450c3008105018e12fc9bf85e305ce1a9c00687d901ae1d4406d80fd1c12176a07ed4f716a9036ea6194f708d5035e87b875109fa0e8c87e83671485031e3b988530ea20e8ca7d409f896a06848e0849e80f74ffc38b406f80f601bc1678c8128da155c3d782db016e027c33688710d761c7c0bc8727113a0db40d7887511860a7ca0688fb01164e8204fd46d0aae1ebc16d80b70e3a0ec438b406f801a01ec640946d0aae1ebc16d80b700de023c04f866d0e3e0db40d784b50ba217d443e869128da153c16d80b707420034a3f84d9058a031c358847b1c2d031e29d838908ca065411b933b0e21027e640808f05b602dc006947f09b2155c38e87170f860db40d7852d0f2e129c07e86a128861b0474482d301960bd41548245083d01be640946d09b2155c43a806f074219b42a7871f096a027ca80836d0eda105ca5983d705a224a204fd3910eda4dfc04f406f8e3a1c5c1b68395035e12f40378873013e1db4254937f0bae134a04fcee5105a022c0f4407b828a003416d80b701fe0e8403d82cf013e036c0ff8179273e1ec41dd92dd27d201f41f0409f80f6155c0a284f3013e1c7c1b681af11861a9c3ec875107aa14dc3a687730a7a1bcc563409f80f60b6c05b80db01fd01ee16d80b701fe05140068557029e040c03d871f035e1a9c3ec875121ee027c063950120d1031e00685f527e60414063857709f9031e6fd83b30b0d02ae0ed824d049616ac07580d6813f155c16d80b7001a051407f814f020601ec38f81af06da027c22082db016e4c541018201001a1a9c3ec90f70aae13cc05380bb016a03b41cf834d0156031c2fc86c907ce27b2063c2db016e4c5420e824505ea1a0408e409f801a051416d80b701fe155c0a7810300f6) (q (ReplayFast.packedGroup 6 0x22342ef8a9114ee539454a40c3930e263c271832b112e262408f8994813f0cac53b40278042035c5584021813e009c01080af013e270404f8027035e0cac5d140af920639fa010c09f004e060c06b802117ae0d9427d8bbf0186270c06d810d178a037442488d68043027c06b80c3138600845d280af08ca2f42061c09f01ae009c0d7832b1749027e015809e817f1f5c0a3409f832e02dc0c180d7023201bc04f80bf018630340c2c84903b1030e1b58e7f021a1d6406e882309b2142a05fc2250325027e08c806f0306065c05b80d7030a02fc4e78a0b013e23441b284eb056902fe03780b70306035c061832b181a02fc0ecc46117e1030e0d7818301ae31b405f80c2830b02dc0cb80d7032613ec0c28a0483270e3406b8193180906160d780d709f6076208cc0b7023208940c2411981ae04643c7418581ae06120cbc02b041a02dc06b8251032e084460f822588ae39fa108c06f0306035ca72822524a605b43a980c2832f035c108818329ca00840cb425181ae119466d422581ae332a108cc1f197e138c07e420d8056075e22e819f81ae285a0cbc38d01ae31940c9c4e3117d04660d780b701ae065c0c940bf817e04620c9c0d70325065e195818588ca306208fc0af1331036e01380d70b1e270a06bc00d023e035c0c28553000a075c31c80db030601bc49680df0f6636048a98197041a04ea0cbc32517b9061606b8a6101b6060c06b802123722732090c83d09a1047e006811e81b7036c06b8be6823f035c2f240e185721652068c7c701a1035e19580d70306038406d89e71cfe1d443ec86a728f20cdc0a940d7865603840c180d701b6054a08cd18908520462070c0e109f6048408f832b0a9e05cc0c180db0da631848b3842908c20464629411f8656036c635806f02a504669f684eb0232081c3de811e8243038419584fb0306036c4f38c610b1e31ac424846118a503861958c7701b71a0c0708465001a036c60b40e1830606bc06d8121030a119407041858b1e109a070ca112856330c23080e08243036c2328cd881c332d44248c8881b706bc00680af0352038406d411580de3022070c70b0c72199a06dc0db030601bc3858c09230e4b8c11288610422141408a95010cf9036e03780e115361c2c0c1819f230e0894108812101b503863858183033e01bc0708a09230e08940908321032d038629d818300de1c2c1b180e1230e4b8c11288610422141422080a7030a1d443ec855901da19f4a4340e199920a84070424f8b9a0c6211bc069029908969718861042b17cc335420f81d6000a106c0bb11a9080e5088741136907c623c930e83b70cfca6b419f86de03046c783ae82632d24a7894dc818f03043ba406f830646e40cf806f018e137c29a81310ab21f640ed800d030629843b780270c72199c38594f3138904c60ed813100de003460d41db80de031c0ed81af09be14d42ac87d721e600345f3800d29a229820edc06f09be14d40ed85590fb200340c194f31399076e22e806f018e00340ed80af14c6242460f41db80de031c006819f14a624245f4419f80de031c00689cd00422982063c06f000a003406381a9125a20e2063c1a9018e01bc0068be6818f01bc002800d0346137c4e68c1d0d5a08543fd8be1018e0ca2037c183033e02fc0d7842f065601ba0cfc1f10b1e076c0cf870b0cce18e44cb876f138107c60f881af04060cac63c420383e2068c0d7890903e70cac53d41f189be14d42ac87d721e6163c0ed89970472285a0edc1a9033d065e4dd89ad049e267a098c18329ca04c40cb41d9865631920cfc58f033d068619589d0833f0cac4f3418da70206320cbc1830aae035c0db40ff8ebe03fc525419388ca31d2068c2b90c2d033e22a80d1019e1ee432684b30ce611ca0c6d4ff060e04820c0c0310e0105f61d087ba82eb0e64976415187060a5a0a2c36d118504fe021844082631a741804129a8da1162090d25323b900c605c8030816f0b6c05b411d82f2224208dc1770f9504562308ad882070d1435585fb083d03f61b180fc81ff1d7c46240db8f4e28ac52680db14e103f608a80dc81e303c4a3e82711e6103c681f87a92105037629d81d90ab1036e0f8901681af0dfc32d40c78d4223e2061c46118a902d61588594813f11844f7409b9396491c4e7407b84b205bc13c406f8882316a027c2ef050900362ab82db016e0034027803d0ada013c16d80b70306030495f837504b609ec00088fb00f600f404d8021013e320403788ae813f013c16d80b70306030495f837504b609ec00088fb007a01ec04d910929ee0cbc574409ba8f253dc612407b83060b6c05b800d009e00f41ba825b01824afc884827b000223eca3d404f809e060a037c0ab098202fc12880dd1215013e8dc807b035e01bc02780b50186136404f8785018e1b8c4da8a1706d2142c87b809a818f0b3c1b688af06721f0a04fc0c309b202d4037804f29ca031c04f89b513b20da415a8370813f149c27384df09b2170c23a8849090e027c61340c789c6137c29d81710d9a539416d80b7001a22bca36887d1902251c3aa838902660dc40f982dd29de47843ae85bb020e1a9487b8629089233b493787890b3e15ca061c0b50a7601bc02782db016e0db42ac87d70fb243dc06180c7059e1e1443594331c1202ac4dc94e10d0222eca04811b004a) (ReplayFast.packedGroup 6 0x18dc2dc813a86c7005c1698541070a1f1ca7781850c6e04ea1abc5f704a505b600b871e823f05b40b782bf023d04661f382531dca0462033c2cd040e04ec03381848613081c38f8af902150a0e1ba835b06121fcc05c828286a3184c2de434d9e020f94785434b8cba195c32f90d285070cfc141433187fa0cc21a3c39d03824b7a1a2c6d1281e4ffc41343398a8204d42b44005800a27fa172c00505c9005e0028016866f00144194333800a404a198c0051a1d04de002813686530014a2d431d800a2e0a180c00527f50bbe00293aa85d700149b242e9800a30ea173c00511490b860028b3c85bb001452442db800a2f2a16bc005199d0b4e0028cd285a3001465042cd800a327a162c00508d90ad60028b9c856300144eb42ad800a30aa151c00518850a860028c44852f00146594285800a330213cc005132509de0028a6c84e3001452e4267800a2a8a12ac005154109460028c708423001462c420d800a3142103c00518dd07ce0028b4483b300145fb41d7800a2ffa0e2c005180d070e0028c1083430014609419f800a30520cec005170d065e0028a3c832b00145b74193800a2d720c7c00516f106160028b848307001456d416f800a2b020b6c00515e1054e0028b28828f00144fa413f800a272209dc005141d04c60028b14825700144d24121800a2c2208fc005164904660028afc822b00145934113800a2f22085c005199904260028aa4820f00145534103800a335a07ec00519a903ee0028b8881b3001464340a1884611ba046c3910a8e070c414875d1c26065435086a2803302840ff801903aa02341254019873207fc07d944f0032444419f831523aa02841a580fd285a0d6406c883d205903f60ff8442814303eca2780190142171ca1685f8814302840ff8252814303ac1a540198696036407d827f03aa0e6495f825b289e514c0d2868506de378c060849105ae0dec319834b014207fc07e8661049251448ea81c5003206dc7e5855f0ab60b8207ec0fb04fe07541cc92bf04b6513ca2981a50d0a0dbc6f180c109220d2c050866b0e3615842ae91d111e503ee074834a81bf1aec09040dd81aa442206dc0a5040d035e250841708f20392067c10f09ba11c42a081710559030636a86d7005902fe534832314e902de537832314f102be2d687f4813f0f2c30040938b5a09242fe4037806e0652037c53f070e1b3c0b781b321e62094a008d1f1c264b9425984550f71019e37385b717a500fe1c2835f031d009e2c8842108120ff48524021800a5052006c62f007d0016006809f0352060c0138021016e02bc049884901b600140c1802700de027c0338021120604c2049c02700de14e405b853d00423002037c027016e060c049806f0042035c5328c0d0a7614f40c28c04816f00140c18093013e019ca72806f004e05bc01080d714c6307c6058b4b0a760d9c3218903180643f4082810b020e4fb406780bf17dd02be049806f0042302204fc093000a060c08f80df0042045409d80bb027e03ba049c0210bc9019e0609128804f11744e680218042060c033802709b21c34010806701260cac73f80272856240ca3c81a91525024e01380d70f85008603380211cfe035c66e832b18ee06a44818aae80cf0084013806706ca060c26c845d115e067c28588170656201413b89e680cf117450a40218042060ca72800506e60e5401384d90126027c73f84e70e9e20942f381a904a2019c05780dd016d02be43f8c8880cf035c00281a9030620c41b9834529ca031c1ca84d9015e019c05b860a81bb14b49ee808f21c6211205bc34501561b449f693dd02061a24103817701f203ec163887325f502be00281a9030650f40ff860b27da4f740478430813f035c3e181a9015e51fa049c02103065394002845d033e06a450889970c464d44099832d13b250f44d4402190720cac01380930042054a049c45d000a155c08c812a804f024c29c802701ba027c05b832108ba068206ec09f028e0374a7b845d13b1037629d817106c603f406e85590226042406787d6828f027c0a38363021a03720a3c45d01ae0c844ee409f812614e4013809e819f209487986cf0722347ca0092e51c2606f40674119911606da033c3910da20e648798825289a1bbc189834f06aa098c350820b058e019c7b0409f823206a4049809f08ba0014a1e832d1351046608c806f0656117445c4119800a047c4458118823f1174950411988ba0cac4f040b78352027e22e89968127075c4438e7e804f25fc2ac402181ae024c273946902da314a002c09f004200141958027174500fe3118ba0804f00840d4803f00420014013832b016d030e8ae8664816f425448c8828813f06a4010403f804206a401080050656035c63c4027834600860108a4d004202dc0c18027013e030c08c803f130e047c52d884901b5047e03784df112e297a01fc027007e030c01089968233008405b8a610186009c010811f0656046208fc0c3004e00840a3803f023d051e0618027071e008406b80ff033a20a41fb8678823300fc4c440db88c22952061c0b7004229840d7802103e5027e0138539004202dc061809f01b6296429e898681b713ec4c7803f807e39fa04fc38f023206bc27d809e8187009c1c78021016e060c22e80c301b6046652c84e30b2d036e29c8e7f06561d3c3a888250fb2))))) (q (q (q (ReplayFast.packedGroup 6 0x27e0ff948d068236fc1a3856f01d617d404f4119a11a193c84740f78a46005a000c001009e06d407b92ef018903de08c81b5002e000402780f702464bbc19992ef025639fc3ac88230f360612091d1c706de222207bc1b500024bbc0d780f6823306d400092ef035e048c07b81190e1606d407e81a9036a0004977812304ce50cc3a78e7e82570cb40a94123836a013c062c0c503050466000866681ef0cb409540018732013c00083af036a0cfc18a81ff022a06d4062c32d038502ae0d08615182d000607b8099075a000204cc399254d00060da8017035e013c00080150156031403e811903fe026208cc1b5002e013c1cc81af01ee0a94075811904a6092c33081dd06b21c5a08cc1171dca19840f3831d1dcd045e0a9816f02561b9c09040f7853e4982062c001002a24a2055c0f5222100060d7804f00020d3c16a802511e602ac6df80c501ea44a2062c1b5002e01f404cc185002e0cb40a9812b0dce0cb4090407d834207cc09f86e703b1000603e81b5002e06a43108399035e013c18a831703fe0a7c097869f06b61a14369800103ea03140e786812842026407685e30256043413c40c584e24d440cf40998d0206b40ce89b5283a07ca027c399007a0db416781af10d606d400b80c5020a013c393889d02f2082407b829f02321a0495883c904f2178c0768045000e463490a86850d2a026207bc04f0e4e082c091889c809f06d4435803d022e0c4402780f70309013e08b81ff0412031408281b5002e21ac0d7836d007a0e6437a829f02321a049588675079209e438b85e3034a03b40228b77009e06b40ce80e3136904660ff8209059e0bd4681821e822f03140da8017035221ac167836d007a0e649cf811702aa1bd408c880d251e0eec17a87170dea198435f82530af207a208cc6f507324e7c00b84cb098a1c5c330811901d6011415282611079055616781a9018a048c08bc5cf0d7a4fa48e940c583520db401e8399047e03142e785d7055203ac2e48154818b0db4167823f05ee19d49e98117036a005c1cc82c7051e0954062943882ab0b3c35e85d7273e094c0aa423f86da403408b8727113a0824105854d10c60a7c091c1b5002e0b3c9f4836d007a048c08b900d05ee09542a6872725de218c12191cf053a03ba091c1b5002e0b3c9f481a9035e0db41cc88cb020a474c41e9417024650240268045000e1a0411f872725de09e42f194b301de030414e804e84f3054c071812a847f0c4426584c50b26046620d811881ef06d400b82cf27d206bc1b6803d112a22746fb820b07aa08fc12a813b020a038c34080f70cc909561678399022e403417b93d328e2153434682c6847f0b3c44e81b5002e06a40d7836d07c2095413c8615012e16f408293d3047e1c5a1f0c2cf1bee06d400b871709fe0a1409a810b022a0af430a8fe687ab06d41e5c01705a50ede21b903d0f6a0b12184cc17021a0c220a4c1491e0a0f9478843b58bda22620ebc10f03ad081e10381b113cd0ece4c694d113e50ec64d0899d07622602066c62525ce4d4485880cd10510ec619789a9076a2cd21d1c5fb0d5618021cfca7b0dca2e8a1cdc32f18e50d962278eaa86a7069c18a42d786c20d9212ec01704ba0b5a006c353001a31d21c5c38b071f288c566802b15e90e2e56989a9165a00fc515438986e22bca1bfc3bb23dd0d8e1b183fb09190dee7fb83e51fe10dce197832718490186030832f064e30821b8c32f064a2ba21b3c07725fd0d9645e83de86c70d8c1fe83e51e110d8e77f83f121390d5671a92710e8d0d4e006862717490b46586845f165900261aa800884bb117c16840b384ba02cc140430d8d9e231a184cc170222280216bc01705ad047e08f82c1057a064a180d0970cb2424215bc2b7056605ba175c2eb2a163bc2175c3eb08020fd4836420d8356083414cc3a7005109660d48028841b06a410641cb802e06720d1c1850396070a0b9c1731f42058c763417382ba056475b41519f9e056480140bd817a05a40b38eac80a7014c02c8f8e82930fc41fe90a28287234c51b86151519050630d8a88827b39d40b48d16822f0d4c00082f281a709dc06982b4809706d402583210545012e9e1836d036a070a014c2eb0602081c19581c3027a081c19581c3002e0b4c175802906020614025813b022e03f41c381b3104a05042338112828305e4350857c822f0bac01482070656070c18082cf073a019c31c892d1bee0a6496f83bb06820d5408b406786020bac103832b038600a40c2804b022604ec0c2801705a6081c390806729e61e52025c207002e0b4c167817326ae0ddc0d182670096045c05a8112822f0b3c31c81ff1bee05e414c830d055201c49e9404b859e4d5c00b82d3040e03f42a181130e4216743c982cd0096045c26040298216081c19581c305d60c0400b82d30e3e050409e818500521f1c133413d802e0b4c1678e7b06ea074c31b8681201a16cc09d402982160cac0e182bf028604f40b38149022605e477c908b011e00a20a4c01705a60e0ca7441438736005c16982cf1bee4e7c08981ef0e2a096431387930efa05420a0c2070656070c00b8301059e0bac0b1815d028237dc18481128283005c169810b027a099c3e38363030a0a140a0814906c904f600b82d30216050c09e8365030a18542de81a302750d9600b82d301ea) (ReplayFast.packedGroup 6 0x8fc12d92f303fe0e64095423f847e090c15c8b968487117c5f1423f86560e7a116c1d7023603dc10f80270d5e005c93f8549038e171423a91830b0a1c4c34986892536448c3b883d70df24c3c10081dd0cba195c802816121950806434816902ba3f920ebc1d70236494c07b801706fa1b442a485c508ea1a4c00480630501075e08d8017043e06ac0d8927f06fa474c1dd814f00ee1a7c20b8693059e075c17a411b81ee087c01386af002e49fc10085cb0bf6046c92a92c50236087c10080f7004e1abc00b927f0b9617e497f8077036250440af820d03ba05ce32e81728237087c07b80270d5e005c93f82010b9617e410685fb03561ca4929837d0da215241eb823f048608b408d883510b62c7a116c6f901ea052c07781d511e603541d291090459090e10f801701ee009c357927f0402172c2fc83d70bf606ac92981b106fa002c12180f5024e07540774243802e152407b86d10236097c921423f843e005c07b8549004e1abc93f82010b9617e41eb85fb24a606c4368823f02361fbc12f9243001508fe10f801701ee49fc01386af0bf606ac1be80f501de075416c4201843e105c037801724fe494c0d882010016180c1848821082e07d2100c0f7043e105c00b80270d5e49fc2fc8201047e4b120b2c41700de0d340b290a707ca42da11fc5d90b9a034207fc0ff026a0b220a4c14900dd087e07b801706fa07a62b1913a817b05cc3e68481017a19440f44211817208420efc1df017907560ea8211a2ca004a106c1b5002d009e013841f00dd068e0d18c6a84173f94104c6571ffd08060378601004d07d6234806e83d3005c93f81e9026a330a0f4c01724fe2aa20f0c39b1659077e0ac816102ba3ad20eecc17065631ca0ebc1d303be18048f780d0839f144c23e886f0049072e01b83de835306a40e541c187a201ba0d4c74105b5030e8b580c283471374630418d8bba0634797826f1e91063613687488303068c08a417b85460c840e1414786e60e2209cc08f06ad03660d481ab0051034620c836300dd031e1df806e806f0e14a7487930f2a43cc2a28385006e44d205ac1af005101be0378c8f016a04e462940b5836a0362037c20d018e27ac05a806f191902d606c80b5259e2da205aca81016a31fc06c80d1191214640d88bad0dd227aa068c0b508be31fa05ac0d9016a06d462980d10e0a1ca427a87d102f5034664680d9036227ac037c0d900de051c068406f96d20604644806f0dce31fa037c0d9016a10ec0da8c5300de13d20c0c0d9041a2a040c0818c828f03640da81c11912494c0a341c181b206d428c8709175a073ca66875d28ca070464141cf98a605ee1958bec828f314c1c28c7f0dce2da436c817b0c260b5c3bb814716020ae40538bad0b72006418f40b581b202d40c6c1b518a502d61d380d9041a2a049298b69031a323c05a8c8d0e0a07068c387dc816b0634647838501b253a46448519016a2eb20c6c38506ba070458082bb075220143c94139841a2a0419781c1160101be06c806f01a306ac540406f81b2244c06389eb00de323c09c81c70e121c142a28c89191a03440c0832b175a00c45f64139818e27ac0378c8f070a03646418325065637646138bed21e60cbc1ff8b01191a06cc2478b68818f06c406c406f80de32341068a8101b200ac5d680c716d216bc644870f0a5101be1068a8101b2023464181390056309c5d6806f031a2da20e0c3a706561f745f6854300562eb20d6c50328c50696196832717b1001600281d7027d067e0cf8fc107ca3ee20cfc3ef07f63ed20c0c7c716d1054e32f90d6828f32349a589ea82430e8496c4107a46e468205fc2dd212a041a05bc6f523820702059c36d2019026638787de80eb01cc946406188be27ea018c30707421b4c4a0825b06ea02cc0cf8099024206d40188061120a277a030c92107421b4c4a0825b06ea02cc0cf8099024206d4018806108be2792030c45f114500c601886d307424d0c479825b054a0dd449080b3033e02649d9820122964444053863d00ea151405b80611caa1d3c879845f04fa07842fd82df230a4e845734061860e048412d86d307420dd4018934311e602cc0cf8099054a08040da8060816f04840da80310da60e849a188f304b60a940c0830706ea02cc0cf8099040231dc05b8b0f064630c205bc075030204840da8c770a8a0e8412d86d306ea2484059819f0132444405394bf0e9e43cc22f9185189501d609081b500621b4c1d0934311e6096c152818106ea02cc0cf80751b02026410080b718ee29cc1918a2c816f04840da80310da60e849a188f304b60a941838375124202cc0cf80751b020264100879f017e248409081b5060e0dd41d080310da64d0c4799111014e096c15280b3033e01d46c082010f3e02643d180b6824300c436983a1268623cc12d82a503020c1c1ba89210166067c04c82012222029c0a3803d02420944150832302a504860d2812104220c8c15641a58f46042a0a3c92102160c1c4a0845f028d067e37c82828147028c1ad416f87420704331415586f60fec1f78fee800306d4000412ba05a0a9a091c0c1058d02ae05581f2818b061430a810a809f198438b4001809e000404fc0c5065a0452000c1a904ce0004a1e80fc800307fc0008395291a1aa435c809f206e1fc437a80eb054e094c12585ad051d)) (q (ReplayFast.packedGroup 6 0x42dc2b190c082af17cc18385ad0b5617d42ba815702161104217821901d203b41768165040e093417b8ef902923b6c75591fb01fe3baa17bc0ed01d20bdc2b18ea91da63c1c07f830da3f63b8a176c44101da53fc1768eed1d9e09bc5c542ed8216110407691b904c20bb4184c25b04c205242b1909a85db042c1ec915b0b8a0b0417c83091f6e158c7df41578be60c1c08584410b5617d42ba80ed05da0f648ad91c30b8a0b041858ff31f76055c780430b82ca09e479085631e290c1e2fa827a85ef158c076804e85db0bb4126825b1e010bb684f82791e15056e12881651df63ac48e1815b1d810bae2a28ced0eb64612173d4af21d10b8e1c188c1130a1b9c51842df96921f445bd42dd96e62cbc5c742d986be528216bc24d04b63c12051c0a30a390b461d487950ea24edc5bd94e919750b2616490ab04f23c62164c16504c23c12163c33d22dd0b16855827904d2093478c90c91ee642ea15ad0b3054310e47a14293a7e640342ff833d048e45ba054c38701510a463308600809f013c83782791de106de06c81b682670964133813305450a368b682b48503042409982a084fb159c2dc4241a6d6174a0a9c65d02a5069619e9230833719741034081825602020b5c1a515be0c8456b4081818e3bf2039c84f0c6222aa032d27101a1017e3cc82ec809f09840b28eec806b013c766803502d24072027d019009e03ac0768f631e5a017c227901b0822407c32c902080bf013c227821f2036104480f404f806a40740b29018806b05ac02f901b081e3b3401a807302c605747d28fd50336489201acf6302d6013c80f90190b36017c80d840f1d9a00d403282910e7244e414084830102100a032c16b00be406c2078ecd009e090480f405f809e0f3c068820f009e0f3c068816b011e013c1e780d10956406480f80651ec6017c3d580ed1e590196255804f203e039c79687ab00ca402c185828c82d7013c80f82692031013e0278ecd082605ac80d824d2031020621b8f2d02c605747d2920b1fa9013e81385630526409c085816b2036096c1628219203200d402c8083089a1ce439b9023002e44e48cd804f204a170404084ab08be496413e42c5a3ae0a4c813809f002e1c7c0a282c385de0452149c29320310b060c394108527192c1039020851b1134811416b9ee610347668279203105560aa816a85130a4c160828d05123f82160cf5905163d72149cfdb1fd20a4c7ad429ba99a1d720c8c0cb03221dfc14d42bb8cfa0452158c4ed013104e60ff813881f70dac1b489b4819b09d417380fb019a065a156c12b18c1080e10189c0853f03c4128818c853b410c832821b210d020e1f1808285070f8c162428187c6499213ec3e3078d02061f183d280df0204037427b88c601ba13cc3fd00dd09a61fd806e80ff01fc0374261880e01ba12fc4e100dd096e1f8806e84ab0fbc037425187da01ba126c3e500dd090e204806e847f10140374221873a0d4a06fc54f01bd013e37a804e843f0fec1db421186da0bca103c035066105ae159816a815f173405741eb81ee0b8a0f4c5bf002d075e07b940e823b0dd408e41d58a8e10aa0e7c0c1078106ae1978b0c83470cbc195832515a9067e6618c6b170216bc66540a98a8e02a20ccc01d0cf505961fc806e82ab1dfc0cc414386d61b34110879a828347ec126413f85820afc15c8ab2825713940374125a2762024370411b8236099c07e854705461d5c0e1411b85620c8409f4119884a12bc2568fea81ff09bc2d1828905861e0c3c087f90c8e0f0a07acfe3084a12c483e40dd885a147206bc1430281035628a86b50cee4be4214883c819f0d2c08c86530cb2424a05ec5d900f209a2048c5c70a46158c2ad86e1096e1254987405d8112021401240238046049200ac015003a0242004c37d01ee005c0f48008803f3294006c45b00dd00269298017001a157405e80eb01da03dc1be86d100ba007c0448085039e0024140401f802e1ca405e80eb002e06ac0da80cf017a03ac00b81ab036a0e7c00f8146819f005c0d8927f01fd017600b872901ea017400b8729017a06ac0da927f011e01bc23180ce80bb005c006855d0e5202f407680d700ba035402280f5010a037207ac0bd01d6005c0d581b5036249fc0f080f501ff051c197801f071503d66358a7b18f204d429240d580ba1a4c252405d817a03b400680170aba035c39481ab036249fc1be942900ba1294347827f050207ac04280d481af4afc07b837d0da211e428b400d802e02f407b85650a920034047806f24765442067cca5196a31cc66d8aa9061a330a006c017036206d40d5872924fe02f4a2a80f70aca152406b81e101d6051c00f80f50c8a0b441978c6118b631ac0d18a7b001a39b406740f587620cbc10340d7802e06d43e8858280bb02e4044808b008e0eec13d806f24761804108825b033e0554322815b01fe017205ec01724fe03dc1be821f0e5206ac01386af023608b40eb88770caa035c07481d50179035e08d801701ee087c0eb84a50d26195443b81ab036249fc07780f50256035c03b806f05d6180c0b2865d182e0434508412ba4a6046c00b821f03ae06d4252869310ee49fc0d587290256057a05ec01724fe488c4798645017908b61d1802683af08b40eb811b002e087c0d5872924a649fc106820127fe04ae2c1883903ba) (ReplayFast.packedGroup 6 0x71498c8cec80fb008408585bd0c2a061202cc021010e173407a840d013e09141238219002e002c00283370d363aec7e18fbd018a3ea402c823280f7005c0898087013e091c03d800b000a0cdc34d860d1d7501ee1c6813b002e1c3403d807c813f0b0c0108029028a027a07ac601010217e2062c1310275021e04380c501da50b407580f5004246842fd857f0b92040c0838871081605b407e827e820f0aa40108017020d040e0108087018a03b4a1680f50bf617242bf80eb23420aa400b8103022a041e38b81a282070aa412c8137029e0a2408940f5818a023c04080210bf2171c08b80810042031404785f90b8e15fc15a8259022a13dc17280f50222040c11040f58042042c12c8137029e082a043c0c50042042c12c8107010e020404785f9056a15fc2e385cb01ea045c08a8137029e13dc1728208822f008400b8717005203ac0ab81a281eb0084085801701ea045438b90970c9e426208ac0210976183c0b640f584b2053c27b80f4810f041c06287250042096400b86010822021c08b814f22a2453c08a802902361c5c1cb854f272216ac0bd836d05f50456010810b022a0af40c24117818a041c39281232a02008400b831d023e04cc7ef8fd9043606bc08b4123818a008430084130822041c00b811b0e2e048c18e81331fcd048e014839700420964280885f2722133c2d5813725c204a47f2411b8042005c84b831d0882039c0284107818a1c940108017020e044408d816d023e06dc84b91b90639046e010810b0002225408982b7030200d2088c0210102023c1764107818a008412c801702461c5c0b6839d020e02040479045056a183c08d41078042048c0b68001002e1c5c06287250216096430081450116104c089942f056e041c94784a5066e04a414e8110820f00840838870824704bc014802102160964000886b035e044c09d82670a8a048c1c681550a6207ca07ac2af01ea0ba208dc31502070b5411b40c5818a00a2069c25902460422066c0210216096400b81090502040c2da82da818b06bc12c80c5072a0e5c1c983ab07960aec12581c9019a4b1408d40cd827600840858259019a044a062c0d3035e05c408a817d273e04bc12582590042074c13380010276042c2a280c5020a048ca7785bd071a185417041238042042c00b81a8818b034c0b8811502fa1c9c00b824b024602040d382cf06da51c4062852721c50316069817d004206bc0b881150496048c0e981c90276031412e417d82fa0084085845f24a60b320bec0d3000205c408a824b04b24bac00983bc82470004010810b04b2005c38b83af10d60dbc133811325d6191400987f681a705c408a824b0042096400b80d30e2e0ebc1b7836d25d601348f2812c81a705ec1e581af02e2045412581d3039204ec062c36d010200840858185018a09d404b85bd02260414087817d01a6048ca4b829682e3008400b82190cfa012c1d587170b5a4e4491a854f05de03f60108259028a0c641dd943481a7000412c85ef096a13dc09b82e5029e3ff2025c0d3009600d2069c23b1021012e10e82351db900860c1804b004100b612c828d04ed008607e820303060f2c01080b504b2046a010c02905220e440b8818300520f2c0bf818503b220a43ae80d325ca384c68f8313072a1884350802101960aac1a7826307960dac1b68083042e173407780a72966395401687590cfe208c99e41d986d60db4366875121ee3954676826b06760b2c70440d38eba347c9b9825901a505fe1e5925302fd072e324866682ff00a40e5943102fd072e16686e7030906f6316862b0d0d01ee166807b0309060e0c1802911ba0f2c0d7813b0f0a000408981cb04060e340de8dd929da1d740f987511cb253cc0ec420384b2099a0e5c18312ae00a20dec635038902e640c80b901dd060e01480fd04b2099c000817f8056044a098c17f24dd04460c1857b0262472c0888fae809b092c129804d25d500de384803721e6072c3c987150a5d00de3e38037050e06f201bcb3f006e1c520e5c75d21e61e4c66f83df0656229c4da8b49158a0b3c96e8e08837b0c941c294d1037a1f1c1958b53115a2d245c081cb0d7615c20ded4e9136900de0b886cd06c20e143c981bd006e080a17bc26102ca3b3c10d8ede81e303c40fe8b7282ff44740bf424f8bfe354412742ed856a093c2fc42c984c209440b28efa856b18040409122855b0e1448042a191a2270a148c1af0275068e113811282330e4419c404b809600a206ec29101024112051c0a301b903d608c80f482d7068c0b540c79576031c55e423184620594128909e8463429c12690b681071994067810a806700cc1188082823f047c085427384e62dca14ac0c505a5081e0858017030a185416941a582560a541564157834a507a040c5ab0be617d41838157194a02040858165086a093410380c70616042c22385c51969020615a83070be617d40ab8ca50b560a84176808101da0b22040c0ed01010bb62d6942d053e2e2a040c10b06120202150c5f5060e17cc08582b50542091c2b1814885430ad418385f30bea055c652810b0b5a092c076856305420bb215ac3070be617d40ab8ca5021616ac17b84470b8a3f4418880ed0ac60ad2188c0ed03f90bde2fa85f30d8d020608585631dfa020412f8cb50b8a330a176d09f216609442b190a6840f))) (q (q (ReplayFast.packedGroup 6 0x594089806d08a645ac85640438082010c035807f02ca08fc128905b20ae172c223819d005a027c0b38faa813f01148c681611fb901fe0b282611dbd01ae03591fb022501ae02085cd01e9010e021806b04d201fc8fd906080ff010c03582791ee60c3201cc5a904da00e2035c04323f64162021c0410226060c07c807f20b245f42e68247009e40ac2fe803d008650b4220823103fa0a7c0358b590aaa073203fc18301f2044c020824d20ba45f42e68247009e17f401e8043008a16aca16844103fa063425280c70aaa2d62037cf81049a3e2a035cf3f049a3d12020c04101da055c04f80dd0589013e035924c80830104061818300de538a020c09f018611040c580ed01f6060c07e85cb0cc2050c8fd8041043201fa020c09f01861104074818b01f603f433080ed030647ec7bb8143009e494c325929102fe01040ca409f805a036401e816504a2042c220815704be027c0958123141231ac09d8a9a8257097c0958183034205847f741a1a51e04cc658410b84c205940768183034201dc08587fd1d8106868ae80c28217030c076818302160b020c5c0ed0306538c0614157818611040ab80ef00de111a0abc0c301d6060c037883a8187009c089806d018503c6a80802680df3dcc07882190216026403780bf02ae19842e591fb028601fe02781a120b23bf4854807f08a6062c7c080e91e7d068613c8f1708a60bf4754404180821e920a1c143214d03c6085809900de02fc0ab86610b9617fc2d680f101da03a48fd82a902fe3ddc569406f82160264037918702ae0b12037c03d034a0b12020c06f00823bf20cacf6908a64102085c5cb005a538c08585ab0bfe47ec7b9915d032a092a0ced26d0215065e2e380f4832b05cc08582f10331064e1dd81de832309347fa418f81ea17342e382a9044e09ec5e74189819e0aa41138bce830b04541ed4181a0e20954836416d8ca6197c83a4039886e00e20b4cc7716be279c3738c5a82af04ac0ab40dd8042060c010811301d6008406e805682af00b406c803d152631845018cbd015232ea09dc0bf0182332c0548cc8822706040ab40f982da05a2051c0d906fd027e84d812b013e04540068c94813f027c84d8183025603ec7178e31046206140b98113021604ec23a886d008a03e40c487d3061e028a0c2cc95087203b479e41838592060c77e824d1e0d060e12d8279213503c613f80f0830308fc1288165213905fe02782f7201d05f6987826482f7265c2de8aae82e711d4099417181f652520b6c25102ca41b209fc13f156e0acc5664169a0f20934837415782ae426c12a90a482af093413490b4806f09348184001806e00020aac6ff0001054e89e8000828b4a5c00041438616000209dd507000101ce0398000826f0ac40004133a356000205ec0bd00010246048800082631f54000412989460002091c1ad0001026604c800082430d54000408d811a000208fc8350001046e2c28000822f20040004115838e0002089c3dd0001044618280008217171400041098e520002083d5050001040ea7c800081fb37ac00040fb8a920002071c4e90001034e2778000819b13b400040c58a3e0002060c70f000102fe3848000816b152c00040b38e0a0002055c5650001027e2b08000810f157c00040838aba000203ec5210001007e13d801e80f7054c18040678ab6000202cc121000100f60da8000805b06c40004029a70e05a4a8940218ac6000200bc2a700ea0a92002c78d0003019c01680210216096405a813b00520004089800504ce0e341e58017038a51943ae90f7110253cc1664017a9da0a12002c0b500ce00a4000811302760964002822504cd001605a8067005200040028017005a044c09d8259034209c401e874b19d9001601680590042042c00b800b0d360cdc0028fcd0cbe3ec2033c02d02f500f6010813b0216184c166884904f500b6014803d0042005c2f0803d035e00b409d403d80ce0b0c033803d00b221ac04186f70dea084a033c06700b240e40769358805b00f40338259019a5334414875d017e4ccc016403d80ce00f4014406780ce00a400080b5027601ec12c801705a6099c17582a280f7008410340678226096404f83290276019c043801705a6099c03d8105021a01f40e1409f835e019a043c2e10532064c12c8197002e0674010810b08be45b40ca875d035e1d4487b813b01f639549378dfb276a029c3408105088a063a03ec02102160e340a1827505960724108405980fa01640bd407d8052027c0d7807d02760f2c2dc8d93014e1fb203ec0ab00fa021c04f824504b201641b68241048e02042e68021002e084417c81df23d613ac93640ab810e027c122825900b20db41208247026e01f40558f9d02c63afa055c087013e091c0108173021501f608281af027601ee010801705a60a542de4059802e0164014809f035e04ec043824501660414167836d05ea1a0407181ff01a6005c04f808703fe016401481af0276008412280b3020a0b3c1b682f50d02038c16d825902120e3443587170b9a49b41c98205010203040f786f910c6073c12b868d0d664644295812f241621c4310819106690166014809f010e07fc1228259035e04ec08983cb00b2099ca30886680b30f2c04f808703fe005c08980210b9a03d40d7813b04b2099c1c6807b00b213ac03e810d0156) (ReplayFast.packedGroup 6 0x495403c84a90176009406f87ef0e32061c0eb800a812b025403e85cb0b5a1f1204ac0f1010a103c048c0cd24aa025a042c219012a0f140488084812f00843954095812200dc8fd80210455003600684f48123172c7b991fb043200dc74785ad009502168fd8ee48107105c0c1407f995627e464a8cad1516046464c40718b9603d2033c57927ed017659789f880ab238c05b401b89ea00da003c01b01a6538c003801b01a619840ad805500e1001e041801b001a020403380d30cc200f48a6805d088e021412480ed01d6000c003886500e606240c6807f049a058a03fc26f0195017600d800d01a61984016815b1c423e6486f92c51191001e00680670cc20214123824901da03ac02e800700fe17a417c80a50d1a181c1da407f818a125c24d817d297a4c6c03f40838cc2006c06991e702920794038c0ed01d6000c13f804d00af05947a1824d1e950136860824d2165006e026801b229a198406280ab0a1a00dc2fb818b007a171c0a382cf0052036c04a8349247e0c5a00dc04d0cc2031405585330a22143c01b85f7031600b406c80230c4204bc1dd814f09920b3c041810500e24a3c8e980ef00360dd42c681cb26920e0401e802d01b202441c784db00ae28ac59980a91669024601e802d01b20cbc53d89e729de31da041c1230265013601e8082804703dc10680230cc2054c89d8343009a0244041404d809a008c3308153041a031c041c1a1006d013607b80230cc244ec19e833f028a171c0a9813b041a01ac04c81150bfe049433a804d23ee03f2026c149048e0c5441c4049903e3292011c5c701ea0834011808f22e6075c2c140238b8e03d402480cd021203ec01680f70da24a7401184170c7e0f5c303854d10864c3c23a84c703a2077a011c04d0b8e03d402480cd01b20424004824b004612740774023819a00b401181df241e006c8f2921f0295013607b85c701ea012406680d9021203ec01680090da2075c0f583790d2645cc303824b10861274077801b086640340a581de8093171c07a800901ee01240eb81eb06f2054c34991730c0e023c0268021005a020c37e82f30866105c03a80ee809b054c01081d705e2054c07b80d903be105c041834502ee0392024c5c701ea002406180d9009201542d680af03ce07b402681928093171c04b80f48047012401180c8812f03dc06180d902120834368858303ba20e4047824b03fe190410281111016181c0168101029a076c0ef8201023e197424c80970a3905361dd814d0b1607c2080c0f700162c7c0ef811f029a0d0c080930e834726045168a270dce286a06dc0ed01d6036a0d0c5f70b05067600d928c832b351c2a88a9a8323033492a418b807a02fc05a818b0be201cc2fb8146831702fc3354189914e2d7a0c0c32b139905fe1c288f482af0d7c1b08a14825311dc33a8128821742f413490a2820f09e41348f1c81e73c1412190ae81c709a480140a383223fe204ac0d3020d01ae07d80cd015501960fd802f804200bc1268269217900be8518255215d003e50882bf13690036006844101c6034c0078e2101d20084a71802f24e2062202dc2691e0900be9388668801f03b4010815a801b034c010806501d6062c0718065001a011c10781b9008a00bc069802102ae042c07680eb0146120c0bf806b001e09a42d48f8d1e8e3fdc21b809500b603cc36d83cc801f06e40c0909d1fde3dfc79e805b01e6121404a800e82ff00f40a38065001a034c07180a3007a093c0f18582801b0194069802102ae038c08580ed01d6003444f817f0bfe171c0c58f8f08a6430a0c5c24d091105fe0bf90bd049a1e820bfc26904aa428a006c0d30042055c03280e3021603b4075866b23e6083c065817f031609bc0068b7283173d041268f4882ff09b40b28b73086e427c0b1c44f1f09032e0b180cb02cb10e413941639e6a093479b40658042034c0a480d30042038c0ab94e300c9056e0698148821701b4085406580ca19a20abc0d3007a07840fa81ab18b5050e2cc873d0b9a0a4a09dc0f701821faa095c23b045e3b3a085c44724ce19a207ec0c30042172c07a86671f3203bc80a91e70259037606e824d04f23bba06eceed04b641b2065d07b049a41ca063c4f50187030c06580c7007a077401080dd01f3197477c40dd8cba034c016800b0042058c7d940c7807a031a065c0d3019600b400540cb8042030c79081631fa5031e01094470b05030e047803d0b05027e32f821e81274a44220407f854a072a037c66701e901ae035825504d23ed2035cfc1049a3ee202bca09132e24c450b404380ee077a020c0d9007a29ea01bc043008200dc02b80eb1ee601ba02bc043006e015c7c082791d51015e0208f530305010e020803702ca098402181831ea63a92021c25102ca010401b80eb1ee63dfa020c037004e01040b2823f01d63e0a020c027006e03ac7c882691f0100de03f8037022601b4035845322d6431c13490a8806f01fc7b9806b006e113c84d403781f201fc0208057012601ac021824d006e086c01c87e480af01ac06585cb0b8e015a03fc0cb00fe010401381830b9603bc04f819d0582457204fc02729c6060a03fc1df004e470c0c1406b819601ac01380ef02ca09840ad8041004e060c03f81611d8101fe2e594c7033a482a035c04102ca09440358f7308a6065c850406b847e)) (q (ReplayFast.packedGroup 6 0x10349298441001e03a40284053805a03644cb404f805a013601e89e6808b0cac60b835f007a336c0f087bf196a150c9db80b1179d010e66c848f0d7605e40fb403b97a6163460d4039891e000201bc0d91481009e06c8aa8802f000c22080ed010600dc00b8038804b00f463b8b5f0ce231ca00bc03d020601f48718003088203b4355803b03d600cc00b8719004e1dc401b80bb0262146c9298501005a03540b8918d007a00b406c87cd0f7e062415f8064802f000c22080ed0d5600dc0138083020602ec098842910be00cc01e801707ae00142fd8af3004a0dc200bd253000611040768027252200ec01b86ab010600cc01e92ff24aa0b0403b815f000a45cc596948f290a005c09f403b806e000c22080ed010600b4005803b008a013402192fe809b000c1eb87ef0771011601e816a8077000c22080ed004e494c05d92eb0262146c280807d21c600f43b8803b01aa20e201dc08324aa092a01bc003088203b401386ab10be01f48718033005a05548a49173006e1dc2019c02d000600cc06984412a0205544098027012200de346867500c6066408d92fe8067000c22092530c9610bc01b80210cce19ac28294470b8e024c74782830f6e1cfc074800300760144029803308a23dd201bc03700061104076808300734bfc1b382c103bd00de01e8003088202ec07681310a36140403e80cd004e17dc04880d5028d00be2a081350559007e14d94d0802b31e41978b34801b43cc41281bb28ca08e45e84003806e003401b80210006007ca718014803f041c0794003806e008400a84c30005006e00680ee802b00dc0108007029100360108007800e00dc0068007006e022c01680d90036015c076801f02ce005200fc02f1f6500362088038800f03b40068007082603ac00f402f9f7e3f3c04f8f28803f113c7cb8f7d1e4a027c7c4400d800e103c209907f214642f404f802e800f000c003805b049a042c0f2903b008a0034075821901da007a022c003000e016c126810b098a0114026804f20bd013600184c5000e016c126810b03ca40ec08a802d218a017c325907f0436013421a80ff01d63e3a022c0450005017e126907f0216000c07a8601032e16c42e682190112430c82f918d05160c0c0fc805f1f89016e001861f000f01a42618006807300dc075808b005a036426d803900ae059c4478fc480af4a3c08a918c807703b407483651e2100e60b080788037006c20a8002805f03b47a5401b800601e420880ed02c2005685590c92116027c7a740038076000c8fb80151ee619a200ac03b000600dc8fb803d063601c400a873d0632006c84890d90cae1efa00dc03b006e000c18d831904d205b43df4015800601c401d806d23ee00f400a924502a209a40b681e0802b000c0388140800f061400d400380760054039809501d6086412480ed0006007c003818e803f428c83f8f8f00723d2a00ac03b00f20454016801f021641fc851803701da03ac7a58f8f086e05647e285990e5a417c00a8743049240ea00fc037007600bc076801f0cce171c02b85ad049217fa02bc04d088209fc1268057205d007e01d80ed006e00bc04380fb056a135c289843f003d00ee01d824300b500ee0428f1d0076172c0a4403b810a3c7416b8f1129c6021478e8097006e0b5c7888d170076028c0378087013901be042806f1e39028e07a82d71e221e1c33340978292021478e915d29c6045422082c1025902160ae80799fea01e47f68085006e03b479580970822027c801409780f203ac7af844f1ff1021603c808501c63dcc05140859fda103c2098ff92006113c32f8f5f043e039c79540799d923fb40cd9008802329ec09a801080cb279c6128c6114f615ac63b404780ee474a022c047008a00f40448065028e160c0a182c7201901ce0178112800f001c1e780730291001e075800680e7008401b4007806e0f3c017801b01da01cc220800680e70934226844f1f0d012e54d804b016a02fc01a818b001a0854039814f024207040ca8ff880972ac454d853f0096019c55780c10656054c530406782fe2ac4195832514c229c42478a410366209437892d3121e1b7a025c32f145500d601e8a7b006e0cbc515801d811e17dc0134011a92631e446f8a7a800b086400280670af2004406881910459004610c800500ce3b92002c0052a0201e40414005812e001404880112a0201e406e823b025608bc1268ed0800b0864300803d0009004610c80110b5a02442ff85c70042199a008c0af00f2540406880830432494c04980212715001605483732a0201e40028035002200740684035aa0201e406880a5003b02bc11d8235006900461cc8ee5009605d415385ad0b920a3a002c005016e02a403c823b04520212002c3732a0201e40028219012e4e9c6ae801d0022160c16793f329660ddc09340b7aa0201e410c923723420342054d50100f2105c010950100f202a4052839b083202bc07c883e81530e6c054844d0cae3bba054cef7045e08f41118ed91e3602bc77440a584323b9486e804a812f540403c80d0812b003401b40918bd617c404a4085a096113482840798882021403c80ed012201e4076802680f300f403c409580fa1f1203cc0850b96025403e87c5081a3dcc2d585f102aa04c442f810300f2012a012c02501be1fbc38c8187097a002a03cc4290432) (q (ReplayFast.packedGroup 6 0xc000818b0032001401e832f001203ec066800b0356005458c93b701421d3a005c001003a000a004c007000a0c94195832f0012003400c8385000600040c5802d01b200cc03f86e700160ce401a8c348017003400480d9005a00140018001031601fc003801900661b9c192832f17021b2c590848f187d002600680070006000400c8009026e0304005874f21e653440a986ca801b001c0018001031600640168a17064a00ac4ec89c1027212e2005c007000a4edc5bd8e591929001e003804f000600040c58019000a00f401680d911ee31e46358391026a53b411c801126a22f9c3ae876100120dd43a890f7105631dc88d8e0524de33b47098ba30b3e19bc0de4007809e000c000818b0032001401e802d01b2033404c8c7718f205a40468c61073e38144768064800300b400380010099001e003800100320014016800f001627e45048b2f0eb65342005c03d001a003c36c8719000200b40038019070a036400180fb019a01ac09185070a120cac00594e9102e0c944da90f3104a38744ee809b22020a82007c001005a001c00c8005001e337c4da800900c1003e003800d0f26209422f800700020064002802d259a27f2006c001005a003400d8a15001a001c0008005005a036400787930f2a43cc87b8b2f0765003e000802d000e006466f8715002626d2006c019000e0004016800d19be26d400780e10027060401889c0801f00b40008003019a042450a400d800603340848005000200b4003879521ee0184005c00700020014016805c800f00dc000c001007a001c22f8c72800f0004002803d18b50006000832506560cbc0018021019a003401e802d01b2005c004800f0e32001c08a806b1f9600a409e8507231a002c05c80232202004a00bc005005a005c01280ad05ce32b2007c001064a0cac010800d007a000c004800f0e32141c0354025805a005c1738b90801f0064004803f001d0006002832b065e000c01080cd001a04240008b331956306c41b80ad0d760e74438811d171d0006002832b0042003400c802d0046461c00080250356123c5fd4025804600641c294e90006033408486d306560cbc3098351004a04140b98034804700641c2800529d20c94195803d185e2f8445381470c2609f2010c027004200341af803d0e32002400c832f06560c9401180172651009e00680d90006001c013802f005201e40698039032900be06c8003029e00bc0698038805f001c06c8fcb008e020a013c32b0042003400c8009004600bca68875d0ea24edc16f4023801200f40cf4021801a02d400d80210046009c01cc019070a0cbc195803329d200d419c80570d9500d658c8c01091e2dea011c02105fe003400d86d3003200141958023005e53443ae90f321ee1e4c16e82d90572003ca668b2f17f5008e1978019005a1b2c590803919910086006801b003200f41928839004220dc00f8c3e8037036400181090166034c00d814f02a6001c016800b0259006e05980070212002405a8005005a22ac01180d100ea067400d4027822e000a006c005004e00641958c17001a1d3c3a890f30f2a534416c8cc3007a000c0668cdb0f7e07840848042801b006400186eb001a03ec06680350e9e387423a8044806b0014013d0e7020a0cac60b8325007a3124024873b03c10036375803d0006014406280d3004e2e2c0048719000e020c05580bd001a1d3c87381051f950036375801921e62094189800c804f00146528019007a39642db874f179e1efc0ea81e080330064020805301b2000c01a80cd0095006601380d9000a00f400c845f14e9006606c80191526014c00293b70eb2208c1af805500a6001406c8aaf1516002401d4055a17e2a2a00cc0d9005a265c00180d30032036401a8009008200145458aa9007702b4520401981b22abc062800301a600f406c803500321c64055853300760104002832f0ef20364033403b81b2000c06980351551006606c800301a600d455480d90082001400c803b151a02b4521403b81b2000c0698035000a006406b80c5016a02ac020802d19da16f44118105021a1cd41978715034600ec02c805508be295a02cc003011e034c0208059019e1754094808102de07fc010403b800a00b406c82e329d228c200cc0d9000a2a2c06c8aaf01b20104002861311024d2c2de8823014e043439a832f064a1c5401d8a1f14a20064522403b81b209fc01881d3143900de0168a1080673324a68875d0b4e32ea012c033070a00940168157064a0cac08793b70b7a1d440078795037d00ce01680d902f6043c4cb4025805a055c01289b529d22852012c483021e0b442de82bf171d0086192803d01b231343b587c70311005e06c82bf057229045628b9116922d4c2a18b3e801f00ec62640058006005c06680d3006e32c4001801701a6036401b8a9300660334061800f004a0144a68802f000a0a6c5bd4005806e000c01980170042001c00280c302a6034c5be848b163500de01980170006033406980210186054c007802500a20d7c06c8007000a4ed43a7875921e6208c02b94d124a600dc3cd8aae80af33241af93b50eb2208c192879b164230fc2478b8080a30d7c06c8aa9196a4ed43a790f329a2330a012c0170042000c0618153001e00cc9298441014e0092007c03d005a279c0198017005a000c508802100f6) (ReplayFast.packedGroup 1 0x1800901a6001c000818b0032001401e802d065e0cac00589a903562b7400a81e9166602343738b21003e2b12004c00d000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32780 : (runProg 6 (evenMask 217) (s32780,get4 s32780 0) p32780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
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
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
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
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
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
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [12] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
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
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h28 h39 h40 h46 h60 h64 h72 h76 h80 h88 h98 h103 h104 h118 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32780 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,(R Z7382 u64 64),(R u1 Z3 1)⟩,⟨Z968,Z5174,Z968,Z968⟩,⟨Z1833,(R (R Z5635 u60 60) u124 124),Z1833,Z1833⟩,⟨(R Z2679 u124 124),Z6424,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u12 Z156 12),(R (R Z4244 u60 60) u124 124),(R Z7667 u88 88),(R u12 Z156 12)⟩,⟨(R (R Z1145 u88 88) u118 118),(R (R Z5274 u60 60) u124 124),(R (R Z1145 u88 88) u118 118),(R (R Z1145 u88 88) u118 118)⟩,⟨Z2133,(R (R Z5771 u60 60) u124 124),Z2133,Z2133⟩,⟨Z2946,Z6660,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z447 65),Z4548,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u28 Z1368 28),(R (R Z5379 u60 60) u124 124),(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u109 Z2313 109),Z5996,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3263,(R (R Z6843 u98 98) u118 118),Z3263,Z3263⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z5057,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨Z1553,(R (R Z5496 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u113 Z2512 113),Z6182,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3545,(R Z7130 u98 98),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3878,(R (R Z7507 u88 88) u118 118),(R u65 Z27 65)⟩,⟨Z993,Z5196,Z993,Z993⟩,⟨Z1871,Z5654,Z1871,Z1871⟩,⟨Z2787,(R (R Z6474 u88 88) u118 118),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z233 65),Z4336,(R Z7737 u98 98),(R u65 Z233 65)⟩,⟨Z1190,Z5303,Z1190,Z1190⟩,⟨(R Z2184 u98 98),Z5809,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2999,(R Z6712 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z504,Z4588,Z504,Z504⟩,⟨(R u28 (R u12 Z1416 12) 28),(R (R Z5405 u60 60) u124 124),(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u109 Z2357 109),Z6036,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3317,(R (R Z6877 u64 64) u118 118),Z3317,Z3317⟩⟩,⟨⟨Z776,Z5077,Z776,Z776⟩,⟨(R u93 Z1594 93),Z5538,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2528 49),Z6224,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3635,(R Z7183 u118 118),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4156,Z7548,(R u1 Z45 1)⟩,⟨(R u28 Z1009 28),(R (R Z5219 u60 60) u124 124),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R (R (R Z1973 u98 98) u104 104) u118 118),Z5697,(R (R (R Z1973 u98 98) u104 104) u118 118),(R (R (R Z1973 u98 98) u104 104) u118 118)⟩,⟨Z2835,(R Z6554 u98 98),Z2835,Z2835⟩⟩,⟨⟨(R u72 Z289 72),Z4400,(R (R Z7790 u64 64) u118 118),(R u72 Z289 72)⟩,⟨Z1219,Z5322,Z1219,Z1219⟩,⟨Z2223,(R (R Z5854 u60 60) u124 124),Z2223,Z2223⟩,⟨(R Z3047 u124 124),(R Z6769 u98 98),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z554,Z4656,Z554,Z554⟩,⟨(R u93 Z1486 93),Z5433,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2395 45),Z6080,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3372,(R (R Z6996 u98 98) u118 118),Z3372,Z3372⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5112 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1729,Z5573,Z1729,Z1729⟩,⟨(R u49 Z2589 49),(R Z6276 u118 118),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3715,Z7259,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4212,Z7612,(R u1 Z102 1)⟩,⟨(R u93 Z1082 93),(R (R Z5244 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u40 (R u39 Z2035 39) 40),(R (R Z5735 u60 60) u124 124),(R u40 (R u39 Z2035 39) 40),(R u40 (R u39 Z2035 39) 40)⟩,⟨Z2871,Z6592,Z2871,Z2871⟩⟩,⟨⟨Z340,Z4492,Z340,Z340⟩,⟨(R u28 Z1322 28),Z5353,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u12 Z2251 12),Z5886,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z3205 u118 118),Z6809,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z4694,(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨(R u29 Z1504 29),Z5462,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u80 Z2477 80),(R Z6124 u88 88),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3465,Z7082,Z3465,Z3465⟩⟩,⟨⟨Z927,Z5142,Z927,Z927⟩,⟨(R Z1817 u103 103),(R (R Z5595 u60 60) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2650 u60 60),Z6376,(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3764,Z7328,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3850,(R (R Z7391 u64 64) u118 118),(R u1 Z11 1)⟩,⟨Z979,(R (R Z5180 u60 60) u124 124),Z979,Z979⟩,⟨(R u40 Z1837 40),(R (R Z5640 u60 60) u124 124),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2720 113),Z6434,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z179 72),Z4254,(R Z7671 u88 88),(R u72 Z179 72)⟩,⟨Z1154,Z5281,Z1154,Z1154⟩,⟨Z2151,(R (R Z5783 u60 60) u124 124),Z2151,Z2151⟩,⟨Z2978,(R Z6674 u118 118),Z2978,Z2978⟩⟩,⟨⟨Z465,Z4556,Z465,Z465⟩,⟨Z1380,Z5385,Z1380,Z1380⟩,⟨(R u109 Z2317 109),Z6008,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3298,Z6850,Z3298,Z3298⟩⟩,⟨⟨(R u80 Z709 80),Z5062,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1565 29),Z5502,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2516 113),(R Z6193 u98 98),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3559,(R (R Z7136 u64 64) u98 98),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,(R Z7522 u98 98),(R u65 Z31 65)⟩,⟨(R u28 Z997 28),Z5204,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R u109 Z1906 109),Z5671,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u39 Z2801 39),(R Z6488 u88 88),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z255,Z4352,(R Z7750 u98 98),Z255⟩,⟨(R Z1197 u88 88),(R (R Z5307 u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2188 u98 98),Z5813,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z3016,Z6741,Z3016,Z3016⟩⟩,⟨⟨(R Z508 u76 76),Z4600,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u28 Z1424 28),Z5410,(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u109 Z2361 109),Z6048,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3325,(R Z6916 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z5085 u60 60) u124 124),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5545,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2532 49),Z6240,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3642,Z7212,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4171,(R Z7559 u118 118),(R u65 Z66 65)⟩,⟨Z1031,Z5230,Z1031,Z1031⟩,⟨(R u40 (R u39 Z1980 39) 40),(R (R Z5702 u60 60) u124 124),(R u40 (R u39 Z1980 39) 40),(R u40 (R u39 Z1980 39) 40)⟩,⟨(R Z2839 u103 103),(R (R Z6565 u64 64) u98 98),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z298,Z4430,(R Z7822 u64 64),Z298⟩,⟨(R Z1227 u8 8),Z5326,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2233,(R (R Z5860 u60 60) u124 124),Z2233,Z2233⟩,⟨Z3051,(R Z6778 u64 64),Z3051,Z3051⟩⟩,⟨⟨Z558,(R (R Z4663 u60 60) u124 124),Z558,Z558⟩,⟨(R u93 Z1490 93),(R (R Z5440 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2409 109),Z6088,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3385,(R Z7004 u118 118),Z3385,Z3385⟩⟩,⟨⟨Z883,Z5122,Z883,Z883⟩,⟨Z1735,(R (R Z5578 u60 60) u124 124),Z1735,Z1735⟩,⟨(R u113 Z2603 113),(R Z6292 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3724,Z7275,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4219,(R Z7625 u118 118),(R u65 Z116 65)⟩,⟨Z1095,Z5249,Z1095,Z1095⟩,⟨(R u40 Z2042 40),Z5739,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R (R Z2891 u88 88) u104 104),Z6632,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4507,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1342,(R (R Z5360 u60 60) u124 124),Z1342,Z1342⟩,⟨Z2269,Z5960,Z2269,Z2269⟩,⟨(R Z3209 u118 118),Z6814,(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),(R (R Z4700 u60 60) u124 124),(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨(R u29 Z1509 29),(R (R Z5470 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2492 49),Z6148,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3491,Z7088,Z3491,Z3491⟩⟩,⟨⟨Z932,Z5146,Z932,Z932⟩,⟨Z1821,Z5607,Z1821,Z1821⟩,⟨(R Z2654 u60 60),(R Z6384 u118 118),(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3773,(R Z7339 u88 88),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,Z7495,(R u65 Z19 65)⟩,⟨Z984,(R (R Z5187 u60 60) u124 124),Z984,Z984⟩,⟨Z1854,(R (R Z5644 u60 60) u124 124),Z1854,Z1854⟩,⟨Z2743,(R Z6448 u64 64),Z2743,Z2743⟩⟩,⟨⟨(R Z191 u76 76),(R (R Z4302 u60 60) u124 124),(R (R Z7677 u64 64) u88 88),(R Z191 u76 76)⟩,⟨Z1165,Z5294,Z1165,Z1165⟩,⟨(R Z2158 u46 46),Z5797,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z2990,(R Z6682 u118 118),Z2990,Z2990⟩⟩,⟨⟨(R u12 Z475 12),Z4576,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1406,Z5389,Z1406,Z1406⟩,⟨(R u109 Z2321 109),Z6016,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3305,(R Z6855 u64 64),Z3305,Z3305⟩⟩,⟨⟨(R Z745 u16 16),Z5067,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1569 29),(R (R Z5507 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2520 113),Z6200,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3613,Z7152,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4124,Z7532,(R u1 Z36 1)⟩,⟨Z1001,Z5208,Z1001,Z1001⟩,⟨(R u40 Z1925 40),Z5678,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2815,(R Z6536 u98 98),Z2815,Z2815⟩⟩,⟨⟨(R Z270 u8 8),Z4362,(R (R Z7761 u98 98) u118 118),(R Z270 u8 8)⟩,⟨Z1203,(R (R Z5311 u60 60) u124 124),Z1203,Z1203⟩,⟨Z2199,(R (R Z5840 u60 60) u124 124),Z2199,Z2199⟩,⟨Z3037,(R Z6754 u98 98),Z3037,Z3037⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4609 u60 60) u124 124),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1468 29),Z5414,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2365 109),(R Z6056 u88 88),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3333,Z6952,Z3333,Z3333⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5096,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5555,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2575,(R Z6253 u98 98),Z2575,Z2575⟩,⟨Z3689,(R Z7235 u88 88),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4179 u60 60) u124 124),(R Z7574 u88 88),Z88⟩,⟨(R Z1039 u92 92),Z5235,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u40 (R u39 Z1986 39) 40),Z5712,(R u40 (R u39 Z1986 39) 40),(R u40 (R u39 Z1986 39) 40)⟩,⟨Z2844,Z6574,Z2844,Z2844⟩⟩,⟨⟨(R u39 Z318 39),Z4450,(R Z7832 u64 64),(R u39 Z318 39)⟩,⟨(R u93 Z1286 93),Z5334,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2238,Z5865,Z2238,Z2238⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6797,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z562 u76 76),Z4679,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1494 93),Z5450,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2421 109),(R Z6098 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3452,(R Z7029 u118 118),Z3452,Z3452⟩⟩,⟨⟨Z908,Z5127,Z908,Z908⟩,⟨(R u39 Z1770 39),Z5583,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2613 113),(R Z6356 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3739,(R Z7285 u118 118),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4231,(R (R Z7646 u88 88) u98 98),(R u65 Z126 65)⟩,⟨Z1111,(R (R Z5255 u60 60) u124 124),Z1111,Z1111⟩,⟨(R u45 Z2084 45),Z5745,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u49 Z2902 49),Z6648,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z406,Z4520,Z406,Z406⟩,⟨Z1353,Z5368,Z1353,Z1353⟩,⟨(R Z2290 u76 76),Z5978,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R Z3235 u64 64),(R Z6822 u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4722 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1529 93),Z5477,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2502 49),Z6156,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3500,Z7092,Z3500,Z3500⟩⟩,⟨⟨Z941,Z5158,Z941,Z941⟩,⟨(R u40 Z1825 40),Z5616,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2666,Z6396,Z2666,Z2666⟩,⟨Z3795,(R Z7356 u98 98),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3874,(R (R Z7502 u88 88) u98 98),(R u65 Z23 65)⟩,⟨Z989,Z5192,Z989,Z989⟩,⟨(R (R Z1867 u98 98) u104 104),Z5649,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2752,(R Z6460 u88 88),Z2752,Z2752⟩⟩,⟨⟨(R u65 Z221 65),Z4312,(R (R Z7684 u64 64) u88 88),(R u65 Z221 65)⟩,⟨Z1172,Z5298,Z1172,Z1172⟩,⟨Z2172,(R (R Z5804 u60 60) u124 124),Z2172,Z2172⟩,⟨(R Z2994 u124 124),Z6692,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z492,(R (R Z4580 u60 60) u124 124),Z492,Z492⟩,⟨(R Z1410 u92 92),(R (R Z5400 u60 60) u124 124),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2325 109),(R Z6028 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3312 u124 124),(R Z6868 u64 64),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨Z750,Z5071,Z750,Z750⟩,⟨(R u93 Z1590 93),Z5522,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2524 49),Z6212,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3619,(R Z7165 u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4147,Z7537,(R u1 Z41 1)⟩,⟨Z1005,Z5215,Z1005,Z1005⟩,⟨(R u40 Z1940 40),Z5692,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2822,(R Z6546 u98 98),Z2822,Z2822⟩⟩,⟨⟨(R u72 Z285 72),Z4383,Z7778,(R u72 Z285 72)⟩,⟨Z1210,Z5317,Z1210,Z1210⟩,⟨Z2211,Z5849,Z2211,Z2211⟩,⟨Z3043,Z6760,Z3043,Z3043⟩⟩,⟨⟨Z531,Z4616,Z531,Z531⟩,⟨(R u29 Z1476 29),Z5422,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2385 45),Z6068,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3352,(R Z6975 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5101,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5567,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2579 49),Z6268,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3704,(R Z7251 u98 98),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4202,(R Z7590 u98 98),(R u1 Z92 1)⟩,⟨(R u29 Z1044 29),Z5240,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 Z2003 39),Z5720,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u40 Z2852 40),(R Z6582 u118 118),(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R u72 Z329 72),Z4463,(R Z7839 u64 64),(R u72 Z329 72)⟩,⟨Z1304,Z5342,Z1304,Z1304⟩,⟨Z2242,(R (R Z5869 u60 60) u124 124),Z2242,Z2242⟩,⟨Z3158,Z6802,Z3158,Z3158⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z4687,(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u93 Z1498 93),Z5455,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z6114,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3458,Z7055,Z3458,Z3458⟩⟩,⟨⟨Z923,(R (R Z5135 u60 60) u124 124),Z923,Z923⟩,⟨(R Z1812 u103 103),Z5587,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2617 113),Z6366,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3759,(R Z7315 u118 118),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4240,(R Z7653 u88 88),(R u65 Z130 65)⟩,⟨Z1120,Z5264,Z1120,Z1120⟩,⟨(R u109 Z2116 109),(R (R Z5751 u60 60) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2933 113),(R Z6652 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4542 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1357 u92 92),Z5375,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z5989 u98 98),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3258,(R (R Z6828 u64 64) u88 88),Z3258,Z3258⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4727 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1533 93),Z5489,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2508 113),Z6170,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3506,(R Z7106 u64 64),Z3506,Z3506⟩⟩,⟨⟨Z958,(R (R Z5162 u60 60) u124 124),Z958,Z958⟩,⟨(R u40 Z1829 40),Z5621,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R Z2675 u124 124),(R Z6404 u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3811,(R Z7369 u64 64),Z3811,Z3811⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,(R Z7387 u64 64),(R u1 Z5 1)⟩,⟨Z969,(R (R Z5175 u60 60) u124 124),Z969,Z969⟩,⟨Z1834,Z5636,Z1834,Z1834⟩,⟨(R Z2680 u124 124),Z6428,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R Z164 u8 8),Z4247,(R (R Z7668 u88 88) u118 118),(R Z164 u8 8)⟩,⟨(R Z1146 u118 118),Z5275,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z2136,(R (R Z5776 u60 60) u124 124),Z2136,Z2136⟩,⟨Z2952,Z6664,Z2952,Z2952⟩⟩,⟨⟨Z455,Z4551,Z455,Z455⟩,⟨(R u28 Z1369 28),Z5380,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u109 Z2314 109),Z6002,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3292,(R Z6844 u98 98),Z3292,Z3292⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z5058,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u29 Z1555 29),Z5499,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2513 113),Z6184,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3546,(R Z7131 u98 98),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3879,(R Z7508 u88 88),(R u65 Z28 65)⟩,⟨(R u28 Z994 28),Z5197,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5658,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u39 Z2795 39),(R (R Z6476 u88 88) u118 118),(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨(R u65 Z239 65),Z4347,(R (R Z7740 u64 64) u98 98),(R u65 Z239 65)⟩,⟨Z1193,(R (R Z5304 u60 60) u124 124),Z1193,Z1193⟩,⟨Z2185,Z5810,Z2185,Z2185⟩,⟨Z3011,Z6722,Z3011,Z3011⟩⟩,⟨⟨Z505,Z4595,Z505,Z505⟩,⟨(R u28 Z1418 28),Z5406,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u109 Z2358 109),Z6038,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3318,Z6887,Z3318,Z3318⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5078,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u93 Z1595 93),(R (R Z5539 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2529 49),(R Z6230 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3637,(R Z7187 u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4163,Z7549,(R u65 Z62 65)⟩,⟨Z1018,Z5220,Z1018,Z1018⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z5699 u60 60) u124 124),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R Z2836 u103 103),(R Z6556 u98 98),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z291,Z4408,(R Z7793 u64 64),Z291⟩,⟨(R Z1224 u8 8),Z5323,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2224,(R (R Z5857 u60 60) u124 124),Z2224,Z2224⟩,⟨(R Z3048 u124 124),Z6770,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z555,Z4659,Z555,Z555⟩,⟨(R u93 Z1487 93),Z5434,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6082 u118 118),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3375,(R (R Z7000 u64 64) u98 98),Z3375,Z3375⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5114,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1730,(R (R Z5574 u60 60) u124 124),Z1730,Z1730⟩,⟨(R u49 Z2590 49),Z6280,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3716,Z7262,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4214,Z7614,(R u1 Z103 1)⟩,⟨(R u93 Z1083 93),Z5245,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u40 (R u39 Z2036 39) 40),Z5736,(R u40 (R u39 Z2036 39) 40),(R u40 (R u39 Z2036 39) 40)⟩,⟨(R (R Z2887 u104 104) u118 118),Z6596,(R (R Z2887 u104 104) u118 118),(R (R Z2887 u104 104) u118 118)⟩⟩,⟨⟨Z343,(R (R Z4502 u60 60) u124 124),Z343,Z343⟩,⟨(R u28 Z1323 28),Z5354,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u12 Z2255 12),Z5942,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z3206 u118 118),Z6811,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z4696,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u29 Z1506 29),Z5464,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u80 Z2480 80),(R Z6132 u98 98),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3467,(R Z7083 u88 88),Z3467,Z3467⟩⟩,⟨⟨Z929,Z5143,Z929,Z929⟩,⟨Z1818,Z5599,Z1818,Z1818⟩,⟨Z2651,Z6378,Z2651,Z2651⟩,⟨Z3765,(R Z7334 u88 88),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3854,(R Z7489 u88 88),(R u1 Z12 1)⟩,⟨Z980,Z5182,Z980,Z980⟩,⟨Z1838,Z5641,Z1838,Z1838⟩,⟨(R u113 Z2726 113),Z6436,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u72 Z180 72),Z4276,(R (R Z7672 u64 64) u88 88),(R u72 Z180 72)⟩,⟨Z1155,(R (R Z5282 u60 60) u124 124),Z1155,Z1155⟩,⟨Z2152,Z5785,Z2152,Z2152⟩,⟨Z2979,(R Z6676 u118 118),Z2979,Z2979⟩⟩,⟨⟨(R u12 Z470 12),Z4563,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1400,Z5386,Z1400,Z1400⟩,⟨(R u109 Z2318 109),(R Z6010 u118 118),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3299,(R Z6851 u118 118),Z3299,Z3299⟩⟩,⟨⟨(R u80 Z710 80),Z5063,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1566 29),(R (R Z5503 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2517 113),(R Z6194 u98 98),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3589,Z7138,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3885,(R Z7524 u98 98),(R u65 Z32 65)⟩,⟨(R u28 Z998 28),(R (R Z5205 u60 60) u124 124),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R u109 Z1917 109),Z5675,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2802,(R (R Z6492 u64 64) u88 88),Z2802,Z2802⟩⟩,⟨⟨Z264,Z4356,(R (R Z7753 u64 64) u98 98),Z264⟩,⟨(R Z1198 u88 88),Z5308,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2189,(R (R Z5814 u60 60) u124 124),Z2189,Z2189⟩,⟨Z3017,(R Z6747 u64 64),Z3017,Z3017⟩⟩,⟨⟨(R Z509 u76 76),Z4602,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u28 (R u12 Z1425 12) 28),Z5411,(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u109 Z2362 109),Z6050,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3327,(R Z6931 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5087,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u80 Z1642 80),Z5547,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2550 113),Z6244,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3644,(R Z7217 u98 98),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4175,(R Z7569 u88 88),(R u65 Z67 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5231,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u40 (R u39 Z1981 39) 40),Z5703,(R u40 (R u39 Z1981 39) 40),(R u40 (R u39 Z1981 39) 40)⟩,⟨Z2840,(R (R Z6566 u64 64) u98 98),Z2840,Z2840⟩⟩,⟨⟨Z300,Z4433,(R Z7823 u118 118),Z300⟩,⟨Z1254,Z5328,Z1254,Z1254⟩,⟨Z2235,(R (R Z5861 u60 60) u124 124),Z2235,Z2235⟩,⟨Z3105,Z6793,Z3105,Z3105⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4664 u60 60) u124 124),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1491 93),Z5441,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2411 109),Z6090,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3430,(R Z7008 u64 64),Z3430,Z3430⟩⟩,⟨⟨Z894,Z5123,Z894,Z894⟩,⟨Z1736,Z5579,Z1736,Z1736⟩,⟨(R u113 Z2604 113),Z6350,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3733,(R Z7277 u64 64),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4220,(R Z7629 u64 64),(R u65 Z117 65)⟩,⟨Z1105,Z5251,Z1105,Z1105⟩,⟨(R u40 Z2047 40),(R (R Z5740 u60 60) u124 124),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R (R (R Z2892 u88 88) u104 104) u118 118),(R Z6636 u118 118),(R (R (R Z2892 u88 88) u104 104) u118 118),(R (R (R Z2892 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4508,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1343,Z5361,Z1343,Z1343⟩,⟨Z2270,Z5962,Z2270,Z2270⟩,⟨Z3211,(R Z6817 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z4711 u60 60) u124 124),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1510 29),Z5472,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2493 49),(R Z6150 u118 118),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3495,Z7089,Z3495,Z3495⟩⟩,⟨⟨Z933,(R (R Z5154 u60 60) u124 124),Z933,Z933⟩,⟨Z1822,Z5610,Z1822,Z1822⟩,⟨Z2660,Z6386,Z2660,Z2660⟩,⟨Z3774,(R Z7341 u88 88),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R Z7496 u118 118),(R u65 Z20 65)⟩,⟨Z985,Z5189,Z985,Z985⟩,⟨Z1864,Z5645,Z1864,Z1864⟩,⟨Z2748,(R (R Z6454 u88 88) u98 98),Z2748,Z2748⟩⟩,⟨⟨Z194,(R (R Z4303 u60 60) u124 124),(R (R Z7678 u88 88) u118 118),Z194⟩,⟨Z1167,(R (R Z5295 u60 60) u124 124),Z1167,Z1167⟩,⟨(R Z2159 u46 46),Z5798,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2991,(R Z6683 u118 118),Z2991,Z2991⟩⟩,⟨⟨Z476,(R (R Z4577 u60 60) u124 124),Z476,Z476⟩,⟨(R Z1407 u92 92),Z5397,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2322 109),Z6020,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3306,Z6863,Z3306,Z3306⟩⟩,⟨⟨(R Z746 u16 16),Z5068,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1580 93),Z5508,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2521 113),Z6206,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3614,Z7154,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4126,Z7533,(R u1 Z38 1)⟩,⟨Z1002,Z5211,Z1002,Z1002⟩,⟨(R u40 Z1928 40),Z5689,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2817,(R Z6541 u98 98),Z2817,Z2817⟩⟩,⟨⟨(R u72 Z276 72),Z4368,(R (R (R Z7762 u64 64) u98 98) u118 118),(R u72 Z276 72)⟩,⟨Z1205,Z5313,Z1205,Z1205⟩,⟨Z2205,(R (R Z5844 u60 60) u124 124),Z2205,Z2205⟩,⟨Z3038,Z6755,Z3038,Z3038⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4611 u60 60) u124 124),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1471 29),(R (R Z5415 u60 60) u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2382,(R Z6062 u98 98),Z2382,Z2382⟩,⟨Z3337,(R Z6958 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u80 Z819 80),Z5097,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5556 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2576 49),(R Z6254 u98 98),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3690,(R (R Z7237 u64 64) u88 88),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4180 u60 60) u124 124),(R Z7576 u88 88),(R u1 Z89 1)⟩,⟨(R (R Z1040 u88 88) u92 92),Z5236,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u40 (R u39 Z1987 39) 40),(R (R Z5714 u60 60) u124 124),(R u40 (R u39 Z1987 39) 40),(R u40 (R u39 Z1987 39) 40)⟩,⟨(R u40 Z2846 40),Z6576,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z4458 u60 60) u124 124),(R Z7833 u118 118),(R u39 Z320 39)⟩,⟨(R u93 Z1287 93),(R (R Z5337 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2239,(R (R Z5866 u60 60) u124 124),Z2239,Z2239⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6799,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z563 u76 76),Z4680,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1495 93),(R (R Z5451 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2424 109),(R Z6100 u64 64),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3454,Z7039,Z3454,Z3454⟩⟩,⟨⟨Z920,Z5128,Z920,Z920⟩,⟨Z1789,(R (R Z5584 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u113 Z2614 113),(R Z6362 u98 98),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3741,(R (R Z7286 u64 64) u118 118),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4232,(R (R (R Z7647 u88 88) u98 98) u118 118),(R u65 Z127 65)⟩,⟨Z1114,Z5256,Z1114,Z1114⟩,⟨Z2107,(R (R Z5747 u60 60) u124 124),Z2107,Z2107⟩,⟨(R u49 Z2907 49),(R Z6649 u64 64),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4532,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1354 u92 92),(R (R Z5370 u60 60) u124 124),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R (R Z2291 u76 76) u124 124),Z5980,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3237,(R Z6823 u88 88),Z3237,Z3237⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4723 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1530 93),(R (R Z5478 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2505 49),Z6160,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3501,Z7093,Z3501,Z3501⟩⟩,⟨⟨Z953,Z5159,Z953,Z953⟩,⟨Z1826,Z5618,Z1826,Z1826⟩,⟨Z2667,(R Z6398 u64 64),Z2667,Z2667⟩,⟨Z3799,(R (R Z7357 u98 98) u118 118),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3875,(R Z7503 u88 88),(R u65 Z24 65)⟩,⟨Z990,Z5193,Z990,Z990⟩,⟨(R Z1868 u98 98),(R (R Z5650 u60 60) u124 124),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2754,(R Z6468 u88 88),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z226 65),Z4326,(R Z7734 u98 98),(R u65 Z226 65)⟩,⟨Z1174,(R (R Z5300 u60 60) u124 124),Z1174,Z1174⟩,⟨Z2178,Z5806,Z2178,Z2178⟩,⟨(R Z2995 u124 124),Z6696,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z495,Z4584,Z495,Z495⟩,⟨(R Z1411 u92 92),Z5401,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2326 109),Z6030,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3313 u124 124),Z6870,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R u80 Z755 80),Z5072,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1591 93),Z5526,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2525 49),(R Z6214 u118 118),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3620,(R Z7169 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4148,(R Z7538 u64 64),(R u1 Z42 1)⟩,⟨(R u28 Z1006 28),Z5216,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1943,Z5693,Z1943,Z1943⟩,⟨Z2828,(R Z6548 u98 98),Z2828,Z2828⟩⟩,⟨⟨(R u72 Z286 72),Z4384,(R Z7781 u64 64),(R u72 Z286 72)⟩,⟨Z1212,Z5318,Z1212,Z1212⟩,⟨Z2212,(R (R Z5850 u60 60) u124 124),Z2212,Z2212⟩,⟨Z3044,Z6761,Z3044,Z3044⟩⟩,⟨⟨Z538,Z4619,Z538,Z538⟩,⟨(R u29 Z1483 29),Z5425,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2386 45),Z6074,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3353,(R (R Z6981 u64 64) u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5103,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5568,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2586 49),Z6270,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3706,(R (R Z7252 u98 98) u118 118),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4203,(R Z7591 u98 98),(R u1 Z99 1)⟩,⟨(R u93 Z1070 93),Z5241,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u40 (R u39 Z2031 39) 40),(R (R Z5722 u60 60) u124 124),(R u40 (R u39 Z2031 39) 40),(R u40 (R u39 Z2031 39) 40)⟩,⟨Z2853,(R Z6584 u118 118),Z2853,Z2853⟩⟩,⟨⟨(R u72 Z331 72),Z4467,(R Z7844 u118 118),(R u72 Z331 72)⟩,⟨Z1307,Z5347,Z1307,Z1307⟩,⟨Z2243,(R (R Z5870 u60 60) u124 124),Z2243,Z2243⟩,⟨(R Z3180 u64 64),(R Z6805 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u12 Z569 12),Z4688,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1499 93),Z5458,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u80 Z2468 80),Z6116,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3460,(R Z7056 u88 88),Z3460,Z3460⟩⟩,⟨⟨Z924,Z5136,Z924,Z924⟩,⟨(R Z1813 u103 103),Z5589,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2628,Z6367,Z2628,Z2628⟩,⟨Z3760,(R Z7320 u88 88),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4241 u60 60) u124 124),(R (R Z7655 u88 88) u118 118),Z139⟩,⟨(R Z1142 u88 88),(R (R Z5265 u60 60) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2121 109),Z5754,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2934 113),(R Z6654 u118 118),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4543 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1358,Z5376,Z1358,Z1358⟩,⟨(R u45 Z2302 45),(R Z5990 u98 98),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3259,(R Z6839 u98 98),Z3259,Z3259⟩⟩,⟨⟨Z671,(R (R Z4728 u60 60) u124 124),Z671,Z671⟩,⟨(R u93 Z1534 93),(R (R Z5491 u60 60) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2509 113),Z6172,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3531,(R Z7111 u88 88),Z3531,Z3531⟩⟩,⟨⟨Z959,Z5163,Z959,Z959⟩,⟨(R u40 Z1830 40),(R (R Z5622 u60 60) u124 124),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R Z2676 u124 124),(R Z6410 u98 98),(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3813,Z7377,Z3813,Z3813⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3842,(R Z7388 u118 118),(R u1 Z7 1)⟩,⟨Z970,Z5177,Z970,Z970⟩,⟨(R u40 Z1835 40),Z5637,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u49 Z2682 49),(R Z6430 u118 118),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z173 72),Z4251,(R Z7669 u88 88),(R u72 Z173 72)⟩,⟨(R (R Z1147 u88 88) u118 118),Z5276,(R (R Z1147 u88 88) u118 118),(R (R Z1147 u88 88) u118 118)⟩,⟨Z2145,Z5779,Z2145,Z2145⟩,⟨Z2965,Z6668,Z2965,Z2965⟩⟩,⟨⟨Z459,Z4552,Z459,Z459⟩,⟨(R u28 Z1370 28),Z5381,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u109 Z2315 109),Z6004,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3293,(R (R Z6847 u64 64) u98 98),Z3293,Z3293⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z5059,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u29 Z1556 29),(R (R Z5500 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2514 113),(R Z6186 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3547,(R (R Z7132 u98 98) u118 118),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3880,(R Z7510 u88 88),(R u65 Z29 65)⟩,⟨Z995,Z5198,Z995,Z995⟩,⟨(R u45 Z1880 45),(R (R Z5660 u60 60) u124 124),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2796,(R Z6480 u88 88),Z2796,Z2796⟩⟩,⟨⟨Z244,Z4349,(R Z7748 u98 98),Z244⟩,⟨(R Z1195 u88 88),Z5305,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2186 u98 98),(R (R Z5811 u60 60) u124 124),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z3012,(R Z6738 u98 98),Z3012,Z3012⟩⟩,⟨⟨(R Z506 u76 76),Z4596,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u28 (R u12 Z1419 12) 28),Z5408,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u109 Z2359 109),Z6040,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3319,(R Z6900 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u80 Z806 80),Z5083,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1604,Z5541,Z1604,Z1604⟩,⟨(R u49 Z2530 49),(R Z6232 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3639,(R Z7203 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4167,Z7553,(R u65 Z63 65)⟩,⟨Z1019,Z5222,Z1019,Z1019⟩,⟨(R (R Z1975 u98 98) u118 118),Z5700,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R Z2837 u103 103),(R Z6560 u98 98),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z292,(R (R Z4410 u60 60) u124 124),(R Z7796 u64 64),Z292⟩,⟨(R Z1225 u8 8),(R (R Z5324 u60 60) u124 124),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2225,Z5858,Z2225,Z2225⟩,⟨(R Z3049 u124 124),Z6772,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z556,Z4660,Z556,Z556⟩,⟨(R u93 Z1488 93),Z5438,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z6084 u118 118),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3378,Z7002,Z3378,Z3378⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5116,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1733,Z5576,Z1733,Z1733⟩,⟨(R u49 Z2591 49),Z6284,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3718,(R Z7264 u64 64),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4215,Z7615,(R u1 Z104 1)⟩,⟨(R u93 Z1088 93),Z5246,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u40 (R u39 Z2038 39) 40),Z5737,(R u40 (R u39 Z2038 39) 40),(R u40 (R u39 Z2038 39) 40)⟩,⟨(R (R (R Z2889 u88 88) u104 104) u118 118),(R Z6598 u64 64),(R (R (R Z2889 u88 88) u104 104) u118 118),(R (R (R Z2889 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4503 u60 60) u124 124),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1327,Z5357,Z1327,Z1327⟩,⟨(R u12 Z2257 12),Z5954,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3207,Z6812,Z3207,Z3207⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4698 u60 60) u124 124),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1507 29),Z5466,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2482 u104 104),Z6136,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3488,(R Z7085 u98 98),Z3488,Z3488⟩⟩,⟨⟨Z930,Z5144,Z930,Z930⟩,⟨(R u40 Z1819 40),Z5603,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R Z2652 u60 60),Z6380,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3767,(R Z7336 u88 88),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3855,Z7492,(R u1 Z16 1)⟩,⟨Z981,Z5183,Z981,Z981⟩,⟨Z1852,Z5642,Z1852,Z1852⟩,⟨(R Z2731 u118 118),Z6440,(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z183,Z4288,(R (R Z7673 u88 88) u118 118),Z183⟩,⟨Z1158,Z5283,Z1158,Z1158⟩,⟨Z2156,(R (R Z5786 u60 60) u124 124),Z2156,Z2156⟩,⟨Z2982,(R Z6680 u118 118),Z2982,Z2982⟩⟩,⟨⟨(R u12 Z471 12),Z4567,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1402,(R (R Z5387 u60 60) u124 124),Z1402,Z1402⟩,⟨(R u109 Z2319 109),(R Z6012 u118 118),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3300,Z6852,Z3300,Z3300⟩⟩,⟨⟨Z722,Z5064,Z722,Z722⟩,⟨(R u29 Z1567 29),Z5504,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2518 113),(R Z6196 u98 98),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3591,Z7139,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3886,(R Z7525 u98 98),(R u65 Z34 65)⟩,⟨Z999,Z5206,Z999,Z999⟩,⟨(R Z1920 u103 103),Z5676,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2805,(R Z6533 u98 98),Z2805,Z2805⟩⟩,⟨⟨Z267,(R (R Z4357 u60 60) u124 124),(R Z7755 u98 98),Z267⟩,⟨(R Z1199 u88 88),Z5309,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2197,(R (R Z5815 u60 60) u124 124),Z2197,Z2197⟩,⟨Z3018,Z6748,Z3018,Z3018⟩⟩,⟨⟨(R Z511 u76 76),Z4604,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u28 (R u12 Z1427 12) 28),(R (R Z5412 u60 60) u124 124),(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u109 Z2363 109),Z6052,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3328,(R Z6947 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u80 Z813 80),Z5090,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u80 Z1648 80),(R (R Z5548 u60 60) u124 124),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2552 113),(R Z6246 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3649,(R (R Z7228 u88 88) u98 98),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4176,(R Z7571 u88 88),(R u65 Z69 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z5232 u60 60) u124 124),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u40 (R u39 Z1983 39) 40),(R (R Z5705 u60 60) u124 124),(R u40 (R u39 Z1983 39) 40),(R u40 (R u39 Z1983 39) 40)⟩,⟨Z2841,(R (R Z6567 u64 64) u98 98),Z2841,Z2841⟩⟩,⟨⟨Z314,Z4435,(R Z7825 u118 118),Z314⟩,⟨Z1278,Z5329,Z1278,Z1278⟩,⟨Z2236,(R (R Z5863 u60 60) u124 124),Z2236,Z2236⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6794 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z560 u76 76),Z4671,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1492 93),Z5447,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2412 109),Z6092,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3434,(R Z7017 u118 118),Z3434,Z3434⟩⟩,⟨⟨Z906,(R (R Z5124 u60 60) u124 124),Z906,Z906⟩,⟨Z1737,Z5580,Z1737,Z1737⟩,⟨(R u113 Z2605 113),Z6352,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3735,Z7280,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4227,(R (R Z7643 u88 88) u98 98),(R u65 Z118 65)⟩,⟨Z1107,Z5253,Z1107,Z1107⟩,⟨(R u40 (R Z2056 u8 8) 40),Z5742,(R u40 (R Z2056 u8 8) 40),(R u40 (R Z2056 u8 8) 40)⟩,⟨Z2893,Z6639,Z2893,Z2893⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4511,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1350,Z5363,Z1350,Z1350⟩,⟨Z2273,Z5974,Z2273,Z2273⟩,⟨(R Z3232 u64 64),(R (R Z6819 u88 88) u98 98),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z618,(R (R Z4712 u60 60) u124 124),Z618,Z618⟩,⟨(R u93 Z1527 93),Z5474,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2495 49),(R Z6152 u118 118),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3496,(R Z7090 u118 118),Z3496,Z3496⟩⟩,⟨⟨Z934,Z5155,Z934,Z934⟩,⟨(R u40 Z1823 40),(R (R Z5614 u60 60) u124 124),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2661,Z6388,Z2661,Z2661⟩,⟨Z3793,(R (R Z7342 u64 64) u88 88),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,Z7497,(R u65 Z21 65)⟩,⟨Z986,(R (R Z5190 u60 60) u124 124),Z986,Z986⟩,⟨(R (R Z1865 u98 98) u104 104),Z5646,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2749,(R (R Z6456 u88 88) u98 98),Z2749,Z2749⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4304 u60 60) u124 124),(R (R Z7680 u88 88) u118 118),(R u1 Z195 1)⟩,⟨Z1169,Z5296,Z1169,Z1169⟩,⟨Z2165,(R (R Z5799 u60 60) u124 124),Z2165,Z2165⟩,⟨Z2992,(R Z6684 u118 118),Z2992,Z2992⟩⟩,⟨⟨Z478,(R (R Z4578 u60 60) u124 124),Z478,Z478⟩,⟨(R Z1408 u92 92),Z5398,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2323 109),Z6024,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3310,(R Z6864 u118 118),Z3310,Z3310⟩⟩,⟨⟨(R Z747 u16 16),Z5069,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1581 93),Z5512,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2522,Z6208,Z2522,Z2522⟩,⟨Z3615,(R Z7157 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4130,(R Z7534 u118 118),(R u1 Z39 1)⟩,⟨(R u28 Z1003 28),Z5212,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u40 Z1936 40),(R (R Z5690 u60 60) u124 124),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2818,(R Z6542 u98 98),Z2818,Z2818⟩⟩,⟨⟨(R u72 Z277 72),Z4380,Z7776,(R u72 Z277 72)⟩,⟨Z1206,Z5314,Z1206,Z1206⟩,⟨Z2209,(R (R Z5847 u60 60) u124 124),Z2209,Z2209⟩,⟨Z3041,Z6757,Z3041,Z3041⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4612 u60 60) u124 124),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1474 29),(R (R Z5416 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2383 45),(R Z6064 u98 98),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3339,(R (R Z6972 u88 88) u98 98),Z3339,Z3339⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z5099 u60 60) u124 124),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5557,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2577 49),(R Z6256 u98 98),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3691,(R Z7248 u98 98),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4187,(R (R Z7577 u64 64) u88 88),(R u1 Z90 1)⟩,⟨(R (R Z1041 u88 88) u92 92),Z5237,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u39 Z1993 39),Z5716,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2847,Z6578,Z2847,Z2847⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4459 u60 60) u124 124),(R Z7835 u118 118),(R Z321 u8 8)⟩,⟨(R u93 Z1292 93),Z5340,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2240,(R (R Z5867 u60 60) u124 124),Z2240,Z2240⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6800,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z564,(R (R Z4683 u60 60) u124 124),Z564,Z564⟩,⟨(R u93 Z1496 93),Z5452,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2433 u103 103),Z6104,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3455,(R Z7052 u64 64),Z3455,Z3455⟩⟩,⟨⟨Z921,Z5129,Z921,Z921⟩,⟨Z1799,(R (R Z5585 u60 60) u124 124),Z1799,Z1799⟩,⟨(R u113 Z2615 113),(R Z6364 u98 98),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3756,(R Z7308 u88 88),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4235,(R (R Z7648 u88 88) u98 98),(R u65 Z128 65)⟩,⟨Z1117,Z5259,Z1117,Z1117⟩,⟨(R u109 Z2110 109),Z5749,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2921 113),(R Z6650 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4540,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1355 u92 92),Z5372,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R (R Z2292 u76 76) u124 124),(R Z5982 u88 88),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3242,(R (R Z6824 u88 88) u118 118),Z3242,Z3242⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4724 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1531 93),Z5479,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2506 113),Z6164,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3503,(R Z7094 u64 64),Z3503,Z3503⟩⟩,⟨⟨Z954,Z5160,Z954,Z954⟩,⟨Z1827,Z5619,Z1827,Z1827⟩,⟨Z2670,(R Z6400 u64 64),Z2670,Z2670⟩,⟨Z3800,(R (R Z7361 u64 64) u98 98),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3876,(R Z7505 u88 88),(R u65 Z25 65)⟩,⟨(R u28 Z991 28),Z5194,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R Z1869 u104 104),(R (R Z5651 u60 60) u124 124),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2755,(R Z6470 u88 88),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z227 65),Z4328,(R Z7735 u98 98),(R u65 Z227 65)⟩,⟨Z1186,Z5301,Z1186,Z1186⟩,⟨Z2181,Z5807,Z2181,Z2181⟩,⟨(R Z2996 u124 124),(R Z6700 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z502,Z4586,Z502,Z502⟩,⟨Z1412,Z5403,Z1412,Z1412⟩,⟨(R u109 Z2328 109),Z6032,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3315 u124 124),(R Z6873 u64 64),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R u80 Z756 80),Z5074,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1592 93),Z5527,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2526 49),(R Z6216 u118 118),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3632,(R Z7176 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4151,Z7546,(R u1 Z43 1)⟩,⟨(R u28 Z1007 28),Z5217,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨(R (R (R Z1971 u98 98) u104 104) u118 118),Z5694,(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R (R Z1971 u98 98) u104 104) u118 118)⟩,⟨Z2831,(R (R Z6550 u98 98) u118 118),Z2831,Z2831⟩⟩,⟨⟨(R u72 Z287 72),Z4388,(R Z7786 u64 64),(R u72 Z287 72)⟩,⟨Z1214,Z5320,Z1214,Z1214⟩,⟨Z2217,(R (R Z5851 u60 60) u124 124),Z2217,Z2217⟩,⟨Z3045,(R Z6763 u64 64),Z3045,Z3045⟩⟩,⟨⟨Z550,Z4620,Z550,Z550⟩,⟨(R u93 Z1484 93),Z5426,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6076,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3357,(R Z6992 u98 98),Z3357,Z3357⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5106,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5569 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2587 49),Z6272,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3708,(R Z7254 u98 98),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4207,Z7598,(R u1 Z100 1)⟩,⟨(R u93 Z1076 93),Z5242,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u40 (R u39 Z2032 39) 40),Z5724,(R u40 (R u39 Z2032 39) 40),(R u40 (R u39 Z2032 39) 40)⟩,⟨(R u40 Z2856 40),Z6586,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨(R u72 Z332 72),Z4476,(R Z7846 u118 118),(R u72 Z332 72)⟩,⟨Z1316,(R (R Z5349 u60 60) u124 124),Z1316,Z1316⟩,⟨(R u12 Z2246 12),(R (R Z5872 u60 60) u124 124),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6806 u88 88),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z4691,(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u29 Z1502 29),Z5459,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u80 Z2471 80),Z6118,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3462,Z7064,Z3462,Z3462⟩⟩,⟨⟨Z925,Z5137,Z925,Z925⟩,⟨(R Z1814 u103 103),Z5592,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2647,Z6368,Z2647,Z2647⟩,⟨Z3762,(R Z7322 u98 98),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4242 u60 60) u124 124),(R Z7658 u88 88),Z141⟩,⟨(R (R Z1143 u88 88) u118 118),Z5270,(R (R Z1143 u88 88) u118 118),(R (R Z1143 u88 88) u118 118)⟩,⟨(R u109 Z2122 109),Z5757,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2939 113),(R Z6656 u118 118),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4544 u60 60) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1359 u92 92),Z5377,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2306 45),(R Z5992 u98 98),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3260,(R Z6841 u98 98),Z3260,Z3260⟩⟩,⟨⟨Z688,Z4731,Z688,Z688⟩,⟨(R u93 Z1535 93),Z5492,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2510 113),Z6178,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3536,(R (R Z7117 u64 64) u88 88),Z3536,Z3536⟩⟩,⟨⟨Z960,Z5164,Z960,Z960⟩,⟨(R u40 Z1831 40),Z5623,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2677,(R Z6412 u98 98),Z2677,Z2677⟩,⟨Z3816,(R Z7378 u118 118),Z3816,Z3816⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3847,(R Z7390 u118 118),(R u1 Z8 1)⟩,⟨Z971,Z5179,Z971,Z971⟩,⟨(R u40 Z1836 40),Z5638,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2719 113),(R Z6432 u118 118),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u72 Z174 72),Z4252,(R Z7670 u88 88),(R u72 Z174 72)⟩,⟨Z1148,Z5279,Z1148,Z1148⟩,⟨Z2150,(R (R Z5780 u60 60) u124 124),Z2150,Z2150⟩,⟨(R Z2970 u60 60),(R Z6672 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u12 Z460 12),Z4555,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1376,Z5384,Z1376,Z1376⟩,⟨(R u109 Z2316 109),Z6006,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3294,Z6849,Z3294,Z3294⟩⟩,⟨⟨(R u80 Z708 80),Z5060,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1557 29),Z5501,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2515 113),(R Z6188 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3551,(R Z7133 u98 98),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,(R (R Z7511 u64 64) u88 88),(R u65 Z30 65)⟩,⟨Z996,Z5199,Z996,Z996⟩,⟨(R u109 Z1905 109),(R (R Z5669 u60 60) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u39 Z2797 39),(R Z6484 u88 88),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z247,Z4350,(R (R Z7749 u98 98) u118 118),Z247⟩,⟨(R Z1196 u88 88),Z5306,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2187 u98 98),Z5812,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3015,Z6739,Z3015,Z3015⟩⟩,⟨⟨(R Z507 u76 76),Z4599,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u28 (R u12 Z1421 12) 28),(R (R Z5409 u60 60) u124 124),(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u109 Z2360 109),Z6046,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3320,(R Z6907 u98 98),Z3320,Z3320⟩⟩,⟨⟨(R u80 Z807 80),Z5084,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1606,Z5544,Z1606,Z1606⟩,⟨(R u49 Z2531 49),Z6238,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3641,Z7206,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4168,(R Z7556 u64 64),(R u65 Z64 65)⟩,⟨Z1025,Z5226,Z1025,Z1025⟩,⟨(R (R (R Z1976 u98 98) u104 104) u118 118),Z5701,(R (R (R Z1976 u98 98) u104 104) u118 118),(R (R (R Z1976 u98 98) u104 104) u118 118)⟩,⟨(R Z2838 u103 103),(R Z6564 u98 98),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z293,Z4420,Z7819,Z293⟩,⟨(R Z1226 u8 8),Z5325,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2230,Z5859,Z2230,Z2230⟩,⟨(R Z3050 u124 124),(R Z6774 u118 118),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z557,(R (R Z4661 u60 60) u124 124),Z557,Z557⟩,⟨(R u93 Z1489 93),Z5439,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2398 45),Z6086,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3382,Z7003,Z3382,Z3382⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5118,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1734,Z5577,Z1734,Z1734⟩,⟨(R u113 Z2602 113),Z6288,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3719,Z7274,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4216,(R Z7622 u64 64),(R u65 Z115 65)⟩,⟨Z1091,Z5248,Z1091,Z1091⟩,⟨(R u40 Z2041 40),Z5738,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R (R (R Z2890 u88 88) u104 104) u118 118),(R Z6600 u64 64),(R (R (R Z2890 u88 88) u104 104) u118 118),(R (R (R Z2890 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4504 u60 60) u124 124),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1341,Z5359,Z1341,Z1341⟩,⟨(R u12 Z2260 12),Z5956,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z3208 u118 118),(R Z6813 u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),(R (R Z4699 u60 60) u124 124),(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨(R u29 Z1508 29),Z5468,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2490 49),Z6144,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3489,Z7086,Z3489,Z3489⟩⟩,⟨⟨Z931,(R (R Z5145 u60 60) u124 124),Z931,Z931⟩,⟨Z1820,(R (R Z5605 u60 60) u124 124),Z1820,Z1820⟩,⟨(R Z2653 u60 60),(R Z6382 u118 118),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3771,(R (R Z7338 u88 88) u118 118),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3857,Z7494,(R u1 Z18 1)⟩,⟨Z983,(R (R Z5184 u60 60) u124 124),Z983,Z983⟩,⟨Z1853,Z5643,Z1853,Z1853⟩,⟨Z2742,Z6444,Z2742,Z2742⟩⟩,⟨⟨(R u72 Z186 72),Z4297,(R Z7674 u88 88),(R u72 Z186 72)⟩,⟨Z1160,Z5284,Z1160,Z1160⟩,⟨(R Z2157 u46 46),(R (R Z5787 u60 60) u124 124),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2989,(R Z6681 u118 118),Z2989,Z2989⟩⟩,⟨⟨(R u12 Z472 12),Z4568,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1405,Z5388,Z1405,Z1405⟩,⟨(R u109 Z2320 109),Z6014,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3304,Z6854,Z3304,Z3304⟩⟩,⟨⟨Z724,Z5066,Z724,Z724⟩,⟨(R u29 Z1568 29),(R (R Z5506 u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2519 113),Z6198,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3595,(R Z7144 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z35,Z4123,(R (R Z7530 u64 64) u98 98),Z35⟩,⟨(R u28 Z1000 28),Z5207,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1924,(R (R Z5677 u60 60) u124 124),Z1924,Z1924⟩,⟨(R u39 Z2807 39),(R Z6534 u98 98),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z4358 u60 60) u124 124),(R (R Z7758 u64 64) u98 98),(R Z269 u8 8)⟩,⟨Z1202,(R (R Z5310 u60 60) u124 124),Z1202,Z1202⟩,⟨Z2198,Z5839,Z2198,Z2198⟩,⟨(R Z3023 u60 60),(R Z6752 u88 88),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z512,Z4608,Z512,Z512⟩,⟨(R u28 (R u12 Z1430 12) 28),Z5413,(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u109 Z2364 109),(R Z6054 u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3331,Z6950,Z3331,Z3331⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5093,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5550,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2557 113),(R Z6248 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3680,(R Z7231 u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z4178 u60 60) u124 124),(R Z7572 u88 88),(R Z87 u98 98)⟩,⟨(R Z1038 u88 88),Z5234,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u40 (R u39 Z1984 39) 40),(R (R Z5706 u60 60) u124 124),(R u40 (R u39 Z1984 39) 40),(R u40 (R u39 Z1984 39) 40)⟩,⟨(R u40 Z2843 40),(R (R Z6568 u64 64) u98 98),(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R u39 Z315 39),Z4447,(R Z7829 u64 64),(R u39 Z315 39)⟩,⟨(R u93 Z1281 93),Z5330,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2237,Z5864,Z2237,Z2237⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6796 u98 98),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z561 u76 76),Z4672,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1493 93),Z5449,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2420 109),Z6094,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3451,(R Z7021 u64 64),Z3451,Z3451⟩⟩,⟨⟨Z907,Z5126,Z907,Z907⟩,⟨Z1765,(R (R Z5581 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2612 113),(R Z6354 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3737,(R Z7282 u64 64),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4228,(R (R Z7645 u88 88) u98 98),(R u65 Z125 65)⟩,⟨Z1108,Z5254,Z1108,Z1108⟩,⟨Z2083,(R (R Z5744 u60 60) u124 124),Z2083,Z2083⟩,⟨(R u49 Z2895 49),Z6640,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4516,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1352,Z5364,Z1352,Z1352⟩,⟨Z2279,Z5976,Z2279,Z2279⟩,⟨(R Z3234 u64 64),(R Z6820 u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4716,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1528 93),Z5476,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2497 49),Z6154,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3498,Z7091,Z3498,Z3498⟩⟩,⟨⟨Z936,Z5156,Z936,Z936⟩,⟨(R u40 Z1824 40),Z5615,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2664,Z6392,Z2664,Z2664⟩,⟨Z3794,(R Z7353 u98 98),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3873,(R Z7500 u64 64),(R u65 Z22 65)⟩,⟨Z988,(R (R Z5191 u60 60) u124 124),Z988,Z988⟩,⟨(R (R Z1866 u98 98) u104 104),(R (R Z5647 u60 60) u124 124),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2750,(R Z6458 u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u1 Z201 1),Z4306,(R (R (R Z7681 u64 64) u88 88) u118 118),(R u1 Z201 1)⟩,⟨Z1170,Z5297,Z1170,Z1170⟩,⟨Z2166,Z5803,Z2166,Z2166⟩,⟨(R Z2993 u124 124),(R (R Z6688 u64 64) u118 118),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z491,(R (R Z4579 u60 60) u124 124),Z491,Z491⟩,⟨(R Z1409 u92 92),Z5399,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2324 109),(R Z6026 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3311 u124 124),Z6865,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z5070 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1583 93),(R (R Z5518 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2523 49),Z6210,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3618,(R Z7162 u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4143,Z7535,(R u1 Z40 1)⟩,⟨(R u28 Z1004 28),Z5213,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R u40 Z1937 40),Z5691,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2820,(R Z6544 u98 98),Z2820,Z2820⟩⟩,⟨⟨Z282,Z4382,(R Z7777 u118 118),Z282⟩,⟨Z1208,Z5316,Z1208,Z1208⟩,⟨Z2210,Z5848,Z2210,Z2210⟩,⟨Z3042,(R Z6759 u118 118),Z3042,Z3042⟩⟩,⟨⟨(R u12 Z522 12),Z4615,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1475 29),Z5417,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6066,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3351,(R Z6973 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5100,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5558,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2578 49),Z6260,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3696,(R Z7250 u98 98),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4188,(R Z7588 u98 98),(R u1 Z91 1)⟩,⟨Z1042,Z5238,Z1042,Z1042⟩,⟨(R u39 Z1996 39),Z5719,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u40 Z2850 40),Z6580,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R u72 Z328 72),Z4462,(R (R Z7836 u64 64) u118 118),(R u72 Z328 72)⟩,⟨(R u93 Z1293 93),Z5341,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2241,Z5868,Z2241,Z2241⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6801 u118 118),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4684 u60 60) u124 124),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1497 93),Z5453,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2435,Z6108,Z2435,Z2435⟩,⟨Z3456,Z7054,Z3456,Z3456⟩⟩,⟨⟨Z922,Z5133,Z922,Z922⟩,⟨Z1800,Z5586,Z1800,Z1800⟩,⟨(R u113 Z2616 113),Z6365,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3758,Z7311,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4239,(R (R (R Z7651 u64 64) u88 88) u98 98),(R u65 Z129 65)⟩,⟨Z1119,Z5261,Z1119,Z1119⟩,⟨(R u109 Z2115 109),(R (R Z5750 u60 60) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2927 113),(R Z6651 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4541 u60 60) u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1356 u92 92),Z5373,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z5984 u88 88),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3245,(R Z6825 u88 88),Z3245,Z3245⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4726 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1532 93),Z5480,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2507 113),(R Z6168 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3505,Z7100,Z3505,Z3505⟩⟩,⟨⟨Z957,Z5161,Z957,Z957⟩,⟨Z1828,Z5620,Z1828,Z1828⟩,⟨Z2673,(R Z6402 u88 88),Z2673,Z2673⟩,⟨Z3810,Z7364,Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3877,(R Z7506 u88 88),(R u65 Z26 65)⟩,⟨Z992,Z5195,Z992,Z992⟩,⟨(R (R Z1870 u98 98) u104 104),Z5652,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2757,(R Z6472 u88 88),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z232 65),Z4334,(R (R Z7736 u98 98) u118 118),(R u65 Z232 65)⟩,⟨Z1187,Z5302,Z1187,Z1187⟩,⟨(R Z2183 u98 98),(R (R Z5808 u60 60) u124 124),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R Z2998 u124 124),(R Z6708 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z503,Z4587,Z503,Z503⟩,⟨(R u28 Z1414 28),Z5404,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u109 Z2356 109),Z6034,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3316 u124 124),(R Z6876 u118 118),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u80 Z757 80),Z5076,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1593 93),(R (R Z5529 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2527 49),Z6218,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3633,Z7181,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4152,(R Z7547 u118 118),(R u1 Z44 1)⟩,⟨Z1008,Z5218,Z1008,Z1008⟩,⟨(R (R Z1972 u98 98) u104 104),(R (R Z5695 u60 60) u124 124),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R Z2834 u103 103),(R (R Z6552 u98 98) u118 118),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u72 Z288 72),Z4399,(R Z7789 u118 118),(R u72 Z288 72)⟩,⟨Z1216,Z5321,Z1216,Z1216⟩,⟨Z2220,Z5852,Z2220,Z2220⟩,⟨(R Z3046 u124 124),(R Z6767 u88 88),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z551,Z4651,Z551,Z551⟩,⟨(R u93 Z1485 93),(R (R Z5428 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2394 45),Z6078,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3359,(R Z6994 u98 98),Z3359,Z3359⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5110,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1723,Z5571,Z1723,Z1723⟩,⟨(R u49 Z2588 49),(R Z6274 u118 118),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3710,(R (R Z7256 u64 64) u98 98),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4211,(R Z7604 u64 64),(R u1 Z101 1)⟩,⟨(R u93 Z1077 93),Z5243,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u40 (R u39 Z2033 39) 40),Z5733,(R u40 (R u39 Z2033 39) 40),(R u40 (R u39 Z2033 39) 40)⟩,⟨(R u40 Z2859 40),Z6588,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R u72 Z334 72),Z4491,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u28 Z1321 28),Z5352,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u12 Z2249 12),Z5875,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6808 u98 98),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u12 Z574 12),Z4692,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1503 29),(R (R Z5461 u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u80 Z2474 80),Z6120,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3463,(R Z7067 u64 64),Z3463,Z3463⟩⟩,⟨⟨Z926,Z5139,Z926,Z926⟩,⟨Z1815,Z5593,Z1815,Z1815⟩,⟨(R Z2649 u60 60),Z6374,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3763,(R Z7327 u118 118),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),(R (R Z4243 u60 60) u124 124),(R (R Z7659 u64 64) u88 88),(R u12 Z150 12)⟩,⟨(R (R Z1144 u88 88) u118 118),Z5273,(R (R Z1144 u88 88) u118 118),(R (R Z1144 u88 88) u118 118)⟩,⟨(R u109 Z2128 109),(R (R Z5758 u60 60) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2942,Z6658,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z446 65),Z4547,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1360,Z5378,Z1360,Z1360⟩,⟨(R (R u45 Z2312 45) u46 46),Z5994,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨Z3261,(R Z6842 u98 98),Z3261,Z3261⟩⟩,⟨⟨(R Z692 u16 16),Z4732,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1536 93),Z5495,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2511 113),Z6180,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3542,(R Z7128 u98 98),Z3542,Z3542⟩⟩,⟨⟨Z967,Z5173,Z967,Z967⟩,⟨Z1832,Z5633,Z1832,Z1832⟩,⟨(R Z2678 u124 124),Z6416,(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3817,Z7379,Z3817,Z3817⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32780 ok32780)
