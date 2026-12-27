import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s33088 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359035) (lf 90169885884436) (lf 57349)) (node (lf 352291) (lf 954863187500105782) (lf 352291) (lf 352291)) (node (lf 532541) (lf 9371954881531346681884) (lf 532541) (lf 532541)) (node (lf 23623114846) (lf 1130494775464869902) (lf 23623114846) (lf 23623114846))) (node (node (lf 1677860873) (lf 3342697) (lf 130852890460196) (lf 1677860873)) (node (lf 59926672416781) (lf 1144037459110920259) (lf 59926672416781) (lf 59926672416781)) (node (lf 55531042086981) (lf 7896071249239915102252) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638257831) (lf 2097307) (lf 15638257831) (lf 15638257831))) (node (node (lf 10671480967) (lf 89620666875928) (lf 7305793448880598712356) (lf 10671480967)) (node (lf 4362477615) (lf 9371846788543219826704) (lf 4362477615) (lf 4362477615)) (node (lf 12248998395249496195084) (lf 7896107282434980642868) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 69826975260727) (lf 1130533261996294212) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 954862087519248516) (lf 878307491057238046) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 93696104730989123407757334) (lf 963880277192015896) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16577650899) (lf 1144030862041055308) (lf 16577650899) (lf 16577650899)) (node (lf 141304291655872) (lf 8560036922513145774088) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 1204363) (lf 3227973) (lf 7674728321559367811092) (lf 1204363)) (node (lf 8412526040113556504708) (lf 954868679756505152) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592303) (lf 7379508364282998194206) (lf 4362592303) (lf 4362592303)) (node (lf 843811) (lf 792718756500865044) (lf 843811) (lf 843811))) (node (node (lf 13624254603) (lf 3211639) (lf 129754184122416) (lf 13624254603)) (node (lf 103915460010125) (lf 6420169578360718196752) (lf 103915460010125) (lf 103915460010125)) (node (lf 12027736550504384708614) (lf 139649520484396) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9224444023324234301610) (lf 1130500274633703462) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10035389073414974177288) (lf 109955995164696) (lf 8560118003799113007142) (lf 10035389073414974177288)) (node (lf 105564995944592) (lf 963856087935844376) (lf 105564995944592) (lf 105564995944592)) (node (lf 999913480043151502) (lf 7379562420672666271798) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16577781943) (lf 1130537662458789992) (lf 16577781943) (lf 16577781943))) (node (node (lf 100615985488007) (lf 1144001175226966046) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653869361651826838) (lf 7084261378811794538524) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101239497) (lf 1130481580922486792) (lf 15101239497) (lf 15101239497)) (node (lf 3227913) (lf 8707745983091911983112) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630814725) (lf 3244369) (lf 129752439291926) (lf 4630814725)) (node (lf 3825524773) (lf 116559171977292) (lf 3825524773) (lf 3825524773)) (node (lf 12819226783) (lf 8265006123018195828766) (lf 12819226783) (lf 12819226783)) (node (lf 1990819) (lf 1044920335768289302) (lf 1990819) (lf 1990819))) (node (node (lf 95117487743115) (lf 3359103) (lf 135253084520516) (lf 95117487743115)) (node (lf 25841409253391) (lf 6641602564839673528336) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535120437257) (lf 105564793733166) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438291503) (lf 828759098861748272) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7674638247921714299016) (lf 1597464) (lf 8707800052675719594040) (lf 7674638247921714299016)) (node (lf 64325255864357) (lf 94563100622872) (lf 64325255864357) (lf 64325255864357)) (node (lf 5704933395) (lf 117659958689846) (lf 5704933395) (lf 5704933395)) (node (lf 2007273) (lf 7231790284410349322248) (lf 2007273) (lf 2007273))) (node (node (lf 1261038683667218440) (lf 819750793317302307) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12953526455) (lf 8264925057125391384604) (lf 12953526455) (lf 12953526455)) (node (lf 1827019) (lf 936833943771676680) (lf 1827019) (lf 1827019)) (node (lf 3375389) (lf 1153003977374351372) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1543626759) (lf 3408225) (lf 8781478923887937257494) (lf 1543626759)) (node (lf 7046897713) (lf 1008922871206674499) (lf 7046897713) (lf 7046897713)) (node (lf 1153027620231151800) (lf 783720898263105580) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676901) (lf 16845930564) (lf 15906676901) (lf 15906676901))) (node (node (lf 25840603766799) (lf 819744752043212816) (lf 134156257230956) (lf 25840603766799)) (node (lf 96218744414351) (lf 810727102864588816) (lf 96218744414351) (lf 96218744414351)) (node (lf 15638012101) (lf 9371954891426951331886) (lf 15638012101) (lf 15638012101)) (node (lf 16577880275) (lf 1130512370469748792) (lf 16577880275) (lf 16577880275))) (node (node (lf 15944596496389) (lf 10469531676) (lf 8707908152260916215888) (lf 15944596496389)) (node (lf 9002857885867424759956) (lf 98961147199512) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832804037) (lf 117660629778496) (lf 14832804037) (lf 14832804037)) (node (lf 69826975227999) (lf 107761266884616) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 990895282651873428) (lf 900818892459933748) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 2056381) (lf 9371810766343270563868) (lf 2056381) (lf 2056381)) (node (lf 6510338079) (lf 1130500272888872972) (lf 6510338079) (lf 6510338079)) (node (lf 3227943) (lf 96766553096206) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 155659) (lf 3506491) (lf 114359142055956) (lf 155659)) (node (lf 1400995) (lf 1008906378532118582) (lf 1400995) (lf 1400995)) (node (lf 4094009373) (lf 774706002426953758) (lf 4094009373) (lf 4094009373)) (node (lf 17248821471) (lf 1130511268139532302) (lf 17248821471) (lf 17248821471))) (node (node (lf 79791760533807327459983364) (lf 3309933) (lf 96768163708966) (lf 79791760533807327459983364)) (node (lf 90673421184014633310388236) (lf 17047249022) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 97926681115941660810297348) (lf 7896107278036934131756) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781927) (lf 792723704772952100) (lf 16577781927) (lf 16577781927))) (node (node (lf 1187857) (lf 107212987154456) (lf 8560181053094384680996) (lf 1187857)) (node (lf 3288702993) (lf 116557896908816) (lf 3288702993) (lf 3288702993)) (node (lf 16040730827) (lf 963869282075770932) (lf 16040730827) (lf 16040730827)) (node (lf 65427854778423) (lf 140754334285892) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 30238650343447) (lf 86866519416862) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015777091751) (lf 117653516156952) (lf 105015777091751) (lf 105015777091751)) (node (lf 16577650887) (lf 15033172044) (lf 16577650887) (lf 16577650887)) (node (lf 3219847) (lf 7674638242969750470664) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597587) (lf 3227975) (lf 8560226080294565445652) (lf 1597587)) (node (lf 6912663591) (lf 12885450816) (lf 6912663591) (lf 6912663591)) (node (lf 4228309023) (lf 9371756724247253647390) (lf 4228309023) (lf 4228309023)) (node (lf 1925349) (lf 1130533258775068692) (lf 1925349) (lf 1925349))) (node (node (lf 15944059559947) (lf 3309943) (lf 107764488110136) (lf 15944059559947)) (node (lf 8707709976289488486564) (lf 85771570872336) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15503909063) (lf 8264952088618760306734) (lf 15503909063) (lf 15503909063)) (node (lf 59930564993069) (lf 1130511269750145062) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 79724190736521) (lf 13086851096) (lf 1153035864956862502) (lf 79724190736521)) (node (lf 92487031301390908245950482) (lf 774706000279355416) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1071978770662473870) (lf 105565330604086) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 140204310192311) (lf 1130537662727225452) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 819742003734659206) (lf 864785690951942188) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3825655861) (lf 9371657643955939688476) (lf 3825655861) (lf 3825655861)) (node (lf 123159665344712) (lf 16845438984) (lf 123159665344712) (lf 123159665344712)) (node (lf 3244303) (lf 8707754990291166740488) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221568645) (lf 3424597) (lf 6789140491931134230550) (lf 13221568645)) (node (lf 3288653833) (lf 123156241842252) (lf 3288653833) (lf 3288653833)) (node (lf 1581121) (lf 109961766567966) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 140754333909014) (lf 7852597349) (lf 7852597349))) (node (node (lf 95118293082253) (lf 3506559) (lf 129755660517446) (lf 95118293082253)) (node (lf 91276186993368266130636814) (lf 94567664025616) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12101532530700077023240) (lf 109962840309806) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 140203773485231) (lf 891809493645049904) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1543675923) (lf 711654507528044572) (lf 1153051259327840312) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 1144008871808172056) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309215443) (lf 139650191573046) (lf 16309215443) (lf 16309215443)) (node (lf 17248886969) (lf 1153002877594271752) (lf 17248886969) (lf 17248886969))) (node (node (lf 1286299) (lf 963877534318641198) (lf 1286299) (lf 1286299)) (node (lf 499763) (lf 8264952078723155656732) (lf 499763) (lf 499763)) (node (lf 2056403) (lf 1130533257969762312) (lf 2056403) (lf 2056403)) (node (lf 3490077) (lf 107761535320076) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4765048839) (lf 3514795) (lf 8707745990788493377558) (lf 4765048839)) (node (lf 10920940896786848186376) (lf 1144030864524427348) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 565315) (lf 7084360466799689891884) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 13959913552) (lf 1892455) (lf 1892455))) (node (node (lf 9961448981879765196806) (lf 107212048007184) (lf 17181818990) (lf 9961448981879765196806)) (node (lf 131404458746023) (lf 7084369458605781860368) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027399305) (lf 8264961099116549947444) (lf 14027399305) (lf 14027399305)) (node (lf 7852679253) (lf 1130533261190987832) (lf 7852679253) (lf 7852679253))) (node (node (lf 29139004465157) (lf 1144021518205829148) (lf 29139004465157) (lf 29139004465157)) (node (lf 1499191) (lf 864791188308672536) (lf 1499191) (lf 1499191)) (node (lf 16443416725) (lf 963880277192048712) (lf 16443416725) (lf 16443416725)) (node (lf 1720444884026638398) (lf 129751499767816) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10551816850382935736334) (lf 1008905283517022260) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 2056383) (lf 109961632350236) (lf 2056383) (lf 2056383)) (node (lf 1843423) (lf 891797947766325260) (lf 1843423) (lf 1843423)) (node (lf 3457325) (lf 17181032462) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 135249863294996) (lf 1138821)) (node (lf 88255274414894044026257412) (lf 13087719478) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559213) (lf 7084333437505344225310) (lf 12953559213) (lf 12953559213)) (node (lf 141302345474257) (lf 1130533258372415502) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 900799099506311300) (lf 3244399) (lf 129753513033766) (lf 900799099506311300)) (node (lf 97318390292621) (lf 819734300642705424) (lf 97318390292621) (lf 97318390292621)) (node (lf 1026930679425286276) (lf 1008900880974053420) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1621353597059760200) (lf 1130512369127571492) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 26939175854089) (lf 98966985670680) (lf 1153049058962374692) (lf 26939175854089)) (node (lf 97318524526737) (lf 139647641436176) (lf 97318524526737) (lf 97318524526737)) (node (lf 14027382927) (lf 7896161325630509187124) (lf 14027382927) (lf 14027382927)) (node (lf 13798700558169410289718) (lf 1130534361642156102) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 47832447049751) (lf 963857187447791646) (lf 47832447049751) (lf 47832447049751)) (node (lf 100617327796375) (lf 1144030862041055256) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116066455) (lf 123159530176596) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326211) (lf 7305739390291907379208) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409359877) (lf 3457353) (lf 1153055654958497812) (lf 1409359877)) (node (lf 100617059360903) (lf 954873083104755784) (lf 100617059360903) (lf 100617059360903)) (node (lf 8523341855) (lf 7822239229252087496734) (lf 8523341855) (lf 8523341855)) (node (lf 1925351) (lf 10403102742) (lf 1925351) (lf 1925351))) (node (node (lf 42332338626565) (lf 3219847) (lf 129754720993336) (lf 42332338626565)) (node (lf 8707709976289488437388) (lf 6715326490739862650896) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1646665) (lf 819750794793762862) (lf 1646665) (lf 1646665)) (node (lf 15906717924) (lf 1130533259983028262) (lf 15906717924) (lf 15906717924))) (node (node (lf 114908697059465) (lf 117653516083224) (lf 7674674293757002055728) (lf 114908697059465)) (node (lf 12282388627) (lf 900806791724777496) (lf 12282388627) (lf 12282388627)) (node (lf 53331750395921) (lf 109963377180726) (lf 53331750395921) (lf 53331750395921)) (node (lf 17249001705) (lf 76974940848136) (lf 17249001705) (lf 17249001705))) (node (node (lf 963870386419851398) (lf 954857689941966892) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 3825655833) (lf 7084324429206577840156) (lf 3825655833) (lf 3825655833)) (node (lf 679963) (lf 792718755695558664) (lf 679963) (lf 679963)) (node (lf 3522833) (lf 1153035862943596552) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11074183301) (lf 3424599) (lf 6494001593950499291158) (lf 11074183301)) (node (lf 7046750217) (lf 1335372) (lf 7046750217) (lf 7046750217)) (node (lf 1441187619047702576) (lf 1144001175227039774) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852564549) (lf 11141341222) (lf 7852564549) (lf 7852564549))) (node (node (lf 774698310208405636) (lf 79169333690384) (lf 127557308317776) (lf 774698310208405636)) (node (lf 91277957943850287122137102) (lf 7084333429808762830864) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027399367) (lf 11677564974) (lf 14027399367) (lf 14027399367)) (node (lf 1144045712696983726) (lf 1130531061630828592) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14161191059) (lf 864780749122306076) (lf 8560226106682844512324) (lf 14161191059)) (node (lf 134702322573477) (lf 900815587817930776) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135158293) (lf 954868679756578880) (lf 64327135158293) (lf 64327135158293)) (node (lf 2089211) (lf 7305586267904576503816) (lf 2089211) (lf 2089211))) (node (node (lf 1286173) (lf 11678277678) (lf 1286173) (lf 1286173)) (node (lf 516139) (lf 819740899189112860) (lf 516139) (lf 516139)) (node (lf 9224371956932425629850) (lf 140747891343368) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3440927) (lf 17181016076) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355786375) (lf 3228003) (lf 91270471270436) (lf 13355786375)) (node (lf 11611234443) (lf 14362001475) (lf 11611234443) (lf 11611234443)) (node (lf 1614019) (lf 98967589650476) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 15838576667) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731956871) (lf 1008885487811190800) (lf 6789149506826970382372) (lf 9731956871)) (node (lf 8781442908838841073806) (lf 100065222246416) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1663051) (lf 864790089602433076) (lf 1663051) (lf 1663051)) (node (lf 7852433461) (lf 140754334187576) (lf 7852433461) (lf 7852433461))) (node (node (lf 99516339626117) (lf 810737553727979550) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424767508503) (lf 12214255640) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426781003847) (lf 9371900862525073948744) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445881521099734106302) (lf 17180983304) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 86441664369572064459407374) (lf 12080930868) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1400987) (lf 1008892084881031196) (lf 1400987) (lf 1400987)) (node (lf 17114587351) (lf 1130531059214909452) (lf 17114587351) (lf 17114587351)) (node (lf 3375413) (lf 6789194530728616263694) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 7674674278363839266836) (lf 1138823)) (node (lf 810742502000967812) (lf 900827140743299136) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12684992669) (lf 95668115193886) (lf 12684992669) (lf 12684992669)) (node (lf 827459) (lf 9932333076) (lf 827459) (lf 827459))) (node (node (lf 109960827576452) (lf 3178869) (lf 101166881374256) (lf 109960827576452)) (node (lf 97318390243469) (lf 9663873040) (lf 97318390243469) (lf 97318390243469)) (node (lf 12027736550504451858498) (lf 117659287601196) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7315742795) (lf 1071946881670430756) (lf 7315742795) (lf 7315742795))) (node (node (lf 44531361882121) (lf 107214597963800) (lf 8560081975002093977638) (lf 44531361882121)) (node (lf 105564995961004) (lf 864776894657298456) (lf 105564995961004) (lf 105564995961004)) (node (lf 16040681615) (lf 9371909858729212428340) (lf 16040681615) (lf 16040681615)) (node (lf 16577880247) (lf 140754334384208) (lf 16577880247) (lf 16577880247))) (node (node (lf 84023517546408279781031942) (lf 10940039198) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7010591510958326464662) (lf 17046683672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761493) (lf 139653010145376) (lf 1761493) (lf 1761493)) (node (lf 3482023) (lf 1153022668803866632) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483134469) (lf 3440973) (lf 101165136543766) (lf 2483134469)) (node (lf 1035923583015338118) (lf 13422362691) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 17114341567) (lf 9371765731446508404766) (lf 17114341567) (lf 17114341567)) (node (lf 1990891) (lf 1130494776001740822) (lf 1990891) (lf 1990891))) (node (node (lf 42333143932933) (lf 3441021) (lf 108864805060676) (lf 42333143932933)) (node (lf 61026184060971) (lf 7822131135164449013776) (lf 61026184060971) (lf 61026184060971)) (node (lf 57729796874311) (lf 9371765740242601426990) (lf 57729796874311) (lf 57729796874311)) (node (lf 130307833233580) (lf 1130538757541249062) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 114910844559501) (lf 123158389325848) (lf 7674728341350577111096) (lf 114910844559501)) (node (lf 31339638579221) (lf 1144001175226662936) (lf 31339638579221) (lf 31339638579221)) (node (lf 14027399313) (lf 12214435894) (lf 14027399313) (lf 14027399313)) (node (lf 16577798329) (lf 6493893499862860808200) (lf 16577798329) (lf 16577798329))) (node (node (lf 31337759285257) (lf 11543273516) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362543129) (lf 94568469331996) (lf 4362543129) (lf 4362543129)) (node (lf 1810635) (lf 882790748243132424) (lf 1810635) (lf 1810635)) (node (lf 3375385) (lf 78074720927756) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1006706695) (lf 3440987) (lf 7305739397988488773654) (lf 1006706695)) (node (lf 3825508361) (lf 139646433067075) (lf 3825508361) (lf 3825508361)) (node (lf 141300197728433) (lf 9371909846634584522782) (lf 141300197728433) (lf 141300197728433)) (node (lf 15638241477) (lf 12349300792) (lf 15638241477) (lf 15638241477))) (node (node (lf 1171471) (lf 734173610343907344) (lf 17181573200) (lf 1171471)) (node (lf 97318524477583) (lf 95667175669776) (lf 97318524477583) (lf 97318524477583)) (node (lf 13490512009) (lf 9371900848231422787630) (lf 13490512009) (lf 13490512009)) (node (lf 7986896979) (lf 1130538758212337712) (lf 7986896979) (lf 7986896979))) (node (node (lf 1220629) (lf 954852741669879836) (lf 8707800060372300988486) (lf 1220629)) (node (lf 103915996881045) (lf 1144009971319816216) (lf 103915996881045) (lf 103915996881045)) (node (lf 1531287650685304852) (lf 1144019866924712000) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 25502318652) (lf 90169080578056) (lf 25502318652) (lf 25502318652))) (node (node (lf 103914386137229) (lf 878301994975412276) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564861) (lf 9371765730346996776988) (lf 1564861) (lf 1564861)) (node (lf 123160135106716) (lf 738675560435449868) (lf 123160135106716) (lf 123160135106716)) (node (lf 3178789) (lf 6789077437138304417806) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208417415) (lf 3178857) (lf 108862657576996) (lf 11208417415)) (node (lf 8633859947400709554314) (lf 15033720928) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1613893) (lf 100067101294636) (lf 1613893) (lf 1613893)) (node (lf 7986798631) (lf 16846274670) (lf 7986798631) (lf 7986798631))) (node (node (lf 96217938911371) (lf 13087408144) (lf 1153012775078117412) (lf 96217938911371)) (node (lf 1450033) (lf 7822284257551779889168) (lf 1450033) (lf 1450033)) (node (lf 59928820162629) (lf 105565196386356) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443416757) (lf 936856485035114564) (lf 16443416757) (lf 16443416757))) (node (node (lf 954848892909928580) (lf 819741998096760862) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 93694038668630720082395158) (lf 1008911876090232856) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12618104422856248672326) (lf 139651399532616) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17249067233) (lf 8707601867903835865096) (lf 17249067233) (lf 17249067233))) (node (node (lf 999903581552459918) (lf 1144013269854871604) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1548349) (lf 9371900838335818137628) (lf 1548349) (lf 1548349)) (node (lf 17114587295) (lf 140747891376140) (lf 17114587295) (lf 17114587295)) (node (lf 3408183) (lf 1153049057485979662) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 286725) (lf 3391803) (lf 101165002326036) (lf 286725)) (node (lf 417827) (lf 954863182198366262) (lf 417827) (lf 417827)) (node (lf 4094074925) (lf 139648446742556) (lf 4094074925) (lf 4094074925)) (node (lf 193520556818512) (lf 1130500273023090702) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 40133852274697) (lf 3178861) (lf 134151425392676) (lf 40133852274697)) (node (lf 59926403915789) (lf 17046683683) (lf 59926403915789) (lf 59926403915789)) (node (lf 46734412128261) (lf 8265006130714777223212) (lf 46734412128261) (lf 46734412128261)) (node (lf 16040911047) (lf 2097403) (lf 16040911047) (lf 16040911047))) (node (node (lf 11745222791) (lf 85766403489816) (lf 8560172045895129923620) (lf 11745222791)) (node (lf 3288719377) (lf 9664299024) (lf 3288719377) (lf 3288719377)) (node (lf 12249124497688531386380) (lf 109963242962996) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 65428660084791) (lf 1071964473856475204) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1237015) (lf 900806791724818462) (lf 1237015) (lf 1237015)) (node (lf 101717107957927) (lf 13422362648) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430134423) (lf 1008923970718318668) (lf 14430134423) (lf 14430134423)) (node (lf 3162371) (lf 8707610875103090622472) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335435) (lf 3293509) (lf 8560172037099036901396) (lf 1335435)) (node (lf 1368103) (lf 963875879145463872) (lf 1368103) (lf 1368103)) (node (lf 4362592287) (lf 810734799445983262) (lf 4362592287) (lf 4362592287)) (node (lf 942147) (lf 828747553519894548) (lf 942147) (lf 942147))) (node (node (lf 11476787339) (lf 3228023) (lf 130853695766576) (lf 11476787339)) (node (lf 130304812884133) (lf 6715317483540607893520) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430052551) (lf 6715425586424339398702) (lf 14430052551) (lf 14430052551)) (node (lf 1941613) (lf 828753601303609382) (lf 1941613) (lf 1941613))) (node (node (lf 10035389090457605750796) (lf 5100560408) (lf 8707691956389057855526) (lf 10035389090457605750796)) (node (lf 1466419) (lf 1008892084880637976) (lf 1466419) (lf 1466419)) (node (lf 1071971074081079438) (lf 864791189114060854) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16577650871) (lf 1130538761970434152) (lf 16577650871) (lf 16577650871))) (node (node (lf 118208171532423) (lf 810742501865848876) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653868811560468630) (lf 711654508132024348) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843413) (lf 1130484879457419272) (lf 1843413) (lf 1843413)) (node (lf 3326217) (lf 1153029265873731592) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9463472261) (lf 3277139) (lf 134150485868566) (lf 9463472261)) (node (lf 2617548809) (lf 116561319460940) (lf 2617548809) (lf 2617548809)) (node (lf 17114325167) (lf 105563719991326) (lf 17114325167) (lf 17114325167)) (node (lf 8929278100447367282850) (lf 1130531059885998102) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95118293049483) (lf 3383707) (lf 17181474884) (lf 95118293049483)) (node (lf 61026049810471) (lf 6715389541134645952528) (lf 61026049810471) (lf 61026049810471)) (node (lf 57729259970569) (lf 9371810776238875213870) (lf 57729259970569) (lf 57729259970569)) (node (lf 13503584176538450182190) (lf 1130504673351368752) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 936845489248256140) (lf 139648916504600) (lf 1153035866164822072) (lf 936845489248256140)) (node (lf 64325255864341) (lf 963864884028997656) (lf 64325255864341) (lf 64325255864341)) (node (lf 102158438002440724053245970) (lf 9371909859828724056118) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443580601) (lf 7305577260705321746440) (lf 16443580601) (lf 16443580601))) (node (node (lf 1261038683667202056) (lf 819750800632234030) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 12953526453) (lf 95667980976156) (lf 12953526453) (lf 12953526453)) (node (lf 2056415) (lf 1130517864806744072) (lf 2056415) (lf 2056415)) (node (lf 3391773) (lf 90169349013516) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617368583) (lf 3440993) (lf 1153022669743390742) (lf 2617368583)) (node (lf 7046832137) (lf 1008922877850550356) (lf 7046832137) (lf 7046832137)) (node (lf 1153027620231151792) (lf 7895990184446622285868) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16443547845) (lf 13288128539) (lf 16443547845) (lf 16443547845))) (node (node (lf 25840603750407) (lf 878301992559493136) (lf 135255768875116) (lf 25840603750407)) (node (lf 131403384971431) (lf 8264952072126085890064) (lf 131403384971431) (lf 131403384971431)) (node (lf 13490495625) (lf 139649654702126) (lf 13490495625) (lf 13490495625)) (node (lf 16577880243) (lf 936849887965347896) (lf 16577880243) (lf 16577880243))) (node (node (lf 29139004497941) (lf 13087506460) (lf 9076843033735778336848) (lf 29139004497941)) (node (lf 9002839869819446395028) (lf 1008905279020367896) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832803989) (lf 9371909865326282195008) (lf 14832803989) (lf 14832803989)) (node (lf 69826975227967) (lf 108860778528776) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 990895282651873420) (lf 98966985867316) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564851) (lf 900805692481929244) (lf 1564851) (lf 1564851)) (node (lf 8523604055) (lf 828747552983023628) (lf 8523604055) (lf 8523604055)) (node (lf 3326247) (lf 101164599672846) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 286739) (lf 3522875) (lf 127553281785876) (lf 286739)) (node (lf 1466531) (lf 12214255651) (lf 1466531) (lf 1466531)) (node (lf 499757) (lf 94568603549726) (lf 499757) (lf 499757)) (node (lf 141302345490641) (lf 1130512367651176462) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 110510650499207) (lf 3342701) (lf 101166210285606) (lf 110510650499207)) (node (lf 90673421238059478307651596) (lf 702640708586242064) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 97926681115943859833552900) (lf 109962706092076) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15503777959) (lf 828752501791981604) (lf 15503777959) (lf 15503777959))) (node (node (lf 9346855575561) (lf 94568939094040) (lf 8707908128071660404772) (lf 9346855575561)) (node (lf 35737416605713) (lf 9371900831738748370960) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027415695) (lf 1008905279020564532) (lf 14027415695) (lf 14027415695)) (node (lf 13798732086116386390102) (lf 1044943975603830854) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 47830836387863) (lf 107212987531294) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107859607) (lf 622616) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430036119) (lf 17046683724) (lf 14430036119) (lf 14430036119)) (node (lf 3227907) (lf 8560081958509419560968) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7158066364012550996100) (lf 3260743) (lf 8707908119275567382548) (lf 7158066364012550996100)) (node (lf 30239724199943) (lf 13087801408) (lf 30239724199943) (lf 30239724199943)) (node (lf 8523341879) (lf 7084369466302363254814) (lf 8523341879) (lf 8523341879)) (node (lf 1990885) (lf 1107970730417373204) (lf 1990885) (lf 1990885))) (node (node (lf 42332338626571) (lf 3342711) (lf 108863999754296) (lf 42332338626571)) (node (lf 8707655931444491223180) (lf 9371648630159615164432) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14430036103) (lf 98967723868206) (lf 14430036103) (lf 14430036103)) (node (lf 7315693645) (lf 1130512369261789222) (lf 7315693645) (lf 7315693645))) (node (node (lf 97316511015053) (lf 116559171977240) (lf 8707908129171172032550) (lf 97316511015053)) (node (lf 12282405043) (lf 783713199668314136) (lf 12282405043) (lf 12282405043)) (node (lf 1712209) (lf 9371810780636921724982) (lf 1712209) (lf 1712209)) (node (lf 9372058511608756486326) (lf 140754334613612) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 963857191810515078) (lf 94563100622883) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 31339772813337) (lf 6420241642551826022428) (lf 31339772813337) (lf 31339772813337)) (node (lf 778323) (lf 738675560167014408) (lf 778323) (lf 778323)) (node (lf 3408145) (lf 1153030365385375752) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10000375941) (lf 3490133) (lf 7231862349700968775702) (lf 10000375941)) (node (lf 7046832167) (lf 123151745384515) (lf 7046832167) (lf 7046832167)) (node (lf 11806208975238779568176) (lf 963857187447865374) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047258181) (lf 11006148635) (lf 7047258181) (lf 7047258181))) (node (node (lf 95118293049477) (lf 3539327) (lf 134153707094086) (lf 95118293049477)) (node (lf 91277957943850287122169894) (lf 9371720687753653223440) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12101532530700077006856) (lf 954858784151928878) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 17114718439) (lf 1130512369932877872) (lf 17114718439) (lf 17114718439))) (node (node (lf 3422740499) (lf 878288799225069596) (lf 7674737355146901635140) (lf 3422740499)) (node (lf 101716973740197) (lf 810743593928343576) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134419) (lf 900825483691229248) (lf 14430134419) (lf 14430134419)) (node (lf 2105529) (lf 82472499068936) (lf 2105529) (lf 2105529))) (node (node (lf 1302683) (lf 1008901984982138926) (lf 1302683) (lf 1302683)) (node (lf 499755) (lf 98966515908636) (lf 499755) (lf 499755)) (node (lf 1728667) (lf 1130534357481406472) (lf 1728667) (lf 1728667)) (node (lf 3522845) (lf 114358605185036) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9597689991) (lf 3539297) (lf 8560226081394077073430) (lf 9597689991)) (node (lf 1400875) (lf 1008923970718318659) (lf 1400875) (lf 1400875)) (node (lf 581699) (lf 810742496027377708) (lf 581699) (lf 581699)) (node (lf 7449944167) (lf 16846028880) (lf 7449944167) (lf 7449944167))) (node (node (lf 87420906365067) (lf 954852740864573456) (lf 135256305746036) (lf 87420906365067)) (node (lf 131403384938639) (lf 819734302119346192) (lf 131403384938639) (lf 131403384938639)) (node (lf 128107132035209) (lf 100067638165556) (lf 128107132035209) (lf 128107132035209)) (node (lf 7852679221) (lf 1071957876786708536) (lf 7852679221) (lf 7852679221))) (node (node (lf 46732801187861) (lf 774706001822973982) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772796951) (lf 100060658843672) (lf 31339772796951) (lf 31339772796951)) (node (lf 134704470204565) (lf 1008916274136842312) (lf 134704470204565) (lf 134704470204565)) (node (lf 141304358953199) (lf 130851011411976) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10551960965571011592206) (lf 1008905279020490804) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1466539) (lf 9371846795140289593372) (lf 1466539) (lf 1466539)) (node (lf 17114603743) (lf 1130512367516958732) (lf 17114603743) (lf 17114603743)) (node (lf 3359023) (lf 7231862345302922264590) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 17181081620) (lf 1204357)) (node (lf 99517413499013) (lf 1144014371850010678) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953559197) (lf 783713201681711134) (lf 12953559197) (lf 12953559197)) (node (lf 17248821457) (lf 1130537656418992142) (lf 17248821457) (lf 17248821457))) (node (node (lf 900799099506311300) (lf 3260783) (lf 130853024677926) (lf 900799099506311300)) (node (lf 95119232770189) (lf 864770297587499024) (lf 95119232770189) (lf 95119232770189)) (node (lf 8412670170696942895236) (lf 11543347244) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257865) (lf 1044925283906158628) (lf 15638257865) (lf 15638257865))) (node (node (lf 44531361898505) (lf 98960543219736) (lf 1153051257985663012) (lf 44531361898505)) (node (lf 106114751783057) (lf 774704900767711256) (lf 106114751783057) (lf 106114751783057)) (node (lf 16040845521) (lf 116560312827956) (lf 16040845521) (lf 16040845521)) (node (lf 13798732086115580952630) (lf 140754334302278) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 84023517546408279848181778) (lf 963877533244899358) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 135801968418967) (lf 1008923970718318616) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798001593970114710) (lf 139652204838996) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3350935) (lf 7674674271766769500168) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3244363) (lf 90170020102166) (lf 2483101701)) (node (lf 127005875364007) (lf 963880277192015939) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953575607) (lf 7896026205547059920926) (lf 12953575607) (lf 12953575607)) (node (lf 1990887) (lf 16845553686) (lf 1990887) (lf 1990887))) (node (node (lf 24740957921293) (lf 3375485) (lf 134152767569976) (lf 24740957921293)) (node (lf 1433647) (lf 7084261372214724771856) (lf 1433647) (lf 1433647)) (node (lf 44535120453701) (lf 7822239238048180518958) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307833233580) (lf 1130534359494672422) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 114910844559503) (lf 117660831105048) (lf 8560118009296671146032) (lf 114910844559503)) (node (lf 16308953267) (lf 86866519113752) (lf 16308953267) (lf 16308953267)) (node (lf 53331750363153) (lf 954863182198439990) (lf 53331750363153) (lf 53331750363153)) (node (lf 2105591) (lf 6789032397843495747592) (lf 2105591) (lf 2105591))) (node (node (lf 13745439023113) (lf 963864889196724268) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362543157) (lf 774704902915325980) (lf 4362543157) (lf 4362543157)) (node (lf 1558297153620230170) (lf 1130500272620437512) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3211543) (lf 8707908112678497615880) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221666949) (lf 3490135) (lf 6789149499130388987926) (lf 13221666949)) (node (lf 3825606693) (lf 622659) (lf 3825606693) (lf 3825606693)) (node (lf 1441187619047669808) (lf 116558836432926) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7852564517) (lf 16845684774) (lf 7852564517) (lf 7852564517))) (node (node (lf 774704907479523466) (lf 107212047581200) (lf 129756331606096) (lf 774704907479523466)) (node (lf 97318524510375) (lf 783705505100316688) (lf 97318524510375) (lf 97318524510375)) (node (lf 128107132035271) (lf 1144009971320061998) (lf 128107132035271) (lf 128107132035271)) (node (lf 1990771) (lf 1062946279485440048) (lf 1990771) (lf 1990771))) (node (node (lf 12013723795) (lf 864776894858919964) (lf 1153035866970128452) (lf 12013723795)) (node (lf 103916265447589) (lf 954858784151683096) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327135043605) (lf 963875879145537600) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056435) (lf 7674521149379438624776) (lf 2056435) (lf 2056435))) (node (node (lf 1279055281468424212) (lf 11677491246) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 516123) (lf 7896026204447548293148) (lf 516123) (lf 516123)) (node (lf 15101305045) (lf 140754333794312) (lf 15101305045) (lf 15101305045)) (node (lf 3473695) (lf 7231862344203410636812) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10134610055) (lf 3260771) (lf 96768029491236) (lf 10134610055)) (node (lf 15772000427) (lf 14362894422) (lf 15772000427) (lf 15772000427)) (node (lf 1630403) (lf 7084369473998944649260) (lf 1630403) (lf 1630403)) (node (lf 7986864231) (lf 15838961772) (lf 7986864231) (lf 7986864231))) (node (node (lf 96217938927759) (lf 1008913528579162128) (lf 7231871364596804927524) (lf 96217938927759)) (node (lf 8781505959783715651726) (lf 9371765723749927010320) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12175328511995280900106) (lf 7822284277342989189172) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 13724904574675183108148) (lf 891820483057057819) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117108525670533) (lf 810734798842003486) (lf 117108525670533) (lf 117108525670533)) (node (lf 65424633258023) (lf 1144014369366392856) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426781003799) (lf 8265105225299742343240) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445881521099733975230) (lf 6125057697579801018376) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 855771350710796430) (lf 12080144436) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 2056363) (lf 10469605404) (lf 2056363) (lf 2056363)) (node (lf 14967038111) (lf 1062934733606715404) (lf 14967038111) (lf 14967038111)) (node (lf 3424565) (lf 8560081961807954444302) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 9002839851673342902292) (lf 1204359)) (node (lf 1026919682631049378) (lf 105558217089088) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 864795044384964764) (lf 9371729702649489375262) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 876647) (lf 10403086356) (lf 876647) (lf 876647))) (node (node (lf 1006739467) (lf 3277173) (lf 108863462883376) (lf 1006739467)) (node (lf 130304007577765) (lf 1143993478645219344) (lf 130304007577765) (lf 130304007577765)) (node (lf 12027664485213765386246) (lf 9371909854331165917228) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040960235) (lf 1107975678689460260) (lf 16040960235) (lf 16040960235))) (node (node (lf 44533509398541) (lf 105564055535640) (lf 8707655927592038826022) (lf 44533509398541)) (node (lf 97318457409680) (lf 900805692213133336) (lf 97318457409680) (lf 97318457409680)) (node (lf 14966907023) (lf 123157382692916) (lf 14966907023) (lf 14966907023)) (node (lf 17114783975) (lf 1130533264412213352) (lf 17114783975) (lf 17114783975))) (node (node (lf 100615985488019) (lf 10603749406) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651925158) (lf 6346391615862070296604) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101255881) (lf 138004279394331) (lf 15101255881) (lf 15101255881)) (node (lf 3514795) (lf 7305793433487435923464) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630618117) (lf 3457357) (lf 107762206408726) (lf 4630618117)) (node (lf 1035927981061849222) (lf 13423370312) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12819292335) (lf 864777994974527518) (lf 12819292335) (lf 12819292335)) (node (lf 1925315) (lf 792718756635082774) (lf 1925315) (lf 1925315))) (node (node (lf 42334217805837) (lf 3473789) (lf 114362363281476) (lf 42334217805837)) (node (lf 26941189316623) (lf 86871082516496) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535120453641) (lf 7379562416274619760686) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906668716) (lf 140748629696550) (lf 15906668716) (lf 15906668716))) (node (node (lf 114910844559497) (lf 286744) (lf 8560172056890246201400) (lf 114910844559497)) (node (lf 64325255864371) (lf 783720896249823256) (lf 64325255864371) (lf 64325255864371)) (node (lf 15101206673) (lf 1144014369366573110) (lf 15101206673) (lf 15101206673)) (node (lf 2023609) (lf 1152999579059339272) (lf 2023609) (lf 2023609))) (node (node (lf 10330428896601853558792) (lf 13087637548) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11511056563710617616408) (lf 9371720694350722990108) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 2056413) (lf 1130511267736879112) (lf 2056413) (lf 2056413)) (node (lf 3408153) (lf 81373255860236) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1543577607) (lf 3539291) (lf 7674674279463350894614) (lf 1543577607)) (node (lf 7046897701) (lf 139651063988300) (lf 7046897701) (lf 7046897701)) (node (lf 141300197695665) (lf 123155906297886) (lf 141300197695665) (lf 141300197695665)) (node (lf 15638241445) (lf 16845832248) (lf 15638241445) (lf 15638241445))) (node (node (lf 17043571204107) (lf 711647910458277904) (lf 129757942218856) (lf 17043571204107)) (node (lf 131403519221927) (lf 9371729694952907980816) (lf 131403519221927) (lf 131403519221927)) (node (lf 128106595147913) (lf 117659421818926) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986896947) (lf 140749300785200) (lf 7986896947) (lf 7986896947))) (node (node (lf 15944596496403) (lf 963856087936163868) (lf 1153035867104346182) (lf 15944596496403)) (node (lf 134702322458773) (lf 819754091852234776) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544308434414017740820) (lf 7896161332227578953792) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 25502253116) (lf 91268592222216) (lf 25502253116) (lf 25502253116))) (node (node (lf 121506572181645) (lf 864790095440904244) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548467) (lf 864776895462899740) (lf 1548467) (lf 1548467)) (node (lf 1826911) (lf 747682759690207244) (lf 1826911) (lf 1826911)) (node (lf 3195173) (lf 8559964868217642598414) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355901063) (lf 3211625) (lf 114360215797796) (lf 13355901063)) (node (lf 1417261) (lf 15033172035) (lf 1417261) (lf 1417261)) (node (lf 46734412161093) (lf 9371765739143089799212) (lf 46734412161093) (lf 46734412161093)) (node (lf 6912794663) (lf 16375832692) (lf 6912794663) (lf 6912794663))) (node (node (lf 10671480971) (lf 1144003925214478352) (lf 8560118002699601379364) (lf 10671480971)) (node (lf 3288719405) (lf 105562780467216) (lf 3288719405) (lf 3288719405)) (node (lf 44535388872717) (lf 9371810779537410097204) (lf 44535388872717) (lf 44535388872717)) (node (lf 1103514964915290292) (lf 1130517868833275972) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 954862087519248530) (lf 878301993499017246) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 93696104730989123407855654) (lf 12885426200) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12617996332616565440534) (lf 963886874261880908) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 17249067201) (lf 1153011673687425032) (lf 17249067201) (lf 17249067201))) (node (node (lf 8191210140077751713934) (lf 864791194952532022) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362575925) (lf 117658213859356) (lf 4362575925) (lf 4362575925)) (node (lf 1843297) (lf 140754333827084) (lf 1843297) (lf 1843297)) (node (lf 3424567) (lf 82473304375316) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155655) (lf 3440955) (lf 107762072190996) (lf 155655)) (node (lf 1351843) (lf 963870386754863158) (lf 1351843) (lf 1351843)) (node (lf 4094074909) (lf 6715389548831227346974) (lf 4094074909) (lf 4094074909)) (node (lf 23623114832) (lf 828747553117241358) (lf 23623114832) (lf 23623114832))) (node (node (lf 4899086345) (lf 3195245) (lf 135250937036836) (lf 4899086345)) (node (lf 90671650296583557193433100) (lf 17046986878) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 97926681115943860034904130) (lf 105564659515436) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16040911015) (lf 747687708499165220) (lf 16040911015) (lf 16040911015))) (node (node (lf 11745353871) (lf 107212852920344) (lf 8781532974780047196196) (lf 11745353871)) (node (lf 35737416622097) (lf 1143993478645645328) (lf 35737416622097) (lf 35737416622097)) (node (lf 12249124496039062568972) (lf 9371846808334429126708) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 69826975162455) (lf 1130537660042870852) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 17044108140563) (lf 900806791725080606) (lf 17044108140563) (lf 17044108140563)) (node (lf 101717107957911) (lf 1144024264971190296) (lf 101717107957911) (lf 101717107957911)) (node (lf 14967038151) (lf 14362001484) (lf 14967038151) (lf 14967038151)) (node (lf 3187075) (lf 1153012773199069192) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597579) (lf 3162439) (lf 7674737328758622568468) (lf 1597579)) (node (lf 3691372583) (lf 1008911876090257472) (lf 3691372583) (lf 3691372583)) (node (lf 8523358271) (lf 7822230222052832739358) (lf 8523358271) (lf 8523358271)) (node (lf 106994141370981130044981282) (lf 1044920335634071572) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7453250302387237781643) (lf 3252619) (lf 135251742343216) (lf 7453250302387237781643)) (node (lf 130303739076749) (lf 7084252365015470014480) (lf 130303739076749) (lf 130303739076749)) (node (lf 15503794375) (lf 810743595539005486) (lf 15503794375) (lf 15503794375)) (node (lf 7315742797) (lf 1130504672680280102) (lf 7315742797) (lf 7315742797))) (node (node (lf 10035389090457605750792) (lf 10939367448) (lf 1153022670817132582) (lf 10035389090457605750792)) (node (lf 3691421747) (lf 10469212184) (lf 3691421747) (lf 3691421747)) (node (lf 1071978771065159822) (lf 7896071254737473241142) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 140204310421687) (lf 140754334580840) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 118209782210711) (lf 819749701120606252) (lf 118209782210711) (lf 118209782210711)) (node (lf 1515577) (lf 8264852999531353325596) (lf 1515577) (lf 1515577)) (node (lf 1745097) (lf 1130485978969063432) (lf 1745097) (lf 1745097)) (node (lf 3244301) (lf 7674737322161552801800) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000343173) (lf 3375445) (lf 135249997512726) (lf 10000343173)) (node (lf 7046750245) (lf 117658683621452) (lf 7046750245) (lf 7046750245)) (node (lf 17114325151) (lf 9371810767442782191646) (lf 17114325151) (lf 17114325151)) (node (lf 1876069) (lf 1130533258909286422) (lf 1876069) (lf 1876069))) (node (node (lf 86321394720901) (lf 3408255) (lf 114362497499206) (lf 86321394720901)) (node (lf 61026049810447) (lf 7084324422609508073488) (lf 61026049810447) (lf 61026049810447)) (node (lf 57729796874249) (lf 900815588086579246) (lf 57729796874249) (lf 57729796874249)) (node (lf 1648378493627318318) (lf 882802294390292528) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 936845489248256136) (lf 139646432993304) (lf 8707908139066776682552) (lf 936845489248256136)) (node (lf 64324987297813) (lf 1008900880973791256) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430150867) (lf 123157516910646) (lf 14430150867) (lf 14430150867)) (node (lf 2007225) (lf 7674512142180183867400) (lf 2007225) (lf 2007225))) (node (node (lf 237595) (lf 878301994572759086) (lf 237595) (lf 237595)) (node (lf 105565532897460) (lf 9371729701549977747484) (lf 105565532897460) (lf 105565532897460)) (node (lf 1826971) (lf 1044920334828765192) (lf 1826971) (lf 1826971)) (node (lf 3440925) (lf 96766418878476) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764852231) (lf 3473761) (lf 7674728322658879438870) (lf 4764852231)) (node (lf 7046897673) (lf 14227767363) (lf 7046897673) (lf 7046897673)) (node (lf 1153027620231119024) (lf 95669054717996) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16443547813) (lf 13288824902) (lf 16443547813) (lf 16443547813))) (node (node (lf 9961376916589078724614) (lf 864770297789153296) (lf 17181802604) (lf 9961376916589078724614)) (node (lf 131403384971407) (lf 98965710602256) (lf 131403384971407) (lf 131403384971407)) (node (lf 128106595131529) (lf 7084369478396991160372) (lf 128106595131529) (lf 128106595131529)) (node (lf 9224480056519836713138) (lf 1044936279022436408) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46731190542357) (lf 1144003926019784732) (lf 1153049061915164752) (lf 46731190542357)) (node (lf 9002857884217955877012) (lf 12080021528) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16443416773) (lf 123158187999296) (lf 16443416773) (lf 16443416773)) (node (lf 1720444884563640382) (lf 114358336749576) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 8117414155484147122316) (lf 954862087988478004) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564843) (lf 7822320292945868685340) (lf 1564843) (lf 1564843)) (node (lf 6376054815) (lf 882790748511567884) (lf 6376054815) (lf 6376054815)) (node (lf 3457321) (lf 114358739402766) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 129752305074196) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 12215148598) (lf 1351717) (lf 1351717)) (node (lf 499741) (lf 9371720695450234617886) (lf 499741) (lf 499741)) (node (lf 15101305041) (lf 1044920335231418382) (lf 15101305041) (lf 15101305041))) (node (node (lf 110510650499205) (lf 3162479) (lf 114360350015526) (lf 110510650499205)) (node (lf 90673421238059478307602444) (lf 774698303697911824) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1026937276696404162) (lf 954857684640301100) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 9076870068535266164902) (lf 882795697320525860) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 26939175854093) (lf 94562496643096) (lf 8781695104366632828964) (lf 26939175854093)) (node (lf 4362477585) (lf 117657408552976) (lf 4362477585) (lf 4362477585)) (node (lf 14966988999) (lf 12080218164) (lf 14966988999) (lf 14966988999)) (node (lf 13798732086116386390070) (lf 1130531063107223622) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 47832447000599) (lf 954852741804097566) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802102669479) (lf 139646433067032) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577650839) (lf 117661971955796) (lf 16577650839) (lf 16577650839)) (node (lf 3293443) (lf 1153018270757289992) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1089541) (lf 3293511) (lf 9003056024455457079316) (lf 1089541)) (node (lf 56628540203047) (lf 1144019869408149568) (lf 56628540203047) (lf 56628540203047)) (node (lf 4228243487) (lf 7379517371482252951582) (lf 4228243487) (lf 4228243487)) (node (lf 1876163) (lf 140754333892628) (lf 1876163) (lf 1876163))) (node (node (lf 24740957888523) (lf 3449251) (lf 114361557975096) (lf 24740957888523)) (node (lf 8707709976289488486540) (lf 6420178585559972954128) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15503777927) (lf 9371756733043346669614) (lf 15503777927) (lf 15503777927)) (node (lf 7315497005) (lf 1044926383417786406) (lf 7315497005) (lf 7315497005))) (node (node (lf 114908697059469) (lf 116553870237720) (lf 1153049059096592422) (lf 114908697059469)) (node (lf 12148170899) (lf 810734797835190296) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395977) (lf 900819986133090358) (lf 53331750395977) (lf 53331750395977)) (node (lf 17249001717) (lf 140754334629998) (lf 17249001717) (lf 17249001717))) (node (node (lf 963870386419851410) (lf 94568939356204) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362543159) (lf 6641602571436743295004) (lf 4362543159) (lf 4362543159)) (node (lf 778315) (lf 747682759421771784) (lf 778315) (lf 778315)) (node (lf 3457297) (lf 8560226073697495678984) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074117765) (lf 3359063) (lf 8560027923010472411158) (lf 11074117765)) (node (lf 3825524745) (lf 123158389325900) (lf 3825524745) (lf 3825524745)) (node (lf 11806208975238779568176) (lf 1008893184392658974) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852630117) (lf 11007123492) (lf 7852630117) (lf 7852630117))) (node (node (lf 6346382602072256233604) (lf 1597475) (lf 135253218738246) (lf 6346382602072256233604)) (node (lf 91277957880799342247591950) (lf 6641611572038928285712) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 13490512069) (lf 963865983540887598) (lf 13490512069) (lf 13490512069)) (node (lf 16040911023) (lf 936845489918836784) (lf 16040911023) (lf 16040911023))) (node (node (lf 10134659219) (lf 810737553593761820) (lf 8560181070686570725444) (lf 10134659219)) (node (lf 101716973740181) (lf 819750793317302296) (lf 101716973740181) (lf 101716973740181)) (node (lf 8929188018558074372242) (lf 7822320312737077985344) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1908921) (lf 6789077433839769534472) (lf 1908921) (lf 1908921))) (node (node (lf 1269907) (lf 1008901980485607470) (lf 1269907) (lf 1269907)) (node (lf 499739) (lf 9371756723147742019612) (lf 499739) (lf 499739)) (node (lf 2056395) (lf 1130537656016338952) (lf 2056395) (lf 2056395)) (node (lf 3359007) (lf 129751768203276) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10134560903) (lf 3162467) (lf 8707908120375079010326) (lf 10134560903)) (node (lf 3154485291) (lf 1008923977362178134) (lf 3154485291) (lf 3154485291)) (node (lf 614467) (lf 7822230229749414133804) (lf 614467) (lf 614467)) (node (lf 7986815079) (lf 15570526312) (lf 7986815079) (lf 7986815079))) (node (node (lf 9731956875) (lf 963859940119330832) (lf 17181868148) (lf 9731956875)) (node (lf 7010555477762724118670) (lf 7822239221555506102288) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15638012041) (lf 9371765743541136310324) (lf 15638012041) (lf 15638012041)) (node (lf 7852564565) (lf 1130537659237564472) (lf 7852564565) (lf 7852564565))) (node (node (lf 99516339626131) (lf 878296495940796446) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424767508531) (lf 954863182198259736) (lf 65424767508531) (lf 65424767508531)) (node (lf 9003002017000365523092) (lf 13422395464) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141304358887615) (lf 134149546344456) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10551960982613777399830) (lf 1008913530995081268) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1466523) (lf 954848888547278876) (lf 1466523) (lf 1466523)) (node (lf 15101321375) (lf 936833944040112140) (lf 15101321375) (lf 15101321375)) (node (lf 3457327) (lf 7305649321597894688782) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335429) (lf 3473729) (lf 9002749779680795328532) (lf 1335429)) (node (lf 125906229502117) (lf 1144014369366499382) (lf 125906229502117) (lf 125906229502117)) (node (lf 12685058221) (lf 7822203200455068467230) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214564942032) (lf 140747018035214) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 109960357789828) (lf 3285391) (lf 135251071254566) (lf 109960357789828)) (node (lf 130303739125925) (lf 79169937670160) (lf 130303739125925) (lf 130303739125925)) (node (lf 1026937276495052932) (lf 8265096202707324796972) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 128108541542600) (lf 1062939682415673380) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 44533509398543) (lf 100066497314840) (lf 6789194543922755797030) (lf 44533509398543)) (node (lf 106114751766673) (lf 810733698323546136) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040730767) (lf 9371900851529957670964) (lf 16040730767) (lf 16040730767)) (node (lf 17114783987) (lf 1044949473161969744) (lf 17114783987) (lf 17114783987))) (node (node (lf 84023517546404981246148614) (lf 1008893184392585246) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015642742935) (lf 14362001432) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101255893) (lf 123159664394326) (lf 15101255893) (lf 15101255893)) (node (lf 3416479) (lf 8560117987306438590472) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630585349) (lf 3375437) (lf 91269531746326) (lf 4630585349)) (node (lf 819750800901554310) (lf 1008916274136809539) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12953575599) (lf 8264961087021922041886) (lf 12953575599) (lf 12953575599)) (node (lf 1892547) (lf 738675561106538518) (lf 1892547) (lf 1892547))) (node (node (lf 42333143965709) (lf 3391869) (lf 135252279214136) (lf 42333143965709)) (node (lf 26941189349415) (lf 7379409277394614468624) (lf 26941189349415) (lf 26941189349415)) (node (lf 57729259987013) (lf 8264961095818015064110) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307833233580) (lf 1098969578946330662) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 97316510998665) (lf 123156241842200) (lf 1153022671488221232) (lf 97316510998665)) (node (lf 8929043885775664726162) (lf 1008893184392282136) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1513254010118275088) (lf 963870381587398710) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 17249001657) (lf 5534662808028219293704) (lf 17249001657) (lf 17249001657))) (node (node (lf 31337759301653) (lf 1008900880973979692) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953542169) (lf 7895981168451274506268) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827037) (lf 828747552714588168) (lf 1827037) (lf 1827037)) (node (lf 3277079) (lf 1153049057083326472) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221798021) (lf 3359067) (lf 7674593214670058078230) (lf 13221798021)) (node (lf 3288637449) (lf 1597516) (lf 3288637449) (lf 3288637449)) (node (lf 1441187618913452080) (lf 8265105202209998159902) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 6778560549) (lf 11812429872) (lf 6778560549) (lf 6778560549))) (node (node (lf 774704907278172292) (lf 734172510832263184) (lf 134154378182736) (lf 774704907278172292)) (node (lf 97318524510351) (lf 7895990169053459496976) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912455614601) (lf 8265096203806836424750) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986913395) (lf 1130533260654116912) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161207443) (lf 900827138327379996) (lf 8707908145663846449220) (lf 14161207443)) (node (lf 101716973625493) (lf 1008901980485435416) (lf 101716973625493) (lf 101716973625493)) (node (lf 1531287650685304900) (lf 1008911876090331200) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2056427) (lf 8559964864919107715080) (lf 2056427) (lf 2056427))) (node (node (lf 1279055281468424204) (lf 13087653934) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 417835) (lf 8264961085922410414108) (lf 417835) (lf 417835)) (node (lf 15101304989) (lf 698139315498287116) (lf 15101304989) (lf 15101304989)) (node (lf 3490079) (lf 8560027917512914272268) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208351879) (lf 3309923) (lf 101166076067876) (lf 11208351879)) (node (lf 11745452171) (lf 1144031964036055126) (lf 11745452171) (lf 11745452171)) (node (lf 1663171) (lf 819749695282135084) (lf 1663171) (lf 1663171)) (node (lf 7449927751) (lf 16846258284) (lf 7449927751) (lf 7449927751))) (node (node (lf 10671497359) (lf 10939924496) (lf 8560036937906308562980) (lf 10671497359)) (node (lf 8781505959783715618958) (lf 7379562399781945344016) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1663115) (lf 7896071253637961613364) (lf 1663115) (lf 1663115)) (node (lf 16443662517) (lf 891820488761327684) (lf 16443662517) (lf 16443662517))) (node (node (lf 117110136348821) (lf 878300893987373086) (lf 117110136348821) (lf 117110136348821)) (node (lf 65424633258007) (lf 105558217064472) (lf 65424633258007) (lf 65424633258007)) (node (lf 65427317907527) (lf 117661166649416) (lf 65427317907527) (lf 65427317907527)) (node (lf 9445881521099197104318) (lf 6789140484234552836104) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 999886538786652302) (lf 13087703092) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 2056347) (lf 1144000075715411996) (lf 2056347) (lf 2056347)) (node (lf 2089183) (lf 1130533258238197772) (lf 2089183) (lf 2089183)) (node (lf 3506485) (lf 1153022669206519822) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 1153022669609173012) (lf 1335431)) (node (lf 1026915284114751620) (lf 954868679756480547) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1564735) (lf 6715425577628246376478) (lf 1564735) (lf 1564735)) (node (lf 942183) (lf 747682760227078164) (lf 942183) (lf 942183))) (node (node (lf 5033287691) (lf 3309941) (lf 114361021104176) (lf 5033287691)) (node (lf 103915728511117) (lf 5829873768000938803216) (lf 103915728511117) (lf 103915728511117)) (node (lf 12027736542807803314182) (lf 123156845821996) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906726091) (lf 140748495478820) (lf 15906726091) (lf 15906726091))) (node (node (lf 44533509398537) (lf 105557613084696) (lf 1153018272770555942) (lf 44533509398537)) (node (lf 864788446912544912) (lf 85767007469592) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16040648847) (lf 9371954894725486215220) (lf 16040648847) (lf 16040648847)) (node (lf 17114783959) (lf 1071984265065775208) (lf 17114783959) (lf 17114783959))) (node (node (lf 118208171532435) (lf 13087522846) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651925142) (lf 6641539521041959993372) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843415) (lf 698134917183275016) (lf 1843415) (lf 1843415)) (node (lf 3547567) (lf 7674728314962298044424) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 3178833) (lf 114359276273686) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 1144024269602144328) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12819292319) (lf 7822284265248361283614) (lf 12819292319) (lf 12819292319)) (node (lf 1925283) (lf 1130500273559961622) (lf 1925283) (lf 1925283))) (node (node (lf 81000834017446539126980612) (lf 3506557) (lf 127556503011396) (lf 81000834017446539126980612)) (node (lf 61026184060967) (lf 9371657637358869921808) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729259986953) (lf 864786791067549742) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 140754334040102) (lf 1957999) (lf 1957999))) (node (node (lf 792713258540826760) (lf 1335320) (lf 8707746009480191049784) (lf 792713258540826760)) (node (lf 64324987412517) (lf 819749693805658136) (lf 64324987412517) (lf 64324987412517)) (node (lf 123159329702032) (lf 116560447045686) (lf 123159329702032) (lf 123159329702032)) (node (lf 17248985321) (lf 81372987424776) (lf 17248985321) (lf 17248985321))) (node (node (lf 1261021641035644936) (lf 1144008874291871788) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 106115288719541) (lf 783712102170083356) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810587) (lf 891797947497889800) (lf 1810587) (lf 1810587)) (node (lf 3424537) (lf 6051207673089068548108) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617319431) (lf 3318163) (lf 8560117995003019984918) (lf 2617319431)) (node (lf 7046733833) (lf 963886879429279828) (lf 7046733833) (lf 7046733833)) (node (lf 869299194305118384) (lf 139648580960286) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16443613413) (lf 13153894427) (lf 16443613413) (lf 16443613413))) (node (node (lf 17043571204103) (lf 783705503086960656) (lf 135255500439656) (lf 17043571204103)) (node (lf 131404458762415) (lf 6715425569931664982032) (lf 131404458762415) (lf 131404458762415)) (node (lf 14027399365) (lf 9371909855430677545006) (lf 14027399365) (lf 14027399365)) (node (lf 16443662547) (lf 882806692436803640) (lf 16443662547) (lf 16443662547))) (node (node (lf 46730922074131) (lf 1008892084880957468) (lf 8707908146763358076998) (lf 46730922074131)) (node (lf 6936804533563976614036) (lf 864790088797028376) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295916741) (lf 116561118134336) (lf 14295916741) (lf 14295916741)) (node (lf 208914994790460) (lf 96766150443016) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 846763051944411276) (lf 864790088998453300) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1548459) (lf 7896071240443822080028) (lf 1548459) (lf 1548459)) (node (lf 6510338135) (lf 1130494775330652172) (lf 6510338135) (lf 6510338135)) (node (lf 3309861) (lf 1153003977508569102) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13356032135) (lf 3228009) (lf 127554355527716) (lf 13356032135)) (node (lf 26941055082509) (lf 15033983072) (lf 26941055082509) (lf 26941055082509)) (node (lf 55530505183301) (lf 864785691555921964) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040927463) (lf 16510050422) (lf 16040927463) (lf 16040927463))) (node (node (lf 11745222795) (lf 1143993478645571600) (lf 8707691955289546227748) (lf 11745222795)) (node (lf 35737416622125) (lf 9371810759746200797200) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928820162573) (lf 900818886621462580) (lf 59928820162573) (lf 59928820162573)) (node (lf 2023543) (lf 1044942876092203076) (lf 2023543) (lf 2023543))) (node (node (lf 954862087049461892) (lf 864780749256523806) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93696104730989123407855638) (lf 1144019866924613656) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104422856248672278) (lf 1008922871206674508) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141304358772929) (lf 6494001586253917896712) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 303139) (lf 864791188510081078) (lf 303139) (lf 303139)) (node (lf 4362575917) (lf 9371909845535072895004) (lf 4362575917) (lf 4362575917)) (node (lf 193520556818512) (lf 10403037198) (lf 193520556818512) (lf 193520556818512)) (node (lf 3473719) (lf 7674521155976508391444) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 286727) (lf 3473723) (lf 108861583835156) (lf 286727)) (node (lf 1368227) (lf 963877534855512118) (lf 1368227) (lf 1368227)) (node (lf 499765) (lf 7084324430306089467934) (lf 499765) (lf 499765)) (node (lf 15101321425) (lf 882790748645785614) (lf 15101321425) (lf 15101321425))) (node (node (lf 4899151881) (lf 3244397) (lf 17181212708) (lf 4899151881)) (node (lf 90673421238059478307651620) (lf 17046683715) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 97926681079912863791333380) (lf 9371810775139363586092) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781959) (lf 1130494776941264932) (lf 16577781959) (lf 16577781959))) (node (node (lf 6420178585566483398790) (lf 86865915133976) (lf 9076680879959936892964) (lf 6420178585566483398790)) (node (lf 4362477613) (lf 8265096187314162008080) (lf 4362477613) (lf 4362477613)) (node (lf 14027415751) (lf 954862082686812212) (lf 14027415751) (lf 14027415751)) (node (lf 69826975031351) (lf 1130538759554515012) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 47830433718291) (lf 900827138461597726) (lf 47830433718291) (lf 47830433718291)) (node (lf 135802102669491) (lf 116553870311448) (lf 135802102669491) (lf 135802102669491)) (node (lf 14967038103) (lf 1144031961552699468) (lf 14967038103) (lf 14967038103)) (node (lf 3195139) (lf 6789194527430081380360) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335443) (lf 3211591) (lf 8560181044298291658772) (lf 1335443)) (node (lf 3691307015) (lf 12886237248) (lf 3691307015) (lf 3691307015)) (node (lf 4228309039) (lf 98966650126366) (lf 4228309039) (lf 4228309039)) (node (lf 1892581) (lf 1130531059751780372) (lf 1892581) (lf 1892581))) (node (node (lf 1155085) (lf 3277175) (lf 17181311024) (lf 1155085)) (node (lf 6936768500368374268044) (lf 702640711807500304) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13490512007) (lf 7822230230848925761582) (lf 13490512007) (lf 13490512007)) (node (lf 7315742765) (lf 882796796832153638) (lf 7315742765) (lf 7315742765))) (node (node (lf 10035389090457605734408) (lf 5100822552) (lf 8560226090190170095654) (lf 10035389090457605734408)) (node (lf 7717969971) (lf 1144000075715018776) (lf 7717969971) (lf 7717969971)) (node (lf 1071978771065127054) (lf 8265006136212335362102) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 140204310323383) (lf 1130534364192292972) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 118209782145159) (lf 864785690750451747) (lf 118209782145159) (lf 118209782145159)) (node (lf 35737953558581) (lf 86871887822876) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843401) (lf 10402988040) (lf 1843401) (lf 1843401)) (node (lf 3211535) (lf 8560181037701221892104) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11074084997) (lf 3391829) (lf 17181098006) (lf 11074084997)) (node (lf 3825606695) (lf 117653516156995) (lf 3825606695) (lf 3825606695)) (node (lf 9371810785588483047582) (lf 7896107270340352737310) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7315726437) (lf 1130537656955863062) (lf 7315726437) (lf 7315726437))) (node (node (lf 95117487743109) (lf 3441023) (lf 127556637229126) (lf 95117487743109)) (node (lf 61026049777679) (lf 774698305845559312) (lf 61026049777679) (lf 61026049777679)) (node (lf 12101424440460528091144) (lf 7822320302841473335342) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 17114718443) (lf 1130511270421233712) (lf 17114718443) (lf 17114718443))) (node (node (lf 936845489248239752) (lf 139651063988248) (lf 1153049060304551992) (lf 936845489248239752)) (node (lf 93089501971846011145191444) (lf 11543085080) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14295916691) (lf 9371954895824997842998) (lf 14295916691) (lf 14295916691)) (node (lf 2105577) (lf 8559955857719852957704) (lf 2105577) (lf 2105577))) (node (node (lf 253979) (lf 95662612267043) (lf 253979) (lf 253979)) (node (lf 516157) (lf 7379508363183486566428) (lf 516157) (lf 516157)) (node (lf 1728715) (lf 1130531058946473992) (lf 1728715) (lf 1728715)) (node (lf 3473693) (lf 101164465455116) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764917767) (lf 3490145) (lf 8560172038198548529174) (lf 4764917767)) (node (lf 10920724719606016802824) (lf 14228676692) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 1153027620096901296) (lf 9371729710346070769708) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15369543845) (lf 16845946950) (lf 15369543845) (lf 15369543845))) (node (node (lf 9961448974183116652550) (lf 79169938022416) (lf 135255903092846) (lf 9961448974183116652550)) (node (lf 105015105872015) (lf 9371756716550672252944) (lf 105015105872015) (lf 105015105872015)) (node (lf 15638077641) (lf 819754093328646196) (lf 15638077641) (lf 15638077641)) (node (lf 2007157) (lf 1130531062167699512) (lf 2007157) (lf 2007157))) (node (node (lf 46732801155093) (lf 1144000075715338268) (lf 1153051262549065832) (lf 46732801155093)) (node (lf 9002857885867424645268) (lf 1144013269854748696) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295802005) (lf 139650862661696) (lf 14295802005) (lf 14295802005)) (node (lf 1720444884563509310) (lf 127552476479496) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1302559) (lf 963869287243235380) (lf 1302559) (lf 1302559)) (node (lf 1564827) (lf 7896107269240841109532) (lf 1564827) (lf 1564827)) (node (lf 8523603999) (lf 1130511268005314572) (lf 8523603999) (lf 8523603999)) (node (lf 3375405) (lf 135249460641806) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 134150351650836) (lf 1106053)) (node (lf 3557138469) (lf 12214362166) (lf 3557138469) (lf 3557138469)) (node (lf 12953559221) (lf 6641611579735509680158) (lf 12953559221) (lf 12953559221)) (node (lf 17248821469) (lf 1130531059349127182) (lf 17248821469) (lf 17248821469))) (node (node (lf 79174032212100) (lf 3211631) (lf 127554489745446) (lf 79174032212100)) (node (lf 97318390292645) (lf 810727101253746704) (lf 97318390292645) (lf 97318390292645)) (node (lf 954873085387358340) (lf 963864884029259820) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1908841) (lf 891802896575283236) (lf 1908841) (lf 1908841))) (node (node (lf 44531361898509) (lf 107213926793240) (lf 9076843009546522525732) (lf 44531361898509)) (node (lf 106114751783085) (lf 123154966773776) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040730823) (lf 1144013269854945332) (lf 16040730823) (lf 16040730823)) (node (lf 13798732086116386258998) (lf 1130533262130511942) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 47830836371463) (lf 954849988058832926) (lf 47830836371463) (lf 47830836371463)) (node (lf 135802102669463) (lf 14227767320) (lf 135802102669463) (lf 135802102669463)) (node (lf 118211661586583) (lf 9371909876321398472788) (lf 118211661586583) (lf 118211661586583)) (node (lf 3318163) (lf 7231952413996934955016) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 3342663) (lf 1153051256911921172) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 109964249628744) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8523341871) (lf 819741998700740638) (lf 8523341871) (lf 8523341871)) (node (lf 1876131) (lf 10066550806) (lf 1876131) (lf 1876131))) (node (node (lf 42333143932939) (lf 3187075) (lf 127555697705016) (lf 42333143932939)) (node (lf 8707709974640019669132) (lf 6641539514444890226704) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8486466154191170060422) (lf 7379517380278345973806) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13429720636300764741676) (lf 1130531060959739942) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 97316511015049) (lf 117658683621400) (lf 1153051258119880742) (lf 97316511015049)) (node (lf 16308936883) (lf 864777994168942616) (lf 16308936883) (lf 16308936883)) (node (lf 44535388905489) (lf 7896107283534492270646) (lf 44535388905489) (lf 44535388905489)) (node (lf 2023669) (lf 140754334679156) (lf 2023669) (lf 2023669))) (node (node (lf 963870385950048390) (lf 107213927055404) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35737953558553) (lf 6715389547731715719196) (lf 35737953558553) (lf 35737953558553)) (node (lf 778267) (lf 1130494775062216712) (lf 778267) (lf 778267)) (node (lf 3490065) (lf 8707800026287440527368) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221601413) (lf 3408215) (lf 8781388851895389683734) (lf 13221601413)) (node (lf 7046897703) (lf 622627) (lf 7046897703) (lf 7046897703)) (node (lf 1441187619047702584) (lf 10603823134) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693637) (lf 16845668388) (lf 7315693637) (lf 7315693637))) (node (node (lf 702640716170477700) (lf 89619861536784) (lf 17181491270) (lf 702640716170477700)) (node (lf 91277957943850287122169870) (lf 6715398548333900709904) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 110514274869385) (lf 1008901980485681198) (lf 110514274869385) (lf 110514274869385)) (node (lf 17114718383) (lf 1044931880975925296) (lf 17114718383) (lf 17114718383))) (node (node (lf 12013707411) (lf 819740898585133084) (lf 1153030369411907652) (lf 12013707411)) (node (lf 99517816152213) (lf 864786790262095896) (lf 99517816152213) (lf 99517816152213)) (node (lf 1744981) (lf 109964048269376) (lf 1744981) (lf 1744981)) (node (lf 1153056760913526968) (lf 7231799291609604079624) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 1269899) (lf 11677319203) (lf 1269899) (lf 1269899)) (node (lf 516147) (lf 7084369465202851627036) (lf 516147) (lf 516147)) (node (lf 1663131) (lf 1130538755527983112) (lf 1663131) (lf 1663131)) (node (lf 3408159) (lf 135249326424076) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208302727) (lf 3195235) (lf 1153051257046138902) (lf 11208302727)) (node (lf 11745468587) (lf 14362001443) (lf 11745468587) (lf 11745468587)) (node (lf 680003) (lf 8264952087519248678956) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 16846225512) (lf 7047274567) (lf 7047274567))) (node (node (lf 87420906365063) (lf 963849490866397200) (lf 17181884534) (lf 87420906365063)) (node (lf 8781505959783715651750) (lf 8264961079325340647440) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8560226109437932765320) (lf 7379562419573154644020) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7852564533) (lf 1130538758749208632) (lf 7852564533) (lf 7852564533))) (node (node (lf 117108525670547) (lf 878297595452440606) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424767508519) (lf 1008906378532012056) (lf 65424767508519) (lf 65424767508519)) (node (lf 1761367) (lf 116561655005256) (lf 1761367) (lf 1761367)) (node (lf 9445881521099734106334) (lf 135249057988616) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10551960982613777399822) (lf 12080021539) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 2056371) (lf 963856087936237596) (lf 2056371) (lf 2056371)) (node (lf 1827031) (lf 1044920335097200652) (lf 1827031) (lf 1827031)) (node (lf 3195187) (lf 8560027918612425900046) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 9002758786880050085908) (lf 1597573)) (node (lf 125906229436549) (lf 900825483422752832) (lf 125906229436549) (lf 125906229436549)) (node (lf 12685058205) (lf 8264925058224903012382) (lf 12685058205) (lf 12685058205)) (node (lf 843877) (lf 140754333843470) (lf 843877) (lf 843877))) (node (node (lf 109960827576454) (lf 3482023) (lf 17181229094) (lf 109960827576454)) (node (lf 103915728511141) (lf 954842291477086224) (lf 103915728511141) (lf 103915728511141)) (node (lf 1630279) (lf 116559775957036) (lf 1630279) (lf 1630279)) (node (lf 7449976939) (lf 1130533259848810532) (lf 7449976939) (lf 7449976939))) (node (node (lf 26939175837705) (lf 100060054863896) (lf 7674638259462424887334) (lf 26939175837705)) (node (lf 864788446912544912) (lf 819740897712504856) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 13624729743) (lf 117659824472116) (lf 13624729743) (lf 13624729743)) (node (lf 16577880279) (lf 140751448268880) (lf 16577880279) (lf 16577880279))) (node (node (lf 84023517546408279848181766) (lf 10603487262) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 135801968320663) (lf 15033171992) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430150857) (lf 139652339056726) (lf 14430150857) (lf 14430150857)) (node (lf 3449251) (lf 8707691939896383438856) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409392645) (lf 3391821) (lf 96767089967126) (lf 1409392645)) (node (lf 1035927981531652258) (lf 13422362659) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12953575583) (lf 100066161770526) (lf 12953575583) (lf 12953575583)) (node (lf 1892515) (lf 747682760361295894) (lf 1892515) (lf 1892515))) (node (node (lf 42334217707533) (lf 3416479) (lf 17181376568) (lf 42334217707533)) (node (lf 26941189349391) (lf 711647911062257680) (lf 26941189349391) (lf 26941189349391)) (node (lf 40136939708425) (lf 100067235512366) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906717868) (lf 1130537658029604902) (lf 15906717868) (lf 15906717868))) (node (node (lf 114908697043081) (lf 123151745310744) (lf 1153035865627951152) (lf 114908697043081)) (node (lf 1482805) (lf 10603446296) (lf 1482805) (lf 1482805)) (node (lf 15101206729) (lf 1008906378532192310) (lf 15101206729) (lf 15101206729)) (node (lf 2023657) (lf 78074452492296) (lf 2023657) (lf 2023657))) (node (node (lf 31337759301641) (lf 11544059948) (lf 31337759301641) (lf 31337759301641)) (node (lf 3825639449) (lf 8264916049926136627228) (lf 3825639449) (lf 3825639449)) (node (lf 1810643) (lf 1130504670667014152) (lf 1810643) (lf 1810643)) (node (lf 3326231) (lf 1153051256106614792) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1105927) (lf 3391835) (lf 1153012774138593302) (lf 1105927)) (node (lf 7046832165) (lf 139648916504652) (lf 7046832165) (lf 7046832165)) (node (lf 141300197744817) (lf 117658348077086) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906709733) (lf 16845766704) (lf 15906709733) (lf 15906709733))) (node (node (lf 774704907479523460) (lf 702640711203520528) (lf 135253889826896) (lf 774704907479523460)) (node (lf 105015240155303) (lf 8264925050528321617936) (lf 105015240155303) (lf 105015240155303)) (node (lf 15638012103) (lf 116559910174766) (lf 15638012103) (lf 15638012103)) (node (lf 7852679219) (lf 1130534360165761072) (lf 7852679219) (lf 7852679219))) (node (node (lf 7748434236364146507923) (lf 85767007789084) (lf 8560226107782356140102) (lf 7748434236364146507923)) (node (lf 134702591025317) (lf 11677319192) (lf 134702591025317) (lf 134702591025317)) (node (lf 1531270608053633044) (lf 12885524544) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 7852630077) (lf 1153003977105915912) (lf 7852630077) (lf 7852630077))) (node (node (lf 10478020865789331144716) (lf 819754099167117364) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11584834534455200006170) (lf 100066027552796) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 14832803997) (lf 10403020812) (lf 14832803997) (lf 14832803997)) (node (lf 3522847) (lf 9076536751577721241612) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355835527) (lf 3342691) (lf 107763145932836) (lf 13355835527)) (node (lf 15772016811) (lf 15033172003) (lf 15772016811) (lf 15772016811)) (node (lf 1728707) (lf 8264961094718503436332) (lf 1728707) (lf 1728707)) (node (lf 7986798663) (lf 15973179502) (lf 7986798663) (lf 7986798663))) (node (node (lf 11745239183) (lf 9664225296) (lf 8707610890496253411364) (lf 11745239183)) (node (lf 8781505959233624260750) (lf 864770298393133072) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928551710733) (lf 8265006135112823734324) (lf 59928551710733) (lf 59928551710733)) (node (lf 16443547829) (lf 1130512371275055172) (lf 16443547829) (lf 16443547829))) (node (node (lf 810733704834072708) (lf 819744752982736926) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 65424633159703) (lf 954868679756480536) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 123158724870216) (lf 65426780905495) (lf 65426780905495)) (node (lf 9408965512754617893054) (lf 8560027915313891016712) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 999903581552459926) (lf 1144013272338382900) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 9224227824150015983770) (lf 116558702215196) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826975) (lf 1098963530625744908) (lf 1826975) (lf 1826975)) (node (lf 3359031) (lf 1153035863346249742) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597575) (lf 3195205) (lf 7305793440084505690132) (lf 1597575)) (node (lf 1026919682161262724) (lf 954868685058244672) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4362592311) (lf 7084360459103108497438) (lf 4362592311) (lf 4362592311)) (node (lf 843843) (lf 1130494775867523092) (lf 843843) (lf 843843))) (node (node (lf 9597722763) (lf 3162487) (lf 127555160834096) (lf 9597722763)) (node (lf 130304007577741) (lf 6346382602065745772560) (lf 130304007577741) (lf 130304007577741)) (node (lf 98531217821732469624815622) (lf 9371954890327439704108) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943787) (lf 792724804284579878) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035244958226898321416) (lf 109962102112280) (lf 7674674288259443916838) (lf 10035244958226898321416)) (node (lf 105564995960976) (lf 954848888546885656) (lf 105564995960976) (lf 105564995960976)) (node (lf 1071978771065159878) (lf 139650057355316) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 17114783927) (lf 1130534363923857512) (lf 17114783927) (lf 17114783927))) (node (node (lf 118209782145171) (lf 1144003926154002462) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076626847213796245654) (lf 6715326497336932417564) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1761481) (lf 1130480481410842632) (lf 1761481) (lf 1761481)) (node (lf 3178761) (lf 8560172030501967134728) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630683653) (lf 3211601) (lf 127553416003606) (lf 4630683653)) (node (lf 3288653861) (lf 116553870311459) (lf 3288653861) (lf 3288653861)) (node (lf 17114325175) (lf 7896071241543333707806) (lf 17114325175) (lf 17114325175)) (node (lf 1990851) (lf 1130511268676403222) (lf 1990851) (lf 1990851))) (node (node (lf 86321394720907) (lf 3539325) (lf 129755526299716) (lf 86321394720907)) (node (lf 61026184060943) (lf 6420241635954756255760) (lf 61026184060943) (lf 61026184060943)) (node (lf 57729796874309) (lf 8265006131814288850990) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826438324271) (lf 828759092217905179) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 936828446616682632) (lf 548888) (lf 8560226100085774745656) (lf 936828446616682632)) (node (lf 64324987412501) (lf 864785690750451736) (lf 64324987412501) (lf 64324987412501)) (node (lf 5839167571) (lf 8265105215404137693238) (lf 5839167571) (lf 5839167571)) (node (lf 2105589) (lf 6124985639985762959368) (lf 2105589) (lf 2105589))) (node (node (lf 1261038683667218452) (lf 1144021519279570988) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 12416639157) (lf 7895990175650529263644) (lf 12416639157) (lf 12416639157)) (node (lf 1827027) (lf 1130512367248523272) (lf 1827027) (lf 1827027)) (node (lf 3490073) (lf 6789077436038792790028) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4764803079) (lf 3375457) (lf 8707691947592964833302) (lf 4764803079)) (node (lf 3825606665) (lf 1008922875703066708) (lf 3825606665) (lf 3825606665)) (node (lf 9445602264933595545776) (lf 7084333445201925619756) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15906676933) (lf 13154607172) (lf 15906676933) (lf 15906676933))) (node (node (lf 25839664226311) (lf 810737552788455440) (lf 17181769832) (lf 25839664226311)) (node (lf 131403519221903) (lf 7084360451406527102992) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912455598217) (lf 123156980039726) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443662515) (lf 1130511270958104632) (lf 16443662515) (lf 16443662515))) (node (node (lf 29139004465171) (lf 10940022812) (lf 1153049061244076102) (lf 29139004465171)) (node (lf 9002857885867424759972) (lf 900818886352863256) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916693) (lf 9371900858127027437632) (lf 14295916693) (lf 14295916693)) (node (lf 2089087) (lf 101164197019656) (lf 2089087) (lf 2089087))) (node (node (lf 990878240020267148) (lf 900818886352863267) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1548443) (lf 105563585773596) (lf 1548443) (lf 1548443)) (node (lf 8523620447) (lf 792718755963994124) (lf 8523620447) (lf 8523620447)) (node (lf 3326245) (lf 90169483231246) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1122313) (lf 3309929) (lf 129753378816036) (lf 1122313)) (node (lf 59926672416805) (lf 1144037461594194016) (lf 59926672416805) (lf 59926672416805)) (node (lf 42336097181701) (lf 7822284272944942678060) (lf 42336097181701) (lf 42336097181701)) (node (lf 15638257863) (lf 16846340214) (lf 15638257863) (lf 15638257863))) (node (node (lf 96217938911367) (lf 1144021517400522768) (lf 1153022670682914852) (lf 96217938911367)) (node (lf 26941189365777) (lf 109960827043856) (lf 26941189365777) (lf 26941189365777)) (node (lf 59928551661581) (lf 7822320306140008218676) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826975260759) (lf 1130531062973005892) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 7822230220957683957892) (lf 864777994370547742) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104703966975552176150) (lf 954873077803057176) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14430134471) (lf 14227767372) (lf 14430134471) (lf 14430134471)) (node (lf 17248821441) (lf 6789149491433807593480) (lf 17248821441) (lf 17248821441))) (node (node (lf 319523) (lf 878307492667850806) (lf 319523) (lf 319523)) (node (lf 4362575901) (lf 123155772080156) (lf 4362575901) (lf 4362575901)) (node (lf 193520556818512) (lf 16845488142) (lf 193520556818512) (lf 193520556818512)) (node (lf 3326265) (lf 1153003977911222292) (lf 3326265) (lf 3326265)))))))
set_option maxRecDepth 524288 in
private def p33088 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x149a962c6510aa61bca448c8a511214b0e140864f09fe4a9a270c65909c14b062f58614a57f03dc04b44e18ace1382400c8c310020f5a95ec80d0f6d4aee32b869b0d69185e30b849c893711ac24d52b9808a024295bc20723754ad6391839ea567011404752b1808a0252249c47109254abe16392ad893a4aae07387a910514a5e2eb81de903f207c4588069252d4aa615986c4a54f1a5c357527b8cfe11cc26b927aa54b0b648f352a38c6a18dc01552a1870a0fda94fc6750d894a7633a849ca53722c443786249047081c11d478f8f1e208a94cc7111132227e457889ea52f209c91e5295871a08ea389c469006a1222270c47109c11c3e3e187ce84ef09dc1fb461d8e26187438744e180a61382949c68123d513862708492a5230b6c8f3528f888a17e40fb528d8daa1c42945c56702f14a2614e829107ed4a1e8de8826a50b20b494286908b0f161c2c185d0a50b217443f522b88e6133c915528388d2019c25a857725024a0c0ca518388e2460a941c7b510554a0633b8577093d49fe036809487431a1c03884ae873f0e7c1f183a0a4fb010c094924e8f5322943d4527b8b1612ba93cc013001e06a293bc00f03551ed644a87b4a4eb13b404b43678e3a1c7c0d6436386ce0f6c1b151bb80fa46ea939c5e90c29470e22191c2a4e310042058c688363010c047801901a106b60d8801b035949be38f91e8a4db49b4937907d04b242ba937c25d04ca41d2936cf671ebe096c7ac526ba1da421c1a29012a4d33cf47b683451eb1499e102804d0431499621185e124111aee1db83a907662da235bc6bb0c521ada931c0b7241e1ab4145926191761fa644b87e8859f09b4167525f81f600aa92ec43b0731496e0a681aaa4b3189c31486d0a4af170c2905255816e2fc2929c14d02f9494604f8106a49f027c068522787ae489c45951938396464c2e8524d82de491a902c4352409492e2da85b90a3d202e1eb881b101549261be88c70ff722b43fd449588e2198c24a85d70ad60782923c5d703c1471622091c483c707240f15245813e033a921c20904e200aa920c43508b948fe00e8642a47b19ec24ec46b0939226e44a889aa4770cac1fb523980a605e291bc2070d0a190a91ac1550b061532919c5e90a41485e342806f0471209603592168f3f2094457879ea4631554917c8b9109322b4424522d8d9e041c290522b8092124a914c6430ea61b842e852279186200245ac42108991e5645a8795244b2184300448788d2121a24cc46b09311f663ec9223915e2092910d2212446423c11f907ca447095c1259070a44341cc84f82452111487e0368090a43b01ac0388520a43701f429046dd8ea61b7290cc4690c9612fc24346dd8dba174290bc26f0146041a90ac14d02f1035e2fc84450ee9034e069801101ad48269048600a4271d442f887290ee548460e38429031207b28f0c42123c1483e20586ad0eb5483620085dd2417180c904c451240f219c434881683ef072c0fb52038bd6480a902c26f061e0bca901c7510efa480621c877488cf15f40fcc7970fa106062de85b503f105ee0bd80130301119610280470cca0d5c10f409988ce0f6423240978132003c04b51ff80da025a3c4c053091d1e1e00687890f0d47f605080d0a3f7180c8fcc76923ef230442f51a1861e46823dec8ad0f7947d62218776a3e7196424651f18cb61a528f7c207047147ae10391eaa3db081c3458238a3d70e2c11d51e9887e1dc28f3c2070d0208e2170c0a305c2041a8f2c32b0735478e029817ca3c3100422851df829a06ba3bbc7510eed47761038234a3b711c424a51d988e2081402a802aa3af197c246488d915e22323c7c78f1139163e283850d0b1e17428eac66700aa12428e9c85d10451f6e45887da8fbf053c1fb47938f261f7a052c1cf01491b7e16b82d307ed0d461a886650dbe1bea8e4c5110a1e0bca3cec7d70c061e7443547cda3921f328e8c6bd05e508f63a8823d0d0a1a243bb51cf8d1208ea8e6c2070479472e0a681a88f9317543e451c99186217a8e3c17302de00aa8e2c5f7039604140fc51c38ea217d43678774a383081c345823ca37f104c23147a5904222943d251b5839246d2443c8a5110d46f6458881ea3771a2c11d51b990be2136461884ca36f1f0c4304853a2f62182428c86910a51e5e3cb8850a36b104c0f151b38822466a8d8c7f3115a1f123b8c7510ee146be40f88b110f546b63f988ad117146ae13782eea3531eac45e51a7814e1a8c8cd51a581023d728d1c8c111654686208845ca33f0e8c1f582f6a33b082410583f6a33709bc1565199848a42128cbd189089d1e663cc87ad0245465640887c3916e1f0a3d7d18908991e6e3cd87aea32705540fb519188ea11dc2e8518f8a7e15f28c6c32b231709bc20a83f683a707140e95189a2f620428c3c31f055946160f181df082e05f2657c421083e32ba8c1c663092546060708fe090db232c22688198f3a20623c2c78510da18923f6c8970fd91fae46187eaa2ff0534015517d839607e28bdc8b7116945e6407917791861f328bac8c90fab21a43ea48c1918623028b9c0a7055945c6207845ca2df1054154516d9182230c40747c98832078a3d5c79b0f9111563e188b70f5507860e481e088a711541e38452a2d707141ff81d2a2d3071c2f0842303d91a8635083f10ba1) (ReplayFast.packedGroup 6 0x20bc8de87a90fc6018c072852325fe19f442c862903320da411782b30da217d438f843f0ee61d241cf419981d2311c0c48d2e81d306340c58c2c81cb4c745c040639f7a026c07382c7209e21643228659209600ec7f640099fbe488483882e90a4e025c0848985026a41e45198061247a20a441587a90f6a460c03180e501d2002404d8225033215dc39d8fd680c70ba483d923d1056215c41387e108d60184880907d0312062c7e180632616011483b856b2106421c39a928d210928ce5c0857723061cec8424985a20240ca4c1d2ff1661149e174910120f601c497e8097012a042401680490086011497f903300c2149c5198c47130a061c4c1809b1f8528ce030907d20e206140c58fc320ee07fc519809b2205149e030892120e23f0c840806301360b1c3d380e6874310f40fd42e985d241ec1d093031d223faa1d0cfef26424bd2174c3a100de21d4174806f012a010c04b852702850ba61d0806f10ea41ec1748fd4801b0034073504d80924c3a1d0d04d074241ec748930ca09b0e849314fd38b8218523f0c6710cf644221d0d10120f601c41d0887325fa12bc334904d00c2025404b8049008604248798fd301364414163910701ce0ddc3d487e0a20f443c25f9106a20b443425f9104a09b0ba4826532180924c7e0388094a63b15dc39b9084a637104c0f05319886e07ca98bc43d03e54c561968156a627010c049531180de024a931d26320f54c3e32c8490a207440c979498381ca260c006530da0f212cc83b400d8f520032826d04d097e412a985c03b0cde4bcc943849ea42f0b6c90b48818f222202984c5ed03e9018e03181ff20023f0c8198149006e026c3c35307915e050a982c8790d21460e8389075049e41f22b5c56b23054c0e0388872a60317e40fd4e918cb221642914e8f9d1e3a442e8519f8876467a97fc5f703e93fb627d84868c2f185c2434feb9fda12cc7f551038f062072880c06d24fe004c44b47e18fc208ba7ead103221212fc8804fd39faa12fc7e952fd8d0612ba7f7cfef09723fb297acfef097e3faa879d0f5097e43ca979c4fb2431440e25c84b322054bb60a68896a50316fc2e38520a4c741f425c9078a30b02fc01548c38bda45f245bc5d5082e078a458c5d503bd22be29188ad85b6229e34291ee914b17dc222917c912f06ac0d7843d112b17dc8be487791221b1243ac68b095d21ce33f84ae846b01e411a487180f24bd2434c1c92309219e2059262847b081c11e46a18eaa1a8242ec04325e5216e03592ec90b319f434a481b88d64a020f4c1c703d107be0e381ee842307f410841d5838a07520ebc1c503ad12162348484891711a424541f1838e07c20f6c1c703d907ae0e381ea845f07fc117449f88d6127a250c46b09411f5e40d87d68f97206c3e547b190361ec2425c86910cd2036434884a8f7f21a43df4791901a1e423ffc80d0ffd1e8e40687a28f1b21743c6482d90ba20b241dc897107520c644b88308fcb225c3f247ad912e1eb23f9c8ad0fe5201645b88048f1722dc3c54837916e20da403c8c3100d1fde46187f68a8722542a14857912a229a279c8a509e521064528840865322c41944783915e1e0a312c8770c49215643a8624908721cc312483390e218922d9c85b0b65202642c85b2900f21542d9480590ae16ca2a1c8430a8513ce41984f287af20241eb4803900a0f5a3f7c80707ad1e2e40183d686531fbc194400d8f1600323c1c78300191e363c6800c8f231e44006529783924a5a94ec06525390e8623983a0a42f081c90b523588ee48d291ec06924791e262388788830310dc0c051a1886a4682900c7512401475e23891d6a3e711c48f951eb80f247aa97dc68123e10b8603a82e08f9307243e44157839a055a372c7530dc909e610482788edf1d443b747738ea21dca3bac7510ee908de103823683bb07240ee41df8392077a0f2c1c903c908861028220843f081410f421b840a086a10ec2050439123e238848e895f11cc257433584160cd22a6c4770a990866102821883eb072c0fa41fb839607ea0f9c1cb03e54be62068758892311c4248448d88e212321cbc079072d4b1e2fa92c68b231a1c2c8529380f24a4a952c0752549484e21f921281af1d4406b51c180fa47028eac47123a94bde1f583e5073508d61038235034a041a11cc02b0c6a08e297ac207035a03cc11a52f3826a023a978c0eb00550ac6037820705b208e2155c2ab07ba0ac2977c5b90a494bb6097808ea5d704bc04b52e989b211cc2c483a0a5cf16d42dc8520a31b10ec8c642e98092025211dc06f040e485c34282e305d208ea3f1c80d0fc54b9602291ce847708ec971c38307ed4b8602484e324fd4b7e2f891f4a39f01bc04a4397840e0e5c8e752dd8e660262941c37125054b6e2e38592a5b30dc42bb8d2ea5af081c1c68689046d4b56103823b04720e0c36f5295840e4a52969c861108f22dc42352d1a32a112a244c46909114b3e337849ca377081c8dd52cd81fa00aa8ddc38b23754b2e05085d0a52b1a2494a52c98d361ac2963c6cf23e949ee03d927a8abf157c2e8451b8a3617422c8c47300f6164425752918d2e21be3628625111e22c44374893914e225444951fb884a1ede2ef91fa801719cc34b8711114222ac458880d10de1edc312800b0329221645888848a4f4a44291c5230b82)) (q (ReplayFast.packedGroup 6 0xfc4156828304fe26b211cc207047126b60e681cf284d09fe4d6827f1be526b613e82811d290a0e1ef83f1055a3b4c6ef8e89050607340e789ad09fa13fc7668ec508e200ac103862f1d3e124426f82431b61509e4dd89b7005550960e681cf043a0814316802a935f108c22749ad839a073c4d689af00553be677c84fd09f2379277ccded09fe3be2a11d423047e09546d654239d0a09246d55421a842095c1258e84a8433a4c11f8eaca83f04c4083541d84ae37ba13fc27f1bb1506e0c581eaa6731a2c03e9338a8330d5c10d541781760752a0ad1970eb5504e20f8379089e50463fd8812a81f06740d1802aa81b09d4179540b861250260408126a80f10f42f981a503ed50162ee85df1ac5500e21e81a103e550068a891b70c014ffe8a891b70c054ff630281230f631ec443543cb83de0a363e6860085130a341e58288a7f723048bb843127b207bc35e80d90a514b6e2f792db0a51454620480b303a931162ef85e118893eb68a88fad096e455a9fcc0d9028548be378875d245e4fda2c0c5810ba14fde29f8558a7eb1c7c21f93f38bea1dca9f8c733073d4fbe7bc910b04a243da9f6c44305eb1c742f8877285e30bd41f282f0a7d71c7496353e9a712483a9f3c4f10bd214ec0788520a7cb20642d953e3a2da1d9a9b2c26b26c94f863448236a7bf09b417f8866a7bb01d48ee53dba56e148a9dcd3b911714f6621885e70ed14f5e27a80a4a7ab10d4189845ca7a7198410e539582b24e529e8c1510dc31b842a6414f8dc6053a960c40f08c147463be92c08fcf03648e8428790021f9c14353cf8baa4e3a9e6c3c308c10f261e48378a79701e48ee53c98cc2086a9e3c71f0ee51fe63c587f906f14f162099380a48f104c92353c38ef6470a9e0c41308c116c61a487f10fea200440685b10ab14efe19286f127494ef640893bba2f6483a9d9c5d50ef217ac9d953b990921562076c4f501d94976118925ca76f1e3442a53b5884a1d9a428c4070de21d622bec8510af94ece29d8614a75f031c9d753b184de0c4407b86cf08860bca9d7c0c1005503b607680a4a75b0cac1b053ab8dfa060c1cf53a9889a4e9e8c4875aa74b101c8d68758a7471fec3e853a1846e47043658522a73f1a1411b539d8baa07829cdc4192735151e2a38156a73717549ae53998cc2087a9cbc40d0d461d6a9b8c411061e4dc29cac6e706c14e4e112837aa72303240ee538f8a7649ca9c6c15906c54e2e03a802a8c7318ac31c5389917a4e1e42585fca70b1dfc1e18098a7071dec2315261a4c20a1a3f7c325044a1fbc3f682caa70310cc1e08460a6cf11049b3537f88621d9c9bed17503dd4dee0b181d2a35b46b41a453798d7a32dc06c9204a6ef10e43be8462a6eb05d40f0537386264dc621a8462a6df10d4179536d8baa4c6a9b5c7070ecd4da61928800a6c34d8428041d782d6075a9b3c0f311854d9611182eea6c74d6c0dd536190761f1a428c85111914d7e45d883b0a054d7606481e2a6b71f0c3dd46398c721ac29acc433077a45c29abc05104314d560c186fd07394d4e32d821aa6a317548da534f8baa078a9a6c7ad0fa54d2e21d92e305ed4d2632d9347808e0872981c4db260545fe039917e829f053c19a508180ea42029a2c5f303ed4d0e2f587728ca3154c32848a780ea229a9a0c04d04394cfe22b83f6a657199c995533d8be645f299dc00f043d4ce6333805524c54cde8f7918d10450d6e028866506b6087a99ac84f0af14cce027848ea663199c02a91da8d3f1a7c13c532f8ba205442a6531d85b24c72996c58b099a21d2995c05509251616283857f8b0a15fc2e853298ace1e222b5c0530ad5146e28b851aa64f0d5410f53258caa121a7f6c6551fd94c8e33f8694a6430cac1ce531d82660c6a986c07d25a94c2e14b92d50c4e087c10e834b051e1b7c1fb838923b90a5e14b835304311e7e14783f680b3016494e879f01110a861a982a0a60f0d0c0da8b5aa5eb212440452f38cca087a978c32b08760e72955c62704394a3620a919aa50f196c10e42a185420862931c82323de087c8c6821ca433199c10f51e387ca0ab28e6c4eb0d29460e333821ca21f0a6410e510d80da023a884c0470431441e26c8094a20b01bc04751038bee07da880c7f906f943ce2da851ea1030bac34291cc9fbf0534978925a914f0bac453483f8056066c0834563887a0e722afc5630abd00260048fde8c2f00ec27d8616907b180440288608c2f14d441f883d237a488c30b507780ca4a7415f92aaa09f05348f1504b86560d727f7c68923dd3fae43d86909d2322447484fd78b8a173c2904fd5a50e4a72748c2bf0d8900267488065001212c427684e320fa41dc337864b1f874a1424e4fbd8c621ac2748d07909b20022623d1af0d211e9621b8462817b193c04d803b050202f43d28486985b10dc44a4b8189f24862598c527243128ce21f83f6930b116c18f49838f8645aa415c3dd03c51f8632386908f6b018c27d85279042210429a42e98bf61e02072c5f922f90026004806f012e02540218875260d018e01d92f280133f7c838800922020ba40319033247a20bc3f1867b00ca149c97f819906d20392328c6510911149e5c089830322039611782bb20e50026004930320f1018e838910105d20024981907900ca41ec04b8135021219ec91e88271052) (ReplayFast.packedGroup 6 0x47bc1598e551bb2046c35e8565040e3c0c11186d31dea381c33780651bed1b4e0e781cd1116081c369802b1caa1a844538dd9023613ec0a188e88da7395413e827f111615941038f030d423b746ec811b0f6a1b4a6f6ce5504fa222c2b28207039a073c239802b008e37a612b8e4c8da7011c6f6427d84fe222c2b282071e061a8476e88a71caa37641f881cd07be073c77e84fb1fae11cc0158047008a0a9c7498e2504fa1b4a6ecc6a104fe376476e8dee9bb3395444586a1114e159410385cf039a17140e78dd9008e378e01584730a41376612b8dd88d4337e42b2888b040e39540e681cf0d423c546f184730056011c598c25720f51a862b2888b040e173c0e685c5039e1a840238de88d4339542b2888b1bf22cc41038f0307e20f7c1f382a71bc647b41798e8f1bda03dc3504ded9dfa095c7464de980563796239851e966309ec7538ded040e3c0c6f28b31097e37bc13e8e929663081c7818de5039a073c74d8de908e600ac0168e8f023609f427d8b311d253a3ea0e8dd89bf3173c2b2888b07e217141f3868123de0bcc6fc851e9bdb37b413e907a9bcb3bac6f24df989b64afa517c167245d222e2b28e5504fe28bc6fc8de32842195c44584db0d2937e677c8df91e3937a62e785c50b7a172c6f4827d1d1d3c7628e8e649e0707340e78471009200aa77cce5507e20f7c51782a704fe173c2e29421257614926fcc497145e39546f1942104fe1a6c1ef83f1145e0a9c6fc4eeb84fa3a32517ce69039e07341028565008e00ac7758e551bae073c0e68205008e00ac8ec8e5f09f612cc5178e51049613b47364eeb88e63992753c04728493a6e24b8de2806707340e7803323b23a6a703cf031c0e229c7534edd8cae4b22769c74d1b691d0e32b83ed0b961a6c32187430e721b9274cce550492097c3a68ea29ba3097c77245658aca39b474c87471ba13ad632b8fbd0d293a6e01780351bc93a6672a825f0e9a396274ace5f096e399273bc5cf0b8a14a2715c25504be3a2a711c539020d38761ef83ed26a6509402883609c0b0efc1b04df98cae1aca019c033005e37626fbc09b255937ce33086b08acb39541318da689bb13742b2848c9bc7173c2e2851e9bb7026c08690769bab017c24f4dc1839a072402881789b7b1a6c91b4db9848a3a2202ec1cd0396162c0d5405b80be017402d8ec91d3e46ec71d4d9d84ca097476093271d11323632f84dd092126ae0e681cf2545222e2e785c5111319f433f851e84ff09fc72a46a1823613ec563427f84fe39ca141c3bf104509fe1ef83f1055a0a0c3508da704fe012472f82811d291e4e73284b51cd91b4e0248047008a1b4c0e48bb31682058c0b28c6b0df23232369c1c917660f7c2de83ed0b960d942b68c6b02d6323213fcd9d0092011c022827f1bb2095c6f786d30e7a37e2369cdd51bb237941ef85bd07da172c6fb83650ada222a350cdd70d420a0c3698793111226ac13185151c1926ae13189ab1dfa0154636c2551d2526ae08b84b70179222628782631e151e4e3698117050201fc1ef83f1055a1e4c0a38ac68f2713f41318f148da70954369807f28460a0414183df07e20ab40e685bd0b96073c8ec80510cb6097c3c994190ada09247538e1d1d6a13fc2a98c8c8f27092475146d384be1a8433e811707be0fc415681cd039e229c41186d323b24d4c97d83bf0962381476e80bd89fe02f2369c74d1d151a861418015002e0f7c1f882ad0b9e17141f385bd07da172c3508ddb05de1e4c12a826304be26ac3698e991e3a222477549ab87da172c6ec8def1bc6222632d8681252a36f2369c5bd0b9e0a0c2e285cb0d420fc41f38ddb05de1e4c12a826304be31b4179802d002a005c1ef82ad022e1b4c44484ff1be5222614080f7158d1b4e3698efd0c9e4b0c27f84b7110722248e984868da719d423582810d2e1a046dc8e8b1dba196c32792c309fe190c44189ab0da61e126dcc68107da172c94992951b72196c6dec64328321b926dcc5c5092e172c2c98e8d1c6a3a6c27f8577191d31b600a801707da172c02a8e931b723a2a3c9c3f107ce376c17785bd0b8a173c2e586a10506005400b83ed0f2631b423c8ed304ae094c6e28db51b731a0432c92950c861d0c3724c6d8f26367414083df07e20ab41f38ddb05e639dc34b82b31b724b0c27f8883111a03dc563929f1b791e4e1f883e71bb60bcc07b8283009239dc3c98ed304ae49d477e479387e20f9c6ed8283008e09fc2de85cf008a1a5c17782b3005a0f7c15685c50b961e4c6ec92c309fe220c563888d02361b1483d867523923a3a3c9c25704a61e4c27f92751bdd222e2a9834518d91e4e327869703922ecc35788831112222c44691d30f261b1424582110cd219cc0b588231c460e347154dbd87e20f9c6ce8dbd023647246e04ed39da601540248daa9da736e40238e8c9be73bd42888ef89bb7376c6f98ed31b56508c13191ef0d023a4a769cdf31bb6508c12a825723de1a046e24ecd8bc20f2a6f9cdf31bad3b160e781cb283d37ce14183df07e20ab46ed827f009237cc74a8e8c9be7012412b823f192613fc77e91e71d4d376e0e781cd23b20a0c02383df07e20ab46f98d9d0492376c8f7868104c637ba6f9c2811be63a5627f8c929be736e41248ea723de1a041318efc935b16241ce428387be0fc4156942507be))) (q (q (ReplayFast.packedGroup 6 0x1114980437f87020f3c1bf46c38d2e1b0a3d0c4d51df11e1e33082a304391d0e03691de8da712c434a4621801e010c13f45cf8cae1ac22e5c01f247d039e3a4845c81131f6424e405b8c96121a019c8530eb500be73980330da63b8c3da805b054a09fc03e86d31dc6016c152827f0f6a01d4017405b80b63b3c12e8e8880b7098c636402f9dc6173c2e285290d361b4c1f685cb0f6a1a143a191eb00b6098c12a8f0b1c1a3904749846b00be044433082a504fe37bc00f800f005e026c91b821f06aa0d5c71286e50366052496b82b301ce1e9c3d4878710521e843108f0301123bf42b2c4b123a9016e36987431c0e38ec7648ecf00b609743378e89093a1984152882f04fe15946ef87a3001e00bc0448d9d036638823a1c74304ca098c76047439ba23b3a369c6572592222c152827f04fa369c369874300ea01f473b46d38e7236ac13e888b054a369c13f80790e861b4c13f807b0b9e171403985289b5b0efc0d64dab9b5609f46d386811d3136ae44582a504fe003c32b821f04fa369c6d587490da60efc74783f107ce01d417982369b57195c44582a504fe003c10f801f04fa369c10283f107ce0fb42e5839d0e8601d411b82f30d36190c37a86e48e8736ac3a18e9e9b5709241268ec0854b0134152488b84fa222c6d88dab04fa094c769488b91163a2471587491d39222e12c82551d821d2476d44d389a61492019c0331ce5197603a865c89af0974726403384fa0f7c1f680331bb2135c33091af0536014410d83610e8226ac762888a9357375c6e28dad049e36d2445c5cf0066135c8d7800f0b8a3baa26bcdd9006609f42e785c51bee3b144458db51b72135c6e2488b806609f46ec8df71d8a173c2e2888b09ae38d2445c03304fa37646fb8ec50b9e17144d584d79116135c2904df79d1636ac6d682411b693766019827d1bee1d346ec4df785361ada6ecc5cf0b8a37647628eeb0b8a173c90d8dd89663014c5984dd99bee37646e240339d5a14e47518ee31d5a04e471b8661235e0a6c02880330e9a1d0470e403384360cdc0e781cd23b200cc72f8e6d1c36094413284c31ca2396494a94191cfa39ec36a86510f1f1e3c9624e379c6e3b8a751cee3001e46bc7534e379c6e1d347514ee384fa369a756c27d1b4e3a9c33091af0536014410d832107860f7c1f683610e82378e72c82651cd9375e6eb8de29d4f38dc3a684e71d47222c745ce8b04b209347424e8b9d46090c7454e379c9a09747364e359dca097474549ab84ca26aa6fbcdf71d5a090c7494df784a209747424de39dca09447514dd99b5a09146d54dd784ca09347564db984b609946d549ab9b8a0964749488b8d02197a32ec1cf03960b6408342a58cc20a9410e427d911609f434084ed0cbd09f6728827d1cb2091c120865c911709f472c8e6d04b6098432ece4d09be395213ec5cf0b8a09f432e89ab00d601bc038806d1c6e38ec125888a9357197413e827f008602544d58dd709da36e48f58e351c76095c7204dd7854a3a9a445ce410da614a232ec4df04fa07340e58e3100da06a41c58e4d0e9a378a26fc047235d09f613e800f005a01240238043008a09fc26f86290c621adc13d8dd71c9a397c32a865d1cd213ec44582110fba474c992806309621a54736488b9c360d143a28e7a89bf137c35b465d827647b226fc27d001e010c13f804709be1974445845b26e247bc04b8e4d09da378a445c0970962003c021827f063e0acc6eb84d909da13a47328e6d1dc639a4033866f1bfa043c6fb44df84fa003c021827f062a0c4426f865d8c4e1ac226fc27d008a011c007818307be0fb48f786b10cba0d94445427d84fa376426f86b09faf05e41b244df839a073c26f4dd9839a073c31d863d005509f6038827d10b637647eb4de39ca20914736427d9bb248749178dd9012a023c13e81291bc613b46dc4de38b9e07342e281cf040e378a90ec5cf0b8a48726dcd4211d9e36e474f522f9bb2173c2e28661235e0874152921d04fd37668f68137027609fc037874d1bb147b62748096a35f0a6c9e950778e9a0d8278ec8590a51137633184dc9e2b0fc41ef81c9039e033c069804d05513c0e25b849c9df304dc9894ef5839a073c103807d00553bae45685249dc7173c2e281cf0396041c16f851e9d8b0b6403a88ad1d893b762f381ee9d8b173c2e28ded0a3d3aee34891af00c53a6e206875a9d1f3b6c1248eba9d1b45e42274e079d9e12f47644df9813619d403292ae9bdb01f48f64de99022112a6ecce551cda092c7284b31839a0724945488b87ce0fb41e2873b07451ed63da8e9f04c63ab23dac24904a23b3a3a1c25f1d451b4e00e801f0cfa1d0a350c80110bd197e32b86948acb09fc72a8dd7021a045c6fe806b1b4d137e316862f00550a0e32f804909be124213fc6a11caa09fc1028207284109fe2b2827f008e1b4c6f48e5484ff1b4c72a81cf039a00ac12582610c5a26ac13f83f107be1ed4153821f1cb20a0c72847938f26397a3dac63b0c5a1ad2369ce6d0d4309f42b2827f0b9e0fc42e283e70cae13ac34a867d0d0219fc1778ec50a5109f613f86a104fa1b4c76e8f148da71594445827d0d421a1472a827f10461b4c3308047043e09841df8ee28da709f45988e5484fb159444582071e0609f46f686d3097212fc77a46d39bda09f444586a10d0a) (ReplayFast.packedGroup 6 0x461ca3ec75f0f02523aa3dc1d325f24c060ac930085930b241ea8378a3eb01141ae51d9a94a06ba8c3cd99230e4ab46cc91870ea2110c8ec832b231a51ec2e2871f23ea0b6c1cd51d9a30e4714a1794a3101e20448bb87c323b151060408f5ea3b350bca3e5187a30e042418f874b214d461e084949f23b20c7ca2083ff230d5296196814d06b9528e229845107fe2c8c1d78bd4a9430cb41af549f82120c7c6cc94410bf211148be949f06561c7c98b88a70735527e1ff941f230f11448c38810a93b10043ac47658e521dda2d7c5af0ecd0dee1bd8764a9370cac8c6843b0eaa48baa4cc415243a0d72a4bd44b0f4d52560ac81d2a9271bf496340e5888a17e4072549187fe1e9aa47c109253d523695d88caa917128c29154899d12521e8ba81eca6ab3a249aa81eca90b1f0c185948390221142a40c20b286951d621294748fcf4f643f38edca8f7395ca3d547fa3521ea2946d17b0f861ea43ad80a70d464a32a3ec6cf08024b7c62d9455247e36521cbc6cf072d51ee72a918ca30f45ec3e184151cf61ea43ad83eb230d51e63aa827307ed51de20a82150dee0d7aa0dc5e7283551d645988bf28e738d495d547180d6024aa37cc9d22a22ffaa36cc5b01c2337a8c3c0a70d46461aa35d44b03a551a610a86f706c5519e38f93168f331e643e9525f8202497aa32c3ad08955136a26844aa8c70c8c400437b87aa0b0c1bd52cd885a07ba081c103259951860e6832d231503fe206945903a503e607f80f89fe33fc49ee9114a8bf0ec4a2d52af81c210b495753a1a7ba4e82a2ecfe327ba422aa2dc225211551668d492f8a8af1fa43e3545597aa1e9c69b545382da05c4015544da2f207a2a25d19508a151268bc8450a88f45e40f7543387d60f6c0f1942b0032027c41182f6a6bb064481c51d98842108c60b476ba81e07da11ed447286636643b5823c8e3706bc0fb423da3b21c7c38d876d063e4d72072c23d00ea03929aec2372891476698b876d19be316c21091e101c2203c8bb81ef0bca167c6ca476d860a337a3b5cd991a3650cca23944b0eda1dac35e944d063a514c9ae91d9044651228eccc9d19be108413691e123b20b2aa26c76d0ed61d44a26545386560e741cd94518d0a513e03c91eea89b105435e8cdf060a10848f0880f10221faca26831f273e5122a26c32b073639ec1118bff0596072413583f6a8970c7c18690a6a893337c6a28225075a4452a23cd99288b470c39992c697272e4c0c88b34a8870fac1ee835e81f303e40154d3f83ee464c0d746e596de34fc0c58c34865f0cbc372544196460ee484c478f8f1e19423dfc7bf102d50fe6a283af172d50f653c8a7d0c8550ee3738758a87303640925437861a11421cbc443262e09bc0828e2b072e0bda96fc71d25bd50d6196802a9117102c4459150a82b1004a179414a6031b9c1b247278e4e4c023cdc79b102d50ce9518d98a8570784a1581e2a8632c8c9088ba4a85f108c20f8c34a85b0134943541f8842507aa15c04b01a150a60f181e10096493aa13d19508a550961859292a84732fc1818fe1197e349c9ee9421844a0c0c844541f883e32d2a0ec1191f89506e07081eea83348741b2541787ee467413986429bcb11d46f253d39d1a48429cad17908951e7e20a834b0f3d4e2e01081aea6ff03640c181f2a5474a8c6b253759eba42249b5c06f23b94a8e3a5830d25454d761858c9ca65b084c155532586960fda98bc5f9088a1dda989c6f31136210a986c30523c14c0639286429d27175c74952c98e3e4b1a95fc41f232d4aee40c844ea55f17940f752ada58e1cd48e152a3a3864a7e18f90a6a52710049078867117e0f4440c8450a51710f41fb5275861a114a887c04d221d3b0620b8ec0a47f06442f281eca46f0ee4229522f8c8647b4119839aa43b0fac157521ba31a0c7a8fbc2ab055e09bc18f51ed8e321c8432151d98fd6203a2b1c32b0ac5460e20b81e0a09b17bc2924fed816e502a785c30d0895185e25986169e071004a0a4efd8d164c32702c6f91c093bd6331848c9dd710dc6eb4ee58cd61f8202fc05f1e0528be2038a2e9dc71794a0d40bd821a02f276dc5e726fd3b4e202937a807300e47f6454388de150a194c203065113ce23684f29d9f1024a0b4e898bce3a22720c42b1c8131b62fa8c6c8f4301c43d0405d80f60172328c03f0ca13b26036925a9d8b10649ae4ec18bae4dd2150c04d05413ab603d932c9037019c40d4ea7886e230a751c675057e1a5c3624e2b8bee38aa74fc4731de93a7602a918289cb1394826487580fa21d274cc44f232a505a749c1e103c6027c8e34e8f82e60792702c32b02ea3812745c5e7116622fc8bb88c1103207bc9ec82bf23c13a2621887669cf710343e1917b03a64e5497c4e7782ca393620681d29c83178c9b54e3b8bd610fc3b94e3787fa0c2c2254e358bce45dc46081ed06e21d9a715c441020a07ea712c5df0c01388642f86009c3b06248b44e0d8e3e0e72703c5dd0c0137de0d2931688cf119c0f64def875a114a6efc1ef269a04926ecc5e5031607b26ebc31508c537462fb8dc581ea45f26dcc6011b6b47dc3b34db18bf211143b94daba40e180a6cec2ef05e6027c9c54c6d8d961c6c3b7488b8f9622fc3ad47d98e3a1dba3dac6c70c851ea620681d48f4f02d40ea47a39992353c1828afe8703)) (q (ReplayFast.packedGroup 6 0x3dce7bf8f7304b63e02a5fc7c1085e45dca0d54bd8fd20a12114c2291ebe422c12890aea977060c0df54b98bf24642a57d195089d52b629e90d8a6b74d6c0e154a9a4a2003c922548f861a3592a44d2b70a51521e443887ca8f70ffca2ec16503a551068bc941aa847091484546cd8d9a208c1764fdb882a0d2c7ed542182ca4fda9bac4150426523a946c017005205e28fac43708c1469634286d0a2eb179c218832b07361f7437e81832911134e1818cde8113134c294403781860292016c037005a022421a8d649cab10343d349ab84be098c12491208e2f39543e84549a4be4bfa044c0371aca0f0c016843322ea022421b936b13550cbe2a487170dea0cba044c02d086e10cc22b9175046e4f749b58681011145d60168437086652a2233c53f08cd00b601b802d1ac9428e36782f69ff310c42f3948727b13fd684b836f216d3e9625a8fa4805b0f0c0164f8d88625102778cf851f1a092c7da4825881a4a32016d1a100591f761958398805b00dc01687dd078620943ee8ef1077e45d272ac7bd0381209665f83031882038420a81091cae508c72a8fe106560fdc5bc882523493bc601b8ef1197e1f7401683bf2842349a7f9c40d28f501b6036806b03e53fc618182251ef93f6e14a83f69e7317dc79ac1f700e645f2778c3c30fb93b2620a817101960772761c08f186a01140ee4dff916623047204de3a1123f8416390a2986b010c0474c17a4be07ca5aacdfd1b6e09846e34b358b6a16e429449ab844608dc8ee93dd0d0201e44d58cb516aa305c04083b103123d324d5c3031bc6038461a89ab166937f66d98ec304ca3b426f1cf391fe209947f949ab81020ec47c347dd806e00b44d5841508ba32fc08483032132378c19587dd073a1a248f7807528063f840708c408fbb42646f1832b00f247bc340909f04ca1f726f1c223046e4dd43408265213d26ae20a845d197e105422e81090606508484c90891a4e093419583990fbb47d47ae47198fba3e12016c02d07863f6a170cef11e4a09946e9402d9bfe3f6c01689ab082a1184195841528ee0b841ce86890e321cc48f7806f0b9651e432ecde31b4d0b861958415021201e48f382e1295a49b4147946d1bf90b8603c91e70cba0b8408383f70022396c7378265220a36a26ffc02d1356042419594af03960cac20a81a123ea479c936828f07ee36a472d82651cdd0226a368088935700b44d5936b046e1a048ee807927ba4f841118d4528da3cd4764945c9bfb37f46ff83f69d930dc47f349aba2ea00b2044cf3b1ff209947fa402d9fb600b4a5c841508c20cac1cd872307321054398872d01120d8476489aaa97300b4a54cd45021252a45aa8c17010252de1d8818920723d7c93c910ca953515484583b1172d31b63bd846088ab1ea422a811e8f6b17d463687b50ee951561128d4496df17942188e410322521a196c32d04b20934838432d9eb609047ac42298452093c1268f668453423c1328f5a805b072c0168089882a0caca3c839b28ee1c8438c943c805b09ec19b810916de2d5465a808107623d7c8458097220608a411384b123ea01b4196808f293e00b4109804920ea42a42518655042202248555363881a4d8c0e94b6f9fb61054a2a846129522dbc0408f5b1ebe093c3a38f66a95352a45cb54b5869e0fdaa54c081295151567ed841502121184881806d011e2174109804503ba0d8c37394b517aa103497c88bd0f565152a5ac225211641c412d873d211d3f6e084831e9e6b3cd47ec82651fb547d620a806d23ea023aa59d1251f0a096487c54b184b641c2a57c39d0d1247bc03a81f2a95b105488291f5842647d2a55c415042605c41ae54a9844a0ec47bf4dfd8cba37f2a53c32b29471c7c1cd549f80da06baa47c043054d51f621c8460a88309bc17691ab01b21af453f8edc8ee34e7c9f08770a55b211c3dd518b802606ba8bad1dd27ba01e40f94a7fa2ea4f6201bc449006d24d63fb87b8847b1c7c6d84037847a24d43af878128fa00dc1df842508020e94227881122f6203c4609177172e351472092d71b2a316c741844114fa29e413781c9082a462c1a5875b0d460abc06180cb281e38aa49ad47d006e072453f943f291e09a41dc893494ff08f43af8781216d08f653f8109066e08f4a3e8097172e020495687811ee129fea3e803703925104a1f948f231a09a43a88a7ea883042419b823d012e51045cb511d99be351404082251f1a4dac88e547da93e1db4a3e549f8eda042419b823d012e0c7c8d28b96a93711048c5548f877224e2a18c723034a0e72a0ac18906f94c160c181f6902b4e7c40a52d78bce484290dc4fd0eb5461e3c29304974b4b5c9cf91c123ba4f74440c07925b520568e093dd0a451f767bd82451f6900de1868036869b1a8c78a4269865651dc8c68753293502a620f83af089d00de08491870ebe1e047408e83214e486c8c3875f0f023a04a4790a7287e42dc21294a3102a1f94408917b0f86203c8bb8109080250ec8768b9701023dc41a69415006e2f545d285e7286100de35190a7021202047b88097096242dc1378e83082a1ea40e9815b014e00dc05482af041a084c3cf826704d2023c16e81ff00ae43a47728a7b11010d3604b84b11d0609ec19b844123161e7c1a690872026194c01e82110fba474c32890c30092443442d81f2a91f) (q (ReplayFast.packedGroup 6 0x337c2178b97076e2ffc98893630f82060c8bb941b18b654de21b9102a8db10bca0d42c9aa4a0c3c66f842f28361f4c17c946d0fa21fec3f6841105924e046a255358752516aa5bc43b296d54ce1078c9ca9ab10ac2f3818929aa07b222fc43308bd16be192917486f723042d7837aa8831db4212802d1a36337c62d83fb288146b6200875a8ebb46b43ae5531856a0de2914c687245154be0b393f6aa5b1f443fd9414aa5709b4201878a8f4b104c3d25415864a0eaca0a475d880e1d725a2c5ef168a4132a94c3ab0691549e2cf853caa4b1adc8729505aa0a3272a13c3b5284e3b4aa91c7fb06f154868bc935ca86714544525175880a45d4a19551f887e17d4a8b86c70eed547638f8776aa370eac1be55198d460aaa9b4c42726d11fce0b18405038a1fcc1a352a3880a058c9518ed2aa2f17d432187270d961ddaa4ac30f086a1044a4a41db8862076aa8ac33307354bbe2da92eea9f31094a7c551389aa0242a09c3252825525e4658768a8270e9ca0953a5a2ee23043f3537b8de2059c9d24e2b830638aa988c40526f62e5a0cbc1632621064e1ff9496800b065c0028192a35350cc8d48850919710344655511876a52bc76948cb918a232c95dc2e52575117e1e0845ea4930f541919248a2eb05ac8ba550f831a05a2988c4052622074a6a3c41f084a351aa86c729258d542e0c581be9f7705ac7dd550981ae0b7c4524765887e1d9233fc67f0c85200e1ed839c8fe71fcc4015507887e1c7ca7fc77b0ee5538e21f871f0ef64fcaa44d4e30f890b96206948881470b9405152498736088c165416988561c1c9248e4082bf057c0b48790a9d3108c22854c984620bb2a60c65b043d52de8bb88c126aa0fac3f3549584de469c46287cf0fcd4d8e04082d182c64d8a166c2d107a20b32a44c7c322f6074ca1fc34325f15046a08844aa86710140b581d2869f0d3c8a8542390224d7620f844ea34f10343e1917b234d1f9e21887e6a68301140bb53118f8a1f2c3f988bf068e1d6c10686a3055148fe214923ea34f1ea48d3875aa5e7101c9799150a433015490c52f382c64a8e3e291b18fe60d1a8c5c7f30fa1349e8c58ce90766349a8c5c3a9075a33da8bad1b106914416009801b011d3b7602692f29c6f008c00a80ce9c6b508c8574c01809a012c1ae4bf182263d725dbcb9725ae36625bcc867231603425a2c529094614f2145c3fd05151a7634e852894ff003c0bc4a4986c201441af48678032003c068473d885638d43e0469f8bce10c40f644a7886238d2190c043262102862188edc805b53048e294c101424b24016832085ab4d543e0402da982028421d840f077a11843bd840f01420ef4a60843b26b20cac01682d51b3245d462d42d58392042411886df1d8654046d4402d881e02841de94c108760cac0168c5b1b324d5460087c1176e0d82050c10905aa02849518321805a042419094c8869f465471b42d5878602866a282d50142530462d8d65287e4b1c9f5836726ba365216ad4c10142110c2078c6c83b7113c8bc92d681430284016810929fe06c41909098836350fc69383b116f102860508c5a82070ec481c40a1881e530421a846108ba1a7c53f86bd036205c40b680a1069e082c0b68171298200b408481db14fa040a0edc3eb05ee44140ed81e30b6a16e45f841db87d60bdc0ed94330d0249b2050c02d168a53040e482f90212028416a80fd07ee16eca1540a18392042405081e30b6a16e42928bf10a5214f41358275094e219c52440a181a209d405083f70b862fc20d8c02d298204240ee9183036216d42dc934107d62fc492794d9009a1cf49364bf1a9120bda5a2cb4518ed1a7e016810918b635146cc843101a61a7c7e38e350f8251ba5a2c109168a53a4a5b4bb7a92a2fc45db5495881a5252a64d4ff29913e161278f8498031b9ca60843b065600b46cc8c0126aa2edc45992f8aa0b1ab46c4538d8dce4e32a81c7ad281554060408b9697e31f044599151241e2fc2a7fc30d0612320a62ac18d03123152a7ec6bd01b20bc29edd3db05e149760d0925ca9f705c410b8362a9f352343b454f784ea4f5aa7ac209040e0bba9d1d3a306f14df69ec84310bce4df2a79c35d29c2087253fcd451b322e5c62d8a7f25ad53c633086b28def0cac37b86f5245d09de3aa82769803102c19586e72876516445993551801495646092550d7a4f6292ac429038e45dc4608edd24aa0364400826b05e553be0d0819b005553b636694eb80f20bb292ac42b0bce3a241ba81ec9eb30c2464e46cd8d9a0bca648cf671eb609147ac469fa4aa32445db40a381461a7aa74c081168949560599254a9cf0ff422854c1805a337ca6094e704da219c6c454e7805a3272a72c7d129c71ef40df5431887a50c2524ca49149a00aa9a0d4e126820d729aac5e7086245dc4609354a78f10fc9e354e186ba19941b054df8d6e4282a6ec6fd0b25536e21e839aa9b3105c0b88363009a0772945c32b25155106a20822c88cf179423354d78faa0f5aa6ac7d129a71ef40dd54d181020492164c189044a0ec4164534d81024d3408f5457a8ae0a2a116c42508a108ae116822b276d0dee21388c10fee0dec40054cf8ef608f2a66c5f303f5532e8c48450992302d464854c98f02429aa63d18925f1531621b917ca98737b429154c185fe3272a2cd45922a1) (ReplayFast.packedGroup 6 0x1094210841f1971553e1af856b06b955362058758aa9710240ea554988024992019c0330c01551e00c800f01a95516a5781d4aa87177c2f085dd18b15506070938aaa7f108c6ec553d80f2496aa9dc875135545ce73d87a907d645caa9cc2bf01412b3e9078ac4955b2b3c55652cd81c24b32292c5c30b9a14927e2c07b095d1f363e686029f731a2c3214f158bc21f043e1917710c207bc08a8602822f3f1478a8f37022e3ee25f8cded045104465f881111e6e04747f24f879f0e123a6f4c75b22f610946f455338bbe482aa96c627095d4e1e9c388c89b6b36d43014f899f1244c2a92c3e307b20d7aa91d39f280647baa8cd20708a53f2e27f8fcaaa2b05440bc509f885e1eda6fec205213d2d565aa8dfcaa13099485655038b86173428f5241881e4902a80c08303814a2e0e5928aa9ab47bc1144b5596aa097c1318ee69efb514c0f049ab93563df2a65c3ff03a9427e10482a8845b10041164f5d9eba427c1289088a5e7105ca29948125e552f676787cb117e483aa47d0ad21a209947b24663a3aa12343c4866306c53e267c4824d222d2b1e5638af6a8fb3e042475115884a51027c5c5df084a10049044f8780aa445274cc4091d3136e62ef8db89f03105c0b8804f03b93dfe7c58f86935726ac7c0824b04c23dfa7c0c9ab1f02091c7ca546f882e52041b0835f040a514aa2ac73f29b1507620089aea82f10b487853a1980e3b3c5d053478cc24d1a56ac5e1051a07aa567cacf247e2b52992cc01019d04465f88111022a3d92798c0751e6138d671a9074a26700440078106a24317d498b84450b2207da88cc415282d43ee9f48bb09e6317d49d08fef087e1dda392c43f0e4a545278ac111021a3cc213fcf1504fd43d60388fe1808e024a3e6c7cd03d92fc67f08bf1213943c62f0828d03d93dde02394709eeb0d4c9924a338ea20cac5194f739eee43c47ba824504ba3dca878cf7704ca093c7b94f759eea09448784f779eee43d412082591ee543d689082431f293dde87d90f5049a3dda88ac415009e014ca0c4f8b9f163f2c08b8f649f17046c08e8f309f0f4274a0e8f5c9efb3e1c88a911904ca3df27c3d1331f16093c7c3513384a20934899529f895e18cc2a647dd80e601d43ee5073848241ca563cad305fa2b1a568d29f15a150d620b81c923174674a1a83f6a1270afc15d909295a3462c62f830915a14a7e186929ea8831004a65949c982351041868c10a8832ab41808ab298230c0c60853a38bc2108c9c9c6030f9a07ba9c5c42d1d9925b64c5920f12d94c462139392a5e7079401585b702ad0f2e2f0842307954a7e1808307157d131e0418533098d15e62ee8578a40300649c5518b86060bec56247e7918245dc137831108761f9a88ec5d71d890b0621681c705813b0e21e8dd09baf03d4452433587b21dca143cd1b050e470c66f85f524023b0c5c98c5b085a10e43b986fd0d7a0cd46a2911d07520c949c987fd0fda0d1c64e84111bad0d1e17d8346866b4fd414342d583960cd40fd42879a36366416a841300da2c3c5c98c5b26e6071c2188cdf278a3514192828701920c540ee91bf07ca0a9c156805127310a1ea998c9d08060bec1369505050d0b5616a8d1a868f09b416542d585aa3b0c5c98d9917fe316c6a283a9068e2e5a16acd1b05aa1fce1db8b9685ab0b541c9c3c101310b566cc8ec306260c545c98bff18b654cc5cb8cdf193a10c413687f3064610cc1e082d4868f0c940b183470726090ca6a4347864a10140b192d723160d1a1c9c43103120e4a761c06d161d371620687c322f61ea43ad80a72a31349e97987a4972717dc21b8dc487274e8c96b42c1a2ee1fdc40081e905820de216acd9917fe316c68d82d5262101b603681090726523c5c98443253d2e4e1c9806d0212470c2fa831f1a4e1dca371d26726ae07721c9c06d08721b8c2fa877300da0e4c17a8367208e1b965c986e498ab10a4a964335866a0fda5c9cc5517250e4e76183930f4a523c853511da8aa337a1c9c06d088a17e4761875107263cd40fb911d2837111411e82f5035d447620c81c902a6053494481dc8727506c036810922390cd61c98334a83701b4761841323ea0f0c979cdb1082647d422285f903ee0e3c79a88a501ae07243a8833507ee028c94481dd05ea477a761cec3291e4bcc8534d278e76523c016806d21324fd46934fc59f8a3d740858fe0a7e7011c04753638042006c08352f380da042476191c3063d46261058027003a06ac1d14ec380da10e4761873b27e509f613e82ae9d8701b4761841128f94476a84831c866b054c19a46e3a7ea01b219ac6e306693b0e0168b971a360edc7614f59aa061f1a761cf5917fe2e5c68d8c9d28de54cc20692f301661f1c1ea94bc83af10140eb486d90da3902747c401074e21448c488b4976f17dc9824169832205a23b5c5f30ed501b60368d988593471418d406d805a346c03682c9176e0acca478d6514ee29ec62d842507f611444078811118245ec74493d90ce636243ad87590d561a94375886e976f51046b244d38bae10640658e8e85930424a4790a7032f471418f406d972e0edca92841100da09bc21a830f08be3514192842b032e2ffc3d28c5b176e3e340c487d10446548a036d501172e5494208810909a64d8c0368c5b0592117c88e406d886e3dc40368ec2a6c7))))) (q (q (q (ReplayFast.packedGroup 6 0x1a4443c846b09d21d5c34b876304ca001c77647638d2e19dc324869110f211ac6e680078daa001c3c247579dd209946e446c387c20fa422e468789ce39ba2c4c3e107d21622334c4e70eaa1d4c10286870c861b0c334873f1e4919a633b846b05061d443ab86470cd11d5e3a284e705061d5c5aa878f29e20994774475789d228ea361c2050ea61d543218017043e172c33b84e708d60a0c3a88e6f0c9219a43ab87630d861e3e6e494f116a91d8e1418a3b09d21d2c6e947578ea20a0c23586770c9219a43ab82510e960efc4118ebc8cd319a42cf8a3a8eaf139c03f8b550e1b53c473a46c389d20252350c13b012d1a1e27386650cc218b4322867705060f842dd82050d0e3c6c7808f290d2221ec43c91bd2446564c40d929d1c5239147088051029a01cc015809f1bea00ec244854f03c64852343c4e70cca191433b846b05061a5c3438eff1e0a1a4436a887b10f24a6c91181ff146e206c94e8ea909d238fc70491eb289e0b645aa468789ce199437e852b092e0a0c2e187510b921a1c2c986a10c26167c2cc8d791ade35dc3b085fd10c245ec4288d03042a55ca350c1830dfa1d442cf85990b3a1d3c6bc8d6f1aee2e0c1d291eb0ec217f475e8f251e5e218c128855329a51a1e34b86650c5a191433b86fd09ce14ac2358283040a1a1c6cd8f210daa1b0c3b087631e4a184c3a58ee70f1e01443868827253608041018a770eae1a842fe470d8dfa0fa41f7881b253a390c7078073029a496c0d780f923de0e6a361c6d50ea22a0c94d8b9911423c94386874b07623b9a343c6970cee11ac3a8869110f2488c446881b253a001c3c286d51c8e384c03986870dfe35e436184e9056637348f782511d6d1a1e6ba8dd509d23732003c6770d2221e49118007259d19a634b88cd151229cc37f918689cf139c343956d07e619a4099865b10b20fa48f8868105de1a1c72b95590492394a343c65b06ee1a1c32d84970b9a170c275934910b215947bb85288cd3170c24b865b10b219a22b2c3f307c21592343c7471ba50dde3aa86b085071a1c141921909624cac270887685070a0c1bb888f9cce36a425b8e6090ef0f841f786f920ed1a1e3438e6e8fc756346df84b51b751a1e1bb82831cce12f46d44589a9e211722b2c13702760ab2141c56500d6170c1bb85cd0a420ddc25883f307c2025c09b813b1cce162425a8e611d3a0a0c15645898b1239ba334c5cd0a5116262b2806b06ee12c42e685c30cb63c722b2c4b1008e02521bbc3770aca39822b6ceaf04923b4223cc7110d2e21dc451437788e61d543a9820506ee190c25682050ea61d5423983770c861a0c33485c30b7617341fa92291f723c8c25f84c30c9611a425884791b8636bc6e78dcb0a223684163856d03fe53c46e486970d8a223c94d86d51b9a093c3a28db68adb092c6d94479840a11cc1f983ef0b92011c87a821d24fe4ac40ab802b275e03b21bbcf23097e130c25882171b86011c98f42178cca1984325846907d20fbc288821700ae01ec03e80711b4a36bc6e48dcd1b4219c42878dcb0d2e0b1c1bb8dcf0e760e64343437783fe1b541bb8625045f1f8c11742178c4e144433286610c9611a423c83e10b761724257850f2b1e011c028804d042e37246e68da11b96368c2b681e51b3e554c2c4866b0d2e154c27f809b1b4a373c5f68d07147e018436a815f0c49563e04a8da89e47389c737413187e617341f785c9026204dc052802b256249fc0ab4e27840a196c33f46878ea61d44343958e935b4adc4d688748f1f3c8477f8f231c4e1b543c75595806a2e027dcc7550ea611cc7dc40038d4a000c94d5593896a1942389c64b09861c4a33fc7550ea611cc33f524f809a0a64095924eab2313fc24354f18eaa0a6ca78558f8b121caaac6c4bd09863bdaac5cf0d1dfe12dc6e346498c9619247824fe180de3f822bfc60d0afd56263568b02ab0f104c0ee449d80ce15dc2504001896613e4327849d0002121a3c7c3430f1d56161aa9266ab07324412e825120e1560621183fb064a112c160880eaaff3894903935caafb0594a44945caaf7108c2f0920aa9ff205ca59c84b0c0150b60b28e4d258746dc7034653887253fa108c5ed086e07da01ec03d0ca6084276ec4e91df10d5e1ab8edc9ef752cc12682411ef51ce614c942c8e631cc439c90b6910713fc01d8883258555e683a908b04863d7a020c041042155de22281f6a8d71004a3553e3884a178c9f1822caaeb1f0c72653878bbe4e1c9da55739ada1ab4645557186260262ab6d56d2adf021c0408afeaadb2a640428b82aad72c0c3568ac8aad355a457f852d160555a629985311ad9448e5c58b4701762c923f9c7f31a3543de87b8f791f2e09047c150f7a246096412690f6a24743f41219122aacf51c429455658bbe36d2ab1d1a916fd29fe00d8a7e8ed710dc3b5556188660f0422e555f831210a4878470f9c9a1c3c0f6555d9da61c3c6ec550f864a543aaadd2070c094ee642886f12771556603a91e683e310c40f854f7885e36e2a53c3bf294d0c8609a8320a3eb104c8fa4e05882e3812775c4111dd553d607e94f687e30fc401786a307be0ab23f7c4270fdd3676a7a8d9ca7f7179c9fd4fdf80e63f7a41fc073107d555e2968604aa8b0ffcaa2555581ea0512745c4211d1547e62ef91f90c01554e2c58fc4aaa3) (ReplayFast.packedGroup 6 0xa0c0238357090a085c25244d185f21af41f983e905e637b466882bf0e25129617c80710d7a0fcc1f484a509a20bcc6f684d584963aa2268c129011d129617c86a307e60f841568de709fa0a04649448582621af42958283090a189c25284d900e2173487a84af025e41321add1bd06b51296763821789f2085a242c357008e04c423982830eaa1d4c1028643043a121414c8ec709f212946b64485808e087413d864702620a0c2428de709fa3b94a4392a6890b011c10e827b0cd6191c098828309f24a9c442835b90f61f821abc1311dfe13e4141821789b235b2098c007050639ac09886a3042e121426a8f0d1dfe371c32784d10f420d6c1ab44d58cb6389c6df84eb269221642b284d51e21121610b8e6b000e121478685cb0e923c4a2e5c0070c921a4c0038ee1026208143a987550cb6190c00b9287005200942e580071dee097c1268ecb1d564a9488782391c1637ac18884ff021623a2324d1f11dc21a041268eaa890b389c7378217842e39ac0038e6706af143c73c42179cd61a3c1ab8649090a2d54735835706ee12143358649042e099472d42178262191c1418feb1b7604c43238283237a139c6cf8217221d12161bb86490cd604c434b86470506121443d8879237a223472b87450d321a346dd8dcd09ce19446cf86691b451a669548dec8d1b1d148de81310c8e0a0c1288ea91d6e139c3288ddd1c3e19a614c9584890b04c432384848c93001c2688ecb027613a426ac0470d7a17342e1956689a3122472b43579cd60ddc1ab804700e2135404a435786ae098c6dd43579cd60ddc33581310c8e0a0c441864904c6367c1ab8dcd188e0a0c3288da305c2085e26882168c930be43478b548ae30acc15e8ded1b5d0dde0038e668263001c09881f11e1d04c610284731c4e0ddc78d866129e23ee47688eaf0492371c023807109aa04c487a43778e1a0dda244c4d5027643d21bbc3f307d20ddc72b824b1ca50dde8e48dec800f15c43248007092e1d542e687530b861d4410287570912196c33e85cb0c86005c94383770da2148407b88a705be04143348ed51d6209240478dc88cd30fa43a884f914b63e344c544898c9219a427c84fb09123c6c1528df0891312243ab86490cd213ec40f44898c9219a427c84fb050653c478d8df5221e493c3328e1109121622334c7570c92001c24b82830d3219a43438ed11ada13bc03593f302523c943b18df08cd307c478d864f050619a4757868d249e1e3c6f84699800e125c14186c31ada13bc023885b0d311b0e00387570c92125c14186870d86018c41088410ec214d240fc007092e17342e185210d87229c40d881f1d42098c3618dae903f09441258db30d8701ac361481b9bc2092c6ee478f903e139a3b1c6170ec6383c4538eaf048e1d2c77347638cde192c75d47618236395a30bc065021e185a389ce0f1c06092c70046498eaa192477f865b0e261ac478047138e261d5e24b80072a051c4e34c86491dfe196c0038efb0eaa1d4c102867d0c861c4c6f384fd14a91c4e3248eff0cb61d4c3aa867d114e3aa42e5910f1d8e09246dd86c382524fca34cc0070d1b125c343c5cd24ad1926141866f0d0e38242c4882d10fe192476394f10fc23c02324c28304c2098c76f8dbb08ca192434846878cde0a0c3438ec704c2098c1258edf1b763aa4023806b08ca4a543248f070d2221e49118499103615bc71f910d071621c2343c007092e1a1c6dd82511d52229ca814687808e216a2c4c065259d15c60038e6a89cf00ecac8400190f621e48de92230001001e34384e7000e3a0c3998eef04ca093c1308dcf0ae23ae22bac66f00bd15c62748fe10276395a273c0070e7639fa244c6490cde4a12242c2830d21000e32586d50d2221ec8de8713091212140018dc886b7220c6f8400786b61d2c273857106b6001c1f083e90ea215d473c86130f02117433485891d4a09446db4589849e394a2bace790dfa0fa41f78589073a396c1418589049e15d41b88e328aeb1bf42e185c9092e164c697857704c238e490b8e3c89cf15c41ad80070dfa139c24b82830b860fa41f785c91e3e1d2c773868d0b12390c2c9839d25b115c614184e7000e0d6c3b086770ea2184c39f84e90f021d2c2cf85a50c921a4443d88790d8653c43ab875105f214ac1f085bb0ae236645cc8d971b2650b42ba8c030bfa078c43280a702721eb4a048b108ae31d441ad8781000e19dc23585c307d20fbc2b88a771b2a1bfc94d86a51b1115c644f86770dfa14ac23585df0bfa217c43088c122f64f643b483c707a610bc21587590daa1c442b888070d321e144e78a0b132e0c3c1cd931d29891d8678f84e90e961a366e3868d0cd22d52346ceaf049a3b9a334c7550ea20b6c8d24589808e13a493f435b800e19dc27382831e4a3cb4784864b0d2221e49118515259e019470b41f18eaa37ca003c4e70cd2189c34380070cee1bf414181f10c921d3c348887b237a0b847978f092b2638b2170c051264d07c624b84e70cd2189c34380070dfa1af4346867705061d541ad87451e1238b4325803f0d2221ec43c91bd2446121c40d8e490d6201e479584ff1bf63b7417040078d0e19dc29582830b861d44309873f0f021d2c32485890d861a4443c922310364a740038d771af21d842fe885f22ee07c462494c5026614f2003c6770c92)) (q (ReplayFast.packedGroup 6 0x452c2a8915694b7506c0fb4a4da8ba05949ad4a4388e611c4862903d215a434485d90d7201205240da9282946f506cabb49ed8f3a54fa4e7c30729cd2726903844e92d3072c4b449c59d2a369a4dfc44505e926ee21689c4932f17fc4c9d1b71da5200e21f83c10e3e200c22f498b885a55724b7c00724c525a63a894b892ab1bc480749398052005c20c80c9223a05f40ee48f38de2420a474c47b217523360c48ffa911b3a6c8d193d890e3103c438487f865610fc706487da1563d7c25e90ae90f312dc7b348779ebe42a425b90aa8f5f101c3d7885083a746540e9487186560ef41b04859880202a21ccc32b077a10cc1cc4841886e4f32410c473219e191425a90de903f46dc302481b9d063a048c847e19ee2090c84b47a186b625a2196c32d2af11e3e430917b10a11d8e1d6935c8ec310fca5347578a62180a389c5df27691c36460917b0d5e4f644b644858392175424246c3861e46ca357ca5b241e26fa34cc0071d2e3c6c12b8ed48d270d6c4aa468d933a03844ea467d94aa1ab44dd4677886e4cf2334d2d30aad127633b849c8ccb06240c689928c3717d432945cd988e07c21c4c35b12c50b7e220917c80070d6c2e585cd0712169c2e589550baa121431d863508e611d423884770bd217440018e4f2a06148436882eb05be394c11f8e568c1717a46f245cd8392169c4aa45cb88e6186c30585cd1cca12cc2e5460b88e6399c25a86451cdd17362e6860b0b95186e2388e612186397c2e6435b86b612c423984710c8a186c85c90bd097a19247b0461b86b61914258861b096e12d47b38649803e005c04a461b86b612c4239861b218a191486390cf09863d8c239801f002e1d2c85580930276098484d4645896218fe31a862d0d29186e1ad860b0e8e184623984710c2242e425c90bc8c2312cc25f90c68c1711cc23890c30966433a2a8c4c31f4914d62a88e548a4f0804101878a891727144b7877b247e0bd44e4435b8a6a0d6c305848b03a2149c308928d2011184653181651271149e1ad860b0a6a298c8d485270a7228ea305c48b0b970e247348e6b0b9a436229aca3b0b420d6c29a45c986264d62243c40f06560ef473d435b890e0d6c2e488610f8645ec3d484ff1d3517262458604890f122c302835b1476218424385c886b7122c51d835b0b9614e429a8a5511f2395405a87c70f8620ec43085010b5a180a2a8c0b526c113562a8880686b713541ad84710c1618447308e5f2321172e24584d588e242ea245ca3b081a122c26a859f0b4e1694536893914c614fc2e545cd8c1e18248c845cba8ba05942b8c7c51092155a26ac57109a213522b8c57109ab21842cf84d48ae31f0c2e48e771251122e51d848b0ae217262d28a428ae3122c51d848710c2169c2cf8a4d09ab1354300456d884a113a2b2c3b9089d14d631d86350c5a18fca1e452791e600b44f644e789fa42fa26ac5dd14e5134620684a58f8645ec90d87a8891713ec27c8376890f1f0c8bd8e4d0aa64be2242c7510bd646421c4c6131d02184c303860d1d0646421bbd47f1d350d6e23890c286af154c245406380c612fc623428387124b8a10bc4131d2507c632784e6826301540038e9f2671047627191d4822710348cb8e9a800f000c00385a52661001e8ea8003826214ac1bb81131bda01f4242820506ee044c7dc8645000e389c0018131050607c477f8ed1006a13e4243811d0a4d07c6102837702263ee432292b7000e389c001807f02620a0c7309595237a21ec1318b55071a07c476c411380060ddc71381130ada09447294113800e0ddc713800302620a0c10b8eff006a193c27c84871042210429a83771c4e000c09881130232383c9278df0842f000c10b82511d51085e098800700060a0caca91bd10f609441328ea50fc219b439d8eb8800f0ddc7138003042e3c6c00382511d61001e10b837706ae3c9c03e88ad000d0d5e003821702620ddc1ab8eb11bda1af4295835a86af085c1bb8e271e3609440014217a9e2001a0f8c66d0d21001e00383771c4e000c1028ed11daa09443308fb91d41001e1bb8e270006098c0f88f1a800704c42958007040a000c32d8e271dee07c478784f92a061d543a9867d14aa190a001c0071cce000c1ab84a51cea11cc3aa8753040a1984a788fb90c861a0c10b44a5840a1294780866129e23ee426a8ec6894b0a0c33581310c961a4443d91bd00c6081473a82a50cc253c47dc881a86af000c239813105061d541f9875307d2081478d8eff1b8e0a9433094f11be23ee43218ed109f63abc3418f1f05de0af426c8cc480070d5c0014485915a0d6e16c852486af011c0389106842f3acc1258ed68007000c239813105061d543a982051b8e372c6dd868309f2190c3328dcd042e367c1ab87e110f621f48de88410ca2368c1ad8daf049636cc14c926706aa093c6db435b80fa22b44538db31b42045429a43579b8e19c43368daf1b9e01f4456929516a9085e27c864700c620848de888710f61a4430d86710d5e36bc140807d115a36ca001c1310506085c6e38dbb0cd6000c6d983571b3e0d6c031435782621af4295924f0a49000e09882171b7613e42348dc70cd6191c35e86a308e60a0c1f983e907de172417c8571110633446cf84d105de01345aa807723764a546ce874502ae373c6e6835500061bc468642178262) (q (ReplayFast.packedGroup 6 0x148c06c84750a3e17d42ed810714fa3b34300843110c245ec357408980d211cca81863b0c5a1acc04480070cfa1a6474b8f1b1e56116c1f9408980d2170c23a80e7011218fa073c63f09d618ec31686b301ce4a9433e80071d2e37241218eb081cf0f841f480e70b8616ec40d412d802e009409680d087e7096c774410780d211cc23a81070c12184c28f422f87e608ba083c06908e611d4083860d21e511c625c84c51f35041e30586070b4e1924083869308e611c444789692321182e034860a820f4e3c9a88017004a041c9b880d0820f4e3c20981e1039201a4239801f08ea11c4012860b0bd214a429b9191020e28ec95c91f50e9a1f8a471d3d92346483a001c00314f920be29f81672771207e4ba921113b11e8611290348f274e54a9f470d87725462369c81f1da5121606c937c85bf03cc16f406980d2121434644fb89f613e47e6448580d212141c446878ef2185233dc67d21c9191633281be8a430c541b74513884211421b7c41126ed0b7685d8fcb21a501a631a863b0da2144c239847500d217a429080f705ba007c00b85a7012223e451d8a630a5e295216ec6350c5a1b4c2d38a3a845f001c15440698a2618d431d86d10d7a01a43a38a7d045e1e7486c422f91c611cc23a80f70a42176c16e874d2ae101a653e86350c761b4428988e30d7a11cc23a80690f3a03dc29085db045e0b7421a8313237e252c3d0843123f10b763c98a7c845f144c23a84730c7618d436880f70a42176c2e285c314fa18b435888e30d7a007c00b87810e960c4c11782e30e1a1802117c313086a0bb41ee93d480d3191431d86350da2144c159847305ba1e04399874b0d0e2464893916322ae44fc33d8069247a0dbc117882e8d0f18d431d86d114fa18b4358851311c61af4239801f002e11d417582db05c6148434385c50bb617f4386c70d082224ce93182a8923324cc88f862d002e098412d9117123241ea499c62d002e0914125824f20f644c448cc30f04390b76239847122a6456c8b2864b12320b7489449198cde0bac7fb80651f850b7678b8f190c5a005c12782450496450c83d9137043a087c16e879e8c8b29f428989190c8a24cc399874b0a26298c258801f002e49fc9588a42926711cc238915322b612d48b249198a5a29523c9c60110be230454491f927b224e2289c513123224cc29b860d0c6a18b4239847114761e4c8c8896d0d2a1f8a4b6c01f002e02423c9c6350c5a11cc2388793239a25a6239847113891f8e3f1958a926724cc31a863b0da2471453e852b0d7a181438693710e964682499ca7d0a5618d431d86d1238a181442f85130d7a25a454449198a561af429d8a7d0a7224643c08821126525a623984750f6e4fec49cc425130124ce51e91fb1431246631a863b0da21af48e2853b0a5629f448c84110e1a181248cd3730e964f52484c40905020752386c85f0e1a2182482c00707e60f8418782a891c711cc23a85f7020a14823cec8f90a62295238dc41308b91a3609b8a7c8b7b1a3447c41378052007c09b85f9088a16f43bd8a5a8c2303cc45245bd826e17e42398477128228ac2de871d0b3e164c51d81a51422216440b884b2aae29522deca2b026e25a422281cb0ea218d400f8a730bba16f438f860108020e2443085d722f6299c3ad88510cfa27d48c683bf23de47922dec137088a17e4014801f0e3504de014801f11c6241409b81a913fe26742f08941145628444fa879d075e0feca904137826e4fd2245d53f22f226ba09bd2c90052007c09b81ab0e3e18d43a591ef073d04de23b84730e3e17c42c989050b321d1c3a5859f11c6122c4848751087e4b242fd8017005205f448c81830c2217642de81dd072204dc09c89aa923311cc238919103c21e4c34945bd8c7600942de85d907ee24e413c490988ee11cc2f8859303061d442fd847507be161c2ec84190c2214ac302885f10c245dc8bd896d22d228aa308c47308ea148430880d915aa261a308c61108e611c485d90c5096a4342482c7510c6a18b4014801f002e24241ec83df082e241438f83bf10fe47940d592130b321cfc0bc926306c524164848417120a00a400f81a913fe24644dd490586b62412484c909126624644a049338ea218d43168029003e005c21f871f077e21fc8f2832b0356166439f836106be3704931491991c600a400f81a913fe25ec332874b077240e2484c919077e250400f8029035227fc48449198052007c499843f035224644ffc47308ee17c438e859293771994823497b9302557c4ff493385ea007c01481ab10fe24664a089098cca00a400f81ab208d19963328a07031625ea3ced2110f3a108c4ff48e3803e00a43bd843905ea06aca7188e3121225ec332904691c71dec8e194e308720bd448c88e3085226ea48cc93312322fb60c8904691c717843bd843905ea0a343ced2111bb2281a245c99d0bc22fb42fa8d9b2a0e122c6cf88d311c61e74908448b9b361dec5f6899d0bc21e742454d9f97da36762f080e1085a4e4a6cdcbed1b3628aa5f6c52b17d9366e4ce894111f217844f693a314e64fac3464d2f87fe55ea623c4012af5122e21c93f52386122a410c4711042430a5f6c5f508e6007c23a8025245a147a4a5c35b12952d5606b8733262d298e239847114c63eb425a8a83897a3e72536c7470e6e36c2531c47308e2) (ReplayFast.packedGroup 6 0x2bc441bc5310c09208e5c98af08f9b008400d89d88f2b527c009921e8db308445158ea68d5310049d384508d1310846a48397196d19f61ff80b3290a552a281c5df0f2a2142278c26f05da466c33e82a681fb09bc06180fd27ad13262f5877d08721dca23fc4c905f2100421285df05e24f6c411852b0a721a243018d3110be21944359177118220c440c91691d12113c0c1825f04c21abc23f44c985f2100421285df05e201f403c85230a5614e43018d3110be21944359177118220c440c91691d12113c37e825f04c24b6c23fcd410aee13220f5c5e513da062c69487cd0bfe10b4218885f10c232dc6a4917722f61b3c0f580d9240a483c63c447d8bbe2bc4298860310c220dc42f88c122ee17ec5078a0b17d630dc0e3843103da02849ec8e8901b6037452d8183030a036435e86fd0ce631e496d8b45016e128c2788d31100e1404281847f08fa1b6435493b697d7177c298860310c245ec3e18a0d086e17cc72a8bd70cee3cd407d82170ed634f4428920f19d63b2463c41d387fe074c0124ad582b255d23cdc52f010608b43cd8126951345dc8b44a7d8be21dba539c42510430feca8845cf800e395c1178e4f0b9e2082533c5ed1186000c0fb4a63821243645b8853d010213a47b84a5b814251b49bc93d894ab108ca7281ec94870ee424546cb884a36e2233c18b08cd1b1e36586c70c8528f61c5936a85470a5415183f6947719bc32584b50d2128ae04f804b000528668be8a1187b2078a4a5c06b02524ae23d9c631077e0cac319862712950dae38f8e3a8653052c1b583290f660652503c53f0bba15ea1f7c3ef07c2001c1ae86fa8f9b17843e649ff8d0a0b6c14182368007000c8bf42178006085a3b5c0030ed527d60018f7c93b3000ca3749d5800644624e2c003290126ee00192f2933b000c8c54987800650d24c1c00328a5260600194ee92f7000ca8b49758006547a2a4c0030a911bde00186f68f6b000c3da496d8006305a4b4c00324bd03e600180f884d3000c134472780061c9a4b1c0031d25252e001922e928f000c8f649418006503a49cc003238d24ce00193ae9253000c7ef483f800620fa48cc0032485190e00186428057000c01547d98be21f62487c567209d00ce2ef8032920b1cfc1af488f8a7e4ee240dc049091d1d563aa888f1036096c72d48ff874e4d7247ccc710d5a34323aace830e8e39ba2e7c7550b9d076e1d781da91a72fac68291a91ae1223e3a58e82910704d404b482184ae39ba40fc62f0d61206e0038e4e8fc7011490f47e182a2464c1ec81e08fbb108c1ff81d50f863c54a41479d876a122a3abd30d22f251b2386c003087609bc195918d28c2073c1f88c0100561f74a6446af89524b6a34cc3eb07ba0d72349c003018a4612346d0391ebe06cc801467d800619846de467b802649da332d0bf0aa6438231dcf5d0c763d9c124908e8c77098c1258f5a88e70ecc1838452826f0be41d294b6820f0c2ca73406986564d5200bc8491071000e0018017145611cc083813711fe251c186870d00d118d642c862d8a62556a239c107084a11cc46985db88021596712847590d620642b24473861a3e2a034c06908e611d42ed460b9c4a481c01245db8c0218142ed852b0a3d18264c188608b9703cc22082f384de0c44179456d87f615b22dec2f905e515b61da844e8a530f2c93282bf23f10e262f982de820f0e2453e8137020e005c3c088208713172c083c10700050d6e2f5876e820f28ec0348473020e14e49254107826e17ec1c48ec5020d08863258062820f18ec31686b9002e1e0433d402587fe15b200fc0d90441005e0838a7d002e04dc5444017803e2674218810714fa17841ad8025002e0c5403484730c061edc42f9177118207bc0f68e8901b2060c37e920513aa0afc96d8a730aee426a1adc025002e01a4239852b24963b141c4401f9726005e47c83890392005c0838a7d06b6182454485bd13a9005e012841100d218ec31a862d003e005c187826f04721ac4482893286b7041c53e813706b6041c3ce8a7c86b72a240838a7d0bbe250430188650f5a0d6c4b18437004a1044034847308ea17dc29480d90c161174322c74b0f49182e17c94d08ad31eb443285fc805310cc0144477877a479211cc435061e46aa110d0931bc504b606482a681cf177c3ab4025804a0e22044c40928b900a61de9320804b19f431d862d0d6602242098029003e005c012812d01ce0344305958702fa0f0c18d82d9043a023c87b40e78c7618b4359808901ce00a400f8017004a04ec1898139043a08e4ac390f7078605f2096c1070112104c073806908e600a400f801708ea11dcab082210a7a2e4c0d485690a5204b4ac3817d0b520f0c96e85928ad317bc2d442218826039c11085390c150886044841301ce00a400f8017004a04b4ac3817d0786490422e84371c45022620981c90112175c8c8866526363b0407391b5025a04e400b862d044205640838a7d0bb6039c2958029003e2e4c2f788970c06217c43191770f7a15a434695610c891a3649493e9121d19962eb8413004a50aa327c7190486097489646498fc2421a322c81f0cca19148218341206518fe3a390ee8c1701a42398025166a50aa2dec42f133a16f47664609820e1a32275cf7b216d0fce327888281cf01a423984750a3e17dc4ce847300d2)))) (q (q (ReplayFast.packedGroup 6 0x46dc3d446b981e60bb211fc63d0c5e1ae411f86b3214108fe31e862f040e08fc35990908d73081431e862f0d6641fa2a9c91102d62402066c1a90efe03349e785a70d7218bc32082050b461bec2a98911121623cc4954553804e00540bb862f0c821bec48f862f002a00742588087012a124c2a940cd8d7206a43178015003a009c32088d9082605dc2d185a70df6024448f84930aa6033404188d4819b005401180cd004e05dc48888cf120236947dd892a91b3005401385a311b205f49ce46b98d724e6c6f346b98352104435c88eb8c7a18bc10482051c6e237e35882ae91b3009c00a817703521dfc9c0862f003a190410285a30b3a169c37d891f035e124c04882110aa627840d4877f11be233c47688d88d7306a4208863d0c5e0c546f246658e9a32420d4c1a90b46246c4ed862f002a009c32086fb02fa37ac50f41a98c7a18bc00a80270c8208140d485d50cca168c37d817d03c2106435c88eb12aa2564356890b02ce26c24acc92502ce29024aad07f068a4382475d00d201e1bc46d986ad136119960d4808f11be4e6c2d189a30c7a18bc00a80270c821bec0be89e513c6476c35c86ad0cca40320d4c62f002a009c32081770b461bec6df89f10352059c466c16312b106a600e8027201e1bc46e9877906d628dc0d48a01119a263246ac8df11aa23ac0b1895487a3081c00e8027041606aca6d81ae851722ec45f87e910320a2c1e8844c93c3020c93589108aa708147b08f3d24d23db42a989e4923f0054013817d0c5e190437d891f13c228c46f5c16712a9379e2f485d50b3a072400a80270c82168c0be88690a9a07841f0841923fa17426dfcdbf1255023e31b862f011e169c34a4a37803a009c2f68a36811f042400a801d011e081c1028c91ab063244847824320f937761d38ddc9bcb1ac46fe4de3875a275a6f0c9b7241e29426eecdc5284523b647688d52aba10c421488fb06d623826e9c95914e629a26e7c779137d37363838da29b97108c212899e9b93081c105843d034a1c8c1d14dc7884a370e6dd88509b7f24448d48900929b05940b3894c94ab17940c58a549b7b36f46df90250982407a6dfc4b7097640826decf431e8212cc7a249fb87520ecc4fd4dbb917e20642b64daf802a009c105820506be0d7437c81789b5336a46d74db785fe46026d9c9e30de22902479c20f11e536be103820520ea422c11f90989b53081c10290732111369648080b31215368e192951a9b4302dc05a8bba9b3f01cc03d92e69b37366c7a9905b03723ff26cdcd9b1e8a06dc80c4d9b836a06cc7c945698ad204926b8d3a510bd34f6a448e4c98033a340f64a67816a5512344c423060a5124966447f8f9e1f0ca3d428d884a10846a48611196d007e23f8cb7003e34a4180828d1a8a1a245b88c3707721784a7f84528d130a346a2868915e2007c694847f196e10846eb80f51a921e048fc8f8b14c70afc7f4447f851a35143448af1238a30dc2f0801f1a52108c07b8b7107721804435881908a60c1c63c93b11a9211fc8fc4689803e34a4186801f1a520a346a28a63186e34e4949853118f2299c212868894cf0a346a2801f1a521004aad845094c7007c694828d1a8a100429b8d3894b7062c878494b81ea4bfa474c44101e607ca447c6ad0d51208e2f0860088ff1af423f45378a6255ea23ec44114cd0a362d18d3d16e20a3467581670a6d0a362d185a708fa2bc441186130baa0a348c14823803e34a423e882316e22bc42d38d310106168c69e859d1a8217547b890ed0f2a1bc48238ceb0316105c8c18c37269e17b44a581f49047168c69e8b7115e2169c69880830b3a3504373873f0e8a3dc485b949d0f2a22e48238849036a4fda343c5eb0d0d14de2ce85a31a82223c69e447d9a72169c698847d0b4634f223ed39b18f2483c45c88490d5a2dc42ea847b0b3a3504517853f19d6155c0ac918283d74e24428401f96e207ac4118c3708fa16dc2da85d50bae351469c8d3d0bc2180442f886122ee23048bd920f10a231e4675877b078635248d0843114b636e48fc80a1196e43c46ec8af10dfa1af40c18d41062a164c8e0801e88fb07ac23e8d450a6e2bc47628d3918f21dec60b8d488a6f11f46a28c01104630dc5b8847d1a8a17848da80a70c06217c432917711821eb40f58823186e1dec6a48a5b281631e223ec77f03d50a366988d3d1a721e2429788e883d72dc40f58d450baa4f3c57885e90c2a14dc6988083012e3dc20f5ca63104630dc20985e1051a180c42f917708fa2bc49b98d39196e07ac2168d4103de35c43db8d4908720bd26b8c2c7174a425a23ec823186e1784146860310be45dc08492cd196e470c6a484311bb2350423e8d38851b0a345788c018a6234e2146c52b104630dc2f08d390a5a34c41468823186e104c9b98cb7085a34e42f081ef1bb203646a084a325ce3b143008c79277621823d8c7b10249298e4118c370826118421a8cb70132300418a8af101c234e421c8d4905f2298c0538b71269a51b2531d3511a8a14c45314c1788161ab40194c019a7231e45f5c6b713db1ab487248239046283436c8d4513da21848bd8beb1a7a10dc4288ceb07861c6c17c85f722fa3cd406c80fb130634e4ac38531014e4ff236cc4130baa4d3c36c81e097d710dc2098a0d141f17dc505d17d1e6a258a4f6cd391726) (ReplayFast.packedGroup 6 0x199c17040318c7e437401890b500b204c6132825b049e3dbc842811d8706425202cc031216a18fc86e84e31385015633789cb219900c609890a50c7e43748088e7d1cfe047484a89db1ede2794018908500aa199c14b897107f2443c10e90cd00ea01e47e7828f097a3f9c82289ff021606cc02c49e5823a42544ed8f6f0c7e097486e49db8092138c8e7411d8c7e43748cc863f21ba094408e8f6e93af09747b749cb8ce219ac84a90e700fa22b2414d0d70b123f9a098c829210a01544e581311fce01ac27180949397272c7b748298c7e095c86e41318c7e43740988257210904c633380550c7e437473e89cb1ede275c037813112de4334342806521ce475425892cf1bb620a47e78891054a3a8c87149d78c7e43741259094939718fc13190dc80b3016487349c9914e439a4e1c2651edd26f690b90e70cd642d412d908509be438c27184d909d2430486690d70003000451d49b380de011c1fc49a584b642124cfc1f503e616d4508498d8026003c0d7419582920dc40da81948707011c8e7415787160e0c0ab497b839a24cc1f84977a5863b4a2e7c4250bbe525a1f0c31107c2173a3a9c3ff2411045608a822c8def0efc37b43ef8ea60fba151c00705451e761fd879c92e3001c99c4841881e2102401c1cb29350d5e3bd8802807f00fc1ab4551897e154248fc3ab2a1d21fe453891e8f9b004c3e64477886611da32ac3bf10fd162625c858880831954020403d868a00f24b2c01f17ad0dae3bc836a845f0f841174959800e3a5a115c1ff0455250e79a8d3e86f7109c1bd493d879e4922497d20116f11bde21d86f69257475c7c34925882e27d248fc6852a4524561fd9412921710fc4bd479f800e3f6a35cc0070f3d09a61df826887f3001c985434f9d8251f217ac0071ee90bbe2149414820f108c08342b588721dec17a42ab93921802013c9b70d72009a123c20904161d4421c83f6804f091c4db8209040a0be41a78dfd055645bc1fc8419144e27c405382f912be009c2109545038a029c10382050f521f043e588bf25f20cec1a08801056a41c2013c0d512be08144e582ef004e270a35cc2f90d71091e12389b705f2289c35cc4111215091e12389b6890b110c1fb42ef87fe3772123c30d11ea082410282f9025a091c1ff895e848f0be435c899905f20814104812d27620bbc10282f9048e25944d78dc5102104b620c812c848f081c10283ad048e094c1d98a131d0e3a148c689f685df081c17c82ef090a10ec1d68a0c890b25644d742ef840e082417782ed0d7a1212488c0a1057e4f62485c63d0c5e379247dc4af0a4505a6192816891c3466484a410f87fe108c2f08d2f08a2043ca2348cd884a54ca40fc4050f4d1eee4fd8de313b51cbe2ae92348df714c4528455387b20824102834f055e04d41e8c207040a32443a4832c869f18f440f433599221d3419641bb840e08241058e51212e394c99f417f88b6425a0bcc6ef0dd61892013c0270b3205e4103817f0e3e10fc8c4417f93e2257c0bc8dcb07fe05fc1ff83b3089d05e64f8895f07fe10f46e4817902fe06ec37e8335128610944658712866b29cc76992c314e906ee103820b07360e8c1d28183004a250c0d4c1631a7905fe40888170f8645ec4258ed30f5224bc2ee8603243624920bcc43d13e2257c224820704161c7c466839b0746106c1d2818302f220443e1891e82f30ffc102844f08a60f3c17c8dc50f7624f40b192a304aa06ea013c95f004e05e44f28553122245aca1687c313ce204443088590c02275c2f08dc912e105e68d48553125645ac41087c30846107c430898d1402381c6e48a5c804f18bc32086fb004e00540bf80d512be081c10289e914be1bc40b59015202e40c41d9824520361d2481640d58b3a035422481a90ef217ac0bc833507a105e600a8027040a168c0bc834e87a336bc00a8027041608142d187451fad0d8e1b2874506b90d3e39d872f06c503561a78449035203541d28daf082a257c10283d107720c1c48543d1a22a08b4373881115aa0d8a1a7c0d50772250a06ac4490352257c31b8641069e1cac1df8daf082a0f444de80d50176295a1e8c4490352257c10283d081ab36bc20a8015004603547e343d1884a0ffc6d2434f889206a41e8895f069e105422481a911f6250c4708a7491f7109450248e19426063469e820b040a05640b283650df229a21a7c4490352009c00e83d1035e257c1ff89b3069e29146e588fb128626f4470899e91f7113c40788c11c822454245897691c30c1c3c9434f869e10941ff844f101e230472089a50cfa23821a7ca13137a23ec20f834e948b17b422481a912be4d9c0fb955107b228144de8e9914ad28161ff820b040a26c498081d2936711240d483d112be28144d9841f1d3229126d2c9b1271a074a1e8c207077e0f441cf4959901e45dc46089589483081c1028da924421d248534a37874e100495f875894633fd48774a1f8d4646b24f1cdc3079e4dea4f0c32526f526c6a63844e919b072c46649a387fe52bca3d4959814253f49ec4955830615ea35cc2070412110435c494d8bbe1da248fc95f1da624f248dc73b1b6123363a884452339154e4668553125523364a688cd13c92406460880105721da2479c5e1259923b6136922691b308941bc48d591aa26da11fc9b7047e23563568a50919f)) (q (ReplayFast.packedGroup 6 0x4c5c53e81ac87a30f441f98b1b02d62dfa1f9c16302ce2f921e8cbc716be059467f43958d361a72094c1291869005600a8a0e872300544bd4383802a28aa1a9c0150d8d0d2e00a847c864300543d942f7802a282a173c0150db10b8600a870c85af00543494003802a000a10bc015042d0ac600a876a854b005433f42a1802a249214bc01513750a5600a898284fb00544c04279802a242a134c01512e9092e00a85488493005437b4247802a1ed211fc01512d908ee00a896881f3005407c421d802a09a210dc0150e4d086600a8962841700544a34209802a2502103c0151271081600a893283fb005449441f1802a20fa098c0150c8500ae00a802a804f110c21f8236802b04c413d8027002a2902098c015047d03562da81f6819b1c7498b40678ba64e3a02cd3ef00b244ac1218fb280b309741228f8280ab089482b402389f63f2200ac0670c7a18bc10381f10432005418a845908ae1acc46a8e7300b2467200ac06700aa04d4011821b0029008e0f880550432082c00a401d85ba13ec273401580ce01540978319026207c40fe82190c7a18bc10382050d661e0406688d500b2005439f9524802b081c00a8209003a008c17b89870d7a03544be8951111a28b2105c067025e04ec31e86370c5e190410585530622087436887810a4a2754066421d80ce154c10586370c5e19043a889d500ce154c1038205043a1eec3a38e34843b081c10594a28437082410283df04f908663a581f083fb019c8e28dd10aa60c620f8c055040e08140f881bb8376421a0f8c6370c5e13b434a41bba1be091484b41978816483c35692608293193c38c90f904a24442098c2070412110c851411d83120ebca2640bd8a622332047c5e10d1100fe46091770bce00fc0f6407d882a28ca033c8f500ce023c53c406780ce289c47a86fb0c5e18f435882f90412081403e81c90826091c0dd8a850bbe180c430886522f61eb46f0830f055e27440538123085e0b1c3db407d94a2257ca5e89b7082223aa033c2f90892019c62381971331019e37d88f480c7060ca6e405992b23ac41208ee880ab081c10283d10c91011e8bb88c10d3e00fe9d58e88807718ec3a490a71ee2092484b40398802076a018d39f27c21dba008c39507220fda006c205005609d448c92ab23dd000601890c10c7e437400084b1096a12fc26190cd21ae3dbc00890a5001a122447040118c7e437401890c10002130c7b784b5219a01c4258814880030004871801100723dba008c055212a18fc86e8e7d1cfe098c132825d214a42d40089084807300048718055212a00ec31f90dd00624304037803f210a095c12d90a5216a136427490cd21ae21747e780390c2e20747f3922305b24b3c51e8067208900fe00090e300aa4254037803b007e439c31f90dd1cfa39fc26f82a50cc2011c9a390a51f9e087c4b78787052a098434590b5219a1e7c1418ddb26d60b9c7f340558c7e4374128824504963dbc84284df214900fe31f90dd007e429402a909504a209147b784df2109015601f90a50c7e437473e8e7f00fa004490b89d7210900fe31f90dd1cfa39fc131824b04ae09847b79095210a42d402387870475000631f90dd0062430401f90a504c6092c12b82611ede425484290b500023f3c05e83f313923f9a000c03b1cfa39fc150823b21ce000426c90cc800300ec00084e921ad000631f90dd0cd600c400090c0807f00ec01890c10c7e43743258055212a0944122824f1ede421485a804708ca1364274885b21d6433486b8fe709f2162430b88271f9e46f414c9267007e0d548084055807600c4860863f21ba192c02c8055210a09747b7806f10ba13a47e7806321ad016601d807d0062430431f90dd0c9639f402c88ad21ce19ac1fc804d0b9a3f3a03ec63f21ba42d44de89c280b318fc86e8031218239f473f8019001e01d4037807d1fce3dbc8668265216a0a5c08e8299051e3f3c4ff805903e1047614b8219043a0d2c31386290dbe08dc13c8282807700c4860863f21ba192c73e8e7f00763dbc131826504a2097485290b5212a421402a811d21ae0044871869110f646f40f88fcf009a0a6409c886707f10046330829b235e086c008800f06a60d2c96a86df0c6209e414191dc823b04c4866863f21ba098c85280550062430401a864b00c628ec7e7887b023a46f45c090e2826318fc86e8265216a098c852805504ba42141289095006243043258e7d1cfe3bf415080631f9d047631f90dd04ba0a9484240558c7e015486e403b8076433409890950c7e437401890c1023a421412b90a506423f3c97586a103f90476098811c83fb3f9c30b90d6807704c484a806f0c7e437401d90a50293095c04a8047210900ee0989095001b0c846f694f505ae0acc95b868b05623f9c43a806f040e18fc86e92e50b164044822814900c2003485a89ad066200ac02389a4801b0c847e7809b0062430401d84691cfa26cc04b9085021207f400641318262421402382e1263e4332170c031218204c4842863f21ba092c85284df21c60b847e781f1103a488c04b92eb027620a2170c63f21ba092c44190a4826318fc12290dc80b33f54873403180623dbc02c84e521b9016602c803109c63dba018c0310262138486e4131806209742b39331210901660188131216a0164842825d048a3dbc972909480b3) (q (ReplayFast.packedGroup 6 0x13ea280c0ef2805085e237846d038e20f200bc62f0316005c4a4818d129e10f45db40778802085a00bc56f0b52177431780170316063403b86fb08d211bc2368401107a085c2808e5d036a159c70c46fb830625fc4fe843d22051b1e1fd83b5042f11bc23682ab07a620f203bc4130316060c03b81e10bae19fc4c740778316266c0c1818b0df61b1c209818d086e4c640fb80770b6a085c8da8a030256558237dc41302e6012c4c781e3086e0352363c1590306062c0c685dd0d8e4c644c788db1d8225cc30086f790c61b7e3de85aa8d8f060c03b82172a6e263a03bc183003601dc03a86c702fa0e6450146c788d211ac2b390b88c871ab4282462f8b5211ac23785dd0af61e5c43186008b5305ac53d44fb840e4a5a26cc78100d912568cb920e86cb104c21b82f6802f05ac31784fb0d8e25744ca84d9002e16a4478401782d6292c00b85b50b760d9434589ea86cb153c998846908de105c7c084950c8621142ab815906ca07741f183eb017e3cd44c346438ade14043c3401782d611a4237846d1d8a26d43568a2f13d6105c8c181e302b2029c2ab80170a0916a62a7856f02d611a42378501005a1e1c4f5884502ce155a26cc6430ade153c0b5846908d642e47b084d90b51190e27d854f0ade14042f1846908de1e1c32188450dbd1b1e27d86c70a9e15bc28046df8366155a36cc0712a5a48aa368c07125f90e862fb80f5074114060b5846908d6398c2808e5c8d8f1e1c350c85f1c0d19fe21b80d5263515e64208d2689f718bc27d89a102d62a042ee846f08d61a2c2bc8e0713f21bf442f884d0af6060c0c68a15087a18fe1df932089f705ac237846b09f626542ee868b1c0e25cc42f884d0af6060c0c6865512f1140626685a889f713ec6d886fd0d1614042bcc46f08d615e48dc8e0689f71dec345846908de13ec2ab884710c2381c280c16b0a0227aa27dc68b02d611bc235846d09f627744f584010bba180441e885f10d60f4c42688190d4113ee28085dd09f61802280c16b005a375c47844fb88de11ac236885f10d6213440388190af60f4c1e68183031a06d4227865513f907e6112837e82d713ec0b581f90db21dac28089670baa4d4498d80a702b22964234846f08da1bda280c6fb0db2132421c85010e764f02280c96109f71e7c0b584fb0bca140431f818b128918fe0e286428a0317940e286d90da2132227dc99b02d613ec36c8ea70b4e480c363851503f211ac86244fb8ed618fc4a2416b8db21dac234846f0f3e178c28081c50f0e211427d870d0cfe155c2aa81830e0e05640b586e7042225e4438897289f71404218879f0bc61dac0e284fb0f9e37643c3884503a211a4237870d0cfe155c0c181910dfa1b7a280c79f0db214044ab82e7131218bc49345018f3e178c36c876b08d211bc38c81c70a0220d441c884d10921ecc2ea931b02b2155a3d9c6d908de11ac4a48955042114060fc86d908d211b428047198f3e07e436c846908da1e1c41a85018a02029c9a889608df71dfc36c41f98db21dfc2d38a390a5649cc38c81f88dbf1b643b58903122e05ac01489128da31bf433f41f98f3e07e42ea86d10db21ecc52c84c90dfa1b7c33f88e70bca1bea3d9c79f03f21754368852f0db21ecc47e8b93134218bc4a247b38db2132421c86fd11ee37444cd85e50cfd1e7e2ce8a708e3307e42ea86d10db216743cf85e30bce291c4c8852f0e311e7e36c876b0b3a11a4237846d101221242ab879f030608443d9895b1292062c48147b38ed611bc234846d101221242aa86e70aae056436c816502d61ecc33f8707122621c448b47b38b3a24c23cfc76b0b3a1c344ad816512611b460e289570a5e1b423c3c46f08da178c403476b8b46299233fc46f08d619fa2afc6070baa4c6c0e48751240614242af47278baa49ca38ccb9311dd1c362f186428df72e4c4c446f78a02005c2ab46df8a5e294a36cc1f9145114d6234846d0a691b460e281c711ae254c5c989488c8711bc23586428d8f229428e91208d67375c47b46a18af606d4227469d8eaa1742349c81900490d2e20c87c901860784065834a8d1711a423788510de248c20fcc1f90d162a1a33fc4fb266907e60fc85a30cfd07e63bc85d50bd61d442ce8a71278e24fc0fc899b16aa111431b8509128519fe33f89608d17168c3454691891e1234007952c8d1710942d3846908de11b42ce893f14e2299433f85e31b8625844f985d523060d3c0ac8e5d25ea155a33fc93f0cce29922e6c1c708de11b49f2941c83f317942e681f92a7d19be1d789a28cd707dc2ea84190f920e0c0f0466788d211bc2b8c1650ae251ea327c30d0325192e19594308c8713ec427857a8c83483c35688bb1076141231fc46908de05942b88e768c7b1f0c72a46378bda175430a462f8bca071c237846d100a18ba2d9c1c708de11b42d987d703d918be42785cc8c530c140c94617a41e26e22e6c46f08d6062c2bd45ab81020edc0e14589881e48ea1c6c38d05b61dda0fdc0f903f5154e8a38fb5049a44b22a4d17711822442292c0e7236e207a27dc46d08de201227cc851277222f42d594b289d301dc439402385ae20ac052401d803a008a273c5ed04fa07da244d44b03a911f60e487e10ba11196182920a87e747a41f941338a7a04cc59a44598832078a1adc77906b50fe629588cc87e7) (ReplayFast.packedGroup 6 0x4c4a092c79f078610dc092871b05f2365c334808110ca17dc3d6943922f904961e1840f17f60494184886110ca1f0c8bd8e7b0fca1ea47268e9b07d60cac05381590d465264156820d05f2336c6a083b1044a020413343098c06177c6cb41258786103c20681c5061214dc2ef93ff0c06318c4308865109610bc0408e7b0f5a1edc0928323058a0f5a29bcc9b22a202cc7ac4115824e0afc090408f9b2a1a2c047811518ae178429b842308022e549648d410f4f0ebc9e94773883e30ca08ad54318ae14dc6cb8b0d0ee6180442f886b22ee206408a80a08ee70c3462345378d16358208dc0170816217c43088c122f64f64744954d0eb61b54339864d0d4e21ba047cb0d18ae3584200808f19b5043e200830d0a6d04363ee810f021a046c9d1468b9b2a1a2c9e18b0d0d16315c21a877304de0c3c6cb8d710cd11dce5868c570bc232643b9879f8a6236123b9c60310c245ec9078d848ed72feca5e8d848e7b1dec9b84715a34e2182345cc57172a336c2f08b0d0d163612363c4390ef64f32278c32b1cf50cce3e7840d0f861e9c6c242a3a3360a9c278833305451a2e29880e1085a02041818dde8cd3039c6c2430986060c2463145798ef615e2333d3dd23ba01e498c455fa6da17540e487510bd6480c26491d10a12157c9e885d089cf00a4a9e8476813f17549a781e1009610f4273809f1185190e20993828c831f3c3e8878b0ff654c2123c5f5048d18a662a92108c47004c2a642478ee61c54123461f860208b22dec5bd1199186603c81ae8b7b1af42de4617860211422d9c779238516a617e91e08b2f1df48e141798f8222cc4848e9a82bf005c2f3843107f6114440788c10ed21d9c33994410d521bac37792908137005c202845110221f0ca2086a90f52393434b809b02be05e229ac30f07864902271c4312a8a1cf4a65446f87b24d52236c7cf118a3a2434f846b8dfa060c01444698efe4e0210bc4e3262d005e2368a65002e11a449f4017802e103410b8017123a51740b2846a88db005c2d481c508de11b4206859914a629c42ee88070a0b1f0442f88b30f52486c30144e38a3a0e0210bc4e30b52005c237846d038a20f42ee8597042e141429a44e389c6294a2cbc217056a264229ac9a1172623f429a8a5889c7138c29ac0170b5214c429a4217842e16a2282c5a90bbe005c237846d038a20f2271cb9311ed133637c887088d71f1442487b488d3199c00b43e984ea09f21e9c72300510f361ff81910bca30020b9c4210c5105be21b85f30f6619da0b5cdbb235901de3788a36809f17cc2a285d7039207d48be8a1904120fa49654017802e258430b816b14e2013c03b8217120d01de0b788d10bbe17cca03891700ee247421b867706ca07dc496819d0d16244c493853127d21daa03bc42b0bbe11bc235846d107a36e403b8e6306e2162c717416f82de05cc48682b188324e420b9c16f124e177c234846f08d611b490786ad27d222cc45d852b0a5a201c41d8921038e14142518173014e3bcc07a84e3027d05ce4c4817303ba032460b896a82e7105c32089730d16263a0b7c5df02b205cc029816f125a1a2c3eb81c71226241c38c85f301de07d48be81a304120f9416b93d682df175c0b783cc82e70564158892d0bae05bc0b983cd842e241c2f980ef03ea1e7c50c42b188d211ac3eb81c71de6162c4a58906809f29c42ef846908de11ac2368217056220f430083cd10c245ec3ac8e5d1cc613341a791d51c964ca40278e19068a25ca158c3d30d16153c2ef846f08da20f415881590b2e277420b846908d6397473181dd099a4cca2cbc5df077201da1e9c59707a628822cbca710bbe11bc236883d079a00cc1e98a1b0d5a26a42cb911d11c9165e3008865106211a423584c70b2e285a1e9c46f08da177c41e83cd0c0221848bd875910d620641e98db90c46187c30c86c710b24a6437942b188d211bc334860082d7185c4b0801702d629ac49b816b056227ac34587ba85630ac40b58417005a16644788a610b660ee451245b3874a05ac9ea89cd085e2e4c4ca81c70bce16cc0da87d68b9b224c38842b182d60ac44ca85e70c861734512464382d624dc0b582b1132a179c0e3846908de11b43dc880914c21f840b389eb005a23c4ac38a4b014e032440389b5106a190a404d2470f7305ac15889950bce071c237846d02b21f8453088070f7205640e1816b0b2e021c51a47e18bce071c3ebc46f08da4bd43da42b182d617cc15881590fae289421b8365126e07dc53081830f6a4ab40df47d7884a0ac40ac816b0802113c40888470f6a1eee2cc8a608f6b11a42378556856305ac0278a250b322984a038a0908021a2c9ae89eb1022105c016917b03ba23c43ad80c914961ab44da404f8be611a42358677086e561c04f81f70562013c2c590b88f670e0c0fb479f817e08223c3c41f055519062eb911d03be029c320476b921a1ace764823a8c2f258400b816b150e185c3598a6b056a2892359c6b314461dec10b857913211ace15a8a288c2f05ac30b8a7b042e1acc4cd461794a605ac53d82170a621814430886b22f62064986899b13a60e5c30b47198a9606740b69314842f178410b470d81de267a320c46908da25ac320898881df03bc075802a8df7110407c81f2802f005c49f462f8a0210f42eb81f322fa066c2e082d70046)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45dc8bd88f32422330c695821d0b3233ec4288d5e81bb03f403b84310bc215bc1e586011b7247e4070886122f60374aaf8673293a46b436a847881bb1784300886b103221848bd843123f2217c1e580dd0ade002a0f5c4190b6e152c22c81e1019605f207ec59900ee389442f9177118223cc050869f1d124f6406c86fd0d7a07ac07e852b0a6614c429184a31a9507ae712885f11824f6435e8e890ce61bf48bb869f0306028406c8865106221848bd856f03d60b6207ec18300ee07242fd8ec90b3e03f40c492db095602442e680830a7a3d922e6ccbb043a348207ecb4f168a4b6c07e84ab0b720a82263c0712a250b666798b5d19e24b6c251849719de092e23d84c683d7101c42887590eb62ddc6a88a1d0c9a1bac35281890f6905ae29881ea80172304744917722d252748d6941d0daa1934253800a829f35444288cf080ef053c03b8c5d0b3210942ef81c902d6092c2e68c2308021804155863505b1173612581c901ce21ac40c86b30c5a0acc073885f11821c4c435881910c245ec29891fb0ade19cc8d6949d10b21a9437485cc8d670b640734635875e0874617462d984a216410e8c3085b321ac40c8c110459092e21285df07f6213a0b5c4250bbe2ccc298840110f5053e03b8c4281f31e0405ed52721b101de3598077280e02f407c8ec91a1e2d9c31a8cec81f303e41258d0f195a18b498640bd8b32501c2f98419039217ec19b80bd088209bc07c917d0196077422c80510b760a9c1fb82d9003e1e040a783c5146102f6aa880bd1b86364a05ecb5917222dcc1828e8e80ef1acc2cc94070ade01dc764816b238a02f20b5c5fb003e1e041d383c5216d01de35980f900ee03e42cc94070ade092c05ec85302d6329c05e8d0682d710942ef86010d9647e4430886b0ce645ec40c930d02d63292429cb61017a2d2a115c401119905ae20087590eb6216437686e90d4a27043da40778b32501c13d83fb084a177c03b888d147e34cc6658b87074e28dc0b594f90dde1bac115407787f610942ef8853109e01dc5b5488d87f6109429880e7119a21ac18288190ada2d4a427c3b505551ace44686b31d9233e2359c88d19f2092e2f987190d66092c448884e9127024490f806b03e922461f28f35123103e62f9844122fa07dc0ce80f8911b1664a03888396f6007c42e8d5c90f70c3490540bd88020c1405e485390a2214c073486f8b6e078242ec3ab13c1216e38c8ec90496215e11d81a30412215648c8036909f00dc10446b38e321aca422c01b001e05f2421c1b3203920fe118919e89130ffc24443f985f20fe241dc0cb005520e68e28c58848f1114123483582ce06fa419c3bf25e120ae1db81c09053100417289ae8d27218443582e50d25207e72a91b701cd1b1620281d48b9b1734362422b8d821afc11592a68b7b16f43cd481d8f8645ca404c2651f09201e2da94288fc352fc72a47758c6e17b422294330ee91f763bf9370823b04745ca47d7861a1f2e2f3842308021aa4a2084510d561a9440788c1276a4f6433986d50f731b14448879e8f67109420f8d4286131bcc44d878c823b0c243d9808f023a16cc58687bb061a1ee23ddc425084631623dccd850802114440788c10d5251045378d9718ae1a9435593d91d12076c33986d50f6b1c4442b878c8ee7108c3b947b3a38a04721a5c5d5069508ae443879e802f005c1154791802e1e423c1c0170f05002e00b800a8f3f005c419479b802e21523ccc0172535189600b86248f1b005c4214785802e1e122dec0170f190f5e138827c823b0c24586808f023a3614a128c988667106404f411d823a2c346c2817319b5047658683330802315c66d842d01c21d5c1828d9706d604744b24333961a0ccc5fd85d50832078c05385a71b0a336c6cb8d75060a1e6a199c36b0ef22fec22287510bda175431b89430a162292184cb950b7a0c246b042dd886a104413792a12341007600e82dc86132c345fd808f06661dfc3cc8c570612470c6cb4309802e10340e2949508620c243e087cb0f5645dc46088bf25ae3a249ec92f91d3619cc34b864d0daa1c44450929b0402080c1eb4333961a2fec0478cdb0f3e0ccc3cc8c5686670ccca36479f97f6023c6cb85e90f321dfc264950706ce169c5868cdb18ae038404b879f2952361405a8d4103123f023cfcfdd1e76020c0cc47998efe21042d1817b2026058c0b28d108ed74bbc93946db82ca1c3a2dec5bd1ac2023c36d8c568ecf1e6405046db88261dfc9c081ad208e062400f468ba6661e244584669882e027a2dec08f05ce3582047c08f1b29049620c8014811f2c343cf8125011e2c34a128d84811f04940478669020a1104200868b1932365c13785bd23f51a2e1cb8c988cd32c3466d955b261904960928d6089eb109c6d1403789ea00da29bd461231a06ba19ec325262104966ca8125238a023a184d1511caa323a092c08f024a15e45ca85f90ca61bf4a678cdb1a820c243348d170f820c941d587f726210c263bd8840824b023c5ca8437161a049429b841106120cf46cb43098f3e1a2c5fe8d1913260c22345c5df0c0621843e186699a2e3b4c5fd4537961a049421b8c990ed6104c29b833d8f3e0cf229bccdd27be361a19ec5df0c06345c430917b10a200546c64285802e230417f842f04da20043b48767050a080c36d86c1067a) (ReplayFast.packedGroup 6 0x17fa03bc7bd2975015e66088f3188500f630288610f862f7c6ae8e7716f5001601e8afb000a00f42fd822d0179001617493eb0009010630091b71ced001601e8afb0bf61e042cf803d045a17ec29e871d00021d7c002833704f615bc2cc873f0e961d1c31a90d521a242ec36a866d0e16228445491bd0fb620b4020805720f6431487a8bf0807b01dc01e8005066e15bc2fd85990b3e065429e95690c6a1ccc39f874b0e8e181486a90bb000242b486888610daa19b43e1816b11322274911889f23a6015c38890c506e2162c81e416ba58a45ac55440658b3e065201ec59906a617ec01e816b021a0ffc002806527d61e04740821d286e0f2e212841f18710d4e01e816b021a0ffc1a983bb18310d4e0b5803d00cb20443e19491021a313a01ed1c502d60ffc002864b06a6554401e886110d61f0c40c949108a20c14668403d800a192c1a9955102d60ffc032803d08a101961828cd101ce338a01ec16b10221f0c8b5917b06a60014325827b0ade17ec3c081950962128c8678065104e00f4a4e435382d600141e5835310c10f2e2cf95690c090d4e3e194cb22d6029c0ac871d262e22944df832f06a6167c28a9469012e26147bf416b8b3e17ec0b583cb032a1e0403b885f22ee4fac5d388f3178505ae1e5886b10320014325816b12c90f2e03b883717e50eee182851287470ecc93a404d809a491211fc23f16150d0e60f8c3d08f22cba002c5990009019624d923d0932019484b86751fd2420487441958bf6065211fcaab23522b9a0cad569295904460888195096a21e20cad0c709863d8a088d0b9217a12f47b040f984a23dc2002c59f000900f68de87db0ca200f48619331210d001600285fb2ad203e2002c59f0222484c03b874b0e7e1ca4000856f0ebe0da430e88ab0ffe4af40bd823f0bf655a429e9009207a435485681b50686065400283bb00c20f2a11fd2130e8e1ca4000856f0ebe0da430e88a9105a17bc3b287510b16160c2fd95690a7a176473490d1218a17443368519094201947f241118b3e01dc2fd871d000205ecab4853d21b240241e885d902221d1c39f874b047e4354856903d06e24c1a11fd279091e162c90f854a822339a43a888a5262e4a3c28c858681231d44137848480ef166404880770ebe17ec2b7871d27d600042cf853d2ad240f486c873f0e8e1d2c86a90d1215a1b54336870b115220b4127849d211a37b486240918b3e01dc04893eb047e060c2fd87e30b16044429e95690f1243147b290bb0c0a12dc42f8af515122ad211fc59f0bf6078420c853d1b3e162c0ee92e708ca4942048c5990121078620c81e0842f17849c9409180ee02442cf93eb083217ec2c582170a7a077423281e11b3e494497342178122162c03b859f27d617ec0a687e3042e4ccc06e853d2ad201e47b290bb218a436425b874b1075085e0a6858b0b3e4fac2fd821708b214f46cf92e7239644cc1d1817c842f1f8c088c14d27d626fc2228a6d047e06943a5805101ca3dca048c07727d61c742f884190bf6167c29e849f03ba032c2c9821709564944048831f0221164e4378592893f01dc38e859f0be217ec29e9569093e02f47b287470e965424868449fa57212ac03592810b250e8e1df83a280af12d4ac9849f1baa402402b92b11ec920ee18f87a31f111ec61828b56847f215c11f43a3887e1ca420c81c91d9228cc990827104c3069c0cf802a84bf229c1d1422d8a62355a03bc07704be08b42cc84f8845b097c03b82610f6216642b7822c906345ec42744cb884a217ca39886a845b10942ef8e250d9647e442f886110d619cc8bd8819045a10042658033293a213c17c854905560da434b864d0daa0e9438894b7114223743cc47b18b32098412f80771061132e20084250bbe389415587b110d620642654831880210942ef84191c4a1b2c7c58033055621ac37e82f90d460e9440c84cb0f6237dc0d29431073e01d41f5833101ba0ab23d8caed0a062b72265c859074e2a3a130c07704be177c57b859f15ea14b4301886122f616643d8425f8b3e01dc2cc883b15fa2c145858b01080211ec296860510ca21ac418881910a62af493289af04be098426548538c962bcc42c8a9a907707242b7885310f620ec1b4821d111920ee03b883a911b3894430917b084a47e43658673293a3e2c8d686d50d2e1c4460888a31d223b3243dc59f0b3218d403b8af915ea2bdc23d85fb0f02430a429c0770c9620ee4298e2510d6206421284011075192e1df864a90a701dc57d484f95722144557483b889e20261dc83ad15211ed61dc8a988f632be44288ade89f32a6c5858ae702ce2c2c27c8ae687470cac1d1472d884a15b2389c8090aa51ace3d886048c6b3bd4495462d8e7e1d2c1b045cd8e5a1cd41b045b7800e52d22a5cfad0aa22a0c8a54465818611920fdc44103f514ce1d783b519d911e60b384f888cb032c10442d990a23572052c5b90149092e28d859282d70c346f7410f87f6119207ec3fb11fd0376061883a80ef166403b80dd01fa05ac2f081c90bf6043c300885f22ee23cc908824b0a6203e2125ccd3043a34ea087c10f171905ae0f584230bc205ac2f7860110be21944359177106220642cf9169242215b40c18ced1a2a343c68287230496125c2c9416b971a2d9c0b58b9081fb17840e48b7d1ab214c4301885f10c2)) (q (ReplayFast.packedGroup 6 0x12962988a98805f1294017854110161b5c6c5856f1c4a47e46dc886110d619cc8bd88191f1652748d688590c9a1b5434b8711114222143cc92a705fa271a2a0c4a5005e202c2a086f7189e213c42183b521e2060c32a8d0c909f210c1d78d389087313c37b85e1010918260da8608901700bc5c543cd88520f321c6c443071916de1da89e286e310641b842e9880a0ba21acc3590b6d162621985888db310ac40543cb88460f2a363c0050239133e26786d88253103c363406b80d604a241dc30f24810c8621d8320854f46841378435061e0fc420882a6906f0e9cac0428b87fa0a2a418c3ff136120762118c00901706346e642e1882a0b823f1c421083e32c237bc4210846304a017c02f094a167c3f186f68fbf204433046f78a5a2e0c3ef8c491992100437b85291af11bde29686f70b3235ba37bc5e108021e9c6988dc321e21bdc68147e38b3e00bc29684a5170655a407a8df71a620ebc6eb8d79080255fa3efc421084630623edc421084a2b6a146c41f05191b5e210842519a5187e1ff82aa8be3134440845bd8bc24892252cd57005e167c2968d4e88eb058c38742d9881a129443040e39d9a47e406c85f0805f00bc2b782d901c616f436b861f183610942ef840108ea180a36bcb59165610942ef91fb2746180c42f886110d645dc8bd881903da002e030800a8c3f1784301886b10321ffa2dec0e319810db697c86d50f523a6c05c80af0d4a1aac2de40e386da038c30f85df0dad1abe20a8025074a0aa230fc36d01c60b6401787e318b9120e1ff916b036a26ba1b6c61f005e0b64622860310be45dc1b6869f030610bc3db8217058e0364ab286fd0d7a21848bd85fb1aae1e0435792db27d21d542558c85090633e442885991ab9187e16c8d6689073a0499b90968903120c24085bc81c70b640178b7b0ade038c59c85df0c0621ac40c861e85b30b643ef85e10fb6180c435881916ae1ffe1dc941c8fc7178436bc603065321ac40c866081c7108c2f0860310be45dc0f6886b103221848bd93a301c6071c62384010eb2507415b880b0dae0cec19447df805e30643edc7db05b119d621086748fb70c04302920723c10b6616c8cc08def060c32a42d9805e1bdc621842d0bc2180c42f917703da060c2cc86550bc2180c430917b05b233e237bc6f706d91c669078c728def1784301885f22ee2dec9088d2886db00bc62142bf8a72522a15ccba11da6307a115cabf15a61bdc56d402f805e1c6407a8df70456375c5ab8ce3196e177c6d5885884571c646eb82b901ea37dc2fd8781057e47ec531822a857f3524aad88588573375c38c80f51bee100421085fb0f022e645b885df23f64e1c115860305720afc42f886b1c2a2064400836d089d16b69f4920f0d5a16b49af47198e3200ba3b2cb7527d22cfa38ccdd70e3217ec3c08c8517d6355a38cc0f51bee1c6488e80bf110633e238cc59900791c4e17e8b468e173b3c7698c688def177c9f446c387fa02a233ac2fd111d19b642c89648cc30c0491b465d971e2d9474789648b6308240fb45419bae00ba027c5d70be6013c0628a18817f17cc38c8541018a02fc077820903e9164e37883ab064a059c2d845418be61c640b8870d041203bc05240178a82005a0b8c41702e2077227ccb7527be2d3a1a6cc5f016e32f2052d17d07ca029450c402f8b3e00bc2fd853d2ad20014568909c862f353423c8cee810b1004155402f862e00162cc8004802300bc1a683f0800b001400885350b2600140088435061e09bc04284f90bbe1974300885f10c24e94418465da38a0042154d17b055119460438a4c8be31af4a454593856a001222bc5f1242600c2008c01100c90aa69cb881c80773fbc15491ee8023167c00280110822025cab0849b00761d1c4d540118b3e004406c8085000a116c15a8b110bbe180442f917701422aec04b940727ba1942008c59f000a0ad422b845b0822025c3aa86610e461d1c114926d1bda0a3c2c9865d0021198624d86518e8e08a22eccaa102c62b322d7c84320c509367b890b7049a425a17ac43702310136187826f08220132153c2f5054d164e24d92db264222b492c933a8b0717c43b24553914e3cc224fd21729850dc692680dc85531a1496d41198bde07dc0ce823a81f30dc424f4085800a160c9b88084809b1b0c02682a8810b00142c18411010a4e0424d40858bf6167c29e859f000a160c042874d0132025c08c40858b06001420893810b06167c04280970936154a042c0f90b3e001404b83c3078216642c182b5174a02140408ef081f3167c00280970782160c5d280f889d72dc45c785af16c9046627582990231090671a8241049e52c2120d07d0482423a2a9c5530e263e64128912482ff2e3c5b291a9164904667b88fd10232436207cc17f01f2437a2c3c1b71e79160e2cf874b0e8e025c2fd853d2ad2523a2a2c407179514563138fbc8a2718ac31986948a070fac1389324894307343ef449ba3824f749cf91dd27c222021b8c60510be45dc1b885e12422328c23c8cb286e30dc460a40858936021424f8ff116b62dcc2818b6c893f2d4c5a5850316b1126e5af8b850a062dfa1cac499055a0e543584499855a198415341eb8a8a07aa242c231034e4ad201bc271006d0dc6607847916550d4e0038411051e4cfa174c32502c654a20b5c1670dee) (q (ReplayFast.packedGroup 6 0x2eb2369d20f175d0ae601786d305720fc69f58e2518b90ae601793eb0da600bc18882b907e221ac40c83cb0ada31744128859173d2096435881910c21abc01283af18390fc615c86d3005e0c4414b886b103221842fd878118ba0fc4741872d0dae2e7215cc8610da600bc188829705711b5e1df82e08da70a5c01793eb0bc2180418886c10e4618fa1f8c7c328f63b4ca6580a707e208742cc8c2485731f0c5d0882505711b062f0885f10c221ac8bb881924221ffc1378d2b179e4e941ec91a68c7f10ec188885f10c221ac8bb87e70f862064360842322d215b40c184830c7e2f32360c7c317c23b4c8d3841519f50afe36782be8c3b108c2b68bca8b8f4fa46034297805e10d4189829708261c6cab083c30b8e166400f8c2710ba314a2e3d55f003d1636613847918a50afe07b82be80c74adc031454190be21848bb87c3242221ba251c85f10c245dc3e1921110ad0a5e0178313052e2e9c15a85e1094615048bb921112ca0f04a5b8c028a8322cc9078bb889470ad421a826f180617849d28e20852f0c4ca5e84a318160c4c25182b5052e104418991a72449128e20694bd056a10d42f084a31942129c9d2925507d631e4282c3c126a9129e20685048947178402082b5292a16646c9449d90be21848bb87c3242211ae7698cec87c70ef441d42a7814e0a9a1a3c427044a0d1a1b9c20f032d0a160c48cea83f33b3c05d94568077058c0c1870e806f0ec40fc402f806e334401b8b8b006e00bc01d80b3856a362a01dc0b3007600dc01785df0bde00143008861160616648bd9541192635fcaa68c4f08f21b9c21b94c51a1a04641e194d8816700ec01b802f056a362c0028b0319262fcc20585df038a4544a2c888b016601043e087c70c9a1a9c3f48284807700dc01d8cd084570c54ab0403b805e0ad401d80371b1500ee0178b93006e313c01b8b8b005e00dc21785df0c02557c42f803b1a7100de01780370a5614c4115827b07c655a4ab58ad90d6e0db42f784a3297a102c13688b3117a2aa4425841310462aec21b94c5285207dca038e712496007c840842721221634400837300010f8e115802f07c62e4c90788bd10960ad44118c5c87c7305c115c0370a6208ac0028ac8845700dc296852b005e08ac6648b931832038c15a8ce281c710c4071422b806e14b401782b50456167c6bc422b806e00bc5c9852d04560e562cf8c48845710bc296852b0b7a1344115859f19160c5406493f9271508ae0718be8806f0e5401b80bd816e16b201bc0bd006e001401782b504550e5605e8037000a319205ec037005e02f41ca93df056a00146504395817a0ad458840bd800a17ec2ef860310c245ec43d836d1b3a069c21b85f306ea207c5dc8599298a325c08c8479017a31c41e1945486eb180c43287ad05fe02dc427436da41e2b221b4d25303b90d069f48ac2857b483c56542a9a41e303214bc5df18b9069e9078c0a8297483c63340378b3e00da07cccab1da62f0a030c4a300c500fe0f386d716ad00de01f802f006e2e4c60c403f805e00dc15a8ce30bc2180c42f81e7005e00dc15a803f00c2166407c83c3069e15045a88b53169a11ec25390a880c3079c235403f8bc2180c42f8431005e00ee1e0803e806f00bc03083c3006e00ec30282b5029602fc1a78ec1003e2cdc6248c5308f60ec4854414b90c21f0c0a583151726171a0a5d171081e0f8c21b8e7b174d018601b802f17260d0201bc03b0c0a21848bd802f056a10b410b80d900c20f0c0d3814b241e00dc18a8c7b2abe2d1a01bc40f282e060c38d83e5006e557c5cc403798f617bc0648ec9006e04f41ca8071052d052e302886122f6217c8bb814a834f103c30288610f86069c4218ecf11020c5465041a7881e079c302886122f6069c18a887910f5069e302886122f6069c59282a910f5069e0f3860510c2557c43c82a912c90186302886122f6217c8bb806103a2069c0a5c14b003e0c5496b887a834f2e64aaf89648297181442f8549003e429c253874b213101860308b991086557c3694061885a085ca0b8061038e1814430917b0f8653dc8fc88830d82080c1ba814b06da2592099c2bd212d00ee01784330782501c01d813325820d02099c03b005e1c8c1e08433282e060c1ce83db08c100ee0178723280e0f04219860510c21f0c15a85fb00760d0420784772642069c0cf9359062a1adc2e38ded115a0d3c16b801d0266078a1a0cb37184e11e42cc8c52807700bc39183c108660da430282b50ade071c2169417042e060c01492b5073a0c8c1ed8885062a1adc3a38ded0002166439f803b0dc6214c30e88a9105a127485590c9219641e41a088f8807737b406c888311a600ec007806f091e0442442c02f08661c8c1e0941703060e741ed95609107181442f91f9058a20042a2c40d0a892206421917b0f86483c15488572abe2d22421cbd92abe2c9a01fc03f1bda018a2e3c8430b8d21ee9078b4690f3181443087c31086557c437c9651d9e31e2235c46b16ad215e5ec8ecf18f51b4e3698cec88d7181442f88c122ee2f0c60c86d70da61a7c744846b1955214e031885e8b8f30347678ba880c723048bb85ef27f61a7c74485c700c5213e09180d92989210e2ef8603101721843e1879998163b3c5d347119b422aac05d8aca8def32e4aaf8c1a8daf30642a0d55f196d) (ReplayFast.packedGroup 6 0xc246b04505854e2e4c282458da41e3192282c00b0a0a007c215858d0e0e36e22c6d55f18ad14de9078c988a0b08ac209863f0016177c28280e38612038c30045058866315c64c8cdb038e10c4136920f081622cc40083230a0908ae209822a894731740178ce2890b0c448d342a7854e12145c98d66893b53ac29b4485890a0a9c5c985dd0c02217c4608e411d8634a2242c00b1ac22e4c153c00b090a365c6b395430b1a317430088610f86296c0178843094612741e386f7054e07522c6d54318ba180443087c3005e338c60183131da64d6468f44858016550c242830918860c24300885f1182390461b860110c21f0c184858c8c7f0c4cab0458d974e1e64769831526b2309a242cd612a86121462b85659a8248448bb84a717f51216aa18c57090a0c5424ccbfb297a3262242c43317f6129cab083db0a090fd60fa87430279077e21e917d03e616d40ef43eb81e653b447441df8a0218bc0cd82d710d204f402281de86a3483c5d84317a97a3202184c43114b50b663828308833f350caaf8c5882f352f464d412d85b2381a017c42d14b5002e017800b1715041e407817929cd019610e83f50dad00be01793eb016617ec3c08065005e4fac00581070b1a00bc1c4812d06a2067c2008317075e007a18bc44f101e45dc18b8c4e86a3362c098863f0712067c2b2432f8bc21e9a190c3b507d5067e212842318a104c6391843b0392105c1df832106560cbc419848504ee04c40cf824929c253ec015835f055b09d41ac412d805e041c1c4812d25be1b2424c412d805e041c2c680b3001609bc064841906220ab435185fb0f0219f413780c908320c4415684990d3618c40968007039210ec391918d07ee46ac269835105061d3c2cf865e8cfb0fc41dc8f028c7f0ff41fd8c6a862f178418b43f1883e108c617439588461e9a1c8d55f1a45041e1ca839100160fc45538005176600bc08391c51745041e2f094ff020d0fc60058391072a00bc30491c507e116f61858c9287e3001455b8c090cfa109420f8c512a1a30ba1cac0b307220014005802f15ee31f45ed91510f8647142de8c3a8723002c5f9802f00160e449f58d8a872316341c8802f088203cca6681a31bee002c1ca85df07fe0fc430043918b1a00bc00583910c7e4fac5fa463f8c124fac628460987fe178421186010556182487843918722002c5f943918b1a0ffc059802f00160e4431f83f11c4918fe017800b016616341c8842510421d7c1888e250d8220921c8c5fb0ebe1e0421288210e460e4435b90e511f20efc1dc90b687231d7c18883911c490e5618883948b1b02cc0058d5687e31094430886b0f8620640128451075e31d4484803287d70ebc673439584de1b321c8c391084a2084430886b0c7e20643578c22872310ec1378bdb18764e947c687c104623b4c1c8821d19e102ce00580b31715046e04083b1038102ce01791c501660ad40058d8a816702cc017800b0566177c0028c4f149e324c08d86008167002c059800b189e177c01783130016388421a9177274a48441f585051a710bce5538ed315c10afe1d5883480c738ac0e0400b805e47140054061953e3b4c560400b8016018459b400b80c2002c25283f08017018400582bf072a018c00542bf805e14b415f8b8280c74ec4017400b8bc201841798063000a1294301886b1032002c5be8a9b020e2d22005c0050ade002a031c0611732018441182f300c616323b2c3a5296e2cf22c6c86b103210c45a389cf16f50bc65a38ecf1649018e411885f22ee028406c802f11824f6435e831105e21f9c0314541a35a2dea179c06105e6129403082f307e300141cac5e10c0621848bd887a85e72e64411885f005e21848bd843506264e94137887a801710c42f086030f6e085c3b2885f10c221ac8bb917b1032002c34f42978a624fa205ec6ad1815018603093eb005d018614b8061017a14c455d40bd80c20a5c00282f3181a02f455e42f3852e00142ef860301c721848bd81a680c30a5c030852b0a622c44071956880c3178414b80050c0621848bd8061241e32820b5c86122f60af2030c297005e01842f0860310c245ec90785e10c06217c4608e890dfa001442f91770d3e060c2f08541106631c42cc816b192d01862f0860310be17ec14b8061000a1adcab590d285734fa4650406180c214f214bc02f05e60fc414b858d05e60ae401793eb0729126620c80c90622466c24c86b0872b202c2968394901721848bd883b10d62064430917b0552177c405483b883203241888a1f2335126620c826f01921262096c26f0259202e42c93e918091636179802f07e221848bd82f3057200bc90781c918160874269858c852f0bcc14b8c4285e7178430082f30bc20ae442f9177062f484400f42f38bc2180418b84230bc20ae4017885f10d645dc40c916903de15b40c180d905461c8c41989cf18e10a8e21d81c9083209bc064831105460bca18bc297005e0c5c9f58d6689a7106413780c90622134c096939923350c5e2f08297005e180439185e110be45dc3f3869f030616642cf8833062e14b4241d3e919090ae614b802f0572120c40583f08c3b483c5cd44838bc2213c30084230bc2217c430886b22ee1f0c40c91690ada060c241861d0a821c8c41d92f0909f17843008bdf10c21f0c7678c8490770e941df89af07fa)))) (q (q (ReplayFast.packedGroup 6 0x2b9c2398aca83bf08bc15480f303be0be491b422f9d8630342d48c1a832b05ac5868c9b1a32065476187ba832b4ef42b641798cea33720b5cd970bba180442f886b22ee2064a9f816b162207240c3821d02f1061e06484191d9211640ee85010b7605b448c928a82f3198460d416b9b2e1774300885f22ee54fc0b58b11054603cc62e416b9b2e1774300885f22ee54fc435881902d62b9c3ed856c82d705ac2b68421223a16dc66c416b9d8630a20aecec32a8500a60038029025b14c40ae86048053002c003803d005204b42ee860110c245ec0b5920f177505ae01e8007001600a409685dd0c0221843e1803d1d9e3282096c17917f900a6096816b1b2e1774300885f10d645dc3fb88192a7e061c0148aab17522f145ec826f088203cc18883af083e0634176935d04460f22014c3ff0c02218420a8029083e55442428af2830f17740e1416b8a6605ac2ee860110c21f0c0c3841f08d62f620c3c60110d620642b682ab07fe2f320b5c7b302d504b60c381950bba180442f91772a7e070c430917b065604b45558ba9178a0c4440184010eb61a8c117412d8bba1804096886083870ca4300419586562c345fe860918b2065466e83e1100506561958415077e39ec3ef41879b2e177430088610f86347c7698c0282d734644108bfc82bb21ac40c8115877249d206fc675176902ae3308cda80c70f5c2b1403d800e10942ed402987720aaa003c0291ace00f4031841700160a9c014811d01be039c42f88c11c8221848bd85310392001c18494050b8e1c6421e832b077e02ac13b925d049229241b0835f055a2762055c53101ce218443187bd10ca1eb4423816b085e53dc8fc86ff0e0a1afc9f48ec1134e02ac63f406380160a9c014811d01be001ca028531022a057429883090b8e039c43187bd01020edc031416b8a620d342d68c5e82bb039c43287ad0a623fb40b58c5e822b4fa463440df800e002c1538029280a1804430917b159d00f6003800b054e00a4a02860110c21f0c01e8531103e43ea01ecac51d9e2a92003c00b054e00a408e803d15f6039c42f88c11c82037c694841903920efc19594ab28ee19f421e94790416479499080790336037448c928b000e237a06fc00b054e00a408e8afb01ce217c4608e411a5200f400582a70052047433e8cf9024a02c64178d5c815714fc29880810606045435980ab0162037c0c3815d0f22120431286ed0aa9061e29f8557037a061c2404181877e0cac21e9321295606840cd827d04762152092c43d024900f6153802915f614c42fd8781032a169401e400d887a0efc1959477082a072ca3c820b2642066c0d0818323ca02040de8159275a0d7437c83ef04260034945416b8946427a096c415024f0efc2784029854e002c014811d0bba049c0968531057104b6093800b023a17740b58600824f002c096811d1622049c14985dd0c02218c3de81e51a91049e2ee860110c61ef4093808103ca0d040e183b719d9049e1e085310bba180443287ad082602041a9956123420be409386b3014e03640c091b486a702042ee860110c61ef462e818b03820edc68f43418102079461c8ced031620aa0f8c3b111b107960c6811a825b002c5888531025a1c440f28bfd177617749f441e5823a233c70341278102049c1818ce2825b2c4436385310bba17fc43087c31caa300a014c2a7005204b2071c7070af900a600581f10052038c8e2811d086e104c0f283c306361c6a0f2c5310bbe4fa46388015105e325a0e1c1e50385038e014800b023a177c07142678cf601e492d94f2805300a40f8800b023a177c300885f1182390400f84132ac20be41334293882655849c083c103920cac1a9890484cf14c42fb94c501b2020435941e5838205640c1867e8053002c08e85df0c02217c4608e410052007c18784132ac100a6005811d0bbe180442f88c11c82007c005811d03e214c41848c190782177c005811d0c02217c42688c10612104c0e4842f29ee1da437e86bd04ce3814195802908ee314ca3b818300f2281c0d5925b092e4d8c3e694a507de2cd42c4829303c9099e300886122f6099c61341f18016177c300886122f60db408e85df0c02217c4608e410612007c55d85f7238a10cca62836503ee03ec58481f1105e3b24572412d854e04b42ef860110c245ec1a0853109a2483c54f4341854e18fc2ef860110be2304720812d0682207c9f48bb889471804430917b04cf101c13344878c0218f443043418c0221843e1834127d201842438a9e825b18fc2518531025a2aa2251c63f0bbe17f442f88c11c82128c578881f12c9128e20884a3061e5582251c6af0bbe17f4251881f0a8a0f0443187bd082210dc0e5832b28ee51e410586b10ac6060c0d0819b0a0615a40ac8081037915a619583c128ee10441b084cd06ba0fbc147928a8a0708bc9458503265a24622a2cbc30bbe17f4430917b10be2304217876917961514133c7590bfa218c3de88650fca020418185ab076e15a41a282c704cd1abe20885df0bfa21845548997078213c4572463f80160472251c00b023a0c24251450587824682251cba7103e2aea153c2a70a0a359c5c9800b09463524aaf8c5c8947104c6cb863f09451416153800b0bbe1414357801f1ac23904383891f031a231c67c87971d82463c6ae46af8a0a002c761867d9886) (ReplayFast.packedGroup 6 0x1984092806119ae16dc65540778196030c13e81fa80c31c7c32a876128a24c5a02bc02903a20034003800b00ae1774300885f10d645dc40c953f00c201dc054d2c90cd901de60c930d157501862ee860110be45dca9f886b10324ec43308c1880af04749d880ab102e212c4118c5680ab10640648054805300a400680070016100403080770bba180442f886110d645dc8bd88192a7e187405486d30e3e4c5c36780570b522ee203bc40101be2efc5da920f117e206405492c917a50186014800d0802001c00584991c0e218443587c310323b3c054866118ca4b2463c4057a41e2eaa01fc44503961d441379461062203cc8c683810c320bb2014c007001a015c2ee860110be2184435917722f62064a9f949d10b21b9c0148415038600fc1cb8031196d00fe01f8c1880531774300886110d6206442f91772a7e1f0c01483970cc203e202bc00b000e003408e93b10156204440b884b17f61344302403f8f862e9ca4891a706222aea018c1cb00fa0efc0ae9442804710842b6400d8016008c0848031023a003401f4031801a001c0188023001604242bc85f90a6204742ee85ff10c21f0c8bd93c30a6216341ba8e551771003600380230062015c00681090d8e177429885ff10c61ef40f28d28801b0e5c08486c70e3e4c5c006812500c221fc3b04061816233e2006c1090d8e177429885ff10c61ef443087c3001a01da02bc0070046042436385310bba17fc43087c30062533c72a85310bba17fc43187bd03ca2592018c0230062001c084863f288a14c42ee85ff10be45dc02b4031806214c40848007001604742ee85ff10c245ec0d385310bba17fc430917b10be45dc95793c30b1900c62088061000d00be39d861a8047008c003800b0062052c017403f8bba1804430917b241e3212017c031005e008c003800b007e105c6b085dd0c0221848bd817906560efc32a82670ec103960ab82d6807f03942ee860110c21f0c8bd93a114b60f1c1a8917b0f86075490d8482806300fc017c023000e002c0178031025a052e0a585dd0c0221848bd8dd7159d052e6eb8b0c825b04b42ee860110c245ec011802f0062001c0a592c902f31c64907955f180d04b6011802f0062002c6b04061887217d43bd86530e761182018c0072786001c2fa84130ef64fd432987370dc600c40dd402f8046002c0178b0d0bba180443087c322f6483c030402f800e375c011800b005e03942ee860110c21f0c8bd870b06a1039618b8bdc805f008c005800709321774300886122f61f0c0bc802f01ca4f0c5e140e59da623e474d4055a51e22944c681fd03b900f621381f08047008c01e803f15f61054003800b00aa35842ee860110c61ef4694818d251e48044c6812d062203941d881c1037e01fc0ac8195033e0a3c34c419f8bf211140e587511e6a26720cac44503961ae43a58db10e620522096c44503961d44096826f01e61272096c0e51ac2177430088630f7a04b469483b1038201fc0ca8a6d135506563a5891a825b060c07a838080ab001c00593b10296358201fc129000d00f60118007001600f401f84191ac2177430088630f7a01545748adf031a557c15f8ab315f211142fc82f680ab01549d8814a80ab032420c928f223a26341b4403f9ac2177430088610f8601da01ec03d0e7a001a01ec023000e002c01e812d007e15e42ee860110be45dc21c81ad155a00bc3bd8ab10ee2063402a403f88720c54321403d8016001c011812d007e177430088610f86217c3fb8411007a17e45728ed30ca62a8455186fd031a13d201ec439007a0e94636403f8016001c096803f172605e62ee860110c21f0c014403f805e00fa096c439161a0c54321812d1726315a096c5e10ac9008e003812d00460f8c57d875106221b5a0b5d17b0f863fca0aec751082a4a2c138843f0656072ca3c82150426086c13e931704be0e02096c00700460574096816b0bba180442f917715f60a8c26980d901e63b8c1a1416b80162c3467a84d308f2356a096c419061e4ec4008809123420e1c9634023800e002c096802315f6375c00340238296008a0aec15d0bba180443087c3025a01da0aec0070016008a0a5cc43005e3302096d4e3000d01de67c8ed317bd00f62ee860110c61ef443087c3007a2a747698aae807b00bc2ec950a80532e9c7698c2680472c346b08411062a1dec22f4007800e04b4014803d000e002c011807702961774300885f10d645dc40c953f02ba471460686c3187105762ee860110d62064aa8816b18f616a465c414b9a86326c1d783fd02f21ecc6a1844f101e45dc70e883880ef052c0ae8077023a2bcc0b5c5dd010b0ebc04240778832032403b85dd14b61804431886b0f7a20640b58ec903ba05640b6870d03060ee40df416b90b230e203bc0c90832350c0cf83af1d92077442c815902da204c03b870c82970574299814a82bb107420f955107962bcc137831107d5052e0a585dd0109052e5868d19223a16dc6c74023805200f4003800b02d606540a5815d0bba180442f886122ee45eca9f82bd00460aa20aecb0d1936057401194ff03bd008e07982df0a0223a42da85c10336008c15041df8f76273a0a5c16b03be1774300886110d645ec40c86610295077e0bc8c9a832b002c003803d005205ac0ca85dd0c02217c430886b22ee45ec40c953f03be)) (q (ReplayFast.packedGroup 6 0x26c59b844500ee2d5c0b9805f164901de20f9425168e0d2c03b8b24813710042d98b570d121794048c59d172901f63bc93ec80bf19ac4614025973200940e88b8b16f62e5c20085d500be007c0488a99284a2d1c20c807d166e0d2c22c8b570f620eec40788c11c820474232885b26121974080821880fb2dec49d807c8123017c00f8401084a4e6c5a3887b0d5a51d43548b3705fa4d9c5ab405f9276017c54c9425168e106404f8b3700fb1d5c3eb405f880210949cd8b4710f61ab445988bf0d52206417c82fd089e2d5c1d29367296e2cda012cb99004a2e2c5bd8b97164a109402f864f1531017e02f8ec3166d017e59294bd168e2dec212805f172a024403e8b648123109449d88cb1d124f64382809116ae028c40791770a921a7c050818f0135028e21288cb27b2100441484510f9e54e2048c7e7101e0ecca0e405f964a52f45a38b7b084a017c03ec07d16ae105420081271022185a03ec31100c900965c58b99004a2dec54c8b2516e2109403bc3ad14cd00960128b7b172e2dc49b38b570b3a2e54383830127c500965c58b37004a2cdc5b88b9916de2e52012cb711732179c0e38b7b172e2c9420084e328ea1d642a084f7075a00940e98595101e13545c7405f8b2a05fa01fc5f9088a1d444528519128500de1d78301282200da018c3ab035100be003802f008217ec005808f0062381c431886b0f7a206401f885903ca2bda01fcd23022a2baa017c02f00620034003800b008200fc02f84170ea211142fc8055251e3cd44529201131a27144c382950146035c2e6931680bf017c2ee807d07e2021452d8c2e80bf34d46a98c4b0ee61004197403f80be010401f8e0710d6206400388591aad00fe00380310082017c703885f22ee21ac40c807710c245ec3e185dd1a462f448d683b9005e00c400680070016187c01f845280ef01f407c916910b230ba02fc041001a001c0058bef1bae03ca020c02f0252003201fc7e3121200fc63a402f8016017c08e85dd0062001c017804119ce33c420080768083047469c818d0756010407e88171096381a020c11d00822bdc70388630f7a54042d28d4a805f024400685790016017c08e8031001a001c0d680f9014a1dec0a583ab005e418a0a5cc2f15d655049e18cb08123001c02f8031001617ec0478e0710c21f0c1798e0710c61ef404881e519cd024670388630f7a25dc0f28bd080ef0c843c3405f80be375c006405f8062002c0d6800d000e01dc05280f900be01f41f88321012103e60c6818b185d0296673955f184502462ee83fb055501f61c88c3a80ef34d46258d09080e06241d585e1103a354c02fc77b208d01066a98cf1105e3542018c00b00be0034052807d008201dc08e85dd082e1d44945800701221c7c3b08031262e0b8c568840102964822048c05f000e355a03bd28f0a0222940cd82d702e203ba020c05f00fa02940068007001603e40488e0710c221ac8bd8819029e01dc2fc82df0cc20102048c0611c0e2184435917b1032355c03bd1ad02ae0ee4351845305f201dc2de956a80ef17e40e484190122466c198807682af34342b6814b8842334207cc11d1a12018423c8d7a81e7354c3048c4a814b001c5f9800b000e003402f8d851c0e01f4052886101e6355c430917b1d361f0c3d4886b103203e464940f38656057420a816a814b002c0038d851c0e21843e18ed31a1901f6005800700be3614703885f22ee313ca9f8d5680630efc19581cb006201f413994770dea09e202fd4e3001b001c0068d8a80af10c402b4041999620bc652400d8296001c0058d851c0e217c4608e41001a010400f80071c0e21848bd886b1032177c6ab84250802482436582ab293a1cb437e83a50dce02946864041801a002c0038d851c0e217c4608e41003e00340a580070016361421b84131c0e21848bd81cb149e01046868ec1077a0cac6bf82931926102caa680330dce1bb437486a710e253641af87cd02b20d6402f8cd107d21bea020c437082620bc00a8d7e801b002c003814b1b0a381c42f88c11c8221840208d3922f6355c5f9840114e603cca4e8d0d19261b9c00640418016001c6c28e0710be23047208d39000e002c6c28e0710c21f0c2ef8bf300823b4c7268d7f1a1a0564266414b800e052c1848c4e8297001c096c00b1b09038e720818d01c5046e49a811a814b105c22481c9087a0cac2b1800d275a29241af81a104fa0d640528275158e4c341858c6080bf14fc7038861108e155c43187bd10be2134a7b86fd0e0a4c843cd8183105a281c02f81bc81f30a0491b40f3884a177c9048e25006621843e1890881d70ed41fd844a81bf470c65540c5881e4e02058c40b03f102ae192803c815306340c58c2a814b105c52487cd13b20b5c07781e30b6a0292031c18d0e0e463a030c5010c5e03ac10c84fb040e0f6c06282d704fa151a02bc70708cd00a6378952e801b10540e5843d077e0cac9d68a4906be51e4a3b83590416018a003c00b00ae001c408881722f6212c7038536800f001c006802903a202a40038061001a015c00580ab1bae381c430917b08922b448f0858c80c3002c003800d0052015c0308e0710be21848bb917b2a7e069a030c1d100c202a466d40618b52326202bc0070016015c03088171096381c055cdd702390186003800d0052015c1cb81d10cda) (q (ReplayFast.packedGroup 6 0x2e2c9dd846c84e748fc5b8427184e62cda134c12907862cdc1348433065609d43504269966e1774134917710be09c41284275a2ee4d549578a9a84e710b4878819116e109c6252860284d348fc4798a9084cf0564387425fa08e40e422d903684b707f4047802f16f62cdc12cc3012a9109465b58b6f1719092617f82ce848700bc5c44201801600bc5ca4181824e11b20a0c3ad07990336200830724c9022e0458140811f06040668181011e08020c0c181037508de2d781b9036e3ffa117c4370e3508867ab8f99036a3d220c0c181011f04a4047421985e22e2a047c08f040f00bc5bd4179877e05e20c0c08f0432081c0478221005e2c645be842f0bbe2a4c005811d16ea13e42988b3f1b6a1bf4383818116d108861e1802f164a02cc21b871b081e17dca6281f71e6a03ec14a9587249e412c8ec421b80c62c22103c207011e08660068b9316f5082e7208b68840f00340c38b8b103e2a62101c78d0f3e150c279883c819b00bc5a5408f819a375c04740cd819a00345b240cd819a07f2100c00d16ad07f60178b5683e33b3c5a140cd811e375c0668187805e2e62077c3ff09121aa427e920a819b07c404780cd03f6061c05f82b101923b24762816d0e1a16d4077949f07ea10041fc813e83f700bc59240cd811e00bc00585df1d862e2c5b880cd172907c604784490bf607c40fd86bd01ea3b0c4a587811fd20b1c84b91c100f22cd405141fb805e10840fd91f9169107ee01784210b52203c460894d0cea2e320f8c1f1005e2c7433a8b1283e310042108449005e052c22888110f86448ca6541e98aee433a066ce411182129a047c0cd0bf600bc5b28a9916ae192c3d8842103d2023a0bcc71f02f103360178a9916ae2dc43d88427019a07a690681d9894a2e2a066ca9916ae4c344078817109607645cc87eb0bf6023c36380cd168e1af41a341d99532039c5c540858bba107c04241bb805e2d920cbc1c7031219040f482bb056e1fe20bbc4230f25053e19284272a564402091d46326a9009e0918027062a3272013cd1b004a07c4091802705f2053c1889505193e320c2038de8829f0c6401281f1004e0be46b283fb037620448bd88511b22509c88e8bfe8247009c17c81231a360c4c17c820f1b12065c1368cde824709eca8286b7004a1e040f89149078a048c889820f19ee34749388de882474d5c9a99109205e459c7db81b304a241bc1c5912e81cb03c40a7408d844a2452013cdd7004e1dec046406f80de039412c825b1f6503967cb825d22890236143802680df43f488582651ef1009e01281f100de009c18886b72a0a1d348584027804e01bc39c802503e204d43a8831901920a740638291011a479c340801b00f208dc0bb868d0e920a0c2e293c6811b048c196406f804a07c401381350ea201bc18886b72a0a499c7398c9121620f14188812b0ea20b4c16d8231071a4d2c2df841b03b20392037c13506320a741488299192201bc9368283078901be73684d71b4d009e012806f03e207ec01383112a0a42c2013c1fb011a01bc18c81fd23ce1a04a27800f046e009ca60871f073a0f6c90e41fd863207ec046806f03fa10fc38f872525ee0e6c1ed82af0cb609a20fec02505f2359466f8c5b1a36069c6a241fb811a048e1e2874927e902360468025024607c4188806f21623f1c0fd8ded03fa42b409d926d10fa486485484ff0a7235aa0fec4fd1b1107ee85782292116090409d8671243242b411090a882470c64a82812283f301ec0d5406f80de02361e2874b27e9022e046808b005501be08486b706220a6c012851503e201bc32f865709621ac434d874724de1f6411b86e5035a414c8308fbf2092090c7a6812f09b63f646fc905880df1adc28a806e83e30edc1dc8cf680df0c4414d81f123de01bc93641f1853609020efc14d24710756063932c838735941808cde83834cc400e40638bc6018a09ed267221204f20ddc44d116a109467041a9875e067a0d3c189106d067e212886c832b081409e418f825604e4977417f887e54720bcc43f23ca4c84a28877681db09c407641738402080c400416b880e103458a415d929603d46cf92ef25fa4b9a0abcdff241d053e257924a807f0dac01f414b8e262dea099c5f30b61048e8e193eb258e1cd41b3871f0d6e1b940d8905e82030ecc58a40f3861a519205dc3ad07662d6a052c4250f821f0c2a494828147105c8c1816d05ae078a04dc80f076626ba03ad48d2769013629d80f5028500965cb8b8b004a013435b877f00e901ae03580b7016a2c4a03ac9ed168d01ae54580bb151901365c5809b153201342ea935105ce024459b8b990fba2d5c070946d0fa61f543d688c927b21dfc0538fe924e6494429580750266048a026ca99164a395405a87c106ee45dc35180a3166e072c21b8ea7042201343bf84111d06118c2308fd12512493c035838527ba1922051ca9901462e64a4a946d16ad028e54c84c90efa4dc45ab92af0e3a2e5204dc77f062a4e6c208809908c60e942198b25270a168c5b284eb0de22e3a048c4c90bd6480c3a881c90baa157c8e885090b01017e40a87a0804b2e5c012836b004a2dec02f80911bae2cda048cb710136203c8bb923f0121026e200876280bf017c5c5407788320bda01fc77901ae373c2ea803e80bf2a6402f836b16e1017ea128b470bd6) (ReplayFast.packedGroup 6 0x764301886122f6005402391c5046d011e2ef810903b2180c42f88c1001600542fd8431042e4f6402380d90d7a08c411985a50541039e00a826f040e177c020810903b2180c42f843b16f60c3c1e093a5045e2cda066c041021201940b58b64816710940b4408fa38a0052020c08b15310056002800d16ae001400680b3002a061c020808f164a14945c540b3816601045c9811a8167061c020808f016603340fe88171096039c00a812d04022c72066c01501660104047818717be14946ab40b3802a061c020808f080e10bc2ef8005019a2a545458a93094e03bc0e280ff055e074c19f8830802b03b40848041021e02cc08e8413086e023c00a81f2821f03b408481870bbe01040478b7b03b2043a076c22d0082022c2098437002a03b2116c08b152618fc020808b030e023c1418a9705022a440928a8d0cea2a520c3c005030d08ae0028c0284330014066800b023a17746c0823f090e2fe2103c0051731043e210810e8083022c0204137800a04da102cb2f12ee307a100c42f0bba0c143a94137801a2ce2076c00b023a00bc0768a9705062a3a020c041026d07f61fd83ba8083046caa081fc800b51140178005057207f412c808b000a023c02041fb883e0ada002c08b005e07ec002811b168e50945c5416b801605ac08e41fb800a00bc54c86c7005e17740ec860310d620641d1416b850600bc5c7411b805e2a62002c005040d01060028afb188633041168d9c807b2cfca008b18800b4f0c02081fb172607ec2bc811b000a04740fd808f066e17e420884390ea22a640b5877b047a194c06b86bd007907ee5ab808b1532042459b81d91b39046e08d857916ae046c047806502d62d1c59281fb17262a620fdc1c504da45443e093690ef608f45b8411b8ef64fd415a806516ae2d9459b8b47080e10b41368b9502362dc20afc69f050a2d9201ec15f03f62f0c01e896483f73b4c0b186df0f89057e37e833716ae2c945b88303044a057c0e287fd0fde1fb413582cd01b20b5208dc1c7052500f6192818d023600f20b4c3fb07663c2a0afc3a90679055e21b9344826f2cdc0038c4e824716d40f1409b8bba1804435881912ee0c243968ba0811700bc0058b95019a026c04581e7001600bc3bd93f5035a2fb45b840cd840200bc5cc809b02460c4c032813708260aacab080cc826f026c045802f171609dca4a8b24824701940178b65005e2e640178b8b013600bc0458b5702462c945b7813704562dc2091c08b16de00bc04d8405171610b42f081c716e2129c21983c122ee230409181ef02970b149ec40cd874a022c01780cd173104de04581c7005e10c4203813702962dc45a3826910f5052e59d8157169904de017809b0826558417c81fd05462d1a066c02f037605a45b8409b805e2dec03281bb011617841fd8201019a00bc5b881372592026a09bc02f011609645ab409b805e2e640178b7b02960acc032808b005e04dc5b0892304860fec0af82f903f6026a09bc065005e2d94017814b0566022c1fd82010432081449d8b4710f6057ca5e88b305f204da10ccb6f16e108161fd808b0fce026a0fdd4b7074a0a7209bcb6f053a04dc3b2414b805e2e64017814b16f507ce1418b8e8297019404581fd03760fec154408b805e2cdc5c9802f166e47140178b7b005e0ae40458201005e0fec2ee8b570842052c904408b81164474158408b805e2cdc032802f040a2d940178b7b011600bc5c581fb005e0942045c397005e2c942e586bd062207cc04591fb1731081601782b916f600bc1fd820503fa052c210845110221f0c10c4205805e2dec10282f9001600bc5928b95005e17745ab842101de2e2a102c02f16f6002c0178b25172a00bc2ee82051716022e04585f101f908160178b570c06108415b408b8a56030407a852d16e2022c5c141f38b9e2e32045c43d03e606840cd820501150ac6076800b0562211407a92ed12950ae6076808f165903fe1ff81c501fe0abc3e088b3287e45aa07fc339067603fa15bc40510c24aec43542af885e2402071c5e301c507660ec8024855b14ecaaa42ab88264f520c0c1fd195103b619b81808183030407642a9884214a2153c4070b25092e2f7824a81ef03dc9ea42a384da0dca07bc3dd01ee4dba150c53d11f50a762ef842505550a4e19294d7247d03361d380cc85071e3c70342819c8245b407e4273a80e0472134c32511d90876237812683230db4581413788460ff42f0860124ca0aac0c8813710bd06461fe85e10c02132c4b2417f86164992066c191103901960668337030205fc1888065019a0cdc0c0817f276200bc1348201166e2dc45b78b9882ff033419b81810bf614d4139821d00ca171474087810ec20b6c0bf4273819a1b1c2ee802f04d20764301885f22ee09cc59b4279835a411a04ec1c70c02217c8bb8861086247e46dc80a10d3e149c34b86730dfe15cc3cf883d013a13ca066c269005e09e459b8b7b019a2d1a13cc02f04d20cdc0c0840f07862e2c59b8b470bc24f540ec93e884ef2c94128d4bd168d090e017800b04a2090a11bcb33241e2ca20f8c00b048607c45904221846e088213ac1b50b0d09c659e8e411691082e1058b7c84d30cdc8e2818084b718ac313872a8303023c0fe820104b600bc094826904e209d42078b3717320604592427584e208ac59b8b99168e))))) (q (q (q (ReplayFast.packedGroup 6 0x6f421e930481af028461380d71d8633aa06bc0b11a3e042c68b853f01c62d92058c0a1184e02c408480a1184e011c3bc80d7047a11143a88b65021617b49478f352836053406f8bcb02ca169c3ca8d0301063cf206fc5ed0baa18dc284847c8163375c57240a1821e2f2c0508cf90846042c68b80b11a262d9406cc5e503161b6a058c047016202843bc8d1f021e042c68b85e519f2108c5e589ef0a9e2d940c58dd91ff21f3c3ea917b11923a6c97c93b501a71a5c36a864d05b102c6058810b1a2d02c60588ae5014233e40698d1f01b251b408640d9814233e40588ae5021e03645e540d38bca02c457280a119f2043c5e580d301b31f3c3e194911a19034e0588ae5259a037a058c0a119f2108c0878bcb008e2d940858d171bb21f3c3e1947b00ce344a050c10f1796034c57280a118e2040406c809905f20c4c655826d18e2343447c80b081b3050c06c8d1e8287011c39d84c881b3011c2ce873b0782345c000870719d50286080810f1796011c0698ae5062a14ec05080d90286029c3d487c122ee148468f841108c610cc0af40a1808e034c57285211a3e02843ea88c90f9e45ec3e1831504f614ec0878bcb13de1ea40538edb1d364f6497c8dc50ce61a8c34b864d0daa1e7c4439219003a4a9a002c0050385009e0028026804b00140124283800a1fca13bc0050dc901b6002806c84e70014a824271800a351a0d8c005036109be002942e84d30014a0f4259800a2bba128c00515ad09260028a768487001465a423f800a2f5211bc00519d108ce0028d3684630014583422d800a35f2115c00519a908660028d72842f00146c1420f800a3652105c0051899081e0028c40840b00146aa4203800a31ba100c00515c507f60028b6283f7001467b41f3800a2e5a0f8c005164507660028c7683a7001464e41bb800a32520c3c005179106160028cce82ff00145e0416b800a32fa0b4c0051b1104de0028bfe825b00146a2411b800a35da069c0051a36034c68f92030d7a1df40878bcb023631c41b7937105f232ac0708d0d016a11540408b648237043c5e591510f821fac8e18cab085a038412440d38212043c5e581011a1a02d43f08cab26e2034c35b88f91f99043e0028d1b0b3a345c096810f1a3e2dbc675811b278a33e208dc10f1a3e2d94218811b1bb104b6002810f1a3e10c45b28d1b0216345c6ec877f19f2046e5b2811b15ca04568bb880f0229046e0028d1b023633e43bf8005279e346a08dc0051a36046c2ce8d168237001468d85d51d8a31c41fe8a4316c9043e0028d1b0baa1de4087938f15c9043e0028d1b012233e45b2836b19d60ebc0c484010846043c68b807d19560c14070944c821f00140878d131a36024467c8b6506d633ac1d787790802108c005846719561bf4073410f800a168c68d410d93de0c343e58d0c821700142ce8d1a820300143bf8d1a81ff168499840fd87fe05da077c3b907622ba2076c3ff25a251ea073c4432685036e1ec91e2819b01c425740b7800a3d7c8578e591cb6131443e84c3215a42a411480b710ea3ab47f185070b0a15fc2b091d509ba4ccc331878920ea42cc7e3802720061a341a2810b151d02de7af90af098a21f428890ac816717548c1409d800a342a04dc0051b31023e00284d880830014020408b800a2b8c57793bf160d0216002876c80d7001410795050d6e41fa032c30b0d5a02dc145920e805b00140164047800a346a020c4d9161d00f60028c5a8067001466f402f800a364200ac0051ac900360028b0e80170c142109395255d001e143800580ca06ec04580070016177c017860110be218446087c31da6003400a8041000a39041389151152100362ef860110c21f0c769886b1032217c460800d000a03f4172860b007a082c363402f8016177c30088610f860104003800b0bbe180442f88c1001a390458b8309011e2e7a005c02f000e002c31f800512ee381c5b981fb16f9002e0068407000a2c9c5ec8be1010a1b1c0594007801a001c00580330bbe180443087c31da61b1400a806b008e50045a040478f863b4c362800d00d62a52019c007005f002c00a80e70c7d005600a80db0d8d002e017800d1649001e02385df000e180434985df0c0221843e18ed322f600342038015152600f4019881f25f21b1c377809d238a0812003c047019a011c077800d0bbe101c005854f163200cc300886122f61d6437786eb0136047400394071741011e07f80ed02021b1c08e8047280e043409b4101800a25dc7038b7d10c221ac172881924e903b60028a9b15fa03b44bb827281ff003411540fd952603f4548409b801a00548e2809a81df00340668aa481db001454d86091579039e00285dd12ee2a6ca008b4881b70c3c20887151c0d03361fd800d053a0ed408040b3801a00548e2800515562eec0bf8ba8808f00340028be115fa321ca008015000a4714622400b80160474023800b023a00bc0068283163e2a5c2928b86808f00341418218808300bc00686c703e10036002800d0081001e2ef860110be23048bb8007038e10c4050869f27b23a240b980db030a19cc34b82028083010410385df008e2d1c14b8b8a808f010408486c7008e081c00a8b7116de471459b4047840e177c032804102120764301886b1032011c0598b64808f2dec1e080e7019a081c2ef80410212) (ReplayFast.packedGroup 6 0x5e00b8afb083e02bc20a805110221f0c40788c1001a00e455d81130f521a8c05391f7042a2a64a3d8b090b322c347208b110ef2091a057c41500a2204400b8afb015e2aa40938808815f00e455d800d0cd22022028c01715f600340288b1106d62bc442c8a9880a3005c57d8401084a1ed4227401782a6011c54c8039157600343bf85a31612005c5789381280e10445868ac92b1228ba00bc153008e003401c8abb0b462c24378877f00062aa454c8163081a08440c183ab00a20c9417487f10fea1fdc40687ab0052075c58689bf162210ac581956b06fa0de435286ab09fe02e405793710e02156c00b8ad882a700e455d8143001900e654c803902a62c340b7879d15f505be0a98b0d0bca00e400681711622132437e862902dd05c60a98b0d007210c40b8955d155105c60a98b0d0072003448f8af101f7104c234407d832e069a01cc047001a2a6401c8171031603ea01cca9903ce0034578803916221de403e81ad033501f60068a9900722c4403e8ad90ef205d457d831f0602089422b9088807305d401c8afa83372a640cd8b0c82e305d40b88afa8337062c823417582ea2a640c183c3001a1dfc0f381290336054c5888b0d035a1a7c21984e710e213343e793c10dce2c244239421155105d60948b110862179c1e1800d0efe2a640d0869f02a61f44586879703762aa49e0936d086605d410d8af0837700343878165035f168c58441a18312062c57883d31619066e37e818303ce04a458884310bce00341e1877f1532054c58681ad08ce10cc58493c1099a099c554417182e22c4434f9177101e1ffa0b8c36b001905be1b58af082bf165408e41538b3a00320a6c325075245d2087c3bf0656203c10e881081a7100421285e307720c344d1811329f220c406993e280af32640e985a70b462d1c6458c97029a015c60540d98efe4f3a02bc0d91772074c02b815902ce02cc08740578bca062c29f80d91772015c642953f0fa21e5c2bd87bd0f9e211c0de84b70aad015e0e9877f082602449c08ca100ae31e206cc1d301b2108c218842d190a32842cb8c64829b074c2d18c97168e32640a68bb90006321400f803f1941007e29f8dc701c6011c334801e829b074c2d18c970a7e169c6458b4702ca39343e288490aae11ec6494149886255720a1c77f1081048e2f384310e2e07b208cc3b502ce2952035c03302460c3c0e9802d008e0464187806a82671dec04d412380660c4c00641198626046422d806d001904661878273061e0464884935327923da4858826521b50466189810d805a0032085c32d23ce49b2082d0031ebe44149a040fb8b3a2c3206ec68d1e9606e47fd40d59942032e3568d8a817b02f462740ab97721ab45f9408b8316063461b406f9c36369c0d98e3080a30eac19286f10eb9000e21b8dd100060b24055400380a2000c01284370be607dc1b2940705ce104c23281dd02b22e4c12c83b110b6022a028c0030cee014406582f480a3014400180250be610dc79a8677280e0b9c03780ab01ba035413986b7028203ec14a8105048621740c040dd88b601b206ac0030be60d9417391c5045501be0848003086e17cc0fb82e708ca01bca938f7e80df014400180250be60d94a0382e7061e090c115885d10b60602028c109000619dc21b85f303ee0b9c15980fb0232032c03780d500a202ac036823508b6030e3a38f7281571914117406f800610dc33b81190196030c17380ab02de17cc1b281bb280e076407d82b3021200940fb806f046a080c040822502ce3cfa055c2e7000617cc1b281bb280e076421b81f70306009420981dd02e2056410183ab064a101c37883490fe21fdc05540cb808a010cac340c385fe030c173827329bd030e08482b3063501be420806f078608ba037c0030cee10dc08c845b28a9000e5c9806f2a6e48040618143082617dc497800303b9030e03784370826030c4c680cb024607da061cb93004a471403782e70186199ca9b920101ba0964a2f825081bb104c06a814d0006042c09140d58266561a061c4372206104c21b806f01aa030c5c98025238a0b9c616838300e604cc06e837104b209440868231084e09ac15383c30401050e0378b93086e104c4c69319100e07da06ac1e301aa16d479a406f886e440c0cd81a1112e066c0d0802505ce01bcac380dd24fa0f0413986b7028342c47b481b9201901be5c9841300de041418d956080df2e4c0d092b30392104c1c181e30b760b740cd802505ce03ec11d829500a6014400383c10e8e3dcc8f7851500de0a0c0a08081001905067998f8f09fe05a206ac1dd03c6477c06a4003886e531400181f68267030c21b80cb02664c6c33f85b504fa3cd40d7810d05221e9411781090e924774882863a821b10dc20981c9021a53140fb815300060fdc2dd931a821b10dc20985b50b86128498d410b886e3ce406e4101835a09dc81f82452069037e01e8137041e04b40a0801481af437c85b82651ee102c6112812c814310049d440638f020522023c0470b46042c68b8d130162347c29f8b650142309c0718ceb00c63b0c572406380c6011c0508c271a2602c468f810b1a2e14fc5b282e719f2038c675809f083231c4a128d0c80c7344c0588d1f16ca042c68b80470142309c2f68bcb02ca035c5728e770f821f142d3884d0f7a340c031808319d6)) (q (ReplayFast.packedGroup 6 0x3ac2a5855108e1025602f853b016e035c34180950e9649cc0c7851501cb0074014409581ae12b40048721062237b402f853b01a6031c03385a70b3a02c41cf867b043e02547b940d7862237b402f853b01a6031c2d3859d00ce12bc0078071043e3242069c00900be0dac2d3859d0a760c44313925901a61d2c93980e525dd034e2d3859d0a76034c6f684af2aa60e7c07887330ed5034e29d85e92496148c30a812f01e21d1ca6a40b78012017c1b585a70b46167429d85e901620c4405b862724b21a44247924b001e19ec30a91ef0e964fc205bc5a70b461232033c05f0012105419585a30b4e0efca3b806709264cac029836280cf017c29d800906560efca3b80c70b4e168c20a85e927360c4418a82f901a6183c399873f0c5a1d541af8a4902b237040338a7f2a2a0a3c1ac80b72562174420e813f0a2e04446a5946b17c5034e01283bf0b4e168c2ce853b24e604a406980d725ce229c11440d78d064bf4aa98a7f0441034e09483bf17e2492a063c5a70bd21d1c34a80af1111030e82080c31ed101be02e806e818706cc806406794fe0c44063812b242a0e7c6f688ae80c73d047a284bf1e8d017e18a8009004e0efc02f80f300be009c20a80090622018c06482990229018e0048027077e017c195841500c60d7c3a0926c80c70c54004831100be009c6f683bf00c614e48ea92fb0222046a031c13f2ab2154c3c080d680bf009c0048311062a04ec0978025093e0efc3b08781216e0ee400a40098622017c033802700c6205405b8335001213b43a680fe80130c5405880670622018c40a805f004e02dc19a812f026a034c17c80090b32167c31a801d0d461aa400a40098202002205bc299053603f410a8213003a169424840638162009403383150362009c188813b027214e408d80c323ba021c05b8f5f0e9a47541098063022102de332810a80c714340588067004e0c540d8813b027214e408d80c30a1e0c448ee80c1138a00ac0e68063016e51dc9914063804e0c4418a873b0e9a1d2c3b784470d72018a061c00f02a6030c03d84ab04ee40e47a5903b0e9a130c81f4153882a1374646932923aa5062061c1110e9a21da033c3110a76205402f80c300ce49cc2ce85a7025203f433280fe825304bc97386d125dd03fe1968241026a139475a801c81fb0a6414d81c08187030c3a381350e960c4429d881500be169c12084df23aa0072061c74b062214ec40a80c3062214ec40a874b01fa017c14c829b003903f63a38f7301fe475202fc315004a046402f80fd0466348c9cd85950b362f446998d2d07fe194207ec05f0622126c18a8025023203f40c2822521161d2c84b40fd8b3a017e18a8025023202c418882f9035a017c0a9939b0a7620540948d3517a203f461741538416085c2008176825302c40d6805f06220c549cd8025029a06b408c9035025208946098bbd199a059452a414d81f206246254129a06a08942d18cca80bf00940588311062a081465e8d23187614ec0c4805e82330ee41d88d2281630c44761894b2796375c18a81190f02425c058803282330c44761894b279603d42fb859d0a76169c4c6815d24fe185409f87470e960a647b9411586560efc825835f02161be453f40f38ec21e0412640eb8a9603ac26084b31f4d03ae7cf84bb2299034e137816b085a081a057c5b91fa500c613981d30d6e0bec88d402982d200940058d57003e362c014840f02a636140188c4f08621dfc9c08d390e0e168c2338d7e806305a40058d57028600a60b480250052002c6ab81830422313c0c580ae8053002c6ab81690efe007c6c58029189e179c21880470016355c012816908ea2fcc209869f0fa21fec057801f1b16002c6ab80250db24e0469c4029808e05a40058d5700062fcc0128ed30f8a21242d18d7f0de200a40a68d85280e34e200fc01f008e002c6ab816901a608440c1809117e6009407580311a7103ae0058d57299e034e0b4800b1aae02445f984c90dfa0094627801f008e3b4c3e087f705de0dac69c401f801604a46ab400b8016011c0698bf30232362c00f8ec11afd007e01281531b0a03cc66880d317e602e400b81690eae007c627400b8172005c0798cd1060a10840a98d8502d2034c5f98025076a0fec075800b1026313c3de85ed007e362c48f8d39087a169c0fb8d6d03065402079c0f302a6361401280b9002e0454a9f411982d2034c5f9840102a63614012836b007e34e462785e5072903ce8e28c4e81a7054c6c280250172005c52780f31b1629cc06940f382d20dac69c80b9002e00941ff8d8503ca1efc03a40b982d203cc08c80b91b160094a3d87c122ee054c6c2953f1bae313a0a9c59d02d104665f980b91b164ecc0b440b9804a05a405c8c4f038e179c0a98bf30baa16742d18d851afe062ca9f81190a7e1f3c3e880470f2e028c2bd849727ce20120a9c02502d216742d18d851afe11fca9f40b9804a05a405c8bf307fe3b0c69c83af1296060cabe80f38b4635fa05cc0b91d8634e205cc025075e05a49b38cd12736324c17e83fd033e02be2ce8d8480eb107c0794051808e059c5fb4039884a01d200bc00d00a220448bd8017008e21440d7401780a220448bd819100a2204401c8abb001a105400b8af10cd2049c554401780a2203c46080391576003400b8aa9007e2c44720885b1619) (q (ReplayFast.packedGroup 6 0xcc002801507f6008c096841f03e615b440787f7001a00f40ed82ef2926026a006c1f3004604b40028015001a074c1d58065005100360188033088200540f98005004604b420f800d041e247c04d85f91042217409b8077005d00c600a8037006200f201bc00507f6008c096841f03e60eac192807c806300540068005004604b40f9820f031a0232016c91f001a083a002c047000a07cc011812d076200b400b80270786103c81c93d50066008c09693cb28b5009e0f98023025a060c0c4818d007a055c1074005808e00b400b801508020014018820f004e008c09681f3075e122c6eb803c80630054011812d03e6216401880150802008c09681f3075e203c40888130f8645ec3de800d007a06249f5803305820c8c2cc802f28f604dc20b81bf02b250ec1b04031802a1004011812d006207ca002c047002a1004011812d03e600dc10780050063026c0ed800d007900160028137002a07cc01c88110f8651ec0694005802a00b400b80bf006200e4002880e807307cc011885902590016011812d002a107c0f983af0e3a002401e818908021fac9f5849b0066001411282c120a20f5416586bd0e960fca018c023025a4fac24d8033044a00c201bc047002a100401380370ade00b400b8401004604b40f983af10b2122c408803d22f60154014920f03a500de011812d03e6063400a8401075e04dcabe80270ea215bc20f824910b2044c418954501be203c408864d0fee1f0c726816102b600dc38187090de622643c286a5005100de0238401004604b40f983af083e09241bf803706fa089c0198323064e200c37981d3113202b43c14027804604b40f98015075e026c38385e30071008e0478047004e0054011803d01d607ca013c1f3004600f4030809b0bce01440588033085a0104219808f004e1c6c09b8047007602d2030c051008210cc04780270e3604dc0588033004600f402382b503e6262c107405183e6005c033808f0506008c01e801700da1dec04d8051011e011ca3687cf22f621440178599041e062c2eb80e100824c6c7f1903900e6496a028c41308660104035845c80470254a6781f300a200cc0478047002a108401185b7104200bc0308136804700540288017010a00cc047804703e6008c40787eb10220ed42108095087a0104a3385b710421c7c35e802f026e24f409281d3063a3afca954051812a17e402882df002d01460f980510176000c04e409583e60254761809d80ce005a04acec3013a005a047c02d002e07cc0478ec30079023e016801701e20054200832b0082108c047813701e60254a9f809b0f02083c34f90b70e46060c0da88331c9a0294019408f805a005c07880150802023c521820e811f00b400b80f1002a1004020808f01361c8c09880331d1602e43ad81d30d46032400481d50182036c1309320817300b400b80f1002a04c401986750171023e20b81c9065610fc51987290b064bdc1ce8685011e513a04ac02d002e03c400a842303e60cac02080f32a7e083c90985830d9e0252079c7cf22ee39ec083841503a503c6078877b018903c604d80f1172600f2078d3590012074c236917b241e00a205ac041008e009c20383a1007a071c07884330e3602ec09b80331da610b41ab87c1013602d48bb88c10bce1c8c0f7839d0646052c40040f1874200f402380eb0029019e09b802d008e058c0848041076e020408240418782019c02081f301e20f0400a806701360efc0238a73026e0184a03802f105e083a078c1f3078200541d28067007a100404d848b041e0efc0238dc701a5019e03383c10029019e03380170e9601b2033c067007a07cc1df804701d703ac2db80d281d71e7410740d38b3200ba033d28f03e6100422483a503060e3c0d2838b1b62083c0338047105e00bc03081371da62084a13816305a21f141e782552361031e0a680f91a6902ee18980b10efe0e4a058c505016102d609b809b007a011c0a4820e81630c4c2e480b5078202c43988733226a451c13182571f32442487f40b58b920a0a058c3c1062603dc18980990efe0c4c9ea84110d6e09cc2e4843b07b60e6c175813d20fe428412990b0811f0b8c97b4051a592023a027c04702c60142006c04f00060034058808f002a4fac2cc8025016a108401940b5810a011c1da87af005d0276001808e809f501c09b80bb009e1664116404f801a013c21b809d004a04b41d580b50b3e046a05ac0b51da61f1c3d6852f010604849bf82d0817702748d481f110ba08fa04ec0b1008d013e00680b1238a501c027818703fa060411b81fb0176103421083af089620443e194910139013e0129407238a013c00a82691041013ea0391c50162013a05dc181060a07ea027c17f047e0f1424d9534801b00345c9801501ea02c40128df7008e04b4146885d104200bc0278136816304346eb810d0162043407a8df7172606c408680f51bee2e4c00a8271017e04dc139811280630acc18c8030816f0ff424a40b1818203d40048dd112960f940ce81a304124dd40ca40958f0217d40bc40678ec21e0202fc56703bd00d605d86bb16b90026033805f0a7617a49cd800901620c442ce85a30b4e02dc06980c7012a00d4097849f025218543a58733073e016e33d927e806b05ec06b83d1200a402c79e9007006a15d4413825d237a400407e805a81af) (ReplayFast.packedGroup 6 0x22dc05e8c5302b2029c29f91ad117222ec42487e90ab2155c373835f041a0a2460485a7001502b604a80250142002400282f9015a175445b80bd02721a1c1e586a8815b10042b781ad173e0ebc0c681a920c61de45d440a1803a00fc1df83a5012a002400282f90e961cec07383cb0141029605680a4814302f405040ad804a103404a80050b46026e2d3809b18a5029604a801d18850156052805500ce3e8a052cfab00e6453a04ec09d2281018e7b490bf00c6432204fcf712186018c867409d9f2e01cc89e409b877201f204ac01d238a00fa049c01d001232143568028810302047b2408fa186436402a90ce811b0e642c8847680c3018404690bd00aa431a046c06d00ca42e2043c6dd0e9d018686290bb00c24342042cfb100c6456a041c0331ee1005601a86bb002902068688007217501fe03f8f611ece01847b14045a5d2011203fc07f217a018c863407f80d6001c85c404590ea0e7a00ec01d000a14ec3bf80af0012169c2ce93cf271e011403f9233114e04ac2d186b70626039474e848d23e64964264873b1ee5007600480050efe168c29d859d271e1adc01485a72496063c348801c80ff1a0c28e84af2a8e04fa03ec02f149901de3418fc4800f130c00340758a5e001a039c4c1000d01b625f800680d712f400340678976001a032c4b9000d018e25b800680c312d400340558966001a025c4c5000d00c61958030808b04ec09440418baa22c40228868807f0c64004831e8077168c3068607265d000e001859d01f606b2019c083000d009e003802710e636f2018c3bf2a9d00be0438006805b13bc06b8006801711ec003c00b000d007e2d1800480170094002877f0016007c01683c3000a050c2b7877f018a03a4017402d805a00cc002877f0016007e2d18031003d00ce0028143189100b601681e7007200143bf8d01081e0f0c9c08199005d00b601280050b461dfc0058be902c60cdc00fc17b202500363bf80048017002c003c0071a9d002e0058003000a024420985d51af235b46248aff003e003413d942b285236dc6648435281a1af4471400d800a322c00687dd199100360018c4900162bfc00280911af251b43e987ad01c24d440538303001a047a00fc00b15fe000c6248005012235e49a880a70baa0be400f8c8b061e0a64664946d01c21f4c3b387ad0a56047c939807f08b61d1c936401f800a35b40058aff26a24db4025827b10ce1adc35680931ed200360408b82801703640024007801a2fa41ff8033000a002c1b58caf1a62001c22487a315fe007ca4887c31022112c1d78b82801b002c002800d0049001e00285a3000a00ec003800b000a0dac698802d273600fc6458b8318920ff41d78176805b002c6b7800506d634c45f483ff005a2e0a01ec3b901d9001e019800519920bf42008c8b0b464e6c6b78b8317d200140038d7906d634c4016803b8b3a35d201bc53b000900cea22800b9af2001e00580071915002e01d94250015001e002844900662fa420c8401007a00ec0038025012e00dc4ef8cfd061a0ee404080411842179c34487ca8083027c1e28f5e806f00cc5f480250802001c01b880f1182010469881db1c82047442d8c48808300dc4078005089200cc5f4800703921d5401d8669231a1e8c6248401084a071c2f3868902e61f2c6624037889200cc5f48025039210043aa8007084a114442c80370f4500ce01d80331a62100403a803b10221f0ca48800a806700cc20a84010eaa001c2128449077e049c408845105f20b843d14033807a00ec2128032807b010401285b71892001c002803d1add01060028007084a015408e82811a620ccc02040558eaa072c1fd8337084a0014028805517d2175420c809f069634c43e481eb004a21641d7832510ba11944078cc726120dec37e824a80ab2084ab140518b2a0012020cbe91042009201ec79d02bd00ee0038016806f46346984007970600dc6248007007316740024037884a00142d18d6f1b8e011c01b8d75280e02fc698866f17d100de29f80e31d8634c2019c30d032633f2018c15926da0f42003c3b90bce1004a0e8395091634c410c800717d229cc0878d00800f0ee420081d10862122c08e8007016e35a2017c0c51a6206b4081402d831a0ebcabe402780c6009c81084c52045009e26184c12051008e346827501b900561d88ce4801b1de43ba836b0b3a066413c400797ce4e6c6444005801a001419b8007000a009c0e98403004604b40f98015007a062421481c7001a0eac192802d032e54ac12f87cf035a4b5c15a809a805b001401381d30806008c09681f3002a00f40c48429038e00341d58325006601ac21a877b01363fe434f86bd0f9e1f443fd837926ca1e2a013c027001a04cc011812d03e6005401e81890852071c006800507560c947fc869f0d7a1f3c3e887fb080e0de43c58223058608e40194027801a001419b8006802b003400a806d004e005c77581d2802b00543bd800c804f00540068003026e0714011812d03e600141d5806d1b62005c37e80270c22053c0194015804604b404d8005005a07ca006c00503e6008c09680310066003400b8015005e026c48f8389041d00be0188033001a005c3088015807a00bc002801507f607cc011812d03b6026a017c0310066001400a83fb004604b40f983ab27d6122c107400d8062)))) (q (q (ReplayFast.packedGroup 6 0x7c28380e1007605443708086806b01f402a807d003a00e401a88750086416c036905c808701f4021906b049e4152021c06d207d00d6006903a803b003403e801d006a026c04f403f8a2600ea01ac07d00a90076006807d00c21d1c0474015823201d4077400d80fa00e400f9329001a005400e402d83d2411a00ec0251036008a00ac67b091d003600e80b5001a01f400a843d03ee22543aa850b00d1005603e801d006e02d40169329007200544c68023004900b60248892803b01f400f80bf00fa007c8f9807d003e005402480530099005603e801f091d003600681cd07ce0fb40e58039003a06ac03c8015073500761f383ed073a00563998e80801b01f400f932b16620f7c1f6835d0006005472c400380fa00e400f801d0d2200b400680570012000c01f807d0086001a016c01d001a015c0048003007e00e4012807d003e21cc016803514fd00b602b802c8087003402b80032a6e00e4012811d011601f401c801d001a015c0048003007e009400f80c1008e05ec016c0291b3500760068057001200fc03e801d001a015c0048003004a00b42708220805b01f400f932b001a015c0048003007e00e4012802d00a615ac249874f00860304048825a808705ec91c840f2941002603e80968007003403e800301be0262001c003007e003403e801f0132010c004817b00b5010e0068039019203140d6403f806e01f404b800d004a00dc03e8083002d00c63aa805d00b100b601680311b3606cc0dc806720b100c601680b91b3606d47aa80651ea1009e01c8026805b029c021902700ce40a2013c02d00ee009c97080310e9601aa018c01f004e4ccc00f8027007e00c497080b7009b0094331804f014900b600f8027007e00c401692e1009a1d2c02dc025005202747b2404d803e009c34880af0166147a018d32b00be243c20b80308087029c06d804b204900fe01c8027003e00f64c6848e805b009c970801f266600f2013c01f01020024021802d0b1601ec059803f24b6009c0268dad0e9602c40278024809b0024a9d40438102002493f8043009a016c2c58060810347fc0148080800f034c050800700964192035c06b01b2030c0338fb480d745948ad806b1f61030e03280d881733e4c7c880651f2902c601b808d0159027680481b9215901ce004803e805f01cc04e802f00ce434a017c02f0e8e3eda017c09d005e02c47d48faf00ca3eca058c0b10096019c8ae40b1a2c201ac8ac409d81364392039c02f219101a604980b50ba202c4397862b09190166049807b01960382017d0e501363da4017807321a501463a38088805f00bc0288f1b1e02196415240519ce6014428390bf0172475402c405180a2030c017915524f641a401281b70e9a0272028d1d500a2016643a806900b10146061802f0952554c0289329004a47cc81581b320d9030e0178fa11f6619642468491001e0144439402f805e3e84071858b2652030c01240e38d1e21d48ea8058805f00bc01240e18166141c34e40a7814e3d1206fc009012d015601b80968017002c02a40db80d601947a240d9a2be012c7d540b1816202d42ae869c80df01bc01240d7a15a42bc03690a881a73d4c7a7806d1ea901062638ef900260102065c1550a22163c44b400580124c0c27481448007000c00240418082001201dc03b0009013602680048193050c00240c181f60012057c0af000902fe34580048123024400240bb86b6001205cc57f000902de4588004816b181c00240b38bd20012058c5d3000902b630a80048137184c00240958c1e0012049c60d000902362ea8004811349cc00240358e4e001200ac015006902163e4800480fb169c002406990e6003c98740558a7e15c2014c029002d007602a801c80c7062c091405780120262023c875011900fe1568004802b0ee400a403d8012051a014c075005100760429152801300142d18063007200746b08009007202540318c568013001401e8047116e04ac09c8093084600942ea803900c6007400482f9007e1a1c02b94e707fa203c4089177118245ec034869f25ae4f6474481830d7a1bf441f8d4080d3032c3ad4047808e00942db803900c6363201ec07d00d210040128095000a026c03e80690072018c01282f9084600f46c6407d80c600e45fd406980c600e400e8bdd00c6002401c801d1902356c01280890f8245dc2048095187e00142d380ad1ac64b5c692803f087601f41d283b700d233d2056c00500c6002401c801d1902356c0128409012a30fc1b58d2503120ec4abe40ab9ec201b47b340a79e8e01947a140a5a012402c0258f3c81470294051807300da3e52052d1391f26001c89f40a39f1e012c89d40a1a0d601cc83340938baa028a031c56f004a002417c80a100c6024ca9f805722ee0ff40534063815600142d385a30012029435b80250142062c2b7809500c6410433d8dad242a0502031c095000a02cc1a7816d208207e403140ab800a169c00480a50d6e0094050818b0ade025409a88b70156016c82040ab814215bc0128009012602aca9f80570f9e1f0c7678028814b0be401280a1015a007c05240adaa7e10048bb80a7901e53a2052c047014a00746ae40a5905e0092050c009012a028405e8025008e28bc00f8c528143025400e8c43014a025405080ad06562e9c04a8009000a0be476080b3082e) (ReplayFast.packedGroup 4 0x3c94f84af0d3a189c318827f00221ad2004c093006e037c06684c70c66004c31080078a9a0382002c03700061d3403e800500124ca403f4005800a000c39d8001006e1d2c01c802d0239001601b80030e9a01f401c801f001201fc01e8037003e01f4001874d001201fc99980b70e960efc012804f2025000e006807d004a007400a80070006024c04a8005001601c495880d7036a401486f806d21b1002e05181b701563d92001c755002a001c00e8025000601f401c801f004e002c01480350045002e0128037023a06340c58071008a010428892ff18a6031c054800b173d008e0138015000e00740128023007600a672c81b71b4d009e01387330111009e0288015000e01f401c801d10ea0094013803f00e601f400a800d004a001c05181b700523d9201fc39f007d009e03e8039003a21d400a839f0eaa001c012801f004e00fe0458d410312315a013c0cd0c6602cc0e581f51296146c3119470802b01f400e803124f6009a003c01d004a01f401c801f000e4c0c43980050eaa00fc0e48a7f01b9001603e8039003a21d439b839f10e64c0c0128003003e02340498a7f000a1a3400a8d9a807f001c3a380b3015a00d600e807d00724c0c01280230a0e00fa003c01d004a003403e8035000e008c718803b8eaa024c05a809b0072)) (q (ReplayFast.packedGroup 3 0x12bc53f801b00de001a000c07d003e00e40018005001200bc01b87450e76143c012851110ea1d34000956f1eb63d9c7b68f6b1e6e07fc33c86470daa1a5c16387b8801b000c39d80050a1e02ec03e80310a224bfc012801f0072002401b83a5023a1adc01780d52ad602f40198062801700dc00f803900fa02d404980050016003c0108009001a03840a88011019e1444009400f80fa024c002801f0072002405a800b001a03842888037253e00640078011019e004e08b80168023078406880b6801f00e400f807d0126001400180b5001621d43a6817d06aa4882006c1cf039207340378a7f0055002e28380370026) (q (ReplayFast.packedGroup 1 0x1486c90df00da012c86184cf1ee1001600080030e961d3403e90d921be01948674001803e00e403e80050012024c005800d00020a7c31c8515010a) (ReplayFast.packedGroup 0 0x80030e961d3403e8039003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33088 : (runProg 6 (evenMask 217) (s33088,get4 s33088 0) p33088).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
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
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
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
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h16 h20 h46 h56 h62 h64 h76 h80 h84 h102 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s33088 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3589,(R (R Z7188 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4486,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5186,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z6120,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u20 Z158 20),Z3800,(R (R Z7407 u16 16) u80 80),(R u20 Z158 20)⟩,⟨Z1111,Z4707,Z1111,Z1111⟩,⟨Z1729,Z5458,Z1729,Z1729⟩,⟨(R u113 Z2605 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4050 u76 76),Z7522,(R u103 Z344 103)⟩,⟨(R u20 Z1206 20),Z4867,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R Z1946 u46 46),Z5611,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z3012,Z6552,Z3012,Z3012⟩⟩,⟨⟨(R Z511 u76 76),Z4212,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1385,(R Z5015 u76 76),Z1385,Z1385⟩,⟨(R u108 Z2218 108),(R Z5801 u102 102),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R (R Z3314 u120 120) u126 126),Z6812,(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3635,Z7249,(R u65 Z28 65)⟩,⟨Z934,Z4527,Z934,Z934⟩,⟨(R u29 Z1555 29),Z5237,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2498 49),Z6186,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3852,(R (R Z7429 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z1138,Z4754,Z1138,Z1138⟩,⟨(R Z1791 u39 39),(R (R Z5505 u56 56) u120 120),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2731,Z6404,Z2731,Z2731⟩⟩,⟨⟨(R Z375 u16 16),(R Z4083 u76 76),Z7582,(R Z375 u16 16)⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z4915 u76 76),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u103 Z2025 103),Z5653,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u124 Z3034 124),Z6664,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z555,Z4251,Z555,Z555⟩,⟨Z1411,Z5062,Z1411,Z1411⟩,⟨(R u108 Z2279 108),Z5960,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3353,Z6843,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3691,(R (R Z7302 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R u20 Z991 20),(R Z4594 u102 102),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u93 Z1593 93),Z5263,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2519 113),Z6270,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z276,Z3880,(R (R Z7451 u16 16) u80 80),Z276⟩,⟨Z1160,Z4800,Z1160,Z1160⟩,⟨Z1831,(R (R Z5538 u56 56) u120 120),Z1831,Z1831⟩,⟨Z2805,Z6450,Z2805,Z2805⟩⟩,⟨⟨Z402,(R (R (R Z4108 u56 56) u76 76) u120 120),Z7707,Z402⟩,⟨Z1322,(R (R Z4957 u76 76) u102 102),Z1322,Z1322⟩,⟨(R u45 Z2090 45),(R (R Z5694 u56 56) u120 120),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z6754,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4373,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u124 Z1446 124),Z5110,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2319 109),Z5998,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3451,(R Z6931 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3759,Z7349,(R u1 Z99 1)⟩,⟨(R u20 Z1007 20),Z4655,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1655 u80 80),(R Z5422 u102 102),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2555 113),(R (R Z6312 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z308,Z4002,(R (R Z7480 u16 16) u80 80),Z308⟩,⟨Z1186,(R Z4829 u102 102),Z1186,Z1186⟩,⟨(R u108 Z1858 108),Z5580,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2933 113),Z6500,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z470,(R (R Z4175 u56 56) u120 120),Z7803,Z470⟩,⟨Z1356,(R (R Z4982 u76 76) u102 102),Z1356,Z1356⟩,⟨(R u108 Z2173 108),(R (R Z5739 u56 56) u120 120),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3228,(R (R Z6783 u16 16) u80 80),Z3228,Z3228⟩⟩,⟨⟨(R Z720 u80 80),Z4430,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1488 93),Z5147,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2386 45),Z6056,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3501,(R (R Z7070 u16 16) u80 80),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3595,(R (R Z7194 u16 16) u80 80),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4495,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1508 29),(R Z5213 u102 102),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u108 Z2467 108),Z6132,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z163,Z3816,(R (R Z7411 u16 16) u80 80),Z163⟩,⟨Z1118,(R (R Z4720 u56 56) u120 120),Z1118,Z1118⟩,⟨Z1736,Z5467,Z1736,Z1736⟩,⟨(R u113 Z2616 113),Z6354,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z353,(R Z4056 u76 76),Z7533,Z353⟩,⟨(R u20 Z1213 20),(R (R Z4885 u56 56) u120 120),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u103 Z2006 103),(R Z5619 u102 102),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z3019,(R Z6568 u64 64),Z3019,Z3019⟩⟩,⟨⟨Z518,(R Z4219 u102 102),Z518,Z518⟩,⟨Z1391,(R (R Z5023 u76 76) u102 102),Z1391,Z1391⟩,⟨(R u108 Z2223 108),(R (R (R Z5807 u56 56) u102 102) u120 120),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3320,Z6821,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,Z7266,(R u65 Z32 65)⟩,⟨(R u20 Z945 20),(R (R Z4539 u56 56) u120 120),(R u20 Z945 20),(R u20 Z945 20)⟩,⟨(R u29 Z1565 29),Z5246,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2507 113),Z6216,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z249,Z3856,(R (R Z7434 u16 16) u80 80),Z249⟩,⟨Z1143,(R (R Z4764 u56 56) u120 120),Z1143,Z1143⟩,⟨(R u103 Z1808 103),Z5516,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2744,Z6412,Z2744,Z2744⟩⟩,⟨⟨Z380,(R (R Z4088 u76 76) u102 102),(R Z7611 u64 64),Z380⟩,⟨Z1278,(R Z4922 u76 76),Z1278,Z1278⟩,⟨(R u103 Z2029 103),(R (R Z5659 u56 56) u120 120),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z3044,Z6680,Z3044,Z3044⟩⟩,⟨⟨(R Z559 u76 76),Z4327,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u20 Z1415 20),Z5072,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u108 (R Z2290 u76 76) 108),(R (R Z5972 u16 16) u80 80),(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z3385,Z6851,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3710,Z7309,(R u65 Z65 65)⟩,⟨(R u20 Z995 20),(R Z4602 u102 102),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1606,(R (R Z5273 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u49 Z2524 49),(R Z6292 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z287,Z3885,(R (R Z7456 u16 16) u80 80),Z287⟩,⟨Z1169,(R (R Z4809 u56 56) u120 120),Z1169,Z1169⟩,⟨(R Z1843 u44 44),(R (R Z5547 u56 56) u120 120),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2828,Z6458,Z2828,Z2828⟩⟩,⟨⟨(R u1 Z408 1),Z4123,(R Z7726 u64 64),(R u1 Z408 1)⟩,⟨Z1330,(R Z4965 u76 76),Z1330,Z1330⟩,⟨(R u109 Z2121 109),(R (R Z5704 u56 56) u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3096 124),(R Z6763 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4400,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1469 29),Z5122,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2323 109),Z6012,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3456,(R (R Z6936 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3763,Z7357,(R u1 Z104 1)⟩,⟨(R u20 Z1015 20),Z4670,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5432,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2575,(R (R Z6318 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R Z325 u39 39),(R Z4016 u102 102),(R (R (R Z7485 u16 16) u64 64) u80 80),(R Z325 u39 39)⟩,⟨Z1192,Z4838,Z1192,Z1192⟩,⟨(R u108 Z1862 108),Z5593,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u62 Z2952 62),Z6516,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z476,Z4188,Z476,Z476⟩,⟨Z1360,(R Z4991 u76 76),Z1360,Z1360⟩,⟨(R u108 Z2178 108),(R Z5755 u102 102),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z6788 u16 16) u80 80),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z745 u16 16),Z4450,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1492 93),(R (R Z5153 u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6066,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3531,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,(R (R Z7200 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z908,(R (R Z4500 u56 56) u120 120),Z908,Z908⟩,⟨(R u93 Z1528 93),Z5224,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2475,Z6152,Z2475,Z2475⟩⟩,⟨⟨(R Z189 u76 76),Z3821,(R (R Z7418 u16 16) u80 80),(R Z189 u76 76)⟩,⟨Z1124,(R Z4739 u76 76),Z1124,Z1124⟩,⟨(R Z1761 u102 102),(R Z5476 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6368,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z359,(R Z4070 u76 76),(R Z7556 u64 64),Z359⟩,⟨Z1230,(R (R Z4900 u56 56) u120 120),Z1230,Z1230⟩,⟨(R u103 Z2010 103),Z5632,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z3023 u60 60),Z6588,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z531,Z4231,Z531,Z531⟩,⟨Z1400,(R Z5041 u76 76),Z1400,Z1400⟩,⟨Z2235,(R (R Z5843 u56 56) u120 120),Z2235,Z2235⟩,⟨Z3327,Z6830,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3656,(R Z7291 u64 64),(R u1 Z37 1)⟩,⟨Z979,Z4562,Z979,Z979⟩,⟨(R u29 Z1569 29),Z5251,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2511 113),(R (R Z6234 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z260,Z3868,(R (R Z7439 u16 16) u80 80),Z260⟩,⟨Z1147,Z4772,Z1147,Z1147⟩,⟨Z1818,(R Z5523 u102 102),Z1818,Z1818⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),Z6432,(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z386,(R Z4099 u76 76),Z7635,Z386⟩,⟨(R u93 Z1292 93),(R Z4927 u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2045,(R (R Z5668 u56 56) u120 120),Z2045,Z2045⟩,⟨(R u124 Z3083 124),(R (R Z6716 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z563 u76 76),Z4342,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u20 Z1421 20),Z5091,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 Z2308 45),Z5982,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3399,(R Z6862 u64 64),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3719,Z7320,(R u65 Z69 65)⟩,⟨(R u20 Z999 20),(R (R (R Z4606 u56 56) u102 102) u120 120),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5284 u102 102),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2530 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z296 u102 102),(R Z3975 u76 76),(R (R Z7462 u16 16) u80 80),(R Z296 u102 102)⟩,⟨Z1173,Z4815,Z1173,Z1173⟩,⟨(R u108 Z1849 108),(R (R (R Z5555 u56 56) u102 102) u120 120),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2835 u120 120),Z6472,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4146,Z7742,(R u65 Z441 65)⟩,⟨Z1342,(R Z4969 u76 76),Z1342,Z1342⟩,⟨Z2146,(R Z5718 u102 102),Z2146,Z2146⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6770,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z671,(R (R Z4406 u56 56) u120 120),Z671,Z671⟩,⟨(R u29 Z1474 29),(R Z5129 u102 102),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2328 109),(R Z6026 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3463,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3769,(R (R Z7398 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R u93 Z1076 93),(R (R Z4679 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5439 u56 56) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2579 49),(R (R Z6329 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 Z333 103),Z4031,Z7490,(R u103 Z333 103)⟩,⟨Z1197,(R (R Z4845 u56 56) u120 120),Z1197,Z1197⟩,⟨Z1871,(R Z5599 u102 102),Z1871,Z1871⟩,⟨(R u62 Z2965 62),(R Z6532 u64 64),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z502,Z4202,Z502,Z502⟩,⟨Z1370,(R (R (R Z4998 u56 56) u76 76) u120 120),Z1370,Z1370⟩,⟨Z2203,Z5773,Z2203,Z2203⟩,⟨Z3259,(R (R (R Z6792 u16 16) u64 64) u80 80),Z3259,Z3259⟩⟩,⟨⟨Z750,(R (R Z4454 u56 56) u120 120),Z750,Z750⟩,⟨(R u93 Z1496 93),(R Z5160 u102 102),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2420 109),Z6080,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3563,Z7107,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,Z7240,(R u65 Z24 65)⟩,⟨(R Z930 u84 84),Z4516,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1534 93),(R (R Z5231 u56 56) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2493 49),(R (R Z6173 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3842,(R (R Z7423 u16 16) u80 80),(R (R Z193 u76 76) u84 84)⟩,⟨Z1133,(R (R (R Z4747 u56 56) u76 76) u120 120),Z1133,Z1133⟩,⟨(R Z1786 u39 39),(R (R Z5495 u56 56) u120 120),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2687 49),Z6386,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z366,(R Z4076 u76 76),Z7572,Z366⟩,⟨(R (R Z1249 u84 84) u120 120),(R Z4910 u76 76),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u103 Z2019 103),Z5642,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u124 Z3029 124),(R Z6628 u64 64),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z538,(R (R Z4238 u56 56) u120 120),Z538,Z538⟩,⟨Z1407,(R (R (R Z5053 u56 56) u76 76) u120 120),Z1407,Z1407⟩,⟨(R u124 (R u108 Z2271 108) 124),(R (R Z5865 u56 56) u120 120),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3335,(R Z6838 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3674,(R (R Z7296 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R Z985 u84 84),(R (R Z4575 u56 56) u120 120),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u93 Z1583 93),Z5257,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2515 113),Z6244,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z265,Z3876,(R (R Z7444 u16 16) u80 80),Z265⟩,⟨Z1152,Z4777,Z1152,Z1152⟩,⟨Z1824,Z5531,Z1824,Z1824⟩,⟨(R (R Z2785 u102 102) u126 126),Z6444,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z395,(R Z4104 u76 76),Z7689,Z395⟩,⟨Z1310,(R Z4936 u76 76),Z1310,Z1310⟩,⟨(R u103 Z2063 103),(R (R (R Z5676 u56 56) u102 102) u120 120),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u124 Z3087 124),Z6736,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z579,(R (R Z4355 u56 56) u120 120),Z579,Z579⟩,⟨(R u20 Z1430 20),(R (R Z5098 u56 56) u120 120),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2315 109),Z5990,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3432,(R (R Z6886 u16 16) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3737,Z7344,(R u1 Z89 1)⟩,⟨(R u20 Z1003 20),(R Z4619 u102 102),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1647,Z5302,Z1647,Z1647⟩,⟨(R u113 Z2551 113),(R (R Z6306 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z300,Z3982,(R (R (R Z7467 u16 16) u64 64) u80 80),Z300⟩,⟨Z1180,(R (R Z4822 u56 56) u120 120),Z1180,Z1180⟩,⟨(R u108 Z1853 108),Z5571,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u49 Z2907 49),Z6488,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z459,Z4162,Z7771,Z459⟩,⟨Z1350,(R Z4978 u76 76),Z1350,Z1350⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5724 u102 102),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R Z6779 u16 16) u80 80),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z714,Z4424,Z714,Z714⟩,⟨(R u93 Z1484 93),Z5137,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2381 u102 102) u126 126),Z6046,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3488,Z7057,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3793,(R (R Z7402 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1091,(R (R Z4694 u56 56) u120 120),Z1091,Z1091⟩,⟨Z1712,(R (R Z5450 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u49 Z2590 49),(R (R Z6336 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z340,(R (R Z4036 u56 56) u120 120),(R Z7500 u64 64),Z340⟩,⟨Z1201,Z4852,Z1201,Z1201⟩,⟨Z1936,(R (R Z5604 u56 56) u120 120),Z1936,Z1936⟩,⟨(R u124 Z2988 124),Z6538,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z507 u76 76),Z4207,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1381,(R Z5007 u76 76),Z1381,Z1381⟩,⟨(R Z2210 u44 44),(R (R Z5785 u56 56) u120 120),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 Z3296 124),Z6801,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R Z774 u80 80),Z4467,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1500,Z5177,Z1500,Z1500⟩,⟨(R u109 Z2424 109),(R Z6098 u64 64),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3574,(R Z7162 u64 64),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3591,(R (R Z7191 u16 16) u80 80),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4487,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1505 29),(R (R Z5189 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6124,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z159,Z3810,(R (R Z7408 u16 16) u80 80),Z159⟩,⟨Z1114,(R (R Z4717 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1730,Z5459,Z1730,Z1730⟩,⟨(R u113 Z2613 113),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4051 u76 76),Z7525,(R u103 Z345 103)⟩,⟨(R u20 Z1207 20),(R (R (R Z4872 u56 56) u102 102) u120 120),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R Z1948 u46 46),(R (R Z5613 u56 56) u120 120),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z3015,Z6554,Z3015,Z3015⟩⟩,⟨⟨Z512,Z4213,Z512,Z512⟩,⟨Z1388,(R (R (R Z5017 u56 56) u76 76) u120 120),Z1388,Z1388⟩,⟨(R u108 Z2219 108),(R Z5802 u102 102),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3317,Z6813,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3639,Z7251,(R u65 Z29 65)⟩,⟨Z936,Z4531,Z936,Z936⟩,⟨(R u29 Z1556 29),(R Z5238 u102 102),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2502 49),Z6190,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3853,(R (R Z7430 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1139,Z4756,Z1139,Z1139⟩,⟨(R u103 Z1796 103),Z5509,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2734,Z6406,Z2734,Z2734⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4085 u76 76) u102 102),Z7583,(R Z377 u16 16)⟩,⟨Z1254,(R Z4916 u76 76),Z1254,Z1254⟩,⟨(R u103 Z2026 103),(R Z5654 u102 102),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u124 Z3035 124),Z6668,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z556,Z4318,Z556,Z556⟩,⟨Z1412,(R Z5064 u102 102),Z1412,Z1412⟩,⟨(R u124 (R u108 Z2280 108) 124),Z5964,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3359,(R Z6847 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3703,(R (R Z7304 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R u20 Z992 20),(R Z4596 u102 102),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u93 Z1594 93),(R (R Z5264 u56 56) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2521 113),Z6272,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z281,Z3881,(R (R (R Z7452 u16 16) u64 64) u80 80),Z281⟩,⟨Z1161,Z4801,Z1161,Z1161⟩,⟨Z1834,Z5541,Z1834,Z1834⟩,⟨(R Z2809 u56 56),Z6452,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z403 u80 80),(R Z4118 u76 76),(R Z7711 u64 64),(R Z403 u80 80)⟩,⟨Z1323,(R Z4960 u76 76),Z1323,Z1323⟩,⟨Z2107,Z5697,Z2107,Z2107⟩,⟨(R u124 Z3093 124),Z6755,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4374,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u124 Z1452 124),(R (R Z5111 u56 56) u120 120),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2320 109),Z6000,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3452,(R (R Z6932 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3760,(R Z7352 u64 64),(R u1 Z100 1)⟩,⟨(R u20 Z1008 20),Z4656,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R Z1656 u80 80),Z5425,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2556 113),(R (R Z6313 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z317,Z4004,(R (R Z7481 u16 16) u80 80),Z317⟩,⟨Z1187,Z4833,Z1187,Z1187⟩,⟨(R u108 Z1859 108),(R (R Z5583 u56 56) u120 120),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2934 113),Z6502,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z471,(R (R Z4176 u56 56) u120 120),Z7806,Z471⟩,⟨Z1357,(R Z4986 u76 76),Z1357,Z1357⟩,⟨(R u108 Z2175 108),Z5742,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3229,(R (R Z6784 u16 16) u80 80),Z3229,Z3229⟩⟩,⟨⟨(R Z721 u80 80),(R Z4434 u102 102),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1489 93),(R Z5148 u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2394 45),Z6058,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3506,(R (R Z7071 u16 16) u80 80),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3596,(R (R Z7196 u16 16) u80 80),(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4497 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5218 u56 56) u120 120),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2469,Z6136,Z2469,Z2469⟩⟩,⟨⟨Z174,Z3817,(R (R Z7412 u16 16) u80 80),Z174⟩,⟨Z1119,(R Z4733 u76 76),Z1119,Z1119⟩,⟨Z1737,(R (R Z5469 u56 56) u120 120),Z1737,Z1737⟩,⟨(R u113 Z2617 113),Z6358,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z354,(R Z4062 u76 76),Z7552,Z354⟩,⟨Z1215,Z4888,Z1215,Z1215⟩,⟨(R u103 Z2007 103),(R Z5620 u102 102),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R Z3020 u60 60),Z6578,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z519,(R Z4220 u102 102),Z519,Z519⟩,⟨Z1394,(R (R (R (R Z5025 u56 56) u76 76) u102 102) u120 120),Z1394,Z1394⟩,⟨(R u108 Z2224 108),(R (R (R Z5813 u56 56) u102 102) u120 120),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3321,Z6823,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3647,Z7278,(R u65 Z34 65)⟩,⟨Z953,(R (R Z4540 u56 56) u120 120),Z953,Z953⟩,⟨(R u29 Z1566 29),Z5247,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2508 113),Z6226,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z251,Z3857,(R (R Z7435 u16 16) u80 80),Z251⟩,⟨Z1144,Z4767,Z1144,Z1144⟩,⟨(R u103 Z1809 103),(R (R Z5517 u56 56) u120 120),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u62 Z2751 62),Z6416,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z382,(R Z4094 u76 76),Z7618,Z382⟩,⟨(R u93 Z1281 93),(R Z4923 u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2030,Z5662,Z2030,Z2030⟩,⟨Z3051,(R Z6688 u64 64),Z3051,Z3051⟩⟩,⟨⟨(R Z560 u76 76),(R Z4333 u102 102),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1416,Z5088,Z1416,Z1416⟩,⟨(R u45 Z2302 45),Z5974,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3393,(R Z6855 u64 64),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3713,Z7310,(R u65 Z66 65)⟩,⟨(R u20 Z996 20),(R Z4603 u102 102),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1627 u16 16),(R Z5279 u102 102),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2525 49),(R (R Z6293 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z290,Z3886,(R (R Z7458 u16 16) u80 80),Z290⟩,⟨Z1170,Z4812,Z1170,Z1170⟩,⟨(R Z1844 u44 44),(R Z5552 u102 102),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u103 Z2830 103),Z6460,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u1 Z420 1),Z4124,Z7733,(R u1 Z420 1)⟩,⟨Z1335,(R Z4966 u76 76),Z1335,Z1335⟩,⟨(R u109 Z2122 109),(R Z5708 u102 102),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 (R u108 Z3097 108) 124),(R (R Z6764 u16 16) u80 80),(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4402,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1470 29),(R (R Z5123 u56 56) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2324 109),Z6016,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3458,(R (R Z6938 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3764,Z7371,(R u65 Z115 65)⟩,⟨Z1042,Z4675,Z1042,Z1042⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5434 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2576 49),(R (R Z6320 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z328,Z4022,(R (R Z7486 u16 16) u80 80),Z328⟩,⟨Z1193,(R Z4840 u102 102),Z1193,Z1193⟩,⟨Z1863,(R (R Z5594 u56 56) u120 120),Z1863,Z1863⟩,⟨(R u62 Z2953 62),Z6518,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z478,Z4195,Z478,Z478⟩,⟨Z1363,(R (R Z4993 u76 76) u102 102),Z1363,Z1363⟩,⟨Z2182,(R Z5756 u102 102),Z2182,Z2182⟩,⟨Z3242,(R (R Z6789 u16 16) u80 80),Z3242,Z3242⟩⟩,⟨⟨(R Z746 u16 16),Z4451,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1493 93),Z5156,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2411 109),Z6068,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3536,Z7085,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u65 Z21 65)⟩,⟨Z926,Z4510,Z926,Z926⟩,⟨(R u93 Z1529 93),(R Z5226 u102 102),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u108 Z2478 108),Z6160,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨(R Z190 u84 84),Z3822,(R (R Z7419 u16 16) u80 80),(R Z190 u84 84)⟩,⟨Z1127,(R Z4740 u76 76),Z1127,Z1127⟩,⟨Z1762,(R (R (R Z5477 u56 56) u102 102) u120 120),Z1762,Z1762⟩,⟨(R u124 Z2662 124),Z6378,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z360,(R Z4071 u76 76),(R Z7560 u64 64),Z360⟩,⟨Z1235,(R Z4906 u76 76),Z1235,Z1235⟩,⟨(R u103 Z2011 103),(R (R Z5634 u56 56) u120 120),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R Z3024 u60 60),(R Z6600 u64 64),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z535,Z4232,Z535,Z535⟩,⟨Z1402,(R Z5042 u76 76),Z1402,Z1402⟩,⟨Z2241,(R (R Z5849 u56 56) u120 120),Z2241,Z2241⟩,⟨Z3328,Z6831,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3665,(R (R Z7293 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z980,Z4567,Z980,Z980⟩,⟨(R u93 Z1580 93),Z5252,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2512 113),(R (R Z6236 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z261,Z3873,(R (R Z7441 u16 16) u80 80),Z261⟩,⟨Z1148,Z4773,Z1148,Z1148⟩,⟨Z1819,Z5525,Z1819,Z1819⟩,⟨(R (R Z2782 u120 120) u126 126),Z6436,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z389,(R Z4100 u76 76),Z7637,Z389⟩,⟨(R u93 Z1293 93),(R (R Z4928 u76 76) u102 102),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2048,(R Z5673 u102 102),Z2048,Z2048⟩,⟨(R u124 (R u108 Z3084 108) 124),Z6720,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨Z567,Z4346,Z567,Z567⟩,⟨(R u20 Z1424 20),(R Z5093 u102 102),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),Z5984,(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3424,Z6869,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3722,Z7321,(R u65 Z70 65)⟩,⟨(R u20 Z1000 20),(R (R (R Z4607 u56 56) u102 102) u120 120),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z5294 u56 56) u120 120),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2531 49),(R (R Z6300 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z297 u102 102),(R Z3976 u76 76),(R (R Z7463 u16 16) u80 80),(R Z297 u102 102)⟩,⟨Z1175,(R Z4817 u102 102),Z1175,Z1175⟩,⟨Z1850,(R Z5558 u102 102),Z1850,Z1850⟩,⟨Z2893,Z6474,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z446 65),Z4147,(R Z7747 u64 64),(R u65 Z446 65)⟩,⟨Z1344,(R Z4972 u76 76),Z1344,Z1344⟩,⟨Z2156,(R Z5719 u102 102),Z2156,Z2156⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6771,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R (R Z4407 u56 56) u120 120),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u29 Z1475 29),Z5132,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2356 109),(R Z6028 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3464,Z6949,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3771,(R (R Z7399 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R u93 Z1077 93),(R (R Z4680 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5443,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2586 49),(R (R Z6330 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z334,Z4032,Z7491,Z334⟩,⟨Z1198,Z4848,Z1198,Z1198⟩,⟨(R Z1894 u39 39),Z5601,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R Z2970 u60 60),Z6533,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z503,Z4203,Z503,Z503⟩,⟨Z1375,(R Z5001 u76 76),Z1375,Z1375⟩,⟨Z2205,Z5774,Z2205,Z2205⟩,⟨Z3260,Z6793,Z3260,Z3260⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4455 u56 56) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1497 93),(R (R (R Z5161 u56 56) u102 102) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2421 109),Z6082,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3566,Z7112,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,Z7245,(R u65 Z25 65)⟩,⟨(R Z931 u84 84),(R Z4519 u102 102),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1552 u126 126),Z5234,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2495 49),(R (R Z6174 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3847,(R (R Z7425 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1134,(R Z4750 u76 76),Z1134,Z1134⟩,⟨(R Z1787 u39 39),Z5498,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2708 113),Z6394,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z369,(R Z4078 u76 76),Z7573,Z369⟩,⟨(R (R Z1250 u84 84) u120 120),(R Z4911 u76 76),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R u103 Z2021 103),(R (R Z5643 u56 56) u120 120),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u124 Z3030 124),Z6656,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z550,(R (R Z4239 u56 56) u120 120),Z550,Z550⟩,⟨Z1408,Z5058,Z1408,Z1408⟩,⟨(R u108 Z2273 108),Z5930,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3337,Z6839,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3675,(R (R Z7297 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R Z986 u84 84),(R (R Z4576 u56 56) u120 120),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u93 Z1590 93),(R Z5259 u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2516 113),Z6246,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z267,Z3877,(R (R Z7445 u16 16) u80 80),Z267⟩,⟨Z1154,(R (R Z4780 u56 56) u120 120),Z1154,Z1154⟩,⟨Z1825,Z5532,Z1825,Z1825⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R Z6446 u64 64),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z398,(R (R (R Z4105 u56 56) u76 76) u120 120),Z7691,Z398⟩,⟨Z1311,(R Z4952 u76 76),Z1311,Z1311⟩,⟨(R u103 Z2065 103),(R Z5679 u102 102),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u124 (R u108 Z3088 108) 124),(R Z6747 u64 64),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4356 u56 56) u120 120),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1436 u60 60),Z5101,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u109 Z2316 109),Z5992,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3433,(R (R Z6902 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3741,Z7345,(R u1 Z90 1)⟩,⟨(R u20 Z1004 20),(R Z4620 u102 102),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1650,(R (R Z5303 u56 56) u120 120),Z1650,Z1650⟩,⟨(R u113 Z2552 113),(R (R Z6308 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z302,Z3983,(R (R Z7474 u16 16) u80 80),Z302⟩,⟨Z1181,Z4825,Z1181,Z1181⟩,⟨Z1854,(R (R Z5573 u56 56) u120 120),Z1854,Z1854⟩,⟨(R u49 Z2908 49),(R Z6490 u64 64),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z460,Z4167,(R Z7775 u64 64),Z460⟩,⟨Z1353,(R Z4979 u76 76),Z1353,Z1353⟩,⟨(R Z2161 u46 46),Z5732,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R Z6780 u16 16) u80 80),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z715,Z4426,Z715,Z715⟩,⟨(R u93 Z1485 93),(R Z5139 u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2382,Z6050,Z2382,Z2382⟩,⟨Z3489,Z7062,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3794,(R (R Z7403 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z1095,(R (R Z4695 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1723,Z5453,Z1723,Z1723⟩,⟨(R u49 Z2591 49),(R (R Z6338 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u103 Z341 103),Z4046,Z7516,(R u103 Z341 103)⟩,⟨(R u20 Z1202 20),(R (R Z4855 u56 56) u120 120),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1937,Z5607,Z1937,Z1937⟩,⟨(R Z2997 u126 126),Z6540,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z508 u76 76),Z4208,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1382,(R (R (R Z5008 u56 56) u76 76) u120 120),Z1382,Z1382⟩,⟨(R Z2211 u44 44),(R Z5796 u102 102),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 Z3297 124),(R Z6805 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z776,Z4470,Z776,Z776⟩,⟨(R u29 Z1501 29),(R (R Z5179 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2435,(R Z6100 u64 64),Z2435,Z2435⟩,⟨Z3575,(R (R Z7173 u16 16) u80 80),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3593,(R (R Z7192 u16 16) u80 80),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4490,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1506 29),Z5210,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z6126,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u20 Z160 20),Z3811,(R (R Z7409 u16 16) u80 80),(R u20 Z160 20)⟩,⟨Z1116,(R (R Z4718 u56 56) u120 120),Z1116,Z1116⟩,⟨Z1733,(R (R Z5460 u56 56) u120 120),Z1733,Z1733⟩,⟨(R u113 Z2614 113),Z6350,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4052 u76 76),Z7527,(R u103 Z346 103)⟩,⟨Z1209,(R Z4875 u102 102),Z1209,Z1209⟩,⟨(R Z1949 u46 46),Z5616,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z3016,Z6560,Z3016,Z3016⟩⟩,⟨⟨Z513,Z4215,Z513,Z513⟩,⟨Z1389,(R Z5020 u76 76),Z1389,Z1389⟩,⟨(R u108 Z2220 108),(R (R (R Z5803 u56 56) u102 102) u120 120),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3318,(R Z6817 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3642,Z7257,(R u65 Z30 65)⟩,⟨(R u20 Z941 20),Z4535,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u29 Z1557 29),Z5240,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2505 49),Z6210,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z244,Z3854,(R (R Z7432 u16 16) u80 80),Z244⟩,⟨Z1140,Z4757,Z1140,Z1140⟩,⟨(R u103 Z1797 103),(R Z5512 u102 102),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u62 Z2742 62),Z6408,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4086 u76 76) u102 102),(R Z7587 u64 64),(R Z378 u16 16)⟩,⟨(R u29 Z1255 29),(R (R (R Z4917 u56 56) u76 76) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2027 103),Z5657,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z3038,(R Z6672 u64 64),Z3038,Z3038⟩⟩,⟨⟨Z557,Z4322,Z557,Z557⟩,⟨Z1413,Z5068,Z1413,Z1413⟩,⟨(R u124 (R u108 Z2282 108) 124),Z5968,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨Z3375,Z6848,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3707,(R (R Z7305 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R u20 Z993 20),(R Z4598 u102 102),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u93 Z1595 93),Z5267,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2522,Z6276,Z2522,Z2522⟩⟩,⟨⟨Z284,Z3882,(R (R Z7453 u16 16) u80 80),Z284⟩,⟨Z1164,Z4802,Z1164,Z1164⟩,⟨Z1837,(R Z5542 u102 102),Z1837,Z1837⟩,⟨(R (R Z2810 u39 39) u56 56),Z6454,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4119 u76 76),Z7718,(R Z404 u80 80)⟩,⟨Z1327,(R Z4961 u76 76),Z1327,Z1327⟩,⟨(R u109 Z2110 109),(R (R Z5698 u56 56) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z6756,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4376,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5114,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2321 109),Z6006,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3454,(R (R Z6934 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3761,Z7354,(R u1 Z101 1)⟩,⟨(R u20 Z1009 20),(R (R Z4659 u56 56) u120 120),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R Z1657 u80 80),(R (R Z5427 u56 56) u120 120),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2557 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z322 u39 39),Z4007,(R (R (R Z7482 u16 16) u64 64) u80 80),(R Z322 u39 39)⟩,⟨Z1190,(R (R Z4834 u56 56) u120 120),Z1190,Z1190⟩,⟨Z1860,Z5587,Z1860,Z1860⟩,⟨Z2942,Z6510,Z2942,Z2942⟩⟩,⟨⟨Z472,Z4186,(R Z7807 u64 64),Z472⟩,⟨Z1358,(R (R (R Z4987 u56 56) u76 76) u120 120),Z1358,Z1358⟩,⟨(R u108 Z2176 108),(R (R Z5743 u56 56) u120 120),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z6785 u16 16) u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z722,Z4442,Z722,Z722⟩,⟨(R u93 Z1490 93),Z5150,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2395 45),Z6062,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3512,(R (R Z7074 u16 16) u80 80),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R (R Z7197 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z883,(R (R Z4498 u56 56) u120 120),Z883,Z883⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5221,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u108 Z2472 108),Z6146,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z180,Z3818,(R (R Z7415 u16 16) u80 80),Z180⟩,⟨Z1121,(R Z4736 u76 76),Z1121,Z1121⟩,⟨(R Z1759 u102 102),(R Z5474 u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2626,Z6362,Z2626,Z2626⟩⟩,⟨⟨Z356,(R Z4063 u76 76),Z7553,Z356⟩,⟨(R u20 Z1218 20),(R (R Z4890 u56 56) u120 120),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u103 Z2008 103),(R (R (R Z5621 u56 56) u102 102) u120 120),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R Z3021 u60 60),Z6580,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z522,Z4226,Z522,Z522⟩,⟨Z1395,(R (R Z5028 u76 76) u102 102),Z1395,Z1395⟩,⟨(R u108 Z2225 108),(R (R Z5839 u56 56) u120 120),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3325,(R Z6828 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z35,Z3649,Z7280,Z35⟩,⟨Z954,Z4550,Z954,Z954⟩,⟨(R u29 Z1567 29),Z5248,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2509 113),(R Z6232 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z255,Z3861,(R (R Z7436 u16 16) u80 80),Z255⟩,⟨Z1145,Z4770,Z1145,Z1145⟩,⟨(R u103 Z1810 103),Z5520,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u62 Z2754 62),Z6426,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z383,(R Z4095 u76 76),(R Z7622 u64 64),Z383⟩,⟨(R u93 Z1286 93),(R Z4924 u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2041,(R Z5663 u102 102),Z2041,Z2041⟩,⟨(R u124 Z3079 124),(R Z6700 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4334 u102 102),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u20 Z1418 20),Z5089,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 Z2303 45),Z5978,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3395,Z6857,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3716,Z7314,(R u65 Z67 65)⟩,⟨(R u20 Z997 20),(R Z4604 u102 102),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1628 u64 64),(R Z5280 u102 102),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2527 49),(R (R Z6294 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z294,(R (R Z3958 u56 56) u120 120),(R (R Z7459 u16 16) u80 80),Z294⟩,⟨Z1171,Z4813,Z1171,Z1171⟩,⟨(R u108 Z1846 108),(R Z5553 u102 102),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u103 Z2832 103),Z6462,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u65 Z434 65),Z4138,Z7735,(R u65 Z434 65)⟩,⟨Z1336,(R Z4967 u76 76),Z1336,Z1336⟩,⟨Z2133,Z5710,Z2133,Z2133⟩,⟨(R u124 (R u108 Z3098 108) 124),Z6768,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4403,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1471 29),Z5126,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2325 109),Z6020,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3460,(R (R Z6941 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3765,Z7383,(R u65 Z116 65)⟩,⟨(R u29 Z1044 29),Z4676,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5436,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2577 49),(R (R Z6326 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u103 Z330 103),Z4026,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u103 Z330 103)⟩,⟨Z1195,Z4842,Z1195,Z1195⟩,⟨(R u108 Z1864 108),Z5597,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u62 Z2963 62),Z6524,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z491,Z4196,Z491,Z491⟩,⟨Z1364,(R Z4995 u76 76),Z1364,Z1364⟩,⟨Z2187,(R (R (R Z5757 u56 56) u102 102) u120 120),Z2187,Z2187⟩,⟨Z3246,(R (R Z6790 u16 16) u80 80),Z3246,Z3246⟩⟩,⟨⟨(R Z747 u16 16),Z4452,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1494 93),(R Z5158 u102 102),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2412 109),Z6070,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3540,Z7086,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3617,Z7212,(R u65 Z22 65)⟩,⟨Z927,Z4511,Z927,Z927⟩,⟨(R u93 Z1531 93),Z5228,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2485 u80 80),(R Z6165 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3823,(R (R Z7421 u16 16) u80 80),(R (R Z191 u76 76) u84 84)⟩,⟨Z1128,(R (R Z4742 u76 76) u102 102),Z1128,Z1128⟩,⟨(R Z1763 u102 102),Z5489,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R Z2677 u84 84) u120 120),Z6382,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z363,(R Z4074 u76 76),Z7567,Z363⟩,⟨Z1241,(R Z4908 u76 76),Z1241,Z1241⟩,⟨(R u103 Z2013 103),Z5637,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u124 Z3026 124),Z6606,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z536,Z4235,Z536,Z536⟩,⟨Z1403,(R (R (R Z5043 u56 56) u76 76) u120 120),Z1403,Z1403⟩,⟨(R u108 Z2269 108),(R (R Z5853 u56 56) u120 120),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3331,Z6833,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3671,(R (R Z7294 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R Z983 u84 84),Z4571,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u93 Z1581 93),Z5253,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2513 113),Z6238,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z262,Z3874,(R (R Z7442 u16 16) u80 80),Z262⟩,⟨Z1149,Z4774,Z1149,Z1149⟩,⟨Z1821,Z5527,Z1821,Z1821⟩,⟨(R (R Z2783 u102 102) u120 120),Z6438,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z391,(R Z4102 u76 76),(R Z7642 u64 64),Z391⟩,⟨Z1304,(R Z4932 u76 76),Z1304,Z1304⟩,⟨(R (R Z2053 u39 39) u56 56),(R Z5674 u102 102),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u124 Z3085 124),Z6732,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z568,Z4351,Z568,Z568⟩,⟨Z1425,Z5096,Z1425,Z1425⟩,⟨(R u109 Z2313 109),Z5986,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3427,(R Z6873 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3733,Z7324,(R u65 Z71 65)⟩,⟨(R u20 Z1001 20),(R (R (R Z4608 u56 56) u102 102) u120 120),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5298,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2532 49),(R (R Z6302 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z298 u102 102),Z3978,(R (R Z7465 u16 16) u80 80),(R Z298 u102 102)⟩,⟨Z1177,Z4820,Z1177,Z1177⟩,⟨Z1851,Z5567,Z1851,Z1851⟩,⟨(R u49 Z2895 49),Z6476,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4152,Z7754,(R u65 Z447 65)⟩,⟨Z1347,(R Z4974 u76 76),Z1347,Z1347⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5720 u102 102),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6773,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R (R Z4408 u56 56) u120 120),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u29 Z1477 29),Z5133,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2359 109),Z6034,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3465,Z6953,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3773,(R (R Z7400 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R u93 Z1082 93),Z4690,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5445 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2587 49),(R (R Z6332 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z4034 u56 56) u120 120),Z7495,(R u103 Z335 103)⟩,⟨Z1199,Z4849,Z1199,Z1199⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5602,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u124 Z2976 124),Z6534,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z504,Z4204,Z504,Z504⟩,⟨Z1376,(R (R Z5003 u76 76) u102 102),Z1376,Z1376⟩,⟨Z2206,(R (R Z5775 u56 56) u120 120),Z2206,Z2206⟩,⟨Z3261,Z6795,Z3261,Z3261⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4456 u56 56) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1498 93),(R Z5164 u102 102),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6084,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3569,(R Z7127 u64 64),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,(R Z7247 u64 64),(R u65 Z26 65)⟩,⟨(R Z932 u84 84),Z4525,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1553,Z5235,Z1553,Z1553⟩,⟨(R u49 Z2496 49),Z6182,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3848,(R (R Z7426 u16 16) u80 80),(R u1 Z207 1)⟩,⟨Z1135,Z4751,Z1135,Z1135⟩,⟨(R Z1788 u39 39),(R (R Z5499 u56 56) u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2713 113),(R Z6398 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z372,(R Z4079 u76 76),(R Z7577 u64 64),Z372⟩,⟨(R Z1251 u120 120),(R (R Z4912 u76 76) u102 102),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u103 Z2022 103),Z5646,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u124 Z3031 124),Z6658,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z551,(R (R Z4240 u56 56) u120 120),Z551,Z551⟩,⟨Z1409,Z5060,Z1409,Z1409⟩,⟨(R u124 (R u108 Z2274 108) 124),Z5954,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3339,Z6840,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3689,(R (R Z7299 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z988,Z4588,Z988,Z988⟩,⟨(R u93 Z1591 93),Z5261,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2517 113),Z6248,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z270,Z3878,(R (R Z7447 u16 16) u80 80),Z270⟩,⟨Z1155,Z4783,Z1155,Z1155⟩,⟨Z1828,(R Z5533 u102 102),Z1828,Z1828⟩,⟨Z2787,(R Z6448 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R Z400 u80 80),(R (R (R Z4106 u56 56) u76 76) u120 120),Z7692,(R Z400 u80 80)⟩,⟨Z1316,(R Z4954 u76 76),Z1316,Z1316⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R Z5689 u56 56) u120 120),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u124 Z3089 124),(R (R Z6749 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4366,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1440,(R Z5106 u102 102),Z1440,Z1440⟩,⟨(R u109 Z2317 109),Z5994,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3434,Z6918,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,Z7347,(R u1 Z91 1)⟩,⟨(R u20 Z1005 20),Z4650,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1653 u80 80),(R (R Z5309 u56 56) u120 120),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2553 113),(R (R Z6309 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z305,Z3993,(R (R Z7477 u16 16) u80 80),Z305⟩,⟨Z1183,Z4826,Z1183,Z1183⟩,⟨(R u108 Z1855 108),Z5576,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2927 113),Z6494,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z463,Z4171,Z7782,Z463⟩,⟨Z1354,(R Z4980 u76 76),Z1354,Z1354⟩,⟨(R u108 Z2164 108),(R (R Z5734 u56 56) u120 120),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R (R Z6781 u16 16) u80 80),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨(R Z718 u80 80),Z4427,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1486 93),Z5142,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2383 45),Z6052,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3495,(R Z7067 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3795,(R (R Z7405 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z1107,(R (R Z4696 u56 56) u120 120),Z1107,Z1107⟩,⟨Z1724,(R Z5455 u102 102),Z1724,Z1724⟩,⟨(R u113 Z2602 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u103 Z342 103),Z4047,Z7517,(R u103 Z342 103)⟩,⟨Z1203,Z4858,Z1203,Z1203⟩,⟨Z1940,(R Z5608 u102 102),Z1940,Z1940⟩,⟨Z2999,Z6546,Z2999,Z2999⟩⟩,⟨⟨(R Z509 u76 76),Z4210,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1383,(R Z5011 u76 76),Z1383,Z1383⟩,⟨(R Z2212 u44 44),(R Z5797 u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3300,Z6806,Z3300,Z3300⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4471,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1502 29),Z5182,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R Z6110 u16 16) u80 80),(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨Z3577,Z7180,Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3594,(R (R Z7193 u16 16) u80 80),(R u1 Z10 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4492,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5211,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u108 Z2466 108),Z6130,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R u20 Z161 20),Z3813,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u20 Z161 20)⟩,⟨Z1117,(R (R Z4719 u56 56) u120 120),Z1117,Z1117⟩,⟨Z1735,Z5463,Z1735,Z1735⟩,⟨(R u113 Z2615 113),Z6352,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z347,(R Z4055 u76 76),Z7529,Z347⟩,⟨(R u20 Z1212 20),Z4884,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u103 Z2004 103),(R Z5618 u102 102),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z3018,Z6564,Z3018,Z3018⟩⟩,⟨⟨Z516,Z4216,Z516,Z516⟩,⟨Z1390,(R (R Z5022 u76 76) u102 102),Z1390,Z1390⟩,⟨(R u108 Z2222 108),(R Z5806 u102 102),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3319,Z6818,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3644,Z7259,(R u65 Z31 65)⟩,⟨(R u20 Z944 20),(R (R Z4538 u56 56) u120 120),(R u20 Z944 20),(R u20 Z944 20)⟩,⟨(R u29 Z1564 29),(R (R Z5243 u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2506 113),Z6212,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z247,Z3855,(R (R (R Z7433 u16 16) u64 64) u80 80),Z247⟩,⟨Z1142,(R Z4759 u102 102),Z1142,Z1142⟩,⟨(R u103 Z1798 103),Z5514,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u62 Z2743 62),Z6410,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4087 u76 76) u102 102),Z7606,(R Z379 u16 16)⟩,⟨(R u29 Z1267 29),(R Z4920 u76 76),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u103 Z2028 103),Z5658,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z3043,Z6676,Z3043,Z3043⟩⟩,⟨⟨Z558,Z4325,Z558,Z558⟩,⟨Z1414,(R (R Z5069 u56 56) u120 120),Z1414,Z1414⟩,⟨(R u124 (R u108 Z2285 108) 124),(R (R Z5970 u16 16) u80 80),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨Z3384,Z6850,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3708,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u65 Z64 65)⟩,⟨(R u20 Z994 20),(R Z4599 u102 102),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1604,Z5271,Z1604,Z1604⟩,⟨(R u49 Z2523 49),Z6284,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z285,Z3883,(R (R Z7455 u16 16) u80 80),Z285⟩,⟨Z1167,(R Z4804 u102 102),Z1167,Z1167⟩,⟨(R Z1840 u44 44),Z5544,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u103 Z2827 103),Z6456,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z405 u80 80),(R Z4120 u76 76),(R Z7722 u64 64),(R Z405 u80 80)⟩,⟨Z1328,(R (R (R Z4962 u56 56) u76 76) u120 120),Z1328,Z1328⟩,⟨(R u109 Z2116 109),Z5701,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 (R u108 Z3095 108) 124),Z6758,(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4385 u102 102),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1468 29),Z5117,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2322 109),Z6008,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3455,(R (R Z6935 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3762,Z7356,(R u1 Z103 1)⟩,⟨(R u20 Z1010 20),(R (R Z4660 u56 56) u120 120),(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R Z1658 u80 80),Z5430,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2558 113),(R (R Z6316 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4015 u102 102),(R (R Z7484 u16 16) u80 80),(R Z323 u39 39)⟩,⟨Z1191,Z4837,Z1191,Z1191⟩,⟨(R u108 Z1861 108),(R Z5589 u102 102),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2946,Z6512,Z2946,Z2946⟩⟩,⟨⟨Z475,Z4187,(R Z7836 u64 64),Z475⟩,⟨Z1359,(R Z4990 u76 76),Z1359,Z1359⟩,⟨(R u108 Z2177 108),(R (R Z5749 u56 56) u120 120),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z6787 u16 16) u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z724,Z4446,Z724,Z724⟩,⟨(R u93 Z1491 93),Z5151,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2398 45),Z6064,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3527,(R (R Z7080 u16 16) u80 80),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R (R Z7199 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u20 Z894 20),(R (R Z4499 u56 56) u120 120),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1527 93),Z5222,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u108 Z2473 108),Z6148,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3820,(R (R Z7417 u16 16) u80 80),(R (R Z188 u76 76) u84 84)⟩,⟨Z1122,(R Z4738 u76 76),Z1122,Z1122⟩,⟨(R Z1760 u102 102),(R Z5475 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2628,Z6366,Z2628,Z2628⟩⟩,⟨⟨Z357,(R Z4064 u76 76),Z7555,Z357⟩,⟨Z1229,(R (R Z4894 u56 56) u120 120),Z1229,Z1229⟩,⟨(R u103 Z2009 103),(R Z5624 u102 102),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z3022 u60 60),Z6584,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z530,Z4227,Z530,Z530⟩,⟨Z1396,(R (R (R Z5038 u56 56) u76 76) u120 120),Z1396,Z1396⟩,⟨Z2230,Z5842,Z2230,Z2230⟩,⟨Z3326,Z6829,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3651,(R Z7286 u64 64),(R u1 Z36 1)⟩,⟨Z962,(R Z4556 u102 102),Z962,Z962⟩,⟨(R u29 Z1568 29),(R Z5249 u102 102),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2510 113),(R (R Z6233 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z256,Z3866,(R (R Z7438 u16 16) u80 80),Z256⟩,⟨Z1146,Z4771,Z1146,Z1146⟩,⟨Z1815,Z5522,Z1815,Z1815⟩,⟨(R Z2757 u56 56),Z6428,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z385,(R Z4098 u76 76),(R Z7626 u64 64),Z385⟩,⟨(R u93 Z1287 93),(R Z4926 u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2043,Z5666,Z2043,Z2043⟩,⟨(R u124 (R u108 Z3081 108) 124),(R Z6708 u64 64),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4336 u102 102),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1419,Z5090,Z1419,Z1419⟩,⟨(R u45 Z2305 45),Z5980,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3397,Z6858,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3718,Z7316,(R u65 Z68 65)⟩,⟨(R u20 Z998 20),(R (R (R Z4605 u56 56) u102 102) u120 120),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z5281 u56 56) u102 102) u120 120),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2528 49),(R (R Z6296 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z295 u102 102),(R Z3974 u76 76),(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z295 u102 102)⟩,⟨Z1172,Z4814,Z1172,Z1172⟩,⟨Z1848,(R Z5554 u102 102),Z1848,Z1848⟩,⟨(R u103 Z2833 103),Z6470,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u65 Z440 65),Z4143,(R Z7740 u64 64),(R u65 Z440 65)⟩,⟨Z1341,(R Z4968 u76 76),Z1341,Z1341⟩,⟨Z2136,(R (R Z5713 u56 56) u120 120),Z2136,Z2136⟩,⟨(R u124 Z3100 124),Z6769,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4405 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1473 29),Z5127,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2326 109),Z6024,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3462,(R (R Z6944 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3767,(R Z7391 u64 64),(R u65 Z117 65)⟩,⟨(R u93 Z1070 93),(R (R Z4677 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5438,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2578 49),(R (R Z6328 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z331,Z4027,(R (R (R Z7488 u16 16) u64 64) u80 80),Z331⟩,⟨Z1196,Z4844,Z1196,Z1196⟩,⟨Z1867,Z5598,Z1867,Z1867⟩,⟨(R u62 Z2964 62),Z6528,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z492,Z4200,Z492,Z492⟩,⟨Z1369,(R Z4997 u76 76),Z1369,Z1369⟩,⟨Z2189,(R (R Z5770 u56 56) u120 120),Z2189,Z2189⟩,⟨Z3258,(R (R Z6791 u16 16) u80 80),Z3258,Z3258⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4453 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1495 93),(R Z5159 u102 102),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6078,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3555,Z7089,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,Z7224,(R u65 Z23 65)⟩,⟨Z929,Z4515,Z929,Z929⟩,⟨(R u93 Z1532 93),Z5230,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2490 49),(R Z6168 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3830,(R (R (R Z7422 u16 16) u64 64) u80 80),(R (R Z192 u76 76) u84 84)⟩,⟨Z1132,(R Z4744 u76 76),Z1132,Z1132⟩,⟨Z1765,(R (R Z5490 u56 56) u120 120),Z1765,Z1765⟩,⟨(R u49 Z2682 49),Z6384,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z365,(R Z4075 u76 76),Z7570,Z365⟩,⟨(R Z1248 u84 84),(R Z4909 u76 76),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u103 Z2016 103),(R (R Z5639 u56 56) u120 120),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u124 Z3028 124),(R Z6626 u64 64),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z537,(R (R Z4237 u56 56) u120 120),Z537,Z537⟩,⟨Z1406,(R (R (R Z5047 u56 56) u76 76) u120 120),Z1406,Z1406⟩,⟨(R u108 Z2270 108),(R (R Z5859 u56 56) u120 120),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3333,Z6834,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3672,(R (R Z7295 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R Z984 u84 84),(R (R Z4573 u56 56) u120 120),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u93 Z1582 93),(R (R Z5254 u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2514 113),Z6242,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z263,Z3875,(R (R (R Z7443 u16 16) u64 64) u80 80),Z263⟩,⟨Z1151,(R Z4775 u102 102),Z1151,Z1151⟩,⟨Z1822,(R (R Z5528 u56 56) u120 120),Z1822,Z1822⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),Z6440,(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z392,(R Z4103 u76 76),(R Z7666 u64 64),Z392⟩,⟨Z1307,(R (R (R Z4933 u56 56) u76 76) u120 120),Z1307,Z1307⟩,⟨(R u103 Z2061 103),(R Z5675 u102 102),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u124 (R u108 Z3086 108) 124),(R (R Z6733 u16 16) u80 80),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨Z573,(R (R Z4354 u56 56) u120 120),Z573,Z573⟩,⟨(R u20 Z1427 20),Z5097,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2314 109),Z5988,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3430,(R Z6877 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z88,Z3735,(R Z7331 u64 64),Z88⟩,⟨(R u20 Z1002 20),(R Z4618 u102 102),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1641,(R (R Z5299 u56 56) u120 120),Z1641,Z1641⟩,⟨(R u113 Z2549 113),(R (R Z6304 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z299 u102 102),Z3979,(R (R Z7466 u16 16) u80 80),(R Z299 u102 102)⟩,⟨Z1179,Z4821,Z1179,Z1179⟩,⟨(R u108 Z1852 108),(R (R Z5568 u56 56) u120 120),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2902 49),Z6480,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z455,(R Z4155 u102 102),Z7770,Z455⟩,⟨Z1348,(R (R (R Z4975 u56 56) u76 76) u120 120),Z1348,Z1348⟩,⟨(R (R Z2158 u44 44) u46 46),(R (R (R Z5721 u56 56) u102 102) u120 120),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R u62 Z3176 62),(R Z6778 u64 64),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨(R Z696 u46 46),Z4422,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5134 u56 56) u120 120),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2362 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3467,Z6957,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3774,(R (R Z7401 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R u93 Z1083 93),(R (R Z4693 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5449,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2589 49),(R (R Z6334 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4035 u56 56) u120 120),Z7496,(R u103 Z336 103)⟩,⟨Z1200,(R Z4850 u102 102),Z1200,Z1200⟩,⟨Z1934,Z5603,Z1934,Z1934⟩,⟨(R u124 Z2987 124),Z6536,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z506 u76 76),Z4206,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1380,(R Z5005 u76 76),Z1380,Z1380⟩,⟨Z2209,(R (R Z5779 u56 56) u120 120),Z2209,Z2209⟩,⟨Z3263,Z6800,Z3263,Z3263⟩⟩,⟨⟨(R Z773 u80 80),Z4466,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1499 93),(R (R Z5174 u56 56) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6090,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3572,(R Z7151 u64 64),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3633,Z7248,(R u65 Z27 65)⟩,⟨(R Z933 u84 84),Z4526,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u29 Z1554 29),Z5236,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2497 49),Z6184,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3850,(R (R Z7428 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1137,Z4753,Z1137,Z1137⟩,⟨Z1789,Z5502,Z1789,Z1789⟩,⟨(R u113 Z2720 113),Z6402,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4082 u76 76),Z7580,(R Z374 u16 16)⟩,⟨(R (R Z1252 u84 84) u120 120),(R Z4914 u76 76),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R u103 Z2024 103),(R (R Z5649 u56 56) u120 120),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u124 Z3032 124),Z6660,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z554,Z4250,Z554,Z554⟩,⟨Z1410,Z5061,Z1410,Z1410⟩,⟨(R u124 (R u108 Z2276 108) 124),Z5956,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z3351,Z6842,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3690,(R (R Z7301 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R u20 Z990 20),(R Z4593 u102 102),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u93 Z1592 93),Z5262,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2518 113),Z6256,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z275,Z3879,(R (R Z7448 u16 16) u80 80),Z275⟩,⟨Z1158,Z4799,Z1158,Z1158⟩,⟨Z1830,Z5537,Z1830,Z1830⟩,⟨Z2802,Z6449,Z2802,Z2802⟩⟩,⟨⟨(R Z401 u80 80),(R (R (R Z4107 u56 56) u76 76) u120 120),Z7706,(R Z401 u80 80)⟩,⟨Z1317,(R Z4955 u76 76),Z1317,Z1317⟩,⟨(R u45 Z2084 45),Z5693,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 (R u108 Z3090 108) 124),Z6751,(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4368,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u124 Z1443 124),Z5109,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2318 109),Z5996,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3437,Z6921,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3758,Z7348,(R u1 Z92 1)⟩,⟨(R u20 Z1006 20),Z4654,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1654,Z5420,Z1654,Z1654⟩,⟨(R u113 Z2554 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z306,Z3998,(R (R (R Z7478 u16 16) u64 64) u80 80),Z306⟩,⟨Z1184,Z4827,Z1184,Z1184⟩,⟨Z1857,(R (R Z5577 u56 56) u120 120),Z1857,Z1857⟩,⟨(R u113 Z2928 113),Z6496,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z465,(R (R Z4174 u56 56) u120 120),(R Z7786 u64 64),Z465⟩,⟨Z1355,(R Z4981 u76 76),Z1355,Z1355⟩,⟨(R u108 Z2166 108),Z5737,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3211,(R (R Z6782 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R Z719 u80 80),Z4429,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1487 93),(R (R Z5144 u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2385 45),Z6054,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3496,(R (R Z7068 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z141,Z3799,(R (R Z7406 u16 16) u80 80),Z141⟩,⟨Z1108,Z4706,Z1108,Z1108⟩,⟨Z1725,Z5457,Z1725,Z1725⟩,⟨(R u113 Z2604 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z343,Z4048,(R Z7521 u64 64),Z343⟩,⟨Z1204,(R (R Z4864 u56 56) u120 120),Z1204,Z1204⟩,⟨Z1943,Z5610,Z1943,Z1943⟩,⟨Z3011,Z6548,Z3011,Z3011⟩⟩,⟨⟨Z510,Z4211,Z510,Z510⟩,⟨Z1384,(R Z5014 u76 76),Z1384,Z1384⟩,⟨(R u108 Z2217 108),(R (R (R Z5798 u56 56) u102 102) u120 120),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u124 Z3309 124),Z6807,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4472,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1503 29),(R (R Z5183 u56 56) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R Z6112 u16 16) u80 80),(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,⟨Z3587,(R Z7187 u64 64),Z3587,Z3587⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33088 ok33088)
