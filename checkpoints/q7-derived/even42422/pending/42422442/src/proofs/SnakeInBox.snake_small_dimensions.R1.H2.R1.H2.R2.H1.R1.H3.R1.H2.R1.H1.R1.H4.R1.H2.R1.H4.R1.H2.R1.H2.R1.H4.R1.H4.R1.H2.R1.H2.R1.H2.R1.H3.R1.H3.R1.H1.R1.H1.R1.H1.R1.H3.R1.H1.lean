import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s42158 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326223) (lf 134154378182736) (lf 57349)) (node (lf 48932092846103) (lf 94568200896536) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564851) (lf 109962840309806) (lf 1564851) (lf 1564851)) (node (lf 17114587295) (lf 91269867700262) (lf 17114587295) (lf 17114587295))) (node (node (lf 9740205138888510980100) (lf 3195205) (lf 1153030369411907652) (lf 9740205138888510980100)) (node (lf 1324114369164140550) (lf 100066027552796) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1153027620231119024) (lf 698139315229851656) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16577781959) (lf 1130531063107223622) (lf 16577781959) (lf 16577781959))) (node (node (lf 87420906365063) (lf 3309941) (lf 87420906365063) (lf 87420906365063)) (node (lf 97318524477583) (lf 7084333437505344225310) (lf 97318524477583) (lf 97318524477583)) (node (lf 8560226109437932765320) (lf 698140415144149006) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 17248936145) (lf 891787498916200456) (lf 17248936145) (lf 17248936145))) (node (node (lf 83418980840614172431630340) (lf 116557896908816) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702859460757) (lf 117660629778496) (lf 134702859460757) (lf 134702859460757)) (node (lf 1098999269653364884) (lf 1130537656955863062) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9372058511608756486326) (lf 134150351650836) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 2483101701) (lf 3522845) (lf 17181868148) (lf 2483101701)) (node (lf 101165338624136) (lf 7822194189957278826520) (lf 101165338624136) (lf 101165338624136)) (node (lf 4094074925) (lf 9371810779537410097204) (lf 4094074925) (lf 4094074925)) (node (lf 1594336947366314084) (lf 1130512369932877872) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 900803498022609028) (lf 3244369) (lf 1062963868517204048) (lf 900803498022609028)) (node (lf 15772000427) (lf 6715398554930970476572) (lf 15772000427) (lf 15772000427)) (node (lf 125358554259588) (lf 936833943771676680) (lf 125358554259588) (lf 125358554259588)) (node (lf 15638241481) (lf 1130538760359821392) (lf 15638241481) (lf 15638241481))) (node (node (lf 44531361898509) (lf 3359103) (lf 44531361898509) (lf 44531361898509)) (node (lf 35737416622097) (lf 9371765731446508404766) (lf 35737416622097) (lf 35737416622097)) (node (lf 16040681671) (lf 137998239465486) (lf 16040681671) (lf 16040681671)) (node (lf 1153052362061512880) (lf 101164465455116) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 117110136283269) (lf 7822203192758487072784) (lf 117110136283269) (lf 117110136283269)) (node (lf 65424633258007) (lf 139653010145376) (lf 65424633258007) (lf 65424633258007)) (node (lf 1108007568553951430) (lf 720923) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140753864818872) (lf 9076536757075279380502) (lf 140753864818872) (lf 140753864818872)))) (node (node (node (lf 13221666949) (lf 3326247) (lf 1153035864956862502) (lf 13221666949)) (node (lf 990895282651873428) (lf 7379517368183718068248) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362592287) (lf 9371846809433940754486) (lf 4362592287) (lf 4362592287)) (node (lf 7852564549) (lf 1130512370469748792) (lf 7852564549) (lf 7852564549))) (node (node (lf 24740152582149) (lf 3473761) (lf 24740152582149) (lf 24740152582149)) (node (lf 95119232770189) (lf 7379562406379015110684) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535120453701) (lf 698139315498287116) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676909) (lf 1130537662861443182) (lf 15906676909) (lf 15906676909))) (node (node (lf 114908697059465) (lf 7822104113566684741648) (lf 114908697059465) (lf 114908697059465)) (node (lf 7717953587) (lf 100067101294636) (lf 7717953587) (lf 7717953587)) (node (lf 1712329) (lf 792718756500865044) (lf 1712329) (lf 1712329)) (node (lf 7852433461) (lf 1153035863212032012) (lf 7852433461) (lf 7852433461))) (node (node (lf 47832447049751) (lf 7822284257551779889168) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925142) (lf 7896026213243641315372) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1558297153620230170) (lf 747687708499165220) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 17249067201) (lf 135251071254566) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 10134560903) (lf 3211577) (lf 1153035865627951152) (lf 10134560903)) (node (lf 1315106070263595045) (lf 7896161310237346398232) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 17114325167) (lf 116561655005256) (lf 17114325167) (lf 17114325167)) (node (lf 7986815079) (lf 1044942876092203076) (lf 7986815079) (lf 7986815079))) (node (node (lf 774704907479523466) (lf 3178861) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 26941189349415) (lf 98966650126366) (lf 26941189349415) (lf 26941189349415)) (node (lf 57730333810761) (lf 1130512367516958732) (lf 57730333810761) (lf 57730333810761)) (node (lf 2089199) (lf 9127526408) (lf 2089199) (lf 2089199))) (node (node (lf 10134659219) (lf 6420178585559972954128) (lf 10134659219) (lf 10134659219)) (node (lf 31339638464533) (lf 109963242962996) (lf 31339638464533) (lf 31339638464533)) (node (lf 1089988771796639890) (lf 1130538756333289492) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 13798732086116386390070) (lf 1153012773601722382) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 100615985488007) (lf 6715317487938654404632) (lf 100615985488007) (lf 100615985488007)) (node (lf 106115288703129) (lf 6715425586424339398702) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101305045) (lf 1130534359360454692) (lf 15101305045) (lf 15101305045)) (node (lf 3449251) (lf 17181376568) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 155659) (lf 3391763) (lf 15838576728) (lf 155659)) (node (lf 48932092846089) (lf 105563317338136) (lf 48932092846089) (lf 48932092846089)) (node (lf 1466539) (lf 116559910174766) (lf 1466539) (lf 1466539)) (node (lf 1585320401457315920) (lf 1130533259983028262) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 84122371432583) (lf 3342661) (lf 140750642413636) (lf 84122371432583)) (node (lf 126456052433063) (lf 117658213859356) (lf 126456052433063) (lf 126456052433063)) (node (lf 1459212463588810756) (lf 16845438984) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1908841) (lf 1130537660177088582) (lf 1908841) (lf 1908841))) (node (node (lf 11745239183) (lf 3252619) (lf 11745239183) (lf 11745239183)) (node (lf 131403384971407) (lf 7895990176750040891422) (lf 131403384971407) (lf 131403384971407)) (node (lf 1663051) (lf 1130493675953225742) (lf 1663051) (lf 1663051)) (node (lf 15906709681) (lf 1044909887320686600) (lf 15906709681) (lf 15906709681))) (node (node (lf 99516339626131) (lf 6641602564839673528336) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424759956) (lf 116561655005256) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426915254355) (lf 11141341222) (lf 65426915254355) (lf 65426915254355)) (node (lf 17249001705) (lf 792714904183635988) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 4630618117) (lf 3473695) (lf 1153029267752779812) (lf 4630618117)) (node (lf 221203) (lf 6715398552731947221016) (lf 221203) (lf 221203)) (node (lf 499757) (lf 9371846808334429126708) (lf 499757) (lf 499757)) (node (lf 1925351) (lf 138000521166896) (lf 1925351) (lf 1925351))) (node (node (lf 5033287691) (lf 3424599) (lf 1153055658985029712) (lf 5033287691)) (node (lf 1417261) (lf 7822203199355556839452) (lf 1417261) (lf 1417261)) (node (lf 1468220762355195910) (lf 1044920334828765192) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 7315742795) (lf 138004547862616) (lf 7315742795) (lf 7315742795))) (node (node (lf 26939175837705) (lf 3506559) (lf 26939175837705) (lf 26939175837705)) (node (lf 97318524526737) (lf 9371810767442782191646) (lf 97318524526737) (lf 97318524526737)) (node (lf 14966907023) (lf 1071941932995690510) (lf 14966907023) (lf 14966907023)) (node (lf 7986896947) (lf 129751768203276) (lf 7986896947) (lf 7986896947))) (node (node (lf 7822230218758660702340) (lf 7084360451406527102992) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93696104730989123407855638) (lf 7822203208151649861676) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553853078) (lf 16846225512) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 25502318652) (lf 8560226081394077073430) (lf 25502318652) (lf 25502318652)))) (node (node (node (lf 1006706695) (lf 3359023) (lf 828759094365454384) (lf 1006706695)) (node (lf 10551960965571011592206) (lf 9371765728147973521432) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8523341879) (lf 7896161326730020814902) (lf 8523341879) (lf 8523341879)) (node (lf 16443580645) (lf 138001058037816) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887580933094851559428) (lf 3162467) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 97318390243469) (lf 9371810766343270563868) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933703852103) (lf 16845471756) (lf 48933703852103) (lf 48933703852103)) (node (lf 69826438291503) (lf 6493884492663606050824) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 114910844559497) (lf 85771570872336) (lf 114910844559497) (lf 114910844559497)) (node (lf 12148170899) (lf 116559775957036) (lf 12148170899) (lf 12148170899)) (node (lf 14027399313) (lf 882790749048438804) (lf 14027399313) (lf 14027399313)) (node (lf 134706483601589) (lf 91268994875406) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 87421443301523) (lf 7822320286348798918672) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737953558581) (lf 7822284272944942678060) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056413) (lf 828752501791981604) (lf 2056413) (lf 2056413)) (node (lf 3162371) (lf 108863462883376) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208351879) (lf 3473723) (lf 1098975073886994480) (lf 11208351879)) (node (lf 125906229502117) (lf 6346391615862070296604) (lf 125906229502117) (lf 125906229502117)) (node (lf 35738222010417) (lf 9371909869724328706120) (lf 35738222010417) (lf 35738222010417)) (node (lf 7449927751) (lf 1130534361507938372) (lf 7449927751) (lf 7449927751))) (node (node (lf 17043571204107) (lf 3309933) (lf 17043571204107) (lf 17043571204107)) (node (lf 61026184060967) (lf 1294366) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912455614661) (lf 137998105247756) (lf 114912455614661) (lf 114912455614661)) (node (lf 140203773485231) (lf 17180983304) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7748434236364146507923) (lf 7379409277394614468624) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93089501971846011145191444) (lf 123157382692916) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327403610181) (lf 747682760361295894) (lf 64327403610181) (lf 64327403610181)) (node (lf 17114783987) (lf 1153018271159943182) (lf 17114783987) (lf 17114783987))) (node (node (lf 6715326495144419672198) (lf 7895909108658213191704) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 864792845495992472) (lf 7896017207143898185774) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510338135) (lf 1130538757407031332) (lf 6510338135) (lf 6510338135)) (node (lf 3178761) (lf 127556503011396) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204357) (lf 3277079) (lf 2097240) (lf 1204357)) (node (lf 101715094462613) (lf 117657945423896) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056363) (lf 9371900848231422787630) (lf 2056363) (lf 2056363)) (node (lf 123709958095056) (lf 1130537658029604902) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 110510650499205) (lf 3260743) (lf 936857580050448454) (lf 110510650499205)) (node (lf 1400875) (lf 6715389547731715719196) (lf 1400875) (lf 1400875)) (node (lf 125908377215173) (lf 1130494775062216712) (lf 125908377215173) (lf 125908377215173)) (node (lf 1621353597059760200) (lf 138002668650576) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 96217938911367) (lf 3187075) (lf 96217938911367) (lf 96217938911367)) (node (lf 8781505959783715651750) (lf 98966650126366) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027415751) (lf 828747553117241358) (lf 14027415751) (lf 14027415751)) (node (lf 17248886993) (lf 1153052355618258952) (lf 17248886993) (lf 17248886993))) (node (node (lf 99516339658901) (lf 94567664025616) (lf 99516339658901) (lf 99516339658901)) (node (lf 1499191) (lf 1736788) (lf 1499191) (lf 1499191)) (node (lf 65426915254295) (lf 12349300792) (lf 65426915254295) (lf 65426915254295)) (node (lf 17248985273) (lf 96767089967126) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 9463472261) (lf 3195173) (lf 7674638259462424887334) (lf 9463472261)) (node (lf 1269899) (lf 7822203197156533583896) (lf 1269899) (lf 1269899)) (node (lf 12953559197) (lf 9371909858729212428340) (lf 12953559197) (lf 12953559197)) (node (lf 1876069) (lf 1071953478740197424) (lf 1876069) (lf 1876069))) (node (node (lf 11476787339) (lf 3359067) (lf 1153055660864077932) (lf 11476787339)) (node (lf 26941055082509) (lf 7379508363183486566428) (lf 26941055082509) (lf 26941055082509)) (node (lf 15503794375) (lf 1130534357481406472) (lf 15503794375) (lf 15503794375)) (node (lf 15906726059) (lf 138005219033176) (lf 15906726059) (lf 15906726059))) (node (node (lf 10035244958226898321416) (lf 83572547584016) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 11879702673) (lf 9371846796239801221150) (lf 11879702673) (lf 11879702673)) (node (lf 999913480043151502) (lf 698140415546802196) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16577880243) (lf 6789194529629104635916) (lf 16577880243) (lf 16577880243))) (node (node (lf 17044108140563) (lf 9371756716550672252944) (lf 17044108140563) (lf 17044108140563)) (node (lf 135802102669479) (lf 98967589650476) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348809) (lf 16846274670) (lf 53332287348809) (lf 53332287348809)) (node (lf 1720444884026638398) (lf 114360215797796) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 1543626759) (lf 3244337) (lf 1153029268558086192) (lf 1543626759)) (node (lf 122606218043535) (lf 7896071238244798824472) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575607) (lf 7822320312737077985344) (lf 12953575607) (lf 12953575607)) (node (lf 15906676933) (lf 1130537659237564472) (lf 15906676933) (lf 15906676933))) (node (node (lf 95118293049483) (lf 3309923) (lf 95118293049483) (lf 95118293049483)) (node (lf 130303739076749) (lf 116558702215196) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933166964745) (lf 1130494775330652172) (lf 48933166964745) (lf 48933166964745)) (node (lf 1648386740300070958) (lf 81372987424776) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 936845489248256140) (lf 6715317483540607893520) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 16308920467) (lf 100067235512366) (lf 16308920467) (lf 16308920467)) (node (lf 5839151123) (lf 936833944576983060) (lf 5839151123) (lf 5839151123)) (node (lf 134705544077493) (lf 9530179598) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 100615985504407) (lf 117657408552976) (lf 100615985504407) (lf 100615985504407)) (node (lf 1405154423445291032) (lf 7822320301741961707564) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 2056415) (lf 891802896575283236) (lf 2056415) (lf 2056415)) (node (lf 3227907) (lf 129754184122416) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13356032135) (lf 3375425) (lf 1153055656837546032) (lf 13356032135)) (node (lf 125356406571173) (lf 7379409283991684235292) (lf 125356406571173) (lf 125356406571173)) (node (lf 1441187619047702576) (lf 9371909876321398472788) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6912794663) (lf 1130538759554515012) (lf 6912794663) (lf 6912794663))) (node (node (lf 25840603750411) (lf 3260783) (lf 25840603750411) (lf 25840603750411)) (node (lf 34637770711055) (lf 139648580960286) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912455614601) (lf 1071941932861472780) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911023) (lf 1153012773199069192) (lf 16040911023) (lf 16040911023))) (node (node (lf 29139004465171) (lf 9371657637358869921808) (lf 29139004465171) (lf 29139004465171)) (node (lf 99517816152213) (lf 1490998) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544308436063486623764) (lf 1130511268676403222) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17114783959) (lf 1153035863346249742) (lf 17114783959) (lf 17114783959))) (node (node (lf 7896026205551489900678) (lf 6420178589958019465240) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 516139) (lf 100067235512366) (lf 516139) (lf 516139)) (node (lf 6376054815) (lf 1130500274633703462) (lf 6376054815) (lf 6376054815)) (node (lf 3293449) (lf 13288276038) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 80273610948740) (lf 3391773) (lf 17181802604) (lf 80273610948740)) (node (lf 84122707067016) (lf 6641602569237720039448) (lf 84122707067016) (lf 84122707067016)) (node (lf 4362575925) (lf 7896026217641687826484) (lf 4362575925) (lf 4362575925)) (node (lf 942181) (lf 1130504673351368752) (lf 942181) (lf 942181))) (node (node (lf 7379382255801213173892) (lf 3244363) (lf 1153051260267364422) (lf 7379382255801213173892)) (node (lf 7181033515) (lf 7822194192156302082076) (lf 7181033515) (lf 7181033515)) (node (lf 125358554284229) (lf 882790748243132424) (lf 125358554284229) (lf 125358554284229)) (node (lf 15638257865) (lf 1071971070926241872) (lf 15638257865) (lf 15638257865))) (node (node (lf 6420178585566483398790) (lf 3416479) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959233624260750) (lf 7379517371482252951582) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040730823) (lf 1130512367651176462) (lf 16040730823) (lf 16040730823)) (node (lf 1153052362330144976) (lf 81373255860236) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 117110136316053) (lf 6715398548333900709904) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638441930791) (lf 117661971955796) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804116164807) (lf 13288824902) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153056760913526968) (lf 10067050518) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 10000375941) (lf 3162407) (lf 1153029267886997542) (lf 10000375941)) (node (lf 1279055281468424204) (lf 7379508360984463310872) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 864795044384964764) (lf 7896071254737473241142) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 7047258149) (lf 140754334122032) (lf 7047258149) (lf 7047258149))) (node (node (lf 15944059559947) (lf 3318163) (lf 15944059559947) (lf 15944059559947)) (node (lf 90671650296583557193433100) (lf 100066027552796) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14430036103) (lf 1130538755527983112) (lf 14430036103) (lf 14430036103)) (node (lf 7315742765) (lf 1130534363923857512) (lf 7315742765) (lf 7315742765))) (node (node (lf 79724190736521) (lf 6715299469142098378768) (lf 79724190736521) (lf 79724190736521)) (node (lf 864788446912544912) (lf 9371900839435329765406) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1071978770662473870) (lf 738675560972320788) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7852679253) (lf 8781442889593360089100) (lf 7852679253) (lf 7852679253))) (node (node (lf 47832447000599) (lf 7822239221555506102288) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802505322647) (lf 7084369473998944649260) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287234073) (lf 16846340214) (lf 53332287234073) (lf 53332287234073)) (node (lf 9445881521099733975230) (lf 96768163708966) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4764917767) (lf 3424565) (lf 8560226095687728234544) (lf 4764917767)) (node (lf 999903581552459918) (lf 9371846792941266337816) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819292335) (lf 139650862661696) (lf 12819292335) (lf 12819292335)) (node (lf 15369543845) (lf 936856485035114564) (lf 15369543845) (lf 15369543845))) (node (node (lf 95118293049477) (lf 3228009) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488486540) (lf 9371900838335818137628) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535120437257) (lf 1130504670935449612) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943791) (lf 96766150443016) (lf 16040943791) (lf 16040943791))) (node (node (lf 1543675923) (lf 7822122127965194256400) (lf 1543675923) (lf 1543675923)) (node (lf 31339638579221) (lf 116559910174766) (lf 31339638579221) (lf 31339638579221)) (node (lf 14295916691) (lf 1130531059751780372) (lf 14295916691) (lf 14295916691)) (node (lf 69826975260727) (lf 17181032462) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 118209782161559) (lf 5829873772398985314328) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639157) (lf 139649520484396) (lf 12416639157) (lf 12416639157)) (node (lf 1728667) (lf 1044925283906158628) (lf 1728667) (lf 1728667)) (node (lf 3318163) (lf 17181311024) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40133315338247) (lf 3506497) (lf 1153035866164822072) (lf 40133315338247)) (node (lf 1368103) (lf 9371657643955939688476) (lf 1368103) (lf 1368103)) (node (lf 869299194305118384) (lf 698134917183275016) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15638257831) (lf 1130517868967493702) (lf 15638257831) (lf 15638257831))) (node (node (lf 9961448974183116652550) (lf 3482023) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 91277957943850287122169870) (lf 94568603549726) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128106595131529) (lf 1107970729880502284) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960209) (lf 1153018270757289992) (lf 16040960209) (lf 16040960209))) (node (node (lf 46732801155093) (lf 100065222246416) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973625493) (lf 139650191573046) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510330671253) (lf 137998776336406) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577650871) (lf 108861583835156) (lf 16577650871) (lf 16577650871))) (node (node (lf 31337759301653) (lf 86871619387416) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548467) (lf 105564793733166) (lf 1548467) (lf 1548467)) (node (lf 17114587351) (lf 891803996086911014) (lf 17114587351) (lf 17114587351)) (node (lf 3293453) (lf 13959364688) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 90117) (lf 3457297) (lf 135253889826896) (lf 90117)) (node (lf 31337759285257) (lf 95667712540696) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564843) (lf 7822320302841473335342) (lf 1564843) (lf 1564843)) (node (lf 1843297) (lf 137999850078246) (lf 1843297) (lf 1843297))) (node (node (lf 9740205143286557491204) (lf 3227973) (lf 936856480538820676) (lf 9740205143286557491204)) (node (lf 100617059360903) (lf 109961632350236) (lf 100617059360903) (lf 100617059360903)) (node (lf 1153027620096901296) (lf 1130484879457419272) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16577781927) (lf 1130533262130511942) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731956871) (lf 3162487) (lf 9731956871) (lf 9731956871)) (node (lf 131403519221927) (lf 7379481342685233922078) (lf 131403519221927) (lf 131403519221927)) (node (lf 1044945627757707400) (lf 10403037198) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 17248936113) (lf 1153030365385375752) (lf 17248936113) (lf 17248936113))) (node (node (lf 86321931657363) (lf 117657408552976) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702322458773) (lf 123158187999296) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098995421161226388) (lf 1130538756467507222) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17249001717) (lf 135249863294996) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 4630585349) (lf 3359007) (lf 17181884534) (lf 4630585349)) (node (lf 1269787) (lf 7895981166252251250712) (lf 1269787) (lf 1269787)) (node (lf 4094074909) (lf 109963242962996) (lf 4094074909) (lf 4094074909)) (node (lf 1892581) (lf 936845489918836784) (lf 1892581) (lf 1892581))) (node (node (lf 1138699) (lf 3277139) (lf 1071971067906162768) (lf 1138699)) (node (lf 11745452171) (lf 7084333436405832597532) (lf 11745452171) (lf 11745452171)) (node (lf 1630279) (lf 1130517864806744072) (lf 1630279) (lf 1630279)) (node (lf 1908937) (lf 140751448268880) (lf 1908937) (lf 1908937))) (node (node (lf 26939175854089) (lf 3383707) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737416605713) (lf 105563719991326) (lf 35737416605713) (lf 35737416605713)) (node (lf 13624729743) (lf 1044920335231418382) (lf 13624729743) (lf 13624729743)) (node (lf 1153051262549885104) (lf 114358605185036) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 6641530511650192507012) (lf 7895990169053459496976) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 65424633159703) (lf 6641611587432091074604) (lf 65424633159703) (lf 65424633159703)) (node (lf 999917328870719638) (lf 1269848) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2089211) (lf 7674593214670058078230) (lf 2089211) (lf 2089211)))) (node (node (node (lf 13221798021) (lf 3195179) (lf 1071947978161979430) (lf 13221798021)) (node (lf 990895282651873420) (lf 100065759117336) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523358271) (lf 116560447045686) (lf 8523358271) (lf 8523358271)) (node (lf 7852564517) (lf 936849887965347896) (lf 7852564517) (lf 7852564517))) (node (node (lf 24740957921293) (lf 3490145) (lf 24740957921293) (lf 24740957921293)) (node (lf 130303739125925) (lf 105563585773596) (lf 130303739125925) (lf 130303739125925)) (node (lf 48933166964805) (lf 1130484879725854732) (lf 48933166964805) (lf 48933166964805)) (node (lf 130307833233580) (lf 1130538762373087342) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 97316510998665) (lf 7895891089861657165840) (lf 97316510998665) (lf 97316510998665)) (node (lf 3691405331) (lf 105564659515436) (lf 3691405331) (lf 3691405331)) (node (lf 14027399313) (lf 1130500273425743892) (lf 14027399313) (lf 14027399313)) (node (lf 13724904574675183108148) (lf 140746884317196) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 84023517546408279848181778) (lf 7896071233846752313360) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 9076626847213796245654) (lf 9371765739143089799212) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827037) (lf 1130494776941264932) (lf 1827037) (lf 1827037)) (node (lf 17249067201) (lf 17181229094) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 11208302727) (lf 3277113) (lf 1044931877553242160) (lf 11208302727)) (node (lf 1315106069726666756) (lf 9371900836136794882072) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 17114325151) (lf 117661166649416) (lf 17114325151) (lf 17114325151)) (node (lf 7047274567) (lf 1130531062973005892) (lf 7047274567) (lf 7047274567))) (node (node (lf 774704907278172292) (lf 3195245) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 26941189349391) (lf 100066161770526) (lf 26941189349391) (lf 26941189349391)) (node (lf 48933703852041) (lf 936833944040112140) (lf 48933703852041) (lf 48933703852041)) (node (lf 17114718383) (lf 127552476479496) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161191059) (lf 6641539514444890226704) (lf 14161191059) (lf 14161191059)) (node (lf 64325255864357) (lf 1474612) (lf 64325255864357) (lf 64325255864357)) (node (lf 1744981) (lf 16845553686) (lf 1744981) (lf 1744981)) (node (lf 13798732086116386258998) (lf 6789194530728616263694) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 118208171532423) (lf 7084252369413516525592) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953526453) (lf 7084360467899201519662) (lf 12953526453) (lf 12953526453)) (node (lf 14832803997) (lf 1098968479434702884) (lf 14832803997) (lf 14832803997)) (node (lf 3514795) (lf 108864805060676) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1161938600137375748) (lf 3277077) (lf 15972810840) (lf 1161938600137375748)) (node (lf 10330573028832560988180) (lf 109961363914776) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1466523) (lf 117659421818926) (lf 1466523) (lf 1466523)) (node (lf 193520556818520) (lf 1071947981182058534) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 110510650499207) (lf 3162439) (lf 1153051260133146692) (lf 110510650499207)) (node (lf 126455515504774) (lf 139648446742556) (lf 126455515504774) (lf 126455515504774)) (node (lf 1459221259681832964) (lf 738675560167014408) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 1621353597059760200) (lf 1130538759688732742) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 96217938911371) (lf 3277175) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015105872015) (lf 9371729702649489375262) (lf 105015105872015) (lf 105015105872015)) (node (lf 181426532737034) (lf 747682759824424974) (lf 181426532737034) (lf 181426532737034)) (node (lf 17248919761) (lf 1071931485487562760) (lf 17248919761) (lf 17248919761))) (node (node (lf 117108525670547) (lf 6715389541134645952528) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002839869819446395028) (lf 117661166649416) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106587159) (lf 16845684774) (lf 48934106587159) (lf 48934106587159)) (node (lf 17249001657) (lf 1153029266679037972) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 2483200005) (lf 3490079) (lf 1153030367264423972) (lf 2483200005)) (node (lf 1286299) (lf 7084333434206809341976) (lf 1286299) (lf 1286299)) (node (lf 499741) (lf 116560312827956) (lf 499741) (lf 499741)) (node (lf 1990887) (lf 1044931880975925296) (lf 1990887) (lf 1990887))) (node (node (lf 9597722763) (lf 3490135) (lf 140753058463832) (lf 9597722763)) (node (lf 26941055131661) (lf 7895990175650529263644) (lf 26941055131661) (lf 26941055131661)) (node (lf 1468229558448218118) (lf 1130531058946473992) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 7315742763) (lf 130852286480472) (lf 7315742763) (lf 7315742763))) (node (node (lf 44531361882121) (lf 3539327) (lf 44531361882121) (lf 44531361882121)) (node (lf 11879702701) (lf 109961766567966) (lf 11879702701) (lf 11879702701)) (node (lf 16040648847) (lf 1130534357884059662) (lf 16040648847) (lf 16040648847)) (node (lf 16577896691) (lf 135249326424076) (lf 16577896691) (lf 16577896691))) (node (node (lf 7822230220957683957892) (lf 7379508356586416799760) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101717107957927) (lf 7895990184446622285868) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 15838961772) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 25502253116) (lf 1153035863883120662) (lf 25502253116) (lf 25502253116)))) (node (node (node (lf 1543577607) (lf 3457327) (lf 1153022671488221232) (lf 1543577607)) (node (lf 10551960982613777399830) (lf 7379562404179991855128) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228243487) (lf 9371900852629469298742) (lf 4228243487) (lf 4228243487)) (node (lf 15638241477) (lf 1130533261190987832) (lf 15638241477) (lf 15638241477))) (node (node (lf 9887652990688889487364) (lf 3195235) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 130304007577765) (lf 109961632350236) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729796874311) (lf 738675560435449868) (lf 57729796874311) (lf 57729796874311)) (node (lf 1648386740300103782) (lf 1152998479547695112) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 792713258540826760) (lf 6346382602065745772560) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 16308936883) (lf 117659287601196) (lf 16308936883) (lf 16308936883)) (node (lf 1728595) (lf 1130511268542185492) (lf 1728595) (lf 1728595)) (node (lf 16443547861) (lf 96766553096206) (lf 16443547861) (lf 16443547861))) (node (node (lf 100615582834835) (lf 7896107262643771342864) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339772813337) (lf 7896071249239915102252) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810587) (lf 1130504672546062372) (lf 1810587) (lf 1810587)) (node (lf 3187075) (lf 114361021104176) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355835527) (lf 3506491) (lf 1107982273275953200) (lf 13355835527)) (node (lf 125905692565637) (lf 6420178592157042720796) (lf 125905692565637) (lf 125905692565637)) (node (lf 11806208975238779568176) (lf 117661971955796) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7449927719) (lf 1098986071620747332) (lf 7449927719) (lf 7449927719))) (node (node (lf 25839664226315) (lf 3162479) (lf 25839664226315) (lf 25839664226315)) (node (lf 61026184060943) (lf 116558836432926) (lf 61026184060943) (lf 61026184060943)) (node (lf 128106595147973) (lf 1044920335097200652) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943791) (lf 1153011673687425032) (lf 16040943791) (lf 16040943791))) (node (node (lf 1220629) (lf 86871082516496) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593337364) (lf 139650057355316) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972254741) (lf 792718756635082774) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880279) (lf 828740402667782158) (lf 16577880279) (lf 16577880279))) (node (node (lf 7895918115861830975622) (lf 9371648634557661675544) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516157) (lf 9371756733043346669614) (lf 516157) (lf 516157)) (node (lf 8523620447) (lf 140748495478820) (lf 8523620447) (lf 8523620447)) (node (lf 3211529) (lf 135253084520516) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138823) (lf 3326231) (lf 135255500439656) (lf 1138823)) (node (lf 101715094462601) (lf 123155503644696) (lf 101715094462601) (lf 101715094462601)) (node (lf 2056347) (lf 9371909855430677545006) (lf 2056347) (lf 2056347)) (node (lf 140752589668560) (lf 1107976778201088038) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 110511187370117) (lf 3293511) (lf 1153035867104346182) (lf 110511187370117)) (node (lf 3154485291) (lf 7084324429206577840156) (lf 3154485291) (lf 3154485291)) (node (lf 117111478853765) (lf 1130500272620437512) (lf 117111478853765) (lf 117111478853765)) (node (lf 197919140266056) (lf 1044949473161969744) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 10671480967) (lf 3219847) (lf 10671480967) (lf 10671480967)) (node (lf 8781442908838841073806) (lf 7822230222052832739358) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16040730827) (lf 882790748645785614) (lf 16040730827) (lf 16040730827)) (node (lf 17248886961) (lf 1153055654153191432) (lf 17248886961) (lf 17248886961))) (node (node (lf 117108525703317) (lf 7822194185559232315408) (lf 117108525703317) (lf 117108525703317)) (node (lf 31339772796967) (lf 1753174) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426781003799) (lf 16845832248) (lf 65426781003799) (lf 65426781003799)) (node (lf 16443580601) (lf 101165136543766) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 10000343173) (lf 3227941) (lf 792724799788285990) (lf 10000343173)) (node (lf 1286173) (lf 7895990173451506008088) (lf 1286173) (lf 1286173)) (node (lf 12685058221) (lf 7379562420672666271798) (lf 12685058221) (lf 12685058221)) (node (lf 7315726437) (lf 1130534360165761072) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624270987) (lf 3391835) (lf 13624270987) (lf 13624270987)) (node (lf 59926672416805) (lf 98966515908636) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490512007) (lf 1098963530357309448) (lf 13490512007) (lf 13490512007)) (node (lf 16040943787) (lf 17181925464) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035389090457605750796) (lf 6346364587667236257808) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12953460909) (lf 116558836432926) (lf 12953460909) (lf 12953460909)) (node (lf 1071971074081079438) (lf 1130485979774369812) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16309182643) (lf 7231916387398939181068) (lf 16309182643) (lf 16309182643))) (node (node (lf 30238247673875) (lf 7084369458605781860368) (lf 30238247673875) (lf 30238247673875)) (node (lf 135802102669463) (lf 7822230229749414133804) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348761) (lf 16846323828) (lf 53332287348761) (lf 53332287348761)) (node (lf 14093884494345342271550) (lf 11006574628) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 2617368583) (lf 3195187) (lf 891809489148756016) (lf 2617368583)) (node (lf 855771350710796430) (lf 9371810764144247308312) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575599) (lf 9371846814931498893376) (lf 12953575599) (lf 12953575599)) (node (lf 15906676901) (lf 1130538758749208632) (lf 15906676901) (lf 15906676901))) (node (node (lf 86321394720901) (lf 3342691) (lf 86321394720901) (lf 86321394720901)) (node (lf 6936768500368374268044) (lf 117658213859356) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729259986953) (lf 792718755963994124) (lf 57729259986953) (lf 57729259986953)) (node (lf 13503584176538450182190) (lf 1153002877594271752) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 936845489248256136) (lf 7084252365015470014480) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1089971177462849682) (lf 105564793733166) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 12470512451469814947858) (lf 85222083985428) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 1103514964915290292) (lf 127552879132686) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 118208171548823) (lf 139647641436176) (lf 118208171548823) (lf 118208171548823)) (node (lf 1405158271937314840) (lf 9371846803936382615596) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1826971) (lf 1130512369127571492) (lf 1826971) (lf 1826971)) (node (lf 3260675) (lf 130853695766576) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7305658333200028598407) (lf 3408193) (lf 1153056756349190192) (lf 7305658333200028598407)) (node (lf 125355869642884) (lf 86871887822876) (lf 125355869642884) (lf 125355869642884)) (node (lf 1441187619047669808) (lf 138000520839195) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16040927463) (lf 140750642962500) (lf 16040927463) (lf 16040927463))) (node (node (lf 25840603750407) (lf 3285391) (lf 25840603750407) (lf 25840603750407)) (node (lf 61026049777679) (lf 6420241643651337650206) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595147913) (lf 1130534357749841932) (lf 128106595147913) (lf 128106595147913)) (node (lf 17114718383) (lf 6789194527430081380360) (lf 17114718383) (lf 17114718383))) (node (node (lf 46731190509587) (lf 94567664025616) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702322573461) (lf 116560447045686) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704470319301) (lf 891797948437413910) (lf 134704470319301) (lf 134704470319301)) (node (lf 17114783927) (lf 140747018534926) (lf 17114783927) (lf 17114783927))) (node (node (lf 7896026205551422750854) (lf 6715326495137909162008) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 417835) (lf 7822239238048180518958) (lf 417835) (lf 417835)) (node (lf 8523603999) (lf 1130504672680280102) (lf 8523603999) (lf 8523603999)) (node (lf 3326217) (lf 127556637229126) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1089541) (lf 3440925) (lf 135255903092846) (lf 1089541)) (node (lf 101165338640532) (lf 6715389545532692463640) (lf 101165338640532) (lf 101165338640532)) (node (lf 4362575917) (lf 9371765743541136310324) (lf 4362575917) (lf 4362575917)) (node (lf 876647) (lf 882802294390292528) (lf 876647) (lf 876647))) (node (node (lf 900799099506311300) (lf 3293515) (lf 1153052359779008582) (lf 900799099506311300)) (node (lf 10994736874783114616842) (lf 7895981168451274506268) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 116561655931012) (lf 1130511267736879112) (lf 116561655931012) (lf 116561655931012)) (node (lf 15638257865) (lf 1130534362313244752) (lf 15638257865) (lf 15638257865))) (node (node (lf 1187857) (lf 3441021) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 100066161770526) (lf 1450033) (lf 1450033)) (node (lf 14027382927) (lf 936833944174329870) (lf 14027382927) (lf 14027382927)) (node (lf 1153052362330144944) (lf 90169349013516) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 99516339626117) (lf 7084333429808762830864) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339772698647) (lf 139652204838996) (lf 31339772698647) (lf 31339772698647)) (node (lf 118211661586583) (lf 16845946950) (lf 118211661586583) (lf 118211661586583)) (node (lf 140753999134904) (lf 135249997512726) (lf 140753999134904) (lf 140753999134904)))) (node (node (node (lf 11074117765) (lf 3211559) (lf 1153030367398641702) (lf 11074117765)) (node (lf 103914386137229) (lf 98966247473176) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564735) (lf 9371810780636921724982) (lf 1564735) (lf 1564735)) (node (lf 7852630117) (lf 882806692436803640) (lf 7852630117) (lf 7852630117))) (node (node (lf 24740152582155) (lf 3375457) (lf 24740152582155) (lf 24740152582155)) (node (lf 90673421238059478307651596) (lf 7822239228152575868956) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15503777927) (lf 140747891343368) (lf 15503777927) (lf 15503777927)) (node (lf 7315693613) (lf 1130537662458789992) (lf 7315693613) (lf 7315693613))) (node (node (lf 97316511015053) (lf 7084234350616960499728) (lf 97316511015053) (lf 97316511015053)) (node (lf 1466419) (lf 9371909846634584522782) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 1130493676355878932) (lf 1712209) (lf 1712209)) (node (lf 7852679221) (lf 9002803818478277361676) (lf 7852679221) (lf 7852679221))) (node (node (lf 30238650327059) (lf 9371765723749927010320) (lf 30238650327059) (lf 30238650327059)) (node (lf 135801968320663) (lf 7379517379178834346028) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691760790363645214744) (lf 2097179) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 9445881521099197104318) (lf 114360350015526) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4765048839) (lf 3408183) (lf 8781587024572645507120) (lf 4765048839)) (node (lf 8191210140077751713934) (lf 116558433779736) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292319) (lf 7896161332227578953792) (lf 12819292319) (lf 12819292319)) (node (lf 9003074085041038983332) (lf 1130517868833275972) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 6346382602072256233604) (lf 3260777) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709974640019669132) (lf 9371909845535072895004) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57730333745221) (lf 882790748511567884) (lf 57730333745221) (lf 57730333745221)) (node (lf 17114718439) (lf 107761266884616) (lf 17114718439) (lf 17114718439))) (node (node (lf 3422724115) (lf 9371648630159615164432) (lf 3422724115) (lf 3422724115)) (node (lf 64325255864371) (lf 117659421818926) (lf 64325255864371) (lf 64325255864371)) (node (lf 16309215443) (lf 1130533258775068692) (lf 16309215443) (lf 16309215443)) (node (lf 69826975162455) (lf 6494001589552452780046) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 100615985488019) (lf 85772107743256) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288719513) (lf 7896161321232462676012) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056395) (lf 1130531060825522212) (lf 2056395) (lf 2056395)) (node (lf 3326211) (lf 114361557975096) (lf 3326211) (lf 3326211)))) (node (node (node (lf 40133852274697) (lf 3522881) (lf 1071957873766629432) (lf 40133852274697)) (node (lf 56628003266567) (lf 94568469331996) (lf 56628003266567) (lf 56628003266567)) (node (lf 9445602264933595545776) (lf 1130480481410842632) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16577847527) (lf 108862053744710) (lf 16577847527) (lf 16577847527))) (node (node (lf 87420906365067) (lf 3195253) (lf 87420906365067) (lf 87420906365067)) (node (lf 97318524510375) (lf 7822194193255813709854) (lf 97318524510375) (lf 97318524510375)) (node (lf 128107132035209) (lf 1130538755796418572) (lf 128107132035209) (lf 128107132035209)) (node (lf 17248936169) (lf 828737104132898824) (lf 17248936169) (lf 17248936169))) (node (node (lf 29139004465157) (lf 105562780467216) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702591025317) (lf 109964048269376) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470204565) (lf 1130533258909286422) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204310421687) (lf 114359142055956) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 48929945346069) (lf 7822131139562495524888) (lf 48929945346069) (lf 48929945346069)) (node (lf 1548459) (lf 7822284274044454305838) (lf 1548459) (lf 1548459)) (node (lf 14967038111) (lf 1130512369261789222) (lf 14967038111) (lf 14967038111)) (node (lf 3162383) (lf 127557308317776) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 90119) (lf 3490065) (lf 17181573200) (lf 90119)) (node (lf 48929945329673) (lf 98966247473176) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564827) (lf 7896107279136445759534) (lf 1564827) (lf 1564827)) (node (lf 53332690018385) (lf 1044926383417786406) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 9740205143287027277830) (lf 3260741) (lf 1153035866970128452) (lf 9740205143287027277830)) (node (lf 127005875364007) (lf 1277980) (lf 127005875364007) (lf 127005875364007)) (node (lf 1613893) (lf 1130485978969063432) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 1071965573368102982) (lf 15503777959) (lf 15503777959))) (node (node (lf 96217938927759) (lf 3211639) (lf 96217938927759) (lf 96217938927759)) (node (lf 105015240155279) (lf 95668115193886) (lf 105015240155279) (lf 105015240155279)) (node (lf 1044949476249747592) (lf 16845488142) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 17248919785) (lf 936823495189987336) (lf 17248919785) (lf 17248919785))) (node (node (lf 99516071190675) (lf 139647641436176) (lf 99516071190675) (lf 99516071190675)) (node (lf 6936804533563976614036) (lf 139650862661696) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098999269653250196) (lf 11007123492) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577896681) (lf 17181081620) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 1409392645) (lf 3408159) (lf 792723700276658212) (lf 1409392645)) (node (lf 237595) (lf 9371720692151699734552) (lf 237595) (lf 237595)) (node (lf 499765) (lf 7822320306140008218676) (lf 499765) (lf 499765)) (node (lf 1925349) (lf 1130517867491098672) (lf 1925349) (lf 1925349))) (node (node (lf 1006739467) (lf 3424597) (lf 1107999865461997648) (lf 1006739467)) (node (lf 15772016811) (lf 7379481341585722294300) (lf 15772016811) (lf 15772016811)) (node (lf 56630687883271) (lf 85221278679048) (lf 56630687883271) (lf 56630687883271)) (node (lf 1925227) (lf 127553751547992) (lf 1925227) (lf 1925227))) (node (node (lf 44531361898505) (lf 3408255) (lf 44531361898505) (lf 44531361898505)) (node (lf 1369121227842879504) (lf 7822284265248361283614) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16040681615) (lf 1130531059349127182) (lf 16040681615) (lf 16040681615)) (node (lf 7986913395) (lf 9395961868) (lf 7986913395) (lf 7986913395))) (node (node (lf 7822122132367603810436) (lf 9371729694952907980816) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93694038668630720082395158) (lf 6715398563727063498796) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108007568553951382) (lf 2056280) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056435) (lf 1153018271696814102) (lf 2056435) (lf 2056435)))) (node (node (node (lf 7231862348606289805445) (lf 3375405) (lf 140748629147686) (lf 7231862348606289805445)) (node (lf 8117414155484147122316) (lf 7822239225953552613400) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228309039) (lf 117659958689846) (lf 4228309039) (lf 4228309039)) (node (lf 6778560549) (lf 1130517868027969592) (lf 6778560549) (lf 6778560549))) (node (node (lf 24740957888517) (lf 3514795) (lf 24740957888517) (lf 24740957888517)) (node (lf 130303739125901) (lf 7822284264148849655836) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729259987013) (lf 698140415009931276) (lf 57729259987013) (lf 57729259987013)) (node (lf 1957999) (lf 140754334679156) (lf 1957999) (lf 1957999))) (node (node (lf 114908697043081) (lf 9371630615761105649680) (lf 114908697043081) (lf 114908697043081)) (node (lf 11289920813158069854226) (lf 109962706092076) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1843409) (lf 828747553519894548) (lf 1843409) (lf 1843409)) (node (lf 16443662549) (lf 81373390077966) (lf 16443662549) (lf 16443662549))) (node (node (lf 84023517546404981246148614) (lf 9371810759746200797200) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651826838) (lf 7379562415175108132908) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810643) (lf 792723704772952100) (lf 1810643) (lf 1810643)) (node (lf 2105569) (lf 101166881374256) (lf 2105569) (lf 2105569)))) (node (node (node (lf 13355786375) (lf 3359035) (lf 1062946276331159600) (lf 13355786375)) (node (lf 1315106070263537668) (lf 9371909843336049639448) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 9371810785588483047582) (lf 139651399532616) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7047274535) (lf 1130533261996294212) (lf 7047274535) (lf 7047274535))) (node (node (lf 774704907479523460) (lf 3244397) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 61026184060971) (lf 105563719991326) (lf 61026184060971) (lf 61026184060971)) (node (lf 57729796874249) (lf 1130517865075179532) (lf 57729796874249) (lf 57729796874249)) (node (lf 1958063) (lf 130851011411976) (lf 1958063) (lf 1958063))) (node (node (lf 12013723795) (lf 6715326490739862650896) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864341) (lf 116560312827956) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327403610195) (lf 738675561106538518) (lf 64327403610195) (lf 64327403610195)) (node (lf 13798700558169410289718) (lf 7674638246268285353998) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 118209782210711) (lf 7379400274593406222360) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416622745) (lf 7379508373079091216430) (lf 12416622745) (lf 12416622745)) (node (lf 123160135106716) (lf 1130537657895387172) (lf 123160135106716) (lf 123160135106716)) (node (lf 3547567) (lf 114362363281476) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3162391) (lf 16375513176) (lf 1106053)) (node (lf 10330573028832560988168) (lf 1245208) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 2056371) (lf 139649654702126) (lf 2056371) (lf 2056371)) (node (lf 193520556818512) (lf 1130534359494672422) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 110511187370119) (lf 3211591) (lf 1153052359644790852) (lf 110511187370119)) (node (lf 126456052375686) (lf 6420241642551826022428) (lf 126456052375686) (lf 126456052375686)) (node (lf 11953940565910847266820) (lf 1130493675550572552) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 197919140266084) (lf 140754334302278) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 10671480971) (lf 3342711) (lf 10671480971) (lf 10671480971)) (node (lf 131403384938639) (lf 7084360459103108497438) (lf 131403384938639) (lf 131403384938639)) (node (lf 1925323) (lf 1130494775464869902) (lf 1925323) (lf 1925323)) (node (lf 17248919729) (lf 140746615881736) (lf 17248919729) (lf 17248919729))) (node (node (lf 117110136283283) (lf 7084324422609508073488) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857884217955877012) (lf 123158724870216) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254343) (lf 11812429872) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577798329) (lf 140747421188116) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 4630683653) (lf 3522847) (lf 1107975676206186532) (lf 4630683653)) (node (lf 1302683) (lf 7379481339386699038744) (lf 1302683) (lf 1302683)) (node (lf 12953559221) (lf 117659824472116) (lf 12953559221) (lf 12953559221)) (node (lf 1990891) (lf 1130531061630828592) (lf 1990891) (lf 1990891))) (node (node (lf 11476770955) (lf 3211609) (lf 140753326932056) (lf 11476770955)) (node (lf 59926672416811) (lf 9371729701549977747484) (lf 59926672416811) (lf 59926672416811)) (node (lf 12027736550504451858438) (lf 1130533257969762312) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7449960523) (lf 138004682096728) (lf 7449960523) (lf 7449960523))) (node (node (lf 44533509398541) (lf 5756068777307456864272) (lf 44533509398541) (lf 44533509398541)) (node (lf 106114751783057) (lf 7822320294045380313118) (lf 106114751783057) (lf 106114751783057)) (node (lf 16040845455) (lf 1130537656418992142) (lf 16040845455) (lf 16040845455)) (node (lf 16443662547) (lf 17181016076) (lf 16443662547) (lf 16443662547))) (node (node (lf 7822230220957885309060) (lf 98965710602256) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105015777091751) (lf 9371729710346070769708) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287348821) (lf 16846258284) (lf 53332287348821) (lf 53332287348821)) (node (lf 2089087) (lf 140747555405846) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2617319431) (lf 3178801) (lf 7674728336952530599984) (lf 2617319431)) (node (lf 10551960982613777399822) (lf 105563317338136) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523341871) (lf 9371909859828724056118) (lf 8523341871) (lf 8523341871)) (node (lf 15638241445) (lf 1071957876786708536) (lf 15638241445) (lf 15638241445))) (node (node (lf 86321394720907) (lf 3228003) (lf 86321394720907) (lf 86321394720907)) (node (lf 103915728511117) (lf 7822320292945868685340) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535120453641) (lf 1130493675819008012) (lf 44535120453641) (lf 44535120453641)) (node (lf 1648378493627318318) (lf 78074452492296) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 936828446616682632) (lf 6420169578360718196752) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12282388627) (lf 139649520484396) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 891797948303196180) (lf 5839167571) (lf 5839167571)) (node (lf 16443547829) (lf 107761669537806) (lf 16443547829) (lf 16443547829))) (node (node (lf 118207768879251) (lf 9371846788543219826704) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953558553) (lf 9371810775139363586092) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827027) (lf 882795697320525860) (lf 1827027) (lf 1827027)) (node (lf 3195139) (lf 11811881008) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208417415) (lf 3522875) (lf 140749300236336) (lf 11208417415)) (node (lf 125906229436549) (lf 6715326497336932417564) (lf 125906229436549) (lf 125906229436549)) (node (lf 11806208975238779568176) (lf 139652204838996) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7986798663) (lf 1130537660042870852) (lf 7986798663) (lf 7986798663))) (node (node (lf 25839664226311) (lf 3211631) (lf 25839664226311) (lf 25839664226311)) (node (lf 25841409253391) (lf 117658348077086) (lf 25841409253391) (lf 25841409253391)) (node (lf 110514274869385) (lf 1130531059214909452) (lf 110514274869385) (lf 110514274869385)) (node (lf 17114718439) (lf 6494001586253917896712) (lf 17114718439) (lf 17114718439))) (node (node (lf 15944596496403) (lf 7822131135164449013776) (lf 15944596496403) (lf 15944596496403)) (node (lf 101716973740197) (lf 105565330604086) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327403610133) (lf 1130500273559961622) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880247) (lf 1153029266276384782) (lf 16577880247) (lf 16577880247))) (node (node (lf 7896026205551489900690) (lf 86871619387416) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 499755) (lf 7084369475098456277038) (lf 499755) (lf 499755)) (node (lf 6510338079) (lf 792724797103849499) (lf 6510338079) (lf 6510338079)) (node (lf 3227913) (lf 17181474884) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204359) (lf 3424537) (lf 17181769832) (lf 1204359)) (node (lf 101715094446217) (lf 139648178307096) (lf 101715094446217) (lf 101715094446217)) (node (lf 9224227824150015983770) (lf 100067638165556) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 140752589652176) (lf 1130538757541249062) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 110511187435657) (lf 3342663) (lf 1044943972181147718) (lf 110511187435657)) (node (lf 3020251147) (lf 7379472334386467536924) (lf 3020251147) (lf 3020251147)) (node (lf 125907571875973) (lf 828747552714588168) (lf 125907571875973) (lf 125907571875973)) (node (lf 197919140249672) (lf 1130531063778312272) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 11745222791) (lf 3375485) (lf 11745222791) (lf 11745222791)) (node (lf 8781505959783715651726) (lf 9371756724247253647390) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027415695) (lf 1130511268139532302) (lf 14027415695) (lf 14027415695)) (node (lf 15638077617) (lf 78074720927756) (lf 15638077617) (lf 15638077617))) (node (node (lf 99516071190661) (lf 9371720687753653223440) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772796951) (lf 1835104) (lf 31339772796951) (lf 31339772796951)) (node (lf 65426780905495) (lf 13154607172) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248886969) (lf 108861718052886) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 11074084997) (lf 3309861) (lf 1153018272770555942) (lf 11074084997)) (node (lf 10478020865789331144716) (lf 9371729699350954491928) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12685058205) (lf 105565330604086) (lf 12685058205) (lf 12685058205)) (node (lf 7852597349) (lf 1130537658700693552) (lf 7852597349) (lf 7852597349))) (node (node (lf 7453250302387237781643) (lf 3490139) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926672416781) (lf 7084369465202851627036) (lf 59926672416781) (lf 59926672416781)) (node (lf 118210990497927) (lf 1130537656016338952) (lf 118210990497927) (lf 118210990497927)) (node (lf 9224444023324234301610) (lf 1130533264412213352) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10035389090457605750792) (lf 6420151563962208682000) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 11879686289) (lf 117658348077086) (lf 11879686289) (lf 11879686289)) (node (lf 1071978771065159822) (lf 10403086356) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 9224480056519836713138) (lf 792710506137124876) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 30238650343447) (lf 7379517363785671557136) (lf 30238650343447) (lf 30238650343447)) (node (lf 100617327796375) (lf 7896017206044386557996) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287332425) (lf 16509747227) (lf 53332287332425) (lf 53332287332425)) (node (lf 9445881521099734106334) (lf 135250937036836) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4764852231) (lf 3277107) (lf 1153030368069730352) (lf 4764852231)) (node (lf 999886538786652302) (lf 109961363914776) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575583) (lf 116561118134336) (lf 12953575583) (lf 12953575583)) (node (lf 16443547845) (lf 891820488761327684) (lf 16443547845) (lf 16443547845))) (node (node (lf 95117487743109) (lf 3178857) (lf 95117487743109) (lf 95117487743109)) (node (lf 8707709976289488486564) (lf 139648446742556) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933703852101) (lf 1130500272888872972) (lf 48933703852101) (lf 48933703852101)) (node (lf 17114718443) (lf 1153003977105915912) (lf 17114718443) (lf 17114718443))) (node (node (lf 936845489248239752) (lf 7379400270195359711248) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1482805) (lf 109962840309806) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 137998642118676) (lf 14430150867) (lf 14430150867)) (node (lf 2023543) (lf 130851414065166) (lf 2023543) (lf 2023543))) (node (node (lf 100615582834823) (lf 9371900831738748370960) (lf 100615582834823) (lf 100615582834823)) (node (lf 106115288719541) (lf 116559775957036) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728715) (lf 90170356072484) (lf 1728715) (lf 1728715)) (node (lf 3285391) (lf 134152230699056) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122313) (lf 3440961) (lf 882806687940509752) (lf 1122313)) (node (lf 125356406513796) (lf 7822131141761518780444) (lf 125356406513796) (lf 125356406513796)) (node (lf 1441187618913452080) (lf 138004682096667) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16577798375) (lf 140754334285892) (lf 16577798375) (lf 16577798375))) (node (node (lf 81604190059559036492267526) (lf 3309935) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 91276186993368266130636814) (lf 7084324430306089467934) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128107132035269) (lf 1098963530625744908) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040960233) (lf 7674638242969750470664) (lf 16040960233) (lf 16040960233))) (node (node (lf 29139004497941) (lf 95667175669776) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916265447589) (lf 117659958689846) (lf 103916265447589) (lf 103916265447589)) (node (lf 117112149942421) (lf 1130512368188047382) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781975) (lf 82473304375316) (lf 16577781975) (lf 16577781975))) (node (node (lf 1253401) (lf 7084261376612771282968) (lf 1253401) (lf 1253401)) (node (lf 11584834534455200006170) (lf 7896026214343152943150) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1843423) (lf 882796796832153638) (lf 1843423) (lf 1843423)) (node (lf 3195149) (lf 135253218738246) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 872488965) (lf 3473693) (lf 17181818990) (lf 872488965)) (node (lf 828746454143238280) (lf 7084324427007554584600) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362575901) (lf 7379562419573154644020) (lf 4362575901) (lf 4362575901)) (node (lf 942183) (lf 1130511270421233712) (lf 942183) (lf 942183))) (node (node (lf 900803497552822404) (lf 3178833) (lf 1153055658313941062) (lf 900803497552822404)) (node (lf 11745468587) (lf 9371720694350722990108) (lf 11745468587) (lf 11745468587)) (node (lf 125357748953220) (lf 891797947497889800) (lf 125357748953220) (lf 125357748953220)) (node (lf 1908965) (lf 1098992668690514000) (lf 1908965) (lf 1908965))) (node (node (lf 9346855575561) (lf 3506557) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737416622125) (lf 7822239229252087496734) (lf 35737416622125) (lf 35737416622125)) (node (lf 14966988943) (lf 1130517865209397262) (lf 14966988943) (lf 14966988943)) (node (lf 1071986469257216176) (lf 91268860657676) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 117108525670533) (lf 7379481334988652527632) (lf 117108525670533) (lf 117108525670533)) (node (lf 65424767508519) (lf 123159664394326) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804653068487) (lf 13959913552) (lf 135804653068487) (lf 135804653068487)) (node (lf 135256306679992) (lf 17181098006) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 13221601413) (lf 3227943) (lf 936839987864404006) (lf 13221601413)) (node (lf 846763051944411276) (lf 9371756720948718764056) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362592311) (lf 109963377180726) (lf 4362592311) (lf 4362592311)) (node (lf 7315693637) (lf 1130511270958104632) (lf 7315693637) (lf 7315693637))) (node (node (lf 24740957888523) (lf 3408225) (lf 24740957888523) (lf 24740957888523)) (node (lf 97318390292645) (lf 7896026204447548293148) (lf 97318390292645) (lf 97318390292645)) (node (lf 1035945575462789254) (lf 140754333794312) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1639370194860933164) (lf 1130534364192292972) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 114908697059469) (lf 7379382255796850196496) (lf 114908697059469) (lf 114908697059469)) (node (lf 3691421747) (lf 95669054717996) (lf 3691421747) (lf 3691421747)) (node (lf 53331750363153) (lf 747682760227078164) (lf 53331750363153) (lf 53331750363153)) (node (lf 7852564565) (lf 1153018271025725452) (lf 7852564565) (lf 7852564565))) (node (node (lf 47830836371475) (lf 7379562399781945344016) (lf 47830836371475) (lf 47830836371475)) (node (lf 7010591510958326464662) (lf 100067101294636) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778323) (lf 2097307) (lf 778323) (lf 778323)) (node (lf 9408965512754617893054) (lf 11140792358) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 79187223900077411688054791) (lf 3424567) (lf 9002947953457562779696) (lf 79187223900077411688054791)) (node (lf 1351717) (lf 117657945423896) (lf 1351717) (lf 1351717)) (node (lf 17114325175) (lf 9371900858127027437632) (lf 17114325175) (lf 17114325175)) (node (lf 1892455) (lf 107762542116932) (lf 1892455) (lf 1892455))) (node (node (lf 702640716170477700) (lf 3309929) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8707709976289488437388) (lf 94568603549726) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48933166948361) (lf 1130511268005314572) (lf 48933166948361) (lf 48933166948361)) (node (lf 1958119) (lf 108860778528776) (lf 1958119) (lf 1958119))) (node (node (lf 3422740499) (lf 86871082516496) (lf 3422740499) (lf 3422740499)) (node (lf 64324987412517) (lf 139649654702126) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430134419) (lf 1071941933398343700) (lf 14430134419) (lf 14430134419)) (node (lf 69826975162423) (lf 7674593210272011567118) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 118208171532435) (lf 6420169582758764707864) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953526455) (lf 9371900847131911159852) (lf 12953526455) (lf 12953526455)) (node (lf 1663131) (lf 1130533259848810532) (lf 1663131) (lf 1663131)) (node (lf 3350935) (lf 12348751928) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9739988966106397196292) (lf 3547567) (lf 140749837107256) (lf 9739988966106397196292)) (node (lf 1324087980348203014) (lf 95667980976156) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1153027620231151800) (lf 698136016694919176) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911047) (lf 138001997561926) (lf 16040911047) (lf 16040911047))) (node (node (lf 96216999387275) (lf 3228021) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318524510351) (lf 9371720695450234617886) (lf 97318524510351) (lf 97318524510351)) (node (lf 1044949476249747652) (lf 140747891376140) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040927441) (lf 882780299661443080) (lf 16040927441) (lf 16040927441))) (node (node (lf 46731190509573) (lf 109960827043856) (lf 46731190509573) (lf 46731190509573)) (node (lf 134702591025301) (lf 1572928) (lf 134702591025301) (lf 134702591025301)) (node (lf 1098999269653364932) (lf 1071941933532561430) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204310323383) (lf 9932832788) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 31337759301641) (lf 7895918115857467949080) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548443) (lf 7896071250339426730030) (lf 1548443) (lf 1548443)) (node (lf 2089183) (lf 936839992360697894) (lf 2089183) (lf 2089183)) (node (lf 3211535) (lf 129756331606096) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 155655) (lf 3522833) (lf 15570108504) (lf 155655)) (node (lf 48932092846101) (lf 100065759117336) (lf 48932092846101) (lf 48932092846101)) (node (lf 2056383) (lf 9371846805035894243374) (lf 2056383) (lf 2056383)) (node (lf 1585320401457315920) (lf 1130531060959739942) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 9740205143287027277828) (lf 3293509) (lf 1044942872669519940) (lf 9740205143287027277828)) (node (lf 100067236438150) (lf 116558702215196) (lf 100067236438150) (lf 100067236438150)) (node (lf 1459221260487163973) (lf 10402988040) (lf 1459221260487163973) (lf 1459221260487163973)) (node (lf 9076870068535266164902) (lf 1130534361642156102) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10671497359) (lf 3228023) (lf 10671497359) (lf 10671497359)) (node (lf 96218744414351) (lf 7822203200455068467230) (lf 96218744414351) (lf 96218744414351)) (node (lf 1044949476249731208) (lf 738675560569667598) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906709713) (lf 1153035862943596552) (lf 15906709713) (lf 15906709713))) (node (node (lf 117108257235091) (lf 6420241635954756255760) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857885867424759972) (lf 1638472) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 16845668388) (lf 1761367) (lf 1761367)) (node (lf 16577896633) (lf 7674638249566820237332) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 2483134469) (lf 3440927) (lf 1153018272636338212) (lf 2483134469)) (node (lf 253979) (lf 6641611576436974796824) (lf 253979) (lf 253979)) (node (lf 4094009373) (lf 7896107282434980642868) (lf 4094009373) (lf 4094009373)) (node (lf 1990885) (lf 96767425839152) (lf 1990885) (lf 1990885))) (node (node (lf 5033271307) (lf 3359063) (lf 140751447720016) (lf 5033271307)) (node (lf 1053937981860438154) (lf 95667980976156) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1468229559387750471) (lf 137997836812296) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 7449976939) (lf 138004279394392) (lf 7449976939) (lf 7449976939))) (node (node (lf 44533509398543) (lf 3441023) (lf 44533509398543) (lf 44533509398543)) (node (lf 106114751783085) (lf 7896071241543333707806) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040845511) (lf 1130533258372415502) (lf 16040845511) (lf 16040845511)) (node (lf 7852679219) (lf 127552744914956) (lf 7852679219) (lf 7852679219))) (node (node (lf 7822230220957885309074) (lf 6715425569931664982032) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93696104730989123407855654) (lf 95669054717996) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108003719927611542) (lf 15570526312) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056427) (lf 936831191771381782) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1105927) (lf 3457325) (lf 7231952435987167510576) (lf 1105927)) (node (lf 1302559) (lf 7896026202248525037592) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 139650191573046) (lf 4228309023) (lf 4228309023)) (node (lf 15906709733) (lf 101165472350264) (lf 15906709733) (lf 15906709733))) (node (node (lf 80999653353768227677749252) (lf 3539297) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915728511141) (lf 7896071240443822080028) (lf 103915728511141) (lf 103915728511141)) (node (lf 40136939708425) (lf 10403020812) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438324271) (lf 76974940848136) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 114910844559501) (lf 5829873768000938803216) (lf 114910844559501) (lf 114910844559501)) (node (lf 12282405043) (lf 1409068) (lf 12282405043) (lf 12282405043)) (node (lf 1712273) (lf 1130504671472320532) (lf 1712273) (lf 1712273)) (node (lf 16443662517) (lf 82472901722126) (lf 16443662517) (lf 16443662517))) (node (node (lf 84023517546408279848181766) (lf 109960827043856) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1515577) (lf 105564659515436) (lf 1515577) (lf 1515577)) (node (lf 1810635) (lf 1130500274499485732) (lf 1810635) (lf 1810635)) (node (lf 2105537) (lf 107763951239216) (lf 2105537) (lf 2105537)))) (node (node (node (lf 10134610055) (lf 3391803) (lf 1071953475720118320) (lf 10134610055)) (node (lf 99517413499013) (lf 86871887822876) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581121) (lf 9371900862525073948744) (lf 1581121) (lf 1581121)) (node (lf 7986864231) (lf 1071964473856475204) (lf 7986864231) (lf 7986864231))) (node (node (lf 1171471) (lf 3260781) (lf 1171471) (lf 1171471)) (node (lf 26941189316623) (lf 109961766567966) (lf 26941189316623) (lf 26941189316623)) (node (lf 57730333745161) (lf 85221547114508) (lf 57730333745161) (lf 57730333745161)) (node (lf 17114718443) (lf 135249057988616) (lf 17114718443) (lf 17114718443))) (node (node (lf 14161207443) (lf 7084261372214724771856) (lf 14161207443) (lf 14161207443)) (node (lf 64324987297813) (lf 117659824472116) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135158293) (lf 1130493676490096662) (lf 64327135158293) (lf 64327135158293)) (node (lf 13798732086115580952630) (lf 792711605648752654) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 118209782145159) (lf 85772107743256) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953526425) (lf 98967723868206) (lf 12953526425) (lf 12953526425)) (node (lf 1826911) (lf 1107975678689460260) (lf 1826911) (lf 1826911)) (node (lf 3358983) (lf 13154058308) (lf 3358983) (lf 3358983))))) (node (node (node (node (lf 1138821) (lf 3211543) (lf 16509747288) (lf 1138821)) (node (lf 84122774184073) (lf 116558433779736) (lf 84122774184073) (lf 84122774184073)) (node (lf 1400987) (lf 7896161322331974303790) (lf 1400987) (lf 1400987)) (node (lf 193520556769360) (lf 1098969578946330662) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 84122371432581) (lf 3227975) (lf 1153055658179723332) (lf 84122371432581)) (node (lf 1035927981531652230) (lf 6641602571436743295004) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1459221260487139332) (lf 747682759421771784) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 1621353597059760200) (lf 114359611883600) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 11745222795) (lf 3449251) (lf 11745222795) (lf 11745222795)) (node (lf 7010555477762724118670) (lf 7379508364282998194206) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1663115) (lf 792718756098211854) (lf 1663115) (lf 1663115)) (node (lf 15906513073) (lf 1153051256106614792) (lf 15906513073) (lf 15906513073))) (node (node (lf 86321931657349) (lf 7379472327789397770256) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857885867424645268) (lf 139651399532616) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106488855) (lf 16845766704) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248985321) (lf 1153055654958497812) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 4630814725) (lf 3178789) (lf 140748494929956) (lf 4630814725)) (node (lf 1269907) (lf 95667712540696) (lf 1269907) (lf 1269907)) (node (lf 12953559213) (lf 139650057355316) (lf 12953559213) (lf 12953559213)) (node (lf 133056612319460) (lf 1130533260654116912) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 13624254603) (lf 3277145) (lf 140753863868504) (lf 13624254603)) (node (lf 59926403964941) (lf 7084360458003596869660) (lf 59926403964941) (lf 59926403964941)) (node (lf 14430052551) (lf 1071941932593037320) (lf 14430052551) (lf 14430052551)) (node (lf 16040960235) (lf 138005084799064) (lf 16040960235) (lf 16040960235))) (node (node (lf 44533509398537) (lf 5829855753602429288464) (lf 44533509398537) (lf 44533509398537)) (node (lf 12953460911) (lf 7896107270340352737310) (lf 12953460911) (lf 12953460911)) (node (lf 1071978771065159878) (lf 1107970730014720014) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16577880275) (lf 6494001588452941152268) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237015) (lf 7822230214356251344912) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 7084360466799689891884) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106603545) (lf 15973179502) (lf 48934106603545) (lf 48934106603545)) (node (lf 1720444884563509310) (lf 96768029491236) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 4764803079) (lf 3211569) (lf 882802289893998640) (lf 4764803079)) (node (lf 105014031999119) (lf 7822284261949826400280) (lf 105014031999119) (lf 105014031999119)) (node (lf 8523341855) (lf 109964048269376) (lf 8523341855) (lf 8523341855)) (node (lf 16443613413) (lf 1130534360702631992) (lf 16443613413) (lf 16443613413))) (node (node (lf 95117487743115) (lf 3260771) (lf 95117487743115) (lf 95117487743115)) (node (lf 130304007577741) (lf 9371846795140289593372) (lf 130304007577741) (lf 130304007577741)) (node (lf 57730333745223) (lf 747682759690207244) (lf 57730333745223) (lf 57730333745223)) (node (lf 1648386740300103726) (lf 1152999579059339272) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 7674638247921714299016) (lf 6641530507245635469328) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 16308953267) (lf 98967723868206) (lf 16308953267) (lf 16308953267)) (node (lf 5704933395) (lf 1130512368053829652) (lf 5704933395) (lf 5704933395)) (node (lf 16443416757) (lf 114358739402766) (lf 16443416757) (lf 16443416757))) (node (node (lf 87421443301511) (lf 116557896908816) (lf 87421443301511) (lf 87421443301511)) (node (lf 35737953542169) (lf 109962706092076) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827019) (lf 1130511269615927332) (lf 1827019) (lf 1827019)) (node (lf 3219847) (lf 127555160834096) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355901063) (lf 3350935) (lf 1153052358302613552) (lf 13355901063)) (node (lf 98967590576260) (lf 7084261378811794538524) (lf 98967590576260) (lf 98967590576260)) (node (lf 1441187619047702584) (lf 139652339056726) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7986798631) (lf 1107993270875504708) (lf 7986798631) (lf 7986798631))) (node (node (lf 25840603766799) (lf 3244399) (lf 25840603766799) (lf 25840603766799)) (node (lf 61026049810447) (lf 123155906297886) (lf 61026049810447) (lf 61026049810447)) (node (lf 128107132035271) (lf 1130533258238197772) (lf 128107132035271) (lf 128107132035271)) (node (lf 140203773452463) (lf 747672310840082440) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46730922074131) (lf 7895918111459421437968) (lf 46730922074131) (lf 46730922074131)) (node (lf 101716973740181) (lf 109963377180726) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327135043605) (lf 882790749182656534) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783975) (lf 936826793724870670) (lf 17114783975) (lf 17114783975))) (node (node (lf 7896026202252887867526) (lf 6346391613663047041048) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516147) (lf 7379517380278345973806) (lf 516147) (lf 516147)) (node (lf 8523604055) (lf 792724804284579878) (lf 8523604055) (lf 8523604055)) (node (lf 3260681) (lf 114362497499206) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1204363) (lf 3375389) (lf 135255768875116) (lf 1204363)) (node (lf 828746454143238280) (lf 6420241640352802766872) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548349) (lf 7822239241346715402292) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 140748629696550) (lf 843877) (lf 843877))) (node (node (lf 684626317392527492) (lf 3162443) (lf 140750776631366) (lf 684626317392527492)) (node (lf 7181017131) (lf 94568469331996) (lf 7181017131) (lf 7181017131)) (node (lf 125908377182341) (lf 1130504670667014152) (lf 125908377182341) (lf 125908377182341)) (node (lf 1908967) (lf 1130533262801600592) (lf 1908967) (lf 1908967))) (node (node (lf 11745353871) (lf 3391869) (lf 11745353871) (lf 11745353871)) (node (lf 8781505959783715618958) (lf 7084369466302363254814) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14966988999) (lf 891797947900542990) (lf 14966988999) (lf 14966988999)) (node (lf 17248690353) (lf 1152999579327774732) (lf 17248690353) (lf 17248690353))) (node (node (lf 117108257235077) (lf 6641611572038928285712) (lf 117108257235077) (lf 117108257235077)) (node (lf 65424767508531) (lf 2080894) (lf 65424767508531) (lf 65424767508531)) (node (lf 103367511432038939215151126) (lf 16845930564) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140753999134952) (lf 114359276273686) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 13221568645) (lf 3326245) (lf 828753596807315494) (lf 13221568645)) (node (lf 1279055281468424212) (lf 7084360455804573614104) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 12684992669) (lf 7822284278442500816950) (lf 12684992669) (lf 12684992669)) (node (lf 7047258181) (lf 1130538758212337712) (lf 7047258181) (lf 7047258181))) (node (node (lf 1155085) (lf 3539291) (lf 1155085) (lf 1155085)) (node (lf 59926403915789) (lf 7379517370382741323804) (lf 59926403915789) (lf 59926403915789)) (node (lf 15503909063) (lf 1107970729612066824) (lf 15503909063) (lf 15503909063)) (node (lf 1941613) (lf 1071984265065775208) (lf 1941613) (lf 1941613))) (node (node (lf 10035389090457605734408) (lf 6641512492847125954576) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12953460881) (lf 139648580960286) (lf 12953460881) (lf 12953460881)) (node (lf 1071978771065127054) (lf 16845537300) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2007157) (lf 8560081960708442816524) (lf 2007157) (lf 2007157))) (node (node (lf 47830836387863) (lf 100065222246416) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015642742935) (lf 9371756731943835041836) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287332377) (lf 16510050422) (lf 53332287332377) (lf 53332287332377)) (node (lf 9445881521099734106302) (lf 17181212708) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 2617434119) (lf 3309875) (lf 936845485422542896) (lf 2617434119)) (node (lf 999903581552459926) (lf 7822320290746845429784) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114341567) (lf 117660629778496) (lf 17114341567) (lf 17114341567)) (node (lf 16443547813) (lf 1130512371275055172) (lf 16443547813) (lf 16443547813))) (node (node (lf 95118293082253) (lf 3211625) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707655931444491223180) (lf 7896161312436369653788) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729796874309) (lf 828747552983023628) (lf 57729796874309) (lf 57729796874309)) (node (lf 1958123) (lf 91268592222216) (lf 1958123) (lf 1958123))) (node (node (lf 1204243) (lf 85771570872336) (lf 1204243) (lf 1204243)) (node (lf 31339638579237) (lf 1425454) (lf 31339638579237) (lf 31339638579237)) (node (lf 16309199059) (lf 1044920335634071572) (lf 16309199059) (lf 16309199059)) (node (lf 69826975260759) (lf 135249460641806) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 118207768879239) (lf 9371909838938003128336) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717107974297) (lf 117659287601196) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056403) (lf 137999715860516) (lf 2056403) (lf 2056403)) (node (lf 3293443) (lf 135251742343216) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13745036271623) (lf 3473729) (lf 936849883469054008) (lf 13745036271623)) (node (lf 1026919682631049348) (lf 7895918118056491204636) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 141300197695665) (lf 138005219033115) (lf 141300197695665) (lf 141300197695665)) (node (lf 15638257863) (lf 936857584546742342) (lf 15638257863) (lf 15638257863))) (node (node (lf 9961376916589078724614) (lf 3342703) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 91277957943850287122169894) (lf 7379472335485979164702) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912455598217) (lf 1130537656284774412) (lf 114912455598217) (lf 114912455598217)) (node (lf 17248936173) (lf 792708307113869320) (lf 17248936173) (lf 17248936173))) (node (node (lf 46731190542357) (lf 98965710602256) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916265447573) (lf 123157516910646) (lf 103916265447573) (lf 103916265447573)) (node (lf 134705007206597) (lf 936833944711200790) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577781943) (lf 101165002326036) (lf 16577781943) (lf 16577781943))) (node (node (lf 13745439023113) (lf 7379409281792660979736) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564861) (lf 9371765740242601426990) (lf 1564861) (lf 1564861)) (node (lf 1827031) (lf 1130511269750145062) (lf 1827031) (lf 1827031)) (node (lf 3244301) (lf 17181491270) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1409359877) (lf 3490077) (lf 135256305746036) (lf 1409359877)) (node (lf 101165338640520) (lf 94568200896536) (lf 101165338640520) (lf 101165338640520)) (node (lf 532541) (lf 105565196386356) (lf 532541) (lf 532541)) (node (lf 942187) (lf 891809493645049904) (lf 942187) (lf 942187))) (node (node (lf 900803498022609030) (lf 3211601) (lf 1044949469739286608) (lf 900803498022609030)) (node (lf 11611234443) (lf 6641611578635998052380) (lf 11611234443) (lf 11611234443)) (node (lf 1026937276696404100) (lf 1130512367248523272) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15638241481) (lf 1130537660848177232) (lf 15638241481) (lf 15638241481))) (node (node (lf 26939175854093) (lf 3539325) (lf 26939175854093) (lf 26939175854093)) (node (lf 26941189365777) (lf 7896026205547059920926) (lf 26941189365777) (lf 26941189365777)) (node (lf 16040730767) (lf 85221681332238) (lf 16040730767) (lf 16040730767)) (node (lf 1153052362329948336) (lf 96766418878476) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 117110136348821) (lf 95667175669776) (lf 117110136348821) (lf 117110136348821)) (node (lf 65424767508503) (lf 139652339056726) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116066455) (lf 16846028880) (lf 135804116066455) (lf 135804116066455)) (node (lf 140753999036600) (lf 738672808166719510) (lf 140753999036600) (lf 140753999036600)))) (node (node (node (lf 11074183301) (lf 3309863) (lf 8560226090190170095654) (lf 11074183301)) (node (lf 990878240020267148) (lf 7084369463003828371480) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592303) (lf 7896107283534492270646) (lf 4362592303) (lf 4362592303)) (node (lf 7315693605) (lf 891813891691561016) (lf 7315693605) (lf 7315693605))) (node (node (lf 15944059559941) (lf 3440993) (lf 15944059559941) (lf 15944059559941)) (node (lf 97318390292621) (lf 9371765730346996776988) (lf 97318390292621) (lf 97318390292621)) (node (lf 1646665) (lf 698136016963354636) (lf 1646665) (lf 1646665)) (node (lf 15906726061) (lf 1130537662727225452) (lf 15906726061) (lf 15906726061))) (node (node (lf 97316511015049) (lf 83572547584016) (lf 97316511015049) (lf 97316511015049)) (node (lf 3557187603) (lf 98967589650476) (lf 3557187603) (lf 3557187603)) (node (lf 184723389874192) (lf 1130494775867523092) (lf 184723389874192) (lf 184723389874192)) (node (lf 7852564533) (lf 1153030365653811212) (lf 7852564533) (lf 7852564533))) (node (node (lf 47830836371463) (lf 105562780467216) (lf 47830836371463) (lf 47830836371463)) (node (lf 9076653869361651925158) (lf 7822239236948668891180) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778267) (lf 2097403) (lf 778267) (lf 778267)) (node (lf 2105599) (lf 130853024677926) (lf 2105599) (lf 2105599)))) (node (node (node (lf 9597689991) (lf 3178809) (lf 9076734929752535203888) (lf 9597689991)) (node (lf 1315079681447600132) (lf 139648178307096) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 12819226783) (lf 9371909865326282195008) (lf 12819226783) (lf 12819226783)) (node (lf 7449944167) (lf 138001863344196) (lf 7449944167) (lf 7449944167))) (node (node (lf 774698310208405636) (lf 3342697) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1433647) (lf 95668115193886) (lf 1433647) (lf 1433647)) (node (lf 57729259970569) (lf 891797947766325260) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911023) (lf 114358336749576) (lf 16040911023) (lf 16040911023))) (node (node (lf 82814444134824463330082835) (lf 6346391609265000529936) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 64324987412501) (lf 100067638165556) (lf 64324987412501) (lf 64324987412501)) (node (lf 16309182611) (lf 1130537656821645332) (lf 16309182611) (lf 16309182611)) (node (lf 69826975031351) (lf 747675609374965774) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118209782145171) (lf 6641530511643681980440) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416639129) (lf 9371909854331165917228) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956932425629850) (lf 1071946881670430756) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3416479) (lf 135252279214136) (lf 3416479) (lf 3416479)))) (node (node (node (lf 79791760533807327459983364) (lf 3178821) (lf 891820484265033796) (lf 79791760533807327459983364)) (node (lf 1324114368627269638) (lf 98966515908636) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1153027620231151792) (lf 1130481580922486792) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16040911015) (lf 1044943975603830854) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731956875) (lf 3277173) (lf 9731956875) (lf 9731956875)) (node (lf 105015240155303) (lf 6715398556030482104350) (lf 105015240155303) (lf 105015240155303)) (node (lf 936859236700815496) (lf 698139315632504846) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040927409) (lf 1153029265873731592) (lf 16040927409) (lf 16040927409))) (node (node (lf 46732801187861) (lf 1179664) (lf 46732801187861) (lf 46732801187861)) (node (lf 103915996881045) (lf 116561118134336) (lf 103915996881045) (lf 103915996881045)) (node (lf 990909030104334484) (lf 1098963531296833558) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140204310192311) (lf 127553281785876) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 48929945346057) (lf 9371657641756916432920) (lf 48929945346057) (lf 48929945346057)) (node (lf 2056381) (lf 9371810776238875213870) (lf 2056381) (lf 2056381)) (node (lf 1826975) (lf 1130517866820010022) (lf 1826975) (lf 1826975)) (node (lf 3244303) (lf 130855843250256) (lf 3244303) (lf 3244303)))))))
set_option maxRecDepth 524288 in
private def p42158 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f740fc8f989eeb3e4c7bb82011ee93e4e10381fb1f25485e0b081a2908f23e442352158a6e14bc0598118a427198c34852118cb209da907c5750bbd036e05580daa41b043400c520b88b6117c14752098cb209dc0cf84a0a40f11641de520582c207aa12bc22d2312095a901c86f11bd480638187a0a3ff016c8fec6910f971f2c46a51fb804e0adc13151f9833e0e228fbc0ab023147d62fb85dea3e702ac06f4917867a0fd448b8914a3cf062c8f351f18d060a3a30ac5c30b8e14ba12bc5ff04ad184e30a85c30c2521b61fa887d10d947be2ae85fb0b4147b61d491eb924e2176487885ca3d3195425085e30af611ca8f3c5e308e5479616a82dd053e037212cc45f04b1090e1158242a3c702ac06e51e1846208ac06e51df8aae1cd28eec8d711f7244c47d51db86de068a8ecc29f003146c602791b0a3af0e7414051d588a611e28e9c10302a547463f487cb8f96222c25551cf8ce212aa8e6c05b095923fe47988fea3970ff420782d2a39301040d251c78cfe18ba8e2c281238743543f451c18cfe018c14551bf810220c641891bd92261faa8ddc8d910a3242442851b98d1e46de13f91b5a1aa23528d9c911109946c62558081235f222c48887e8a35b13942658c9ea35739441b08d5ea353017c29848a5921e2292397c62f0f4a1cbc2ef491792462192236c43f08d91f7e48b87df234f22f430551a5883a11ba8d1c82f23432444445519f873a2dba8cec0610131466e02f80650a6146664a18939038224ba8cac7a52329465e31b84d709151fde3fb8832a32b1cb42ef519386c218e40158264a32318dc26d8690a31f015c1cd827f10bf0f4441c891110bd463614e80b10231462e8c5812d023e3d3a8c5cf15024e3c8a8c4c1610349039630084630f750386070800f01c9436e22d90daa30346043055187844e111c0da824aa2cb10fc8b25185883e17a48c1c60d230311c48bfc8c3118a21e28bec22d04ad45ee2cb87e1104d08de112860b0ada08da0d6c32f0e35069e0d38011035945e601a84838cae12061bd82748143120c1fb8480813f0284006809ea2ef018404f47cf8082126a3e6c00b0f9e1f328b5c7a30ed21ee42e68734a2bb18348adc7b12223248445d50fd864e43f240ac90f10293e5e23087bc9ea7192c24c4f4d8cbe1a4a03bc04f025604a403b8fef1f921c5c7fb4f478c72098a03bc12b0096012403b8f970a363d1a03bc12b009e012403b8f4d1e9e44b47ff4f4d80ee012428d85191ea901de094812b009a012402380771f963d3c7dd830100f31a14145407780ee01e40268049008e456c7a6915d222245d428d8f52a2231a141808f5309de44448b54f4da2b601340248f4d22ba1a240239127075e0eec38b879e9e9b456c03b8079009a01247a6915ca2bf0ebc1464f4d86021a140238f4d097a44468af828c9e9b13a48888f4c8aef11743db45738ae615dc2ef51758cf20a2a8b9c0b1060e04628b8c7650c321a428a1c001228545be1a78414a2db1d3c3ce516b89de45a633b84bca2cf0d1c1df5165883e11c28b1d14510c122be48888d48fab1f5445785baa2c305840f7515f83b2282a3dec7a30f79218e4798862a2bb146c7a4515b825204ac0278049225545660218018a2af158c2dd51558ca212628a9c651094145468a5869092032354475c91111d51f663ec8900a29f144428b859b0bbd45366958d290bbd452e8a288d6a2931964021849ca28f22e44435145922620c241bc56b14ad1f7601f838303510bfe3ee8836816b08c405a42fb85fe0bec20a51438c6e1a448a0d109091944ce47988ae905b146c28c83148fcb20b430687e5118d208e8998822a27f1b1418a513d8d060a3289dc16503d144e60b081e8a26f045c18a5135886e0902899c923117544c60ce818b003144be0c38197003109062f18240a25b147c2958feea2573f2c7a5851b1f9109662ff822d022e0962894c7a30bfa1bcc3dd51278d0a0a3a892c43108fd448e44187f792121fda888c65f2221202e479880a91cb242447251218e161c343829058a23f244c440511d8d0a0a3288dc48b223323944848882914f248c4535117900a22f2455d0cb117922a646288aa8fc31f844545115910e22e441a5113885e43da456c5bb1102244c45647b78f461eda888c001221f18dc886c48b22171a44884c8811226235a85ec621217a2382883c859121e246a882c29d0621440e23a891ca20302dc35b90f6a1ff248448a50fd885e11e2860c3e1218143ee2ac8018a1f3102418c50f7853a0b6287ac3fb0621437e21e90dea1e74394237481990e6201648c88188fc71f8c40250f18a9a165a877c16b21db1cdc2c050eb868e43a614e84330829439e1128236a1cb432c43950e3886a064423950e1887e10f45f750df867a0ea286ec1990441436e11681d104ad436632a849ea1af20bc86ac9111071434e495846d10f71f9443d48c98f962324310484b91f2212a424c923109143460b08018a19f08b412c50cd8aaa1602865c919122d432643890c79246208a862c92910572314415492192462482861c0b705b143062168478a17f188446a90bd9222232285dc921124621c285cc43f083a089418e8471018621e411c84758fc6207a120c22b03260902239c22b04810fae23a83eb08e542de112841d046d42d611385ed0882092a859c50d0a5d) (q (ReplayFast.packedGroup 6 0x228e1e490de8497089c1254249844e092243ec4db25e5208643e8820900f21f44034867918a219a437c8c511851f6e43787da900321bc40047f390de1fca429c8b910a51f5e45c87d6912722e444947f991721fe2401c8f910052166487885890af246442b4809923220220afc91902bd21a6491886880bb248c02e455391e6154a3e9c8f30fa52286479890a8a172424285489b921222823f3c9130fcd0a6e489829a8feb244c3fa4855922221523e4c9110f9118864698620913323443104897919e1882435c8cd0c41170645b85c090d322c42e04867916a170242bc8b30b81154e45185528a1722642854855912e142a429c89b0a150fd643583f4908721a41fa480990ce0fd21a2c85706891f9e42983448fa721541a2429b90860a6a0afc80902bd01763f3805c80171f4c00547d18fa2002a3e4c7c900151f5e3eb800a8fb71f6c005528584564a12935c05524d5495602d9254a493134492451df8f4a477a8fdc63f23f544a63d19128a39f016c8e750fd88a643f28afc06d22bd45ce034917282d308bc0b447358f4a1cd23dac7a30f691ee63d187b88f771e8c3dd423d845608f211fc22b047d091611582448d6b1e9c35a4255845a095212dc22d04b5094e1168252a61710ac3d4513d80da44f295bc5fd256d4ac634092b0a4a701b4929527380d249ca072c7a301c9449e0389126a613102420183bea60f198c982d23f094d4c0e0e48018a60303ec00c52e789b64b9a97fc061042602728bbc21322ed4bf633292e305010dce1b9841485bb018c180828a85af0b5c1fd82dca5f7171c29a52f98dca1c7297bc13f012d4b5e26d92d6a5eb1de42d252f3805a4b5a978c03709f922be2e185c70a6120e63318839115e484a977c65124fd43ae22c90ea903f207c1fa88c510d5222e1aa81a8908321bc42048399072222c14084ad0722161c0f752ed82320ce48fb80b10e1a0b6a8dbcf4d05d246da975c2e923713e5e2fc8f96a5d3198c3e552e7805a464488492d6a4c71d94409d26310254b96031809ca5c746d4348513d877644f2970d20b04a54b7e3e6888ca5bb17dc2d252db85be03e21d8c3b125b31a0c14443ab851a0a2c1d582faa5af18dc91a52d58b1a2e2a969c04d0d224ae496552d18b220e8c46f52cf903211aa907d1950bbe059c2b045798af2483a940c6652501474633191d0a59b0474040517180da0eec8f8490d8cc612aa46fc6650502210443788df121a45c2965c01f040a020a964c10f00314b1e2c784aca58b0ebc88e52c38cca4942960c0af0bbd4afe31b865f0d1d4af60948080a57718d4909525d8d064972901c7f324061a3a95cd2030fe54ade3798f96a56b1d8c041528d842a4a32936d1c300f916762ce926ca56714a42ef52b180de167c25e52af8d4e232e366862111da244c4654009801203e2956c04109391b4e33582f30d4e0a0494f86d291e3242c47988f0a557110c8aec5eb22b94aa63bc911ca54f199c35388e38eca221c48245379226238a299c5330b9e14da952c6410ade1d0a043c39d10be021a3fdc9110ff523be48488eea5470ad431e9276a36746cc19252a18d9a4a7e420886f11ed4a7605180f8a537042404f4865924621941fa5299a50e49aa94bd29300fd490e2c79242a52b185c25552938fe621bc44a84a8a523064407152438ce2490c1cd9254a49b016c9269254a51f1de41e14585841e02722c1c5830b8a1612926d24d10814a36019809ca5171de42d35243a48612b2944c4ab250f03e43ff888ea50b178c11f52838baa173c2d0525f88120c3a440c8811226016c92f51b3a36620e243fc02d0ad6056424681c510fe2036488880ca5030e6c140527f807a127293ec2df0d9949ee1bb836f082949e6027924fa49e020a93bc6a70d7949d61be81a6a4e70c048ba522f874648bc92a9243a486224a938c647007a49be275849ca4db16642ef526b8cd212aa934c03901b9499e3b4862ea493013c92452658c2e46c2931c86f1219221e48988cb0c411f663ec8886a4c3000c07c525f911a473a8ebc04d010f19bc8eb4085810a0004043525d87620a328b0c21122c1496e33891b0a4b3201441251bd854a10523b3c52b02a51d8e8de88808c3b1d9c30e8762a4af008c2d452558ce20a02929c67922bd47160fe839b238a0212928c2e704fd493e3f9924d90de22548e7524b80724622924c66d0b1a12b2923c4630c0245f2918d23110814886332839b244246d492042cd859a0afc20a5245a23e2232921c8b9107d0b3e16780dea48318cc348523f8d2248f68d088d4a4770ba413f45a98c8215a424645a78b4e17342d452398aaa169291bc72b0caa18ba91ac56b091948ce1d19220a46321bc46f868ca45f19b42ca84aca3b700e400b80ad23b61052916d213009e48ae46e87f181060f1645c87f087870f0c20083c4a45300c409c91f2a44f0e7414091b50d25489641e87ff92121ffa911c011001a07a2910c66500ae0a02408c8f310210e3e3b8877303d90e2e1c783f90715487e11385eb089e1ebc862824aa43b17dc25785a0a23b01c488e521b83a617ec2d252198326178c2c051298bfa1b843da4f9988c244a2481c41f08522eba0f8c031012e004c06f41ed83e200540f645778ee615da3b0c6610c6a1c9434588d51222240c3b04f93807609ba7bbc4410bda46027bacf751efa) (ReplayFast.packedGroup 6 0x48c03e545584064f844188084a8a700bc36791150b51210e32592ac87330e6442150d180ce4342a28c1630031513e338827ea89b4f8c09491bea8970f14042538780d24e1aa24c63900421fac3f4914521aa3d1c1329311288f10841499440a88b008409491bf2835510e041807701095106332804d26220a0419e844510870be44258842a87f19949c752b58046082495a85a8a87b007c965876325ad4cfe2b7933ea877046c8d8491380d2244aa1cc6650d2150de01c922d035550d6052827d01eb03d4422c1bb0f990bc631c80210cca01243f587e9228a43547a38265116a4c44140833d08420bb41788865108a0aea91ac01f09ba48d2a19c03b04e550c632b8270a85f0d8412f540d8cb25032a16c64306ce01f4a15c83104c94fde01f93f691171914445542982a60382a13c65900864ec2a12c28b21d60a32a11c03f06fe09bc21b9216a84300fc32b838304e9507e01e849aa83b048c8d8541b8c724f8aa0cc659282f010c250541581024f2e1e293caa827198c26980210d6718e4a0442a78d660a9aa08c0230105503e31c865f22a24f8a966c01d00924b32a06c043093d502e00e865f025650269018080a80f0bcc988540589d249fa8fec65f23f9500e3229234a803191413193ff855247ca9fec64b09ea49fa9fdc0432765436602090d8a7f3192c93752b38a464aca91dc66b24754fde32686d186f209d2367c36327ed186e367861b0da14fae335801d023a4faa9fbc64304c94fd6322848aa7e719a400e812b23614fc61a383c0a2c7458c1e853b58ad64ed29f7c66b04fd4c8e1e19322875701c41d553ed8cd6013409293eb85e64fa604091c304fd0eb603693b285f74fa41d5862304ea09cc1b682bd05f610541d68286a7d30b1c1ba826ea7cf0af420a53e589961a3a9efc05327bd4f8e01382b104c54f86016836104c94f7e052811f20594f7632b8274a79b00bc26293cd04c94e669cc88d6a7b70d1c22c83c0a3770c948dd8692a7b3170c2d253d7886643da9eac1cd02d14f4e1738b54a7a300d403193b2a79f193413953cda28a235c90953cb91ba1a4a8fac55523e94f260178645246a0d849e3c88905fe09929e2c061012d4f0e9a6882ea7831d3c2c153bf89b64ed29dec20f012d4eee1b0919322c60f4a9dcd0ff0f614ede2c784c909594ed63228263222a12329d9c6790c9a4ec6146828b04ea43ac13953af8cb209d29d6c31d12654eae01b84f701354ea632c8272a74f0b2413947d5a58e163c3ea8890a5bf0564052802525bd4e960308213012d4b7e96f92c6a747464c9d0c63922a14e7e01b809aa73b018c04b539b8bee16829ccd14504c94e5e03284f301354e5601b84f901354e4e278809aa72300bc31c868f11ae45141319229855248a29c7c6390d214e36332930e911700bc24682650ac6222a98ac66526294e2e02692ca908319c402d82e910814d76016935ca7131a14084828a9f43198c26584ab234223547d05387861a19fc1474f9f82c24c049024913861a244a2cacf9f0b1e16529c2c45b07814d669ac84a6a58f0164963538387b611e29c0c45108f54a560149294a6ff182c42b88bca52b14fc44f889d223e468494a537d80aa49ac1759286a6f70d1c1c253798d060a2a9bbc2a50c5d4dd62e685d50a694dce8848692a6e305a400c536f8b221d929b6c8d70d154dae4779366a6d3174c2ee8530a6cf0bac36653658af612829b1c4a30a6502b635980ad054d4d8622a847ea6bf1d3c2be51238c7a029401482b50196448c24548839106465a9aec56b09114d6e1aa83e8a6b344cc4485357900a42da9aac3fb04854d4e85d87b0a503015c940488391064d4644d853ea62b4c549614695a586435434a4a4784020e7c2c88a46a69f23549a6d1a1239d4d2e33184ab0c6e48fa9a4d1cf0c6e468446a9212a68f19949135345831a05a29a1c6350d214d060149196a67f19042464c3fa67e2cbc0da8c3ea67f06e40db8b18a67b44242434fa19f421a3a99dca0b171606dc57353398fa203e299bc03726514cd63728532a05b0b9c86f4fa18c6212722cac59520593e7e7cf858d1f414cce22d8252a66302bc06e532f869205a2996c03101354cae031809aa653192c24e47d18ffe1f42993c56b13914c9618191c0a6470e6c5b75321893a126c32a85808d2b2354349c6950c2e1a4a98fc8d50d1543662bd90d8a2d301948b4531d8c02096a98dcdd11ba6177a98cc5ff04a94c5e3eb883ea52b4a542455315a36a4c3a8a0d30f0c6e00b48a053138a1e14d2961c05325854c46332827ea61f18dc347530d8cfa12f297bc2ab06b22022979c7a10e561e7a1c0c3810af9248e02a8922908321048e752eb8c6a1a52970c65109394aee0b081eaa4a317342ea8530a48714c4917c50f003147768ee8742a45b033400c5227805218dc912d10b232d476e1c88780a1bf03e4912827e9247473c33882e710832254420827e92330c0c489c67f051524463e380a0921f17fc23190ce9217202c00541eb83d607bc22d85ff219d242647786cc91f31a1425e487f83f621fa479c23123b51b4e02986d291a7199491348d189a648b2467c66525d5233633291b6918b08b49704087809a021a461c05b248522e602f92f6916f133c95d48b580924b0a459c04d24a122c602d922e849b089c1264239844a08e211ac2250469))) (q (ReplayFast.packedGroup 6 0x322caafc65f0c725524a0d4c9d86fa3634207822f080a08c48ac958f18f232bc64c84c5193a146c63e8315023e557aac7c231045e45646c6840f080a137c2698cdb1cce3954094851b062a344caafc2eb0a8e25d2aaec0491a3d550e72a92751b99504eaae930ea51304bc0948ce2a4eb013ca09525d8102013c6cc437d86fa368a90bc5dd0ba614ba6c8c05b119d35fe052811f26f932ce295814e992b0154944437d9b1a08bc118837d192a31e464c91591966322a64acc951b2932de28c8e54992b3634117822b0462456465b8ccb0c72008434988d711ba45141e28265192a0d540fa81ff040a33146608041242d32de6598129046208bc8ac93cb003a08bc1169443010207d410481ff009a37246b2955f1b813256aa18c949967506c8a29590992b0214a21812f19c50df61be8d8c9903013c256437da7963204ac79373004618dc43e848d0b52158c6c8837d0252510c04081f5192a01341158e0f24ea34f264acc9506fb08ac6608cf506fa069c0fa82110106012c6624c95845608b40949443010207d40ff804f192a53640d3837d1afd32566a692c51a61323e117822b007e0692640d58f18f2325464086610cca32dc92e8c8e990300a431b822f04561a4497388d71902447c8a2848d0b52517c2b18cb319160df401f81aaab1f563cac8c8d70d25563e1178231223e451443e869311ba0f14ac78c791902517c645803f0031563e0118209010a510c097954319c5563635791c6ab1718dc31c8e1b00863712ac4c6610d21561e13382d2ab0b23749a15583809e56061048082aaff18a4361557d873a2d7aab8d57123f509c632b8270aadf3634ab78daaaaf7012c0fb807caaf3029408f80caaaef36642628da6aaeb1314909556faade331aab9c04f0c66134c3319408aae320d41e294429ce71e3c739556f856a0ff420782d9168d37ae6f5878f1bc555b601a8d84aad745144275569912623d2ab3c3af2445559628d8e98aac71fd40655561845e08b40fa820303ee37246b2955f875e07a2aaed2b90101556e2f69518aab3013491d555785d6047c19252a1a54209faaaad55505d60b9c70555558bba174c2e585d91a160ba48a655539bea0b9c6895551a3860202aa7c44108dd553633191b0a2a345447a3554b9e8e55268a288d70d19551e02d84c5119d551611782310031550e0419457009e32fc28d8cdea84f1a14038942684e30dec1385541812625f2a9fc9a10b6a2672a9ec6510c9e15f2a9dd0f30f5554e62fd877903ca169299ac541095e045c99a553790ba21d2a9ac5e3016602ac2ef83ff04854f060d093c0aa6707740f18018aa6317ac112885684ef0e0c13b552f85460c52a96c45b0bf607948be552b8bd217ac62f552988b6074412955278bf6074c12a55258bf6074c8be552388b607841295521aa1e445c305551faa1e547688b860c900f201c463551b8baa173c2d25519849a545e411860aaa2b2484863844f29c6093436280e70a71544e2aa85f7095e48742d195118eaa06bc90f550f884e030c11c4b298bd617b4594550d820612e4299550b816e039c0a850bfa17e1a3aa84c4b90031541e3b9845d0bfa1ee2a82c5c30b8e5312a7bc41b063a53da13bc65704ed540e2fb84b90a710c5e3b885f90f710c4e18b8403062554062fb81cd0b4953fe0c99284a9bb10d4a6e54fd82121b941988314a9f71efc3b89128a9f31dc495b54f785260aeaa78c6e329e153d60c9857ea9e74c2418854f188c21eeaa77d0bb0f5d53b62ae8168a99f0f9ca6754eb885a0f8423e54e980d20a1aa73d11d0a65539695888f9077d530ea61891aa9c7113c2f987b0a9c306140ca8018a9bf143c05a54dd832208f2a6dc65304e552460b59490a997114ca6554d9875e01b489c513f81ce44faa6bc3e308f953563b987b8a9a71f1ca4054d18f823e62a67c43108f95336229832f08fd532e19690c0a993151c0a954c58a8e5312a63c7bf0dc615daa62c6e5021214d2a61c8a50ae152ee28794baa40f0a0c90354c18d821afc31747c58e6e4c2a309c4430f5d15163e285450c254e0e2289382a9071f1ca4154bf884a1d043d4549f886e035c11e8183031e51c42e3808900324764a4f813f016952f606a94bc8de71bcc2308314a97b033c00c54bb81fe02d2a5cc347071152de87287a8a96b1d540d783c2a96743943d551eb875247ac3d754b1833216021b5c42506d61ea2a57c85d104d52b632a849ca95719fc14454a98dc6118418880690629529e443888c8beb17d42a28610a94b24843d854a38ab205a2a4fc0d7047a527c16c54a185b25274169549f85a6063ca4ec65304e9526e21586b70f5552660c88388a8eb10bc1939474a92f15542d154958a8e0552a49c4b70c5d524639b8388a91f035c11e548d8666522e3e3948987ce0282a43c199071152160348018a9070f8c050548188a20f7423e547f889e1ebca3ed0c50499441e0ba90e686d7441c1b5547b871a51e620482d4a8ef067c239547588a611faa39c75f0f5d22a64548928a8e3035c121546f80824b82a36c03f04dd51ae0d794698eaa0f02a33c00d0515519622883db08f9518e4018828a8c301342688671010646bc256545f8c8a4f8a902c20f240922b6103856b005a22b4246545d8c9a00d4139545ba2d213cc0ec809ca2d313cc8b454598d9e0d8c8b154578092) (q (ReplayFast.packedGroup 6 0x56ae2ee85d3233556a616594daab4f1d8c96555a1840a234213ec2e703fa0e6ca2b91c304f91bfe37f8538a1af435c131559b807a4782accc4c709554cb60a2932cab1f08bc1188071003155de322802f237f46fc13153d3a7a625fa913c4d7244d120624082752adf0de42c050df85e619ac86f541389ca199435953d3968e030c54253a18be60932944c2b7168d31f663e94131cb136f6944870d1b794a269e993a1251155b621587aaaad743242375289812201ac2ee85d30a5e103c202809100d20c4402f8c8700d61c1cab5854125122d52ab5cda709ce134c73d55639c56134c70f53d3a742103c20293f30e1e1c1c18a854127a6340c2a3809106fa55ac64395631b4d55ae67180651995558e2738e2712ea0bac6d753d3881e101418a8d8d1a06331c6d793d31afe362403c8d98aaa7137c2738e5c80f301c403c545f90e611aaa1fc4e50c72502a43bc84710ed4fce9a393a18dee36f29a3c5dd0ba614d296bc2e712e94a56a0d91b3aad60c92816c4cd27e5398617491b32475242e4858180913f07fc2c7946086fb02446c68cc7023e04a4681805f190d0246ab7837d0122338c44f4dd9805e517a6a9c0532059338e328803709ee127244fc37d2a8a00cc00d889f1b1a55b46638d951a6a506c41a914725ae368a665d5771b29227e6d395990121220e9d0941a81230244441867f0dca0a2a0d5c0330355220e6a9837d1b1a103c11783fd0462220c00c803505a62d1a441c89f19c6332c66d888309ae355e67582b11bb1220e6658cdb045e08c400c801b0066355c09682b1110637626abcceb19e2330432f91410ad6339a6a9c5dd06fa024420785d3080a19e4145828d062a354c2974ce399c60ac47d84cdb9aae336a6a9c405081645a4279929b19770f7c0ec8d52995300cc10d4091881e101465d809106222d5a048c0911952398265dc091195232ec6ce837d1b1a4a54ad09289a512363294ace61252a4d1c6e082e91bbd4d1e66593471c0a37d470584d7281d4d1e1748e671d6e135c9a35295999e0ba467852899b120ba46d74e618a563662048ccbb1b3a0df46c6956f1cc20244aaa86f51d3a4994a0d8835228e332c9a09552a4cb348c1738e049d3b37041738d069d2737049618dd8812336746c68e61080a103c18783fd19760b4c1be956f199602447498b3d0562373426b8dd89d2717742e98e92812336746c68e61025a1014207830f06fa08bc118809100313a4e37a8534812302445aa4e619b3a0df46c6956f0bba08bc2e98231199e32fc29a8019006e336c73086f5262a33aa730ccdb0dea135c6754ca9894632ec6ce837d1b1a55bc65492172b42332c74984cb09823982749c12d2a8a2e1c048c09112fd332e01b95449953128c2ee85d3199e332c7498ca919d53a4e2658e4da69e50fa6abc2b11b9932ee44f837c9433103c2028231045a04642958310913f00d4aa245018946485a1bed56f1b1a0df4acd8a190a021bd490b4005898200a429f9295113e0014ab14ca98dea14ba64ccddf1c9a4fdc6ae4501845e08ac1188ceb19523a4c73f801d251213340278c99056237648ac85011cc22b2c05e8019007e355c24487eb0101122688f87cd02e6122264ccceb19523a4c73f9289009e133400e822f045608c464c8dd922b214047308acb179e006401f82671aae308c0ba817f00fe1d8c2444c99809e133400e9265289928661be8a191b4d322e26c945e943355bc37a8a192b36322c64c8ca19942397426c8e8e994313742718e5899171a8cab78ca12b36174c2ee8535191636349448cba9aa71de41e04a19aade322cacd8d8d0bba174c275853519424a2450c8cba9a8b354c1048d44997701e4652c10912f928666c6959b2ade322c1fe840f046208bc8ac82d319424a24ac785d30bba13ac29a88f9046208bc00c804122b2006c1fe840b194a3ec46a882b11d1e081465d9253070a390c1b08989143204240ec912699773a3c10285d30bb235dc2d2804b285a1e1474e4ca589c601e40848231045e45644b982b11ba932863828cba9933328464c84d519495696323840b0bb21abc31787930f1a1cd2ad1c081238648eaac7cce309c6339a645cc8b2b36177420785d3080a08c411695a10622563c29a526d809a49b491d55a18dea55baacfc2051c01517ea2f911527e9322eacd837d1b1a103c11783fd046233ac6548e931c0a04a4acf8eb7191639848ac82d31bb20ac465989729917567c75b804d0252007426c80810fd61fa488f90d50916185c4598c8aab3f0134094801d045e08c4174923b107a20fc42883c5064a020415884d91bb24564730559d829625d2acdc37d1b4e5666383956eab2f333c7058df91afe342aacac01d0046336aac9c5dd0ba614e2aabc66923611fde3fb80ca9a3f0c541454caf87b20e2264ec021003a332a645c52b1a4509de01f827698f3161c640437daade31e437c956f18f21abc1be840f045e0ff41188c7d0ca2456416986c298f30df41178231193a31e48ac8c7d98fa137c2728e5898fb328426b8c9898f332741be8d8d046208b468f8c79195e322c65082b1283604b441988512aae0c9463e82df2b1f055408c4d1f89ce13947474c9d86fa363464e958f09ce134c673955f1d56146c6ea8d1f0562506cab59556aabf17742e985cb0bb24c6caaf8e84ab1f32746c68c79195e) (ReplayFast.packedGroup 6 0x341e006822d11ae237488f9145078a12340408085009607d46818d312ace3512681cd072ac133e61168dcd1a9218e4733865f0d1e235c46e9145078a464c042957b1c7607d4ab38d6e99d700f466d803b007236ac67c8dcd1a92344c31c804901021fac1e2914511ba099434783670cc2197c7358e6f19d6399a67cc03d19b600ec01c853b00ea36ac1158d0f02a603841548d030fd60f148a288dd1e8e4afc9878d390cc24cfc67c4d03810201246814d0f845a222488f87f311ae0204042930f0092012c0fa86611a0234bc1dd92229a0f05e41324cf99bbe379c6f18ceb8d5e1cac32791c699b708ac08d812f024a386c687852b1c62197c98788d7228a336c0704cd38d6600341868cd3023604bc0928a191a1d334e45886b300721a546698081010a0134acf8d3c99a722c4359803b007200f434a830d078a23746698ceb009a504a675c3c511ba1fac88f8dab1bea570c69e86af0cfa4cfc9878e0f0cc2193c709872b0c5d334e6e6938d1b811ace186958f0d2a22c4115823101c64784154811b0d663d1c41a83c5010201346c446b3a3c2046c6d582310456038c16882a92b1e37146e0804d1cc202046ef87e921aa22d43594695861a22c46d5822b0462000400d802119a6563c09780e305520b446e08e611a0e1a54359c52b19f112aeada8dcc861b22c403a8dab0d6612ac186801b0046008400f8d2319d614ec115823101c60b446e6850525dd33ae6d5822b04623adc07182d11b9a34e432884a10af637546b28de31d2646d445b430d845608c41868ceb02360372675cceb061a55346d5822b046239dc8f0813d01c6345c15482d10092374404088311e8d33ae186812f19d61fac92e4ceb825e36ac2ee822b0ba6172c2ec8231228a038c15482d11e8e553498d430d99d600ec00682a901aa0c348a28f471b090c36186888d121a3662186c231045a013c02680491bf2345c186811899d700ec01c803d045608b4070811b19d61fac0408085009e013402581f51caa35346e88df91ae618dca2a95671c7d33aeaa1911f2a9a353443e8e7a895736ac11582311c3e013c2558cd301021fac1e2914511ba336c071958b2425336e6d582a905a23d1c6e24cd3845608c466d44ab809e08ac118811b0956006c06e44ab823608ac11880dd023612aa359c8b119a61aca255c663045600ec6e280e1055212aa669c11b0456334c027866319d64784070801b00760aa46ef84ab9e8e468c2554ceb8cc608ac67591e101c2006c01e803b0552373431c915099d7198c02787cb257d334e1158e8523c2566c070801b007639541548dd1257e452c7a346b3916208bc115822d19a633ac700954d1d0a197c35992bf0c6e235c46e911f078a123404080850ac6011c02581f51ae607a41d78e3f0406492c6a646b39b5608bc1188e55007a006469180470d6546de15480e29d6f08ac1188cf901ba038c09e8e0585a23ec2700cdab045e08c400d80030042341c691937d290a33e2691c5dd0456174c2e585d9046233d498d4d07845608c467a8dde99f308ac1188cf51a0d33ae4588dab045608c48e58cdb803633e2669c8b11b5608ac1188cd30cca336c70f8ceb236233e60108dc519eb0b440714cdb99b6334a675c01b2361336e6d78665009a46da669c8b11b5637e493a95b51b8122c66d5809106fa011c66d8d2300d2019cae38cf919d622c46678df91ad2007433180810fd246849638e009163024469180692b8e36ac66d8cf919d6019c023837d0cca381400e8cd319be33144588cf11b22471431a8cd70f0e33d2702c6650122011c1be80810fd243549888e0505d246c470f4e058cca0df48d88e8499d70244023837d1c5633ac7028eb7003a568a67cd55f19f24fcc73f4cf989a65722458cceb198a333c67c84d31161571eae3801d198d571e1be8091008e336c69180691b561be4ae595c727e6496c70255cb9cfe337c73b801d09ca5052ae4c4bf09be452472a55c78cc6134c1be91b0ab2718dc24555638ce222caaafd56327e639fc66f84e51cee1be4aaf53f389a613447524d2399b6348cac953eb9a0e49ac6ef51cbaac6387c7158e310cbe46c2691ccdb26d21be46d54cdb812236ac03593f3012201c49f5840500d6103c1878047001a36ac28c8d5719b638146e08def199e348c6fa4d5789d24b8266dc091008e336c7188eb71bbe33c47338d2389be511266dcc9d23960244023837d2b8a20fc1e280811a460bcc59e95c719b6137c6ab55c79c56137c70d55c58cd648ec13f82f31a1d570e7028e0b257e37d2acec4e92291348e69184df1a254fae048806b06fa01d4ace8e2b27d6388c9a384e52b854fae669809100d6343c0388def008e57149f585191c61571625f84df2292386aae0c8ab0f555676048806b00e20df403a959d24ca5554ae095c380d612cc28c814f12f95706aaa84e50a3256fe6fe82e71a355676202809100d6103c038830f06fa01d4ace55bd897e4522acbd5971bdd56ee1ec83e503d956d601d95b4ab7300f407155a9807e56a2adbc0432b51455e47f8742801300240e24d658ca2375427385dd045e174c2e585d904620104ac78019263601b43318d6503fe163c96388912266455c25052dba5b601e2952c03902991f663ec92a4ab6b194c1688272ab6704e409f8090ab6304fc29855af806a56a2ad6c13f0a69)))) (q (q (ReplayFast.packedGroup 6 0x485a255d1e106f903d61118dab0bba174c07a809100d61bd4255430d80d6286207ac30d045e08c407a806b003103d607a84bf1b564bbc2808519194114062ee85d3095714d4205cdab0e0e088a07acd8d061a36ac111822f045608c43f784ab0d661404ac784ef0a36146400c804700de03d48f080e302360aa416888b081eb1014207830f2aaa102c1be80810fd61fa486a87fb0fe257146678d0b1ad2385c07a8795077a2fba3f8c5dd0ba6172c2ec8cf11c164534a1a8d7c8fdf1fbc280c5011b311fbe1868231045e00643f782231b5649c4186958f1b1a011c03586f52b6a22cc3f8822b0462377c73391b72aed1fc61158231236e39846e095771be91fbe3f78d8d0a0202441be80471b56088c66f801d01021fa486a936900d237e491d86f51d091fbe1868d8d01220df40238dab0446191c03a840f080a19dcac7806f00d649bc187814f2b2a02043f588370fde333c6628cbf04fa335a3f7c40b080a0ef411687ef1ad2342c052896b108a26da3f7c7f10fde4b5c68048379b5656949a347f1a5ae34423f7c40508160f1c1cd83bd136d140628087f12b2a3274a0c82230fe2140400e801f1982339c027837d193a4fdc66b8209010a1fa43f7913321aa36ac0488d8d0ac616ec2c78cc519fa019c03686f7106d1fc628080211b0a56d46d546b38042008c11582310956565467a8dcc8a03013c18682231b5608ac11887f10d66140425591e1027a038c08d82a905a202043f491a127d655dc689926b1ccd14063598500916704bc67548b19b2a55dc6c247f19b56088c37a87f081eb029407a47f1809e0df404087ef10c61fa48d090d50fd602446c6830d1b56088c32385dd081e174c20285cb0bb21fc418a88370cf201b48d886170cd233c48a68d7d289a02949f587cd04ea0564144835519320e440fe83d0906f128cacb9555289d1fc6027837d01021fa486a809100d236bc91d8d888e57122c88a8262895713d4970430d9b1a0034111840f080a12ac33c86b3061a347a337cc7d04061fc441a430d84560034048803d00720c343598dab044619bc39580e1055200ec00d8da31a6a36149da8d948e5717742e9813d0a5d1ace6d586f5044512ae359830d1b56088c37a800d012200f46fa8df9098e006c70584ab0cd2507468546b3861a36ac111866f0dea09e400d800d09561acc68b88411a511ace026812301021fa486a91a12476473c742466f801a024401e87070cde131c26c8e768cdf39542668e588957103c2028311012208c41169217027a0462186c00d0122088c6d584ab0e0e013433b803b007200f400d8dab0c8e3284186866f1aa204bc04087e921aa48ec37a8d5c8cdf00f4650804d003636ac33787eb0fd2447c86a923b0d6648d437a8eaa8d6700ec6d586450dea377a337c081259604bc747430d994201346d58d491b9a396472e830d025e4b2c936942d0fd2399c73590d50d5e18bc3958e6f0cde22cc2958d128957088c6d5870709551a561028836895712ac111800d012200ec01c803d0d6604bc34a87951d451ace111800d012200ec2558d89007a006c35988b119a6081404287eb223e451467c8e3b2806372267cc00d012200f401d801b19f2373499f8dea99f331f43678e731cd5334e72e8dd51c8e32de322945498fb19149f048b5916a24dc0bb894e916b05fc0bc892c916317642e5800d012200f401c857f0cee36ac207822b080a569488e8079062a4e244c0894902ee05fc49883d712ed1ace0068091007234d234ace591aa23ec472193c91d1d12ae111800d012200f46d5870719410c361028e5c844736ac4588223097e4bbcaa98da685e300ec00c42239b4e22c46d5822b04620c3434a82230036008c01084ab01c622d470242238d2a0c3445886b30446341c251958f007a32dc72c422391620c3434a86b30446563c01e80390076396470d8cf90246146c689422391620c3434a86b3044636ac117823105e2456445a8fb11d32388c6fe863919b50bc66fa8c7d009a386c689812305e2020245ac65128090bc670d955519fd088e6d580b7044608ac118800d008e01c403580e323c222d4168811b1aae37340408df505e2344a359c695061a22c46d5822b0462121466986b3001a011c03588b50a324784071811b05520b4404095771b8a3a7467f48b59c4622d46fe46b399a61a5418686b31a0f14646fe804d1a1e146429588b59a36048caa888b48d67334c31b84850d2a0c3445886b31bde0134aa280391a8250f471346b398fa5554359804919fe340e091808099ff1fa41e290d511ba4c44ae146b39a161acc66dc04d119d31f603a80e714321acc08d813d0cbe37f40268c7c99a71a5418688b12b1e00e466d8d8d0246334c6a8851b19fd334e683811b2b1e00ec03886370456048c3598cd30cbe235c46e9141228a0f142b58d0301060384aae82a90a363d1c7d84d078a5614647118ceb8246346a66dc8b1061a563c01d80390c6e1a546838cdb1aa24afc28c8d5c99b70c34ac788b1007200ec31b8d070d2a01d41158cdb0fd64514675852b0a323ec47a382a92851343e28c8e2299d7103c2028ceb062a01e2675c0e719a5336eac78039007618dc6838081010a0124102955d0a56334e95f86b38bba174c2e585d92aca453234ac30d11621a54359803d007200ec6698cdb19d614ac67c86370d26) (q (ReplayFast.packedGroup 6 0x11c2a14cdc10b0547e621a91f8a83b432412654138cfe502e036828aa80f10241fd8386a807042c00c53f5830a00629f9d3bf08120fec9f353eb86961cd23ecc7d91bc54f9e1c38389007e09ca8b5c34b0e8e45aa9f2c7370f513e5e3b88f96a7c3143435a4ceb869200623bec42919d6543a3bdc77d0ef51f8e3f18878a79b175429753c780760e329dfc311274e0c529dbc03d0a0d4e2e239938b04854ed69bb8414a75300ec9e753a780d20a329c5c03901bd4e2621a9385848611cc01c91f2a6fb20641f553698942141a8c5d18b1e3e3f2c0908f4a99fb1efc67e536582563c7a9a5c34b08294d1e077824c8ea312443a8865aa28345041c6533f91ca20ca938c43324e14ceeab59186a66f4324235533388660db49f3531d807a128298ac01703dd4c460318286a533048479e527185aa49be1b68414a4cf180423187bc91ff1d0c47f8896a4cb1bbc317525d864245923bdc77b0c5d35de2f18d769f331efc7cc524b887a43ca90bc87b08dd48460b587370b0548262f8824ca40b116c20a51fd80764e9a8f0c34719fd374621a8dd0a39707042f8824aa38b06642c151b780de00628bdcdc104e600d4283514d8c5e445414283bea283102416d51238e72221a88ac76d0eee18ba888c6d70dba18ba883c347270943c621a8472a1bf17dc29a4eb788660cac134829d05a91b7e25785a68db31b6436f862e9d573504a4f4ea5805650b2751c4e5281528662628a18916300ac458484589ce21123f7c6430fdd1a5626e86949d3b014c86f427d809a09f274cc66524813a4e11595349d1f107ca9d4e85809a560273fc4d12b0539ee01395709cef136ca1e4e73805e4efa1d5c685075539be02a92989cd7132c8fe4e678c8a4f3272ec66327c9396626b93149cab13149a54e4780824822657c74f195d390e32a84989a8b178c6a24d0b8bd2342a71fc65f248138ee31a9588880b190c2024c8b8042322a718c04f2b3138ae2ae95009c4f023caa04e238aaa53d270fc01f2af5386e08f91229c2f17cca3f4e13886a5262707c423220d382e00e94429c0b139c9c54e01805650ba6fec059276d37e602694069beb009c9fa42cf807a0b3a0afc22902bd35ae2f98d6a9aaf11246ab4cf18bfa33c23f8c0650fe137be01793f49bd7016ca274de789ba495a6f1c02d267d084610894d89bbf01849024dd5886e51c26e8c5e328ed373633482eb1b931a9c3664dc5886209026a6c5ff1a99176632a85d89b83010c9d44d9989f24cda47cc07111f1365602192109b0b113c86389211b09363622a95249b0b17cc6b5824b0eaa06bc2d24d7da2924bbc1694d7788e6090c05591309ae706741224caf868e067c6574d6f8be6245448f90c7124221ec12694e305d645926b5c44f0f5d35a621588052196439ca48930a9acb05dc6aec42b21cd355e2f794729aa317cc863892104960e7c3d74d4d88be045c12d4d498bd6182a6a2c19f0e9e16026a0c0d729b934f645d860a9a731dcc1e04d358bd2182a698c6e319d31efc0724ce799d2339c2ef4d2f83ca4cca694d17b0495348e21a824092170294012890a9a3f17c40db824a9a37041c0a64d178bfe344e08390ce9a23182c687d1110f5d342e2d690f08f73180423187b89a0f1d3ca584d01a2fe183267fc1d108b60ef267ec6e101c933e618883150156521267ac43328f20e1a678c6ed0ede1ed2675c821123e1eaa66fc7710f35335e3b887b499a701a48f84ccb999614d2667c42b0471332e8fb806b0a5d331622b8b7a8f6f118437187b699831d1c3174cbf8ede499a650c4630c0203943dc86db24cd32760c491d89933118c98e4c7d8c9e563250cc0230c6e234433186372426008c46b88d5223e468424685af190122ce010863911a122c62b683670301222e0269310908b18dc88592568fe313c499646b3a23e451444545d980824d922e9c4f3266d14060308161041e07ba255c22f04620bc2202c36704c90df61cd92fc844718dc26d88ce81eb03d4643837d0446017cad942239b5612ac2808065080a12141118cca880b36ac255850100ca17742e984051cba338c29844059b560df4255850100c60184032811b080a338c42244058ba617642d18405081e0c3c25f8dab11624bbc3f88e770d6635dc2c78b5a8fe3011c6d584c909c2345c66f8df91cfe029437a90df1d09140625f87f10bba174c048850125de14d46ce8d9509ae135437a8ea4916322c473d8e7709aa3952458c8b11cba132472c48b18986130474748459b2a368c2618d9889570df425587f12a8912ae20785d3080a176411680650116018c0308089061e168c5aa933b10890df63f8837d23c202421bec37d0fe2174c2ec806500c6023402f80610b4612ac202840f061e08b44ba893112ba260c0db8845943235aa1becdab081e174c20285d9108a02441be806500c6017c030830f0b4622c44ba8c7d1c56387c6b58e271166163c4e54c7d908a02441be840500c6103c02f830f12ea22c40328dab24ca22cc4be4a199ad20b9c68048b39996338c35984cb09c239ea458c845012236ac111c6f500ca088a422c7f1108a026a395c6450e5521163f885012b5520de322802f0fdd1fc6006803101211cae017872a8fdf4cfc1b393c68d6756fc7114501828a4782205c02f0c8a098a111c5dd0ba6017c29c40f59b56088c37a80f50816) (ReplayFast.packedGroup 6 0x5b061b3930aad7f1d2c3d056bd884605fc87356bb90e65ae621e846ea20310ac40290cb220144fe227913ea95f00cc0d151cb888e472a880cccf22021eaa9d7c6750f01216640290e69037010c9d74369903621641b445f1838217c41d494af04955ade197845308f55ad60088015012d5ace3a5862ea8ff00ec01c83849ec7049476c4f31a8fe21c2779cf311de63d8a932c6e924c95826b57960901bd5ac61c4803f070d5abe009800d01bd5ab62f9844f049535462278d50ad5700c499553a1889e4e82b54d693006a0e12b53c19128665372b52c75d11954676911919cad4711bc86495eaacab595418c56a188a60cbc23c46498c9a19241c5569f895e57be2fb95eead3b193c361569b8d8a039c18954e7a9ce0c4a9e3c039278d481e0f09206ad33066c136838aab47568c3d856978546537a9a5d2c926955a5628691f4a8fb538c22785f328f95a4e1c2968704e55a461a3874d0e8e45328dec7a723795a3e79380daac9707840ed8018a6970c4ca97828300310e8622485f31ad60e841254f298f4a4d2a793c03900760e2a78ed64b06293b962e3850f27153b5e7668ed705e63b9278dcf1d1e4e3b1c78d8f231e52008431c826509ca451446b8e98854f02c4153487790ee5a2a114c22906862192b46c55d0bbd574e2ff95d2ad17106c238427984f20ef2a49c5350a661434a4955fd88b657f2b44d1f3047950ceb439433070951ae2f9844f28d5291e5238fcca8d7431c490946aa9ab1174a6a5687870a195c1c456858e6e1e82b41c7550b555a062878538abab17fcaea567f80de07bab3ed4df003148161a3920487eb4d1c41583f4a8c70abc4044131a8c604c2a3fc9211ad50aeea3f82baacf709e41df5679888611c2b3bc06703d159d60c68388acbb115cb2e54eb88ae1f0ca7556738d461e82b38c455219d59be39b9484acdb1d343a39110acd701e429956698bfe436ab33c47512515216a42950eaccb1504ae256638e1e42cab30c39510c9597e2eb85c90afd59763e195b2acb7205c22690c7268d596640c846e9a5315342f88d28acaf47dc00691e2acab447429c5653839e4c62b28c41d02ee439ab27c4b72c71593602f8063061d592e378828d061d3bce08e8ef2ac931284a0c803d05a505be219826702dd582e21982672c15591e22a847cab2f17cc2278347077e58cc3aa81af2b2d59162e7964381a202d2b20c74f094158fe9069318ac7b12c4299563b8ab61dac3a393eaac735304b1bd3e10c5d431622785f3218a538ab1ac52b0b4d58ce1a383bcac6345f403390ceac5f10cc0cd80d9047958b67dc8f4b05e63f4ab15c031012d58a690682529eb7170c2e385389e5f48bc29c4eed9dda3d6c08e8f2eac4f46348fb82d8ac4b12bc2fb852eac4720146675621806202629e6c5f7279955c63419570ac3f24946ab561d80be025c0078118a78b488c9e2561b8ac2177ab0cc5f1089e355c0e090c4ac270dc420a4cff83a2584c67f561782d60872b0ac5ff241a096c29a81cf245d570e2ff917d2b86433ab09c3c10d060a2c0348252ac231ebc6b48924ac1f0d1c3b983beac1b01840f7560b80620b4a3d9c7550f65582600881eeac0f0a14188560580c60a3279acf351dee04747b356038ee61ee2b00c56d0f5157fe1959137853a44da75bc6c11d6d573e1ec95cea26f117c89b416f81b20b4a0afc1b302de057aafec77903ca0f02afdc1b5075157e63709534abef17dc22e877f2bb157d6a5595e8abd717cc8c350bf8eb21d7485f43b1876257aaaf9c5551a8957c62fd86a30a8212bc28284fd006e025c03081132bdf49442d155eda5b257ae893828700da169aaf4d12729d214caaf3c7bf2b65573e1a3956121d61e94ae755e5887a0f3423755e38c661a32af0c541013d577e204838cabbb107c3d455db8efe1ef2aecc6e10f7944de3729136abaf1d546b555d588020d24ae9d20d219d57460d786de9e7b3cf408e8f68ab9f0d1c87584590f4e4532ae6c5f711f1572e6e0838aab931d3c0cc838aab8f19ec3c04cc1aa8633041c555c58d461412ae1c1c92419328607286d5194153de15293e0a79b4f342d1487790ee53daadfc755225156ce37087baab5700f42bf55a580be019c10c55a3a42e24aaacfc4af0a65566e88e85a6ab33075c25a85a6ab2f35ac862d0c5049551ae6b5946b0495565640283232b1556360cc834929e9562e4398470ab070cac14e84610dc61edc9df868322095576221955ca27f538c89f93a0ab03074c6a6557ba206333aab8c069051552dea5b8470aacf0f0c03c928aaacb1e9c1508414aac310cc134874d070d4d1e2f99346aabf1b1438e47e38fc604d2aaec915123e55566a89216aaa71a8c3ce5303839e4c0aaa8c05f01355536a1a90e6aa8709a4a9dc74d071554d63df8576aa0300ec06f54f58392528a906c11324195366864824a8f7717f43dd54b18aaa4862a4fc44b0499526686587aaa593045496450e9845e0d2487454918856521487346a18d421d343ce54038222500a820c267032a0e2a7d5d0411f560e6c83c520981de112c9045485a2064c2aa3fc847103951de13391e2a8e747dc00691f2a8e30b6c38682d2a8ab10cc360826905b5513e2f285dea89b08c42ee852f0a6a12cc08c5119a2321af2a21c18903360062a1ed0cb0f8950d640c8470a85f07446a6542da192))) (q (ReplayFast.packedGroup 6 0x5eb4aa897b72eda3f3c76c912b09a62e1abdbc5ed049a1104bdac44b17f15ece6e097b18afe0e0c2be57af831a00627dcc50709221b0a3a4c507096215e4b1c874907113ebe7e58faf1f9e3ee47e98f1f1d463b62bd6c00f001a0462944c2d72ea63ebc7e892891e3d4fd64bd916512e942464be8b5506422dea751c04d287d36beba980e127a63c7a6d5c1cd0435369e110821f030a07ca6cec40107ee5aa26c4c03927e9331e848909f09a63c12643cdab1b5e36746d38d89190e3a8c663547b886651ea98ed0070cc63fc2316c65126391586361862d0ac15ea601993f5013941ee83d8ae4aad306540225519aab65462763c123023e3b1a365cfd11f9e3d2c7e98fc90cbe1a9c02a84cf0d9655a448657a79fe23b84804900b200e3f9c33484d31c6218cc91f55478c6e551abd1d7a32f4e5ea479157ab8382545abd4c11d1dbd5e9e09081251d8d5e9603280350135208e411824aaf473d3c78a812b1d995e067a88fbd00a65e027b1cf4b1ec63f2aa8bc5ed2a2e092a937c0c314e50dd61ba926eaf432ee44d9952115695e7e976843306711f667be900d0fb23f9a1bec05706f95e766e0971d0a0d5e460ca818524195de629e897ea28310cc01e804122815d9e79290071ff2402c7de90091dc23a8e319804d1d453e46bb39778948f3f5c7c88a471f895daebb58f2302523b7abb5c12d025e3b1a3f7d76b0fdd4d967ff8ffb1f763fe47f28f7b0cd64b9a7c4cfcb26ca3b623f7d069209e3e243f79024af1f2df4bc79790af3706140ca92c8af33479416b82d50072577abcbc43d1d1d5e560e985a2af27019c0349632af2340dc4ae578fa06e5e361918adcaf1713f4bc4c6510d855e1e4bc91cb13055e168e589b2aeeb0c7c5fe5753aeea5d4abc1d14906f6160abc0cff91fce3ef47ee9007201e135c469577f886a08acbbecceb08293efe17582e71f7d5dee437860caef32bd4580831f12cd5d4e5a997531685410e17582e720855dde1f59775ae8e5cfabb9c41f08dd5dc6033805f043952de20f94b6aedf3ca4b1c576d92ba2b941908adeaed7415c77b84d9209d5466a8c8ae4aed30c74191953eaecf5d9c579832112bd5d9e18e832312c1454e8a98506aecb17b422097638c1a208c1265761a0c63bdc2699052aebf3fc47708fcd1e4a4024803801d025255cabacc43f08360a4cb45975923015d76ab5824caeb7112caad575990e216fc4325757825249b2baac53d18015d4e18f897aaea340dc191895cae9f151c06b8154aa3340dc83dcadf063a2b7281bc5ed088254627b5c5d50a713bee7b5907b1df640dc0248e60ae9b0f344bc574b9ed6048c77d57498642280ab9fd73f12e95d1e191832116795d162db89c88fc71f8c1f5574386420c8c50b574186721c72b40c59f2d0254ca98ac01326295cfe18e8972ae7b10d40f79609031208f2b9dc1072a4d5ce60839528ad671d14b59573788b6345ab9ac107121d5cce8978220adfb10ac40290cb199e1eac05b96fc82cb05949b057318bfe1154689572f867a59eab96c1d505060f0ab95cf9328da08f2b94cf3d1df15c9e0c98244abf7111cafd4e238bc6388a337c0230cdd5c962f18242ae3701b41475677ae3659da5b4cb7716d20f245c1446b81b20ece0c7823c859b10f423541658f7210c4b2384630c0245f41d99631121e039411587a302ca105415382cd047a0c5c8b057239e3e3b6408e8f4aae43084c8be571fad6a5832b8ec035012d5c6e00b801502311cc6295851f09f905960b2873106a517c619e84470be15c66143931100da085ab8bc5c52439434e8698d56ae2b107c1e494bf21ca11b2b89c74f290d5c4620094329ae7178c21b80d91ae54d1e2269346ae1f17ec91c570d88b25b2ab75c4512dd55c2e1799034ae1321c4b4557078bee3612b82c1e51a9901ce25c8072ae07107c3d557018ed6156c2d056c18ed61dd4a6043a58bc647d2170c2e10749594e906965300311cbe340872eabf7209c42e95faacf70a4c2108808a6c310c49b055fb867a0f2cafd5537904a20a4404884b067659ec17a537d879e4df470743a7867a10f4b5c9537074d4cde1e493368f7b0c24412477bad82439a235c3c908d50fce22e85fd0ef61b9c3de427987e60cec13c82f4adff1dc491c56fd8d6e0b5a3bdc5fd0c5e1dec37687bc8e671ccc2ae8352ad930c9c229842f2d915a8e22796a2a5f7170c97d55a38886568ab7dc4f10131157e2af87349e433c847ed812d1f895be6b7887b0a27f197c422436b8f4a0d4420a41c7a18e248489f41c38e8205e41b54007838e001c0e156f7895e1412b7ac7230a3e1c6ab6dd0e7261605acb6d5103ad7a440ca5f56f188565bc2b79c3cf2cb2383ab78c92512565bbe1849216addb1de43cf56eb87ba11eab74c03101b95b9e1a683c0adcb1154217847ead9f5b3c43852b78efe4adab71c2af10c9576e22e95daadc319dc31756df87f20f02b6ec3f7219d4c5e02d93171bd55b6e39b90ccad870c247e256038f7e580a184c42b2d850a9e18482a6a3db11243af91ed1aad5b6632996ccadaf0a0c18756d5876a0c3ab69c64d04e95b463a291dead9f431c9d056cd806a09d2b65d0c7124251ac204913ead930a748808925104a44faab3c77903b2559aa72c1e129c95b1e0ec96c58bee48e2b61c8052196439c451c365261511ae451953708d5) (q (ReplayFast.packedGroup 6 0x5e3457257f187ca5fc2bfec19104413cde0618f36afeb25f42da8980acf3107cb3c579b8d2a1f1c06d97f50e0a0f9411081912eb25e6cba9578daf1a2572bfdc6530d855fd606d869507ca12643e3871d0f1e5fd410f822129ba05840ca954725925d4abb7cff91dc2401c272976ea36b3ff47fd8fbb1ffe3b7c319865f09ce1a2c8da888a86eb0d547fc8ee1200e369427283752edd3f167e58ed91f9a3f1427197f98412282abfbc9b50b7216d44a057eb8d6e3f2c76c8fcf1f9a1394a6d89b525de3e22bf2c5ed2eca183445d951518b15e3ebf597e4a2a729342dc89bc93df16dc63046958f8e036c07387bf0d2a12648a9853b0e2e1c4428d97f122565e3c4f78ae52fbe09240d785a701ce1d5470b944eafe3126407381172ea644ae76c8fc71f9e44acb44c04f1ca9454e06d869509321f1c07387bf2d12454c3e78edf1fca3fec26f8b7b2eca2b9a8a9c7c70932039c389878f2fe2454cbfa8f890f9e27bc4bd57f59e4e47cabf9c93b0b6e27028a9cff92fd6454abf8cfc51db23f347ea8fc7041215a452d568981b61f1c08b83392ea64e263e78fca8d2b1f1c06d80e70f161e443ca86950a761c5c385851b27125264bc789ef15ca5f7c12481af0b4d27bebb289ef2ed5526607392d0a6cb039c9b2538981ce045c9b2d75325a1250e2d88942a5a344ac7e88ed91fae3f347ea8fcf0b1a134431d93068d2b1e543c8878b07b20f1c3e380db0d2a4b443868339022a043c18282fd06024d941aa80e12ece321c9c4940d227e0dd29c4c0e127a544fe6d88da91912365c89f8db2a6cb5d44a2187cf26c94b46073871d0d6e55fc9d397e30fde0454968843527125de489c92232d114b460708f8925a25dac4da842b293216e4220893aaef317142e186150b4a12f2a6dced91fa63f5c7ea8fcf1f8e51ce33388448fdf51ccbd6975329b63eba34ac7950f221f1c06d8117021a044c19c97530e3a5de48aa8435288608f48f995b500361fbc3e78694afdf185412257edafbe0fac43c886f0c1a17aca2757e78d2e1a743c7870527ce1024b1b53d58d6e03d2791cfff1dbe3c8c7f28ffb003a137c32f910e9e77095c2f5860b1176431cbf34f398aba4f5279bcaa7158610fcb454f339e662a4c1908a8c9e670c8c18f8aa29d933cdc79c8f331d9244fc79d57e592d65f944e957eb8a7a2cacbf28c64afd32a2c9d08a66afcf25ac9d089d2afcb113caad5779aeb23d4caa3c0e11f123f1c7e58ed909b2271a3e7d779170d12668a484990f9e19541c54f87ae7e26fa785c53d18c216dc52a4eef9dde3c2c7808efd2a8e3c2234acf871dea1a548265751aea2126abf1cff91f9a3b848058fbd201a401c02684e50c6a233ab0dd0071dc240247d986930c66586abf0d79104415f7ebef8a4f0b66316abefc5b70b5a2942beec443296d5f6e45587a8afb30384792576fa00e3b848048fbd1f6618cc74c961b80424e62b08c995134a0c744e240db81b65992a26c5eb23d3110c20f9180a283010c8a0456196ba5d6c578425792e240dc4e240db8ac2036c19580792c3647a43e38713096201ac29485230a821efc3018507289a095ca0c979e84af10cc116810d19d65584b088387070a1d1cbc88257080658e2b08d56108661c4c38687bf05920af48ac96390e8e3ca42af838908761d540c297672fa6513c2f59610a89f28542db8b9aa89b0cac21987c70a820f941ec878b0f22513cbcf918d289a1194134976ea89f10cc116810d19d65f5c1c68257034a058c203944eafaf09a415e91590abe58e206dd61b0ac21f1c19c91e90e1a0c0406d87130a820d542838dc127a55f4e4ed85b7150d5f1e6b18db11b5232246cf8d87009650fab0dd1e90ac21c4c25785290a46150430197c708660cacbd6822d2c36141abe3c7c723d2158419c870d06021c4c2a083550a0e00f402193d3a7a63c6abb5c92f0b6e25b24ebc9d70b662512968c9590b6e24b2688c5eb1a2147a62b0871300d61504bb592d10a0e1f1c21a91e9021e0cac67594432d2547a621a91e92f8d4b462a0871300d612bcbb587c7097e0f643c58791223a141cbe38117021e0c1417e95bb2efe36946d48d631912362c6dc804b25a15f1e21a941925da0434a2195d507195dae2839751886a066c01e823c9f135dac7c4515392e65d444bd4561af8e14a429185410c061a8c38e86b701ea454c257854100221a8c28386510bca586c1ff84330ac2177ab0dc0110bca586c02180412fa65f563c8838cafa7004402080430bca0e14b0dc40d0696586abe8c1912f9f0f9411057cd886a33aca218388af8f5f1c2a086a322a7454c38e57cb886a08ac035823d04860dbc2e484150162510abe4d18d2edd5f1e0cd84350a821a8c38e85070c5a08f2be2cb910b6e2832be1c97512f626142268e8eaf6b107caa742498bda1f9412449efaeca0c8c4f785b915ed5e5e18e899c936b26d4bcb89bcaeb303847e78f1f1f963b64272812b138d5466a3f80e2a68b0d249a2487790ee0fbca8c90372f69546683d8add15ca5d6456f4877aab6546456e8ae510ee2b7aa4cc5ed049a526441253d586924f52abfc6232afd56ae07181a12b555f060d097aeaf7f0ba45ab57bd85ae0b548f2840928fd268e4cc91cb13455ec68a497b0af7701240918e60af070de4bc157b99ec6048c0938edeaf6f183c45d90c701ce) (ReplayFast.packedGroup 6 0x160a058c0db06da1d3c6e880b11e4e478a058c0db06da14740588daf1ba226d4382916d0eaa437419586b701ea1afc75b829d01ce1efc7c486b12f1e5b044b746b18866141435885230a5210042038748936b0cac84a40b181b614746d7836d0f7e02c4382870d1ba25eb48f18f890e9e039c86e916d0eaa5b04ab8896f2fc502c64da871301b636bc1b68dd12f5a478c058806700d601a4800966522e502c606d851d06da36bc3e389b50e261efc8c693e12f5a37448f19455023208c421990dd22da55c488a846522e6593c05849b58a3a036c3e38daf06da3744bd6843301ce1efc38e96270d461e24938801300ce01ac03483c3279a291c84880dd2f1e3e244a1c5b912851fbe2e885db0a5d14766d780e70f7e1fbc29d851d0a3614543e389b48fdf0db406d874f0fde04546e8968f1e761c3438983011ba20d5486e97671fb65e749e94f3b81b60db46d787c70fde04543a78dd12d1e3e2407387bf1e76437496892f922da1d544b787792afe4d9414686250ca63ee466d8faea5a31d3c34b869d0f121c14a7b92d126cb4fcc20083f727cd4b461a391df0c5d1fbe3e383390fdd02c628284b100d61e0408c80b11e511fbe1b680db1b5e1efc3e3874f1ba25a3c7c497ad01ce3cec86e92d10e0a45b43aa896f0ef253a43f7496f93ae385c49785b312dd4b4638e86a30d3a1274ba99546a3ab10b48ea526988120d1c9df4daf86da036c3a78daf086649a41c3838b03425752934c43302260434133920d19d659d2902d7532eb136be06d8dd10f8e045c19c8dae93a324fc2d989d09b5f045c6d751dd8a7a2b2a8b9cfdb2ecd40060cc821c9fff0374133947928fd0db63e3836c8d63141403584b1231a3ca4317436d8f7e1ac4073836d0a76147428d8515136b5f94574436d8d620f643df836d01b61e5438689b506561194a7484330f161d3c6e8913f2cae599428386870922321c03597c8936b0ce418082df1ba20384bb391b523ba1f3a1b6c7950f160f6406d874f0f7e1ac46e883c701ce1c744da843306da5e0cbf5978f19b645cca7494711afa043c9e080dc99b71f3c7ff8edf1ff63eec80084e70c6a336a1b6c4330f2a1e2c3a796650a0e124c03584b123c64634a38836d23be53024dac7950e3a1adc1ec83e501b61efc3588dd1078e039c070957f1f124e9c79d87ef23ba26d48f7c5b912614776b328507092612bc96495bb1e4715649a246b187ca036c6e8810d022e1f1c3a7878b0f2a1ac429d85410e2e1c2cbc1936505ae49a4a3d46b187b2045ca7480db1ba21f1c3ca878b0e9e044c08687bf0d621c3419c8f23227f158c1aa97832ede1f3c7fecffd1ffe3b7c7fd9003200218ec2738e3f0e4a4772791c4330a0e1a1c2498ceb23c65f5ca38838d031a4762358d4e9078e5f8c38e86b70d625fac84897c30b725e6a358c71d0d6e3744283849323c63e24be1420d80f60832343c4b10d0d1a562838fb909261e9c358977c861708b490240db8f7e036c34a87c706161c4c38b832b227e4b448f7821f00ce5e7c8fb940d1e4547be07391eea5a344fcbf0830b0e2e44fc38980db1fb64f5a89fc69506160cac1ec87910f161c5c389870d01b61efca7487cf1ffa3eec8008fff1dbe400c7fd8ff90c76013435384e725fa42fc5c74fe5ae8a24f2185c69506160f947f292d10e1610cc89f52d186163f9406d83e50f8e039c1108191032a478c7c4895d0f9e5d944bd527187ca10cc382913f843e08840338191212a589a7f2c30b07ca5f82185c7c70d2a036c1858fe5227e49c429d851d0e16146c0738499225610ccbd39807022a043c14e909505aa08ac9688783070643c42e285c90b4243acbef81ed2eca3dd44f652d1ac5e5f32938d13f01b60c2c7f280e70f7e47bebc78fdb8f9e3b7c7fd8fdb09ce5fe289fc7c71fca0c2c34a80db0f7e1c443c787051f8a33d4133913f212a039cc03978ea27f039cbc79807022a043cbe64fe586161f1c06d80e7022e04347f2853b0e161c4428d8499227e44ac84898052fa144fe34a962f06163f9438880db0932146c385853b022604343e397cd0f06045c073912b2f4e42442dc85b50b6248348f78a609fcb045c3e380db27124244c0293d686171f1c34a80db01ce1efc1e383d90f161e443ca92d11fca14ec385851b29320c2c84a97b72cee49c2185c0e72ea25e9c89f830b022a019c938d76d0b4e5d94bef430b845610cc8c6962705aa4f849388eb706da0de418590f10d0e171439a862e9fcb1c7435b91552f1e5fdc785900320023ffc76f8ffb28e63f92968c7950f221e2c1ec87c70d2a036c0738117021a044c14397490a761c2c28d98032fa24b44c03d091300b16e42da8a0eb00710ccb17980306f2062416a84032ba5600e343843321e208f4a3d85c5058209a41b687352c6d5d2614383c70e3a1adcbf597e321225fdc2dc85b52e92293ac00c7cf20ae3c14841909f09be4242bffd44308e55fc63f293a0ac9f17dc219918d242a3ca4b27578faf1e3fe29ebc7cf1ff14256219810f053a4f5c16a803b01b9421e20e82389ddf3bbc83fd07f210e131c84a57d1aebe5e9c01e80dc9e031314780507f89a6137c83f579bae92282234ac0db0d2a5e6c389871707ca1264be880e11e471f3c791579b8d2a0f943e380db01ce1efcbcd853b0a3a1c4428d851509325fc4bf2912b2f1b))))) (q (q (q (ReplayFast.packedGroup 6 0x3bd6ba58efa96ff44dc299912d0f9e600477a90910b6a2d645bf832113013bd67b290591dea40c482d84e7200149c638886970d3a1e243c785350baa46de9f591729e6f02c406d81eb0f223cdc82f97830e161d2484fc19f28f53cde1f287950f160f643c883c701b644dc05881eb0f8e17fc3df8f370a761c2c8f191b70a7217542d0909f050e01b412a51e3a282126a8dbc0b101b644dc0f5912d1e6e1c2c29d83e50f2a0f643c883c70f8e1efc84f963b096e45cc8bdc2690cb545ce31782a12c71427e84f98072fbe0fac43c886f0c1a17ac2f48c13087e4fca84fd12b213e06bc8328253087645748b9904305d23d7a8b9ca0316b606e45a8509fa256183c84888bb117e248440a90650bd64d4c84f917312f1427e106979aa0cb41944c24f3787ca1e543c58791078e036c89b80b103d61f1c2ff87bf0a6a1c742ea86b70d8245549f59801300e513ca4997df083e1eac865844328bd07ae2ff84330a8258f435196650a6a141c25784b30baa143428781eb2832427c3868f370f220f648a08ceb071a458412a509f8e3a420c84a41eb8e9e07ac82650958d82506425080411981420e3c8878b27d6530283fc4332f793bf6848907f1df93c16851909f1ede3c1481e9095210541ae1a3845b29ca58ca784c5eb23053c0620e91829dfb3bf47808f08a0cb2d741908b84875717fca3b40db87561c0c37287010df61f1c06d975320ca1f3c83543ab87561d3c3e380db0bfe02c482f87170e161c448bd916d28ee14e42ea85c72f62478a8bdc74f0bfe1e2c81285390baa171c287904d1a8a56ac2be8259255a5d7cba986311f923f5c7e7858d099e4c1a812d78307b21d3c1aa911d06265d4c812962d1f9e3b642738b54a243188c25e505f8bfe1d3c29a85330a1e41340d0818d20bb46dc98c40db875617fc05885410f8e1d3c3518505095e12cc0f5904d0a6a1bdc38185410bfe1d3c3518505095e12cc0f5904d0a6a1b94283849122f6036c6a28557222141362ea85c70b0107ae0cc818d03d64c621d5c0b1075649c437b85ff0e1614d428685330e0a4134361874d0ca61e748c692b104a5413605885ff07561bdc93891550e161c3438296710f220f643c594e72ea660043e7905b20be448477a905d28e64132938c6f70bfe1c2c29a850d0e0a1b0c3288506875702c42ff9271075551e63ce9477a56209529fac42721cd4fce4eb8f0b230a31a42da8c70a4e359c412c83389e6f506479b874723c31d343174f378bfe478a79ad77b12513bce687860c9ddb107c238918310e617ac2f48805216e2b6a764d61116870c841918bac875749c4779854107561c44380853b0f8e02c43df8b4304b21264ba98f352f8a54a41438015001a073cb1f4b4381c2126418997531e6a5f149e985eb0c1a22ec463892110f64fd45a1873723c25d4c9a98eed27e52d0e3ce8ec90eaa3cdc3098b42a7a74f4c4c24ef3816249c438087110a820eacbfe84350bfe433c98c8ee50806116c29c93e1256201bc3ce87470e9a18bc25b93152e793bb6779839d1dd94fceba997dd18694d4e30987af16da11145a952d1acf25f7a938c7c7075602c4938935325a24be490253d3970a2d749c4ca8b21722d32968c5ff2dba4b429b2c50f0a614d4e1d580b10bfe10d4968871d25f21f1cba986c524e21efc9a990cf080210ecb53944f0bd61ec4495887b1ec64fd29a9d05720c63bdc7b384e5024a25f2968c69d0f1e1bec9f3834b2fcd49c61d580b10d4649c438e528992625d344bd52718d4617fc2838dc12cda478e867918d88020fdc1c3515386964442896d1271a5e23e279ac0e120c63bdc8278f3509be271a819c4712d163ee620e8a7a9e97013446943ab8bfe02c4b388259067202c42ff967104b20f1c3df83ab0d8a1bec380879107b21e2c1f2975329563d8c7e78ed920663f3478fc4e712f90eae1d580b10bfe59c412c87bf01c21e541f2871d2ea614ec2a08f4b1db23c7c7e6811d1f7141a67f38f251ea2401c7e68ee12012137c70d43ab8bfe08b405884350f8e1e4483487030e2e0ce429a85331a9a117c2e385db0a1e0eac0378319288610241c69501048941a61f2878b07b21e543c887c7086a0f1c2ff80b10f7e096489686c50e0241a42ff90cf08024c6428285072be212cc6e092bb071944b6ba984350e3a3b942a085392ea24474a6d912aa0d35d4c832906920d7416477a84e7170d41a63028f0b22a6274cbbb844326a541963e79056a0675d4c25f95f1225a415c77b906520c641ac7b3903320d20494024863b25fa26148b9c75f130544b6bef944f2eee110c2f593528b2b5d4c14382892fda003403696af0c463bdc82990632ec23cd413992750b2a272a833d7532f8a40968338ef720ca418c8129069004218ec32f93990d193ee68a9953f087e3ee2895c31320ce3bdc82790631ece40cc84ac4df20030bcc5aa4fb9aea6454c20f91831f5f17ac4e94f3ba2fe0faa6d7c0170022037a523c34b23bd26d6bc1874881631f1c05887030df614ac37287010a0a1f3c9c4912d1ff63b7c269909092df10cc16a947705b11d2621997988a3b506406d436d8b1a4c1a06dc0e1251102c606d851d01621c5c385836d1ba242521b6c51d01621c5c1b687110e16150429d80db1b5e039c3df87c70e9e33d48a4912b22da5db43aa8e172eca2e12358ccf52292) (q (ReplayFast.packedGroup 6 0x65486e8507283203842ec94072cf93b96a0c8f629d9b02c437d85330cee07ac1d5821f00de08840c281950d4612f491790de9d8f17347b54823904618326d7c6850c5d270e4e085ad138526065dc961917951b2e59385ad1649145ea0c953b09410ec62f68817100a431c45e824d024e18320f5c0b10f8e07ac37b86fb0e021b943818a470762374461985171ba2481228bd665095e27421d8ca4707623f947708ff9200e3f34272898f2f2e26f21d8ca472cca12bc28384bf06aa50644e8961a83d70eac05881eb0e9e37441d886cb0a821c5c38580e10a2e1ac48f7897c8a2f37440708da51b463c14baf91490a2e14442bc838a8d970eac0f583b11ba21d3c058853325f64dd461986cb0b0206340d08dd12f620384a0397a329be54244a146cb83d602c429983b11ba2260461943b183d61d3c1d580b10e221a5c34e87890e0a4bec9ba97b327d6501cb1b41eb8f8e0eac05887bf076214ec2a087170e161c4424c8f051fca07ac07086b1ae463b1c76681291e2907ae24c8f051fca10d477281eb0a72179c2fb860d2fbe22ec45e89212196577439b879d0eaa184c3658323144a16e45e941eb886a3b9424c8b992a061ac46d78b99096e3c2c18981eb2ea616e4b168a029e170a2c88e94f708b249a4b4896b1269507ae18981ea8d6310d411e944329be0a8cba98fcf1f8e136c0f543b181621ac41d88f0b18663f9407097a298673b847fc900709ca30ca785c3b101624dd43e383ab0e263f447e283f707f60c54ba943b18d6202c429984bf0d4612bc1d88c339dc23d44803869311ba0f1496697d88d630eac05893750a6610d47e887bf0f8e391c97d90f10486126461996af2afe1a1425b868125761c741e1978106361ac478582df23693f463c4878f27d65f9a723d2fb086a090c87880390a6658f43518507095e391c7b1c4a10bb2189c3ce8387068e1e02782d0071dc23d447e68fe709be048c4be4c33a5f6090c2998ee52d5e272e86f84bc8b2b10241a596368757036c05887bf078e1f1c1ec83e5075637442ca87010dca1c0c523897b27a625e44ae8931083e5a8a2cac0db0f8e0f941d58dd10f2a1e2c1ec8791078e02c44e5853b0a821c5c38580e1204a5d7c2ca978d0bda183445d88c7218e21ecbda8a4d0b72461c61949cb8756158c3e387950f160f643c883c701621efc1aa85331e0a447438687d91ffa3d8c3e74943928624f42d989ca9f9314f450585b317153d8e6e883e5130312bc1d8c0e12f4627421d5c0db0f8e0f943ca878b07b21e4405887bf06aa260429d85410e2e1c043858f63223a3d6c1d583b11fca44741e385952f1a17b430688c710f63f2407097b51d8e293476681ff04913f261e3843521e24e2c108952f0b4e10ecbb997de8b2b3f447eb8fcf1db23f547e98fc90c661c9433386a7294e49221d8d11d078e0ec42ca4f6386265d4c8338fcd1b82536a4c0c3e50f2a1e2c1ec879101623d8c37b86e50e0652ac3ec8a47130216dc4984f638f8e0f943ca878b07b21e441e380b10f7e14cc88e8f050e1a0ce416f8f630fb246d4785cf0b1fcb60147f247d986aa5dbc7fc90071dc2403480783791b82139439287d89ec714cc88e835509665e74be2976e9e6f07fc8cc4f05a9ce291c38e86b72f853bde89e85a0948f3d8cbdc8ecd025e3d3a1d5d7a72ebe5d44070419f886633d41c4826922a5036e0cf870301b61bdc38086fb0162291c77b874f1e0a45b467a83ab115e4944bd84f058e9e1c0c37b89b5936a5e0c84f4ef78162036c0cf8a470f8e1c0c37b86e50df63c1479b84991ebe3bdc8888f67ac762e6279bc19f0df63c1405880db148e17fcb3694789e0b02c406d819f148e1bdc36b86dd0e021bec3c8878b1e0a49448f193eb1ebe18ba782c0b1033e0f943c583d90f22036c52386f70df617fc8f18f5f22220d2cb1d855f2cfe095277ed8070d61291e38184330dee1c0437d85ff045a599428384b30a4259b45238cf504d244443d2834b071215e464e4a478e061bdcb36878b193a12445239110993b450421994190e920b5464e947a96ff5ec483f4a619ebe3d92480c9010d190e0e09182eb12e907ae8488b55171e2dec21f85eb083e460a0cfc7c70162036c3df81eb033e1c343898717065614cc82f912d14c212647af83831eca2e62530c533225a17fc29a85d520be0c6c3c883d90f160f948f193eb1ebe0e0ca4986b1afbe1ac42da85b10b722982358c41f21c24fcc2f58fe51e16460a1c1c7cf1e09067e05880db03d617fc2198f3724e20e0c82f874f22da1c2c67a86b104ce06640cf90cf2632100c22d968105b24c547ff43839e6e036c05885ff24e244dc0f587c709322dfc3858f5f070614e42ea8efb17323bde77e9063209e3bdc7b3905300923952777cb991ddd3beeb1d85a10eea45ca777d12b1dde42421c1c0db016217fc9388f3703d612643e38b7f0e163d7c7b2838317332e645c485ad17152e662da85b117313bd65c785b517350e0e30180b101b607ac79b9137225a17fc3e3927109322dfc3858f5f1eca41ac288853b055208b43df912b20ca3bd42f58607117624849a987550f3a1d1c8b9865d1df65ff483f85e504ce0e0c10e9303241e028c6908ca71c06048c6a94efb8bd63bea7b2d63b096e45ca7afc74d22f53bee848912d06aa41ac9a992891dc2048c03d80871ebd) (ReplayFast.packedGroup 6 0x6643a7942919b51b2e2f585ed15e10ee60c287031dc9061605883e5030a040c07f94e1044106160588da7066a0cc438987c70a8e1efc97d93751a0e0f940c289d72dee1264365963b193a0ee2365c0db0a650ee62fb956904da524a0c2d2fb26ea341c871853300f20c6c1f2811b030a5ce4110821f029a05ac0ca80e3014606bc4e88e9d1df61d541dc86cb1dfa42dc40b90c7124242d43098af09dfb2a2cacb8a668d971b2cacb8b849d3b3d447de8e9d20153bee1a3879d22ce1cdc1fb843b296e1b2c1258825219635a43d484291525061697d90e30a660f940a68221043e06540c2806f01c607cc28785ff0a693bbe20f8f769ddb57043054ee5a99202c26d3c0b11b4e0f942a38153020608840c294bd02a93b5e0ca826707093b26bbe8f29097618ba6d3c3e50162151c0aa8153015608840ca929099b70f94ae44cc1802600340714c9d8a660f942fb963b13ae524c06d874d1e4d2dfeb2c823894c3496485b49d7830a3ce24e8c5eb0bda17a459d49c38caa12824dac0ef2eb5268e2f585ed12e117762208d1e8a3b201466780b708660b642048d688707333c53343739ad2333c20490c2858711048d242bf85d64e82144cadf22ca2b920f5c0ef293d036e86f84b9245d02c63e3828903d610cc06d80b10f7e0d5416187030e1a1c4c38b832b0a661d2403c82bf21ba088410f8195030a01bc8ec83830a3a2e6495890df03b21e742ee846506e514760ca84330962268a15fc1eb05860cac38180b10e2e14cc03c87130e1a0a243df835507063f6c1aa853300f20e0c21984b1095e141c4e897a3057e0b249f0851d09221d3c2ca83868a3b00f42198ee519810e0ebb382c92edd0b0e14481eb01621efc16186fb0e021b9436e838321ba088410f8195148e14744da8eed2fe926d621986dd1ed6268e2578ee50a0d14766d18da51d9201b4a124383851207ac16186fb0dee1b9438080b1148e0e0cb368cf513a209a4b1d91108707291c7708ff9200e3f3476484e500f2599484842c3851207ac21980b106de0b0c2a0870b134643741108499032a06448f28269070626d428e4383855236946d38383223a5e9a4d1c1eb05861c2c2a080b106de0a244d189c31fca250c6e8916d2c761dd483f826922e5270e4d186b113863d6c76389d71ba22dfa4ebc4991ebe147628e8b98938710cc4da8dd122da41fc7ff868104d2004c7b284bc936b12645308b98934736947708f511f9a048c4d142c3851207ac3df80b106de036c38e86c1058626d411081950942141c9eb8f671ec526d63df80b101b607ac144836f0e3a0b0c3a48533148e26d44d142c38e3a1adc07a86c10d7e4dd497d874f22da16042be911528de0b0ca738464936b07ac35f82891fca12c484a850693473f741c1928886df1c4476693750cee1a743c4878f236d0a261f287bf01b607ac1448333065602c4381871725f61d241b7853300f24dd4389870d078e0d543c883d90f1611949f58c9d134626d489f8fe4936b5e8c4da8b991f92158c7fe49b5a6ea17dc86f89b50b49268e19987030e2e14cc19580790e260c6c25884af0a0e336c4eb8eef13865dac9688871218e268c85a8f371dad336e29984af09620ccc18d97a3016e336c777c49122e5336ebef97d3083e0fac40c8238993b0d546d193332edd0dbe219822b048643c415f836f07b2119420a47498ba2176c29a428987ca02c43a48701148e336c92886dd0dca3bb41ec878b05123b249cd8942936b488c998474983d6336c05885330e163b347768c9d0f221d244da8269229214745cc97a699b70f940588cdb0e02291c37286f703d63bbc3c880791d9226d47f24eef8162336c3808a470dca12bc03c89d11d933d447e692d71f79336e1f28cda9b4f3b847a8900b1f9a5eec7de4cdb9b4e1e5464e81eb01621efc3e3879107b21e2c88e831319b61c2c3a489b504d245247b28efd1e09336e1e3871d2fc6336cbf543839b463b847a8900b1f9a43ac1c14da78f2a07ac058854109624dd4841871c993b02c46e88c9d1dda0f9476480db07ca1f1c3c58791016232747668dd103d658bc776849b0a663d6c7638da70e1643c410897a707562e62766c7111d993bb62a085051d9b1bec2994c9d83d6374405887c70f2a0f943c883d90f16447464e8da71d931c045238fe527ad369e6e8962f09360c4c782980729b532766e885410966369c28386f71939369e219854109664bec1218c33a1e20344a21451d9d8e17dc77d43ab8bee168a161c4332c7a141ca60834b1e520b0c1c285d9280d067eb36819e83d71f1c0f583ab0442064428e80e121ba150424c87110e161c0438b853b030a065410f80db01621efc30190690bca30cc6d385f703ae3cba6d3c2210322038435890dd0932087c6d3806d06263bba6d3d0dd044206440c2819502d6369c00c83471386038428794df2d2e14e4201953f0bce10fc3068eed11763e44a358ec8986701bc5cc80190122537c208914e8a3b1f1c78587030dca3b340f583ab044206440c28195043e43740588a470a3a30cc7b58fc50bee075c9214fc593865d64bb489909ed74ac4b36879c8a3b07ac1d5822103223c2c38186e50dee3b3486e851d0a0d3c2e05885331d9a07ac1d582210322087c86e8f0b25621e7461987470e9a3d8e5cc8f158bee524a785c21f0a6601bc1108191030a))) (q (ReplayFast.packedGroup 6 0xa4425981a08b3310d40a68243020e185423297ca86eb24143b241a193a206841b58f2707d6107c4388873218e2484c028375044e092c4048c3f14b20e84520437596622c646ab8b2e8343182c79d8b7c815b02c42a380d50456067c0c287bf0f8e1e541ec81a10dca1bdca558da701ae02b4a6481070a5611946e885051e0a0dd20d0c19f0f2a1e44058854701aa1c746d380d3019a56d40a98103034116561ec960e8ac3008473f455f82865aaa296c4312c8d14a60c394f4897710d46574405805610121fec10f2d2d0f0e1a8855e87731baca7b40f5881e03d435b83fd05b10dde02d883886df00bca0042c58be65452160c05525bd0a260338f9e834310d4a218ceb071903560cf83d9034202c42a381850f8e0cd40aa80cf01aa02dc219819f078e1efc1bb810902060b0436286fb0a5614143c882891e0a33aca5e9783031a0e32160c7bf0162151c0c2819f0f8e068419a83770212041c2328155016e10cc1e387910f2a57a438e97e30d6e1afc36082c506de03d4794887705821414258862e86ef068466080b085130a241b7cb8506de2a2a0d0c19f07b202c40d083310e261c34381831b0f8e067c0c285470f7e1e443c58377020e040c07f813b2bd2321cbb380e7078e0d541dc85052dee141c34385230a5227440f68dc11e365f1c1e18f2707d621c4863824d0976147659a85ad166512ee2498f2300310f0ebef87510af216541c691df07f658da1dcd767078e0d5478285631ffa18141dc8f2707d621c4863824d165616e44fc43778162151c0d08703066257a40cf87c7030a1e2c3c887130e1a1efc97d93750e92053425d84650fb202dc1e383771e0a5bdcbef8f27034a0f0a1bbc5812b560ddc47944bb8a8e17fc68b853508020fdc28793c701c50f0e56985ad15a10dae1b58c510b6e292a1b5c5b90b6a293a0d0c0b10a8e0dac0d0438388922fb21b7cf27034b10745bf41a18162151c0c287c702aa02dc0cf83c70f7e054c084810301fe06843c883d90f2a11940d286b701ea166443b836f06ee0e0cadc850687074bbc2c18f0486df0b0428386950c590b0635b8e8f077106960cf80b10a8e1f1c0a981090f7e1e540738155016e1c743628a08834302c42a381530212067c3c883d90f161e54a7497e30dee1f620cfc0b103420cd4ba781a101620cd42a391d30162151c0c281a1066a1f1c0aa80cf01aa02dc0d286fb0dee0b0419a80cf01aa151ca5e819f19d60634ab093691e090dae083815285831efc37b86e50d8a0a245c28a1516ba2a2c675841f0a3a10fcab088730a5a11bc1e68b78834b02c40d083352e9e06840588547030a0cd43e38155019e03543df843307061c141b7869d0f121e3c34b86a3020e04240818cf5051606946758388834b0b0406780d50a8e06941e1816129790696219846522725de477281a5191e0dac8b94383834202c42a38185066a1f1c0aa80cf01aa1efc219871d0d6e1afc36082d1058a03d41c181030a661d2425d8ec929821d1c8c6438382aa02dc0a980e7020e04241c18ceb070e0e143a785d90a0e3c121c1c6cb0ac2182c43b88bd2ab620141c14cc1866a5322296c3470dae59b488a91110abe0062292c43f1add0a262f585170c16110c22688bd2c462a8a0d0c1a10e061b9437d86c5030a02c42a387bf0f8e05540a980b701ce041c292852b0a5a28246e882890a0a3c12504c6cb0b3221dc3d88925125220144158ccf2fd121de221844d16a516665c28b4d16ba2a2c667831d1032459228bc5eb22b6182a1dccb7b0b7228220d0c87701620ee409d80ff02060cc4389870d030a151c0d0850500f2141cbb38dc12f8a1d3c24997af0715068605883b901fe040c08380e710ee0cdc3df83310e260c6c0c28cc10a2e3c143a7916d0d024ac425e8599268a00640d095cb2781330605883b901fe040c08380e710ee0cdc3df8331063606142a386150a2e3c143a78cc11b825f041c54cc18e9e4f049af94510b05145e3658b7d23d215821dcc0b10a8e14cc66084b3095e21dc198807926ea4bec19b87bf0e260c6c0c283b90162151c3df8dd11c8d0ee60a683b92e6e345c98c840107ee4c54a8c43b99dfa141c01e85170772038a77ec9d10e9e5ecc8b68581231a1d540b592bb2c663bf45c08b851e172db4b0c8ae4998302c443b83310a8e14cc03c8713030a33046e897511e0a3d44803900b1ff23b847f38fbd09ae008c9f64cc18162151c0a6887706621c4c0c28cc09dfb3c9c819887110e6248440293531df933062998cc11e5e17dcb1d90df2926143c3a68f0a9e5f01e425e868122da126478297809e4f110c21f843d17ed3bf685b8a8a90ef02c42a3815301fe040c0aa8877086a034c6758efd286521de3e380b10a8e054c07f8109020e039c0aa81851e5e1adc38280e3016e3c9c01e874f0a0e3c1443b4f2f8e3a1e3c785cf2701c53c1678289ef8b7227ba782ca0f0b6a282a77ed4432a313bee86c83849dcb43ecbd84e9d88521ea21dcc017034909b62138238830b0f940c287030dee02c41dc810301fe09b4a70819e97330764945426d8162151c0c286fb077214ac282852d0a4a03fc081810701ce1b943df87c7193a0a245cc963b13ae09b2144c6cb0ac2182c45d88c72a2a21ec144426d8df61bdc24c86d70dba59b4317801904da196a6d3d49501610a2683d8288993b) (q (ReplayFast.packedGroup 6 0x380c0298e60890b40c426d84df090a12fc7b584bd00ca329a25ec4bd006a329a25ec6230a36194c25e8c89206710442ed83ff2f4a1fc404e8149016a0b6400c89d704dd40c67e38da89ab30d5404e81f50822176c0a081451a4a33b405a805300325ea40ab8d59121615ac7534fc78c9a3f1a815c2e916a13b0628c8ec0a0534f2c0424daf8f4e1e946d750278b1a129a3e5c04f0f9540963d287a30d060eec3c05001a5d222da7ffcca31ffb13846534fdb9126243268ece25258648ec68e4fd58a3239a268ece9b1cf214ac68e41b383661f327e9c68f25723b227e8ce07009a38b475c923b107e0f147798ced11261964a0291cf1d013f3e33e8e809f930aa479d8659009a38b433e8eb91f9233b4a028e95025e39827e4cf3b0cfa3ae4154804d1c5a04a47304fc78f4e1e94b704fc580760b2409d91f29f7b1e9c2ed84130ba21724738872f1cad3eae31988d09f4b007400f8cc29f3f382480b8ea9009a139c4694f93803a04ac0404f8f89be50427c5cea709a6329a7b5cf6b1cbe135c7484f6d9c92133c7204f6b89b6138472d4f679b4a13846cf4f658eea16827b1cd9b099e36927a9cf53098a133c72f4f539cfa136c72b4f3f99c63afa79ed1cf1d153cee3d387a50cb218ba79cc63b0ad2121a79ac7a70f4a3cd4317865d0cfa4c3c7a68e689e6f3af495f8e649e6b194c32b8f350cca4bac7084f35a4824d0c75f4f2f8cc619946fd4f1b9d06338c73c4f139d52338c7484d059b16363c9618d049e23380c71492c31a413c3e31b86351cd93c3602d8da69e0f0acc1314f0380a60b9c6d34eff8f8e0f8cb5b4ef98c6e55d2778c43104793bae2c6866d0ec93b5635382b70d793b4e1bc8f929b4f19948dc4c8f80664a9260bc4092da928266a4917f2d71272e217833308fd21de22085ed2305217e439887910732014865886f106308dc98546b58b0615542c2857d0b86525a2c2c06100661612247c8310d9d11ee42f925484fb12fc34e87850cea1e24247800d04fa010401b847b13960a2c1468877222a1c1c37e82a50d6a41347a9447b8f12369c247827d008200dc41c87850f1a010c1c5803d0036003433a84bf14121c5438386fd05ae305c23d8c8f1e263c3c77c836319eb0acc59f4c8f991e134402790af20da3e347a181291d49323e82a903b1e7e5d5c84d4c178dfa1c1c3c48da710721e3425192b10a363b5410e83130a8e28045018931063e3cf2504c839071612fc43b84a3256212f410e8779140a281c5048c8f09c63c4c1b18eea90ef21dc60b9097099a429a60bc4d109c6424a43bcf0d1e0e1324781483990723c341038ed2907308241018f8c88f73bac81784d1205509f624784bf1b4e1e343c2878904fa3bfc019803508f645a44e58779097e11ec958838b0b0633d441c88771e2240a243bc4bf09aa42bc7c6902f191e0d8c2b78c16907328247d58b5e88f733d4849908109aa425a13ec48f097e369c3c687850f121c1c38a827d006600c401a858307160b5c23d89cb107111ee247827d006212fc38a8707006a0b5c3c2878d00660e2c2c1801b1b4e1e2423d883990723bc443b836106c63e3a43bcb65167e0acc43b4f118b0642248478f8b06c615b45b24ef1a0da4154261905088f71a7433a86fd0e2a1c1c6d3878d0f0a1e248b492b10a361dac18985470a2218bc04f86b503ea100c1fd847b2ea641c481a90271f4a0e6ca2c427d897e1bf438a87071b4e1e24797827c891f1e242478f1b1dfe1c1c34e84bf0f12123c78d8eff0dfa1c546d38f3504fb3b54788851b1de2272c95880491e6e1374011904520da09f47d64f37a116423481c90510d4e3cda788d08109ba425a778cf7309ba3db276ac6fd0e2a1e247818f0f1df23c44958851b0d4e3b5476780511e6e272c7784f3785d619ac13f929f26cd3bfe79b8eff1e1a13547834f379e6e138c26e90849e6f422426c90a69e6b12fc24e8f2f9e5e3c3426390889e5f130c2688efe891f1e2478d848f2022130c7f64cf599ea422426090a699eb128c2648cf4907320e4817448f9e361e242478ff70fe23cba247cf1b0f0a1e2479a9081212e427479f864109aa15a40148cf50e2a1c1c37e90552132426c951848f11d13cd69cb85471e361e24797d0111fda13548024f298a8e054278dc69d1dfb12fc24e4ef3803a4af2772c02101013b2602680809cff0b249d44e478ce247326d3c7890f1a3f826b7c02922364a8a67ad0850986424a660c41f2a9932be2d68d34995311d485b45ef888617bca779678991f425c958911d1f5a0e6c8224c878bd63cd43094c3f8292026a5bfc16b0b052de6218972494b317542e3857c90ef21dc858448fa28e123a525c5eb1de528267d890a906c641e24e5d2a911f123ce654932a90ef42b42b4908a907340ac26190288fb311441ee84788e8f06d422395168dd7181c455930a8d2b0f9c3e396728d0f003c00680932e6518b66ae925904951666b6783ea88cb17ac20f84430c1a22ec45e88c71242432c43d86130f5211bc3aa8737078e1e72148c34707ae521a0d0c419129d067ea5f87412985061621190e681b701a48ba40d5939614ca058c44d1a2102b606a87bf016206140cf84350a8e02b418d847706621c0c1ec859901a6033409d92fb0a6611cc0c4905d086a4bec23981890a661d246e883c70456119493d97ff01b6) (ReplayFast.packedGroup 6 0x18cc0ab8f3711ae235488f90d511d6363c81d8df91a7e326c65a8d331bc631ec7698c829bf349f403c4d3fa076447c466863302ae40cc6fc8df71c2234cc6f18cd11a7e3b4e1648ed2a06740ec0ab9033206940ee3d28657284241a281ac51b1a5940ce88f873720661e2c68350338e6e1a2438b87969e6f2334319903a905b12144168e210e2e3a3279ad11f206920b66908d8e8d37367c46686b71d6620b401a806509e25e940a0869b20664484139482d9b3e3acc18d865f119a18cc0ab8411080e20b464d868f11aa43546e490711bed3726174888a905b367c46681570c6635bc75992bf11aa23ac4168dc905be0ba403c8cd09b93197c6e488cc905b055c95f88d511d6367c759865f119a1a9c41686cd05be0ba403c8c90905b055c6cf88cd257e008c3628eb311ba0f1479a8f3702462354475865f0d4e20b2686cdaf1a7d20b618d8411080e1b3428d882d05d2343279bc54112f93cd618d8411080e046c09e8ec901020c540248d0d80f23432759c4851b35233624288cd1d061c2c7464d598ec63b22466c1570f4e1e947e388cd1cc63ad4ada86530e1e33b46d7862f1c5a00a4703865d0cfa3ae41748e39195600d403284f12f4a356413a4e39825201349f448cd8a323acc4664d2b8b5244248c84d2189e20524bd248cd919a34ac69090671d7934860ab865f257e235c88f90671a42008c0148cad0fe233ba690d06702ae348413986571d7e16a47544d21806a3482466c1570822101c7328e691c3a194c6d78df706220ba44668b55009a13c464d4d2b82ae34ac79b86531b5e3cd2695cd2b1c5e1c2c71c4d2b91aa43548358ebd0ca636bc70692c30a3634aa690cea9195a21f44228d20a0d7235486a906b20f310442039071905a01e2835c41107fe101c188906b0e160b6470487f105d2222c656506b82ae362c174888b16aa13c465e50678f4e5fea82dd1191a650b2e3d3865305961b0a829c0551219409e33987ee9e1f3aa4ada8ce69d8b471c3f74e559d7e56d467b41f18592050c0f8437987fe17241bc82152086069c0a182429a6700a4245450390823af2242c50302ae2e1c25187a70f4a13f432684849a0b356cada8cc295c74cf4920450382ae369476286630a0650846cb919125ce23548d092c71a662b8c6b0913d239e34fa571c663204d140e76286631b4a2b8c25181570f4a17243d185d70afa3c3c72a8e6d0d22235446d90d52342218c9638d711a0a15b46a590670a06326c829924919020d541bc8e710b0e16bc71e905b07a2188c8ed4d059cda175c2e4857d02ae0ffc2068b890a0600d48338d4b1a0a41ac71e4d058822101c83293a5028205246824e559d8a369450c85d70b9215f433181571caa15a42b58cb51abe419c8c88d8111aa46849634e559d8a055c33191431ca941ae1c4836516c941a61bd965f0ea5419e030803507fe1724107971d23120514121506580c64e941d7814102923c7498847d584021f52831c3910b0e140282fc7c716f538c63318e30a0bb013c00f82030105416e8d087a70f4a18bc34191cf1bed41664408de2a0a72e243a08b60a08700d41bc82152d6a06a281dc1570d1540d646b8e3ea0630efc8cf46d1807e1b42762cae31b513ace3878dac9ceb052404f4d219ab6508475f4d079cea3acc92b8ec495c719343d387a50dff1a5c317469b88220ffc37f44858d3618ba0abc157090a366c64484d11b4911ee8d68ca309a639e20abc485006a055cb69881b08f63d4c74046ff828a052416c447b890a055c40d80352da611ec2628da888f73d4c731415782ae017c2e884850bb614c424284bf08220ffc23d809f028a05246cd86ff098a365c6e08ce305b11bfe242815700be17443d385db0f4a2b8c6d4447b82ae017c2e884850f4e176c3d2847b0dfe3a04571c64d1a4218ba37fc15700c212146ba80631bf6017c68c808903ea0d542e88407081a3cbc683825b078e0e6c1de897915c603bc8c7447b82ae07d41aa806100c61bfc2678d071c0635e41cd847a9a0f121425f85c90bae3d4c7b6940d22f255ba37fcd071b52055c02f84850bb6174437f4d0782ae017c2e884850bb6341c6d48d218ce614e2683c4070822055c02f8063061e02243d387a50c5e19341348e2d21825d4a0abc4bf006a026c20885db02ae341c68ad32d028202d20abc035097e02740fa809b090a1e9c20885db0f4a0ffc2e884070b9210342eb801902ae40ec683932d028240c41aa97a902d2084c0e596a92d0e3c7416c862f2e32338c7a98d151cfa3a9c7148ce71cbe34847018673208600a405293169a2b34546fd8ce11a32395c6a780530ad6242a68ac4c319ba34546fb8e1d1a96009405282e7262d341e25f8035013a12142e485d7206a206c683940ca0a313842648e80a09f39f475384cb1e2540ee24284bf0292452481ad035207639f42608e90a07713542618e78a06b395c72d84c91cbd40c620883ff04de09d432982d8890b1214ade8d969f933f1c32c8daf1c0e3f246e049098eca1a9c4848906897b239c3929156890b1e943d384850c5e19f432e8daf2062135c26d84df0c6e12fc25e8ca3192232c428d8c7f05e6014c81a8c93207348c496150358e1e32b435392a0a05732c46488411080e0c448158c92897b1e943d3862f0cfa36bc01a97a504e60aa408d8e911d5a05040a48d211c52)))) (q (q (ReplayFast.packedGroup 6 0x19ca08cc1f11e760464340853b1a09046608c837b06f21a240f88673a2da206a281c42b21e655b208cc37b023207c432c85c90bae45e4422448187b245b21bdd41903e10de608c81f1059613e46d44119823207c4240941882330dec0f88f3b0cb21e9c2ed84130ba2101c2e4840d0a06046464f8c971b5e1cbc33e8c91077e32e41ce902a82330dec0f88f3b02321a146cd41198a061ddc1bd81f11b820aa479d81191f923a047108dfb0ce601347308e868233140c3bb837b023207c479d865d02ae1a6cada837919c238847208dfb003a38e402688d305d23a2c33d8e8686f31a243bb81f11e7619746e082a90cb2055c3d385db082617442e4872f0cfa32f434c8cd51c32393c1bc8df299ab335434988dd078a382c1048e0299ab01344698e371cc23b0a34dc1f11b820aa479d8e831c5e382433e804d1cc23af2281c37b023207c432c87a70bb6104c2e885c92b6e3a0c6568e4b1f8e36bc3978f9f1d690dee1bd81f12b6e04646d6437b894614ec3d381f10f4a1964762811903e23cec1bd85030d3638bc71695b50ce633548168e328d37055c0f88f3b06f6140c3bb81190cba1a6c339867b1d6a56d434c91b08d371a6c0f8815710823ae435191488a07128c29d902719550dee0ab837b0a061bc66498c91108232c2281c11902ae013c34d93cb0eee020400e86f12b6a140c7174777823204bc0958e2f2b6a3352378ccd5108233ca34dc1191c123834ada902d19a10dee344811903e23cec0ab867b06f6013c34d8e091be256d4097869928291a6e0f8804f1e7619ec08c86f11b1e013c0ab812f0d363b22378c68903e219640ab801f0d3256d480b8d5b11a61b44725469b82ae474234cc1f10cb2055c00e8fa50da232f21bdc1f11e7619ec40d8157192232e402d88d3192e0dec65a934f1c75046629d81f11e7619740ab85db0ba21adc34c877719b2046465586330d36327c297867f23fe324234dc67d0e3904660f88dc10d6e10441ff877705b214ec34d8d0d03e23cec40d80430bb6174420685d70a621bc402f81390156046404b91592f2234b698181688d371a6c686c1f11a0f13b48a44cd983e214ec66c8f3a8eef14ec0f88f3b0eee33667e390268eef07c429d91490bb6174466c87772b6214123bbccd903e2206c29d941922923cec021815707fe103424085052e2645b43bb8775273a5c7c6c98d631b5248846c54d058cf61fba66cc1f12832206c32c87a70bb6104c2e885c919b11a6629d81f11e76206c32c87a70bb6104c2e885c900ea452434c94190a0a3366240872f22d932f66768cd119f63d2c66c448183e2196402185c90bae1202422c6d10b011a6e29d87ee8ceb356424544858cca04bc7e9437985d238e20f8c1f100ea3acc7e3869a8597055c5c341f18cea14ec0f8864d1f8e1fbc3d387a50ce618ba0f8c48503e2366a111c5db0ba246a20f8c1f106f2088c1658dad0cea1e9c3d295b50ca618bc32e867d244e33ca165c7a70f4a399473486530cfa18ba111c67502ae088c73295b50ca60b2c8338cdd1b5e38741548df7025a0ba48dd42238cbe19d40ab86370d16235c88f9341108a21f41118e5528423412422c5db0ba217242eb8f0e8447055c32f86750c6e1a2c46b911f268216a40008dad2b6a194c1658daf19aa088c668437983e21e9c20887a5080e3ad432982cb1b5e18bc7168e070cfa3ae418897be83e307c434d8da91b2e19d4032853b06f201e4422891915c70c043a4484586f219d435b853b0e3a1b9403c43798cea1adc29d81570f4e1e942e485d706f21c7433e862f0cae21147088cbd1c05226e71f8f38908b1994319868f11ae235446c911f21aa226c2958f111e7214fc71a81271a590de66d886331b161e943d3867d0c5e195c3328379078e48021bcc7a50f4e19f431786570cea055c9128157005a00a48858157090e158c1bc856919ee357c769814320850de672483791aa91a6e33a853b02ae141c5c341f18cea055c0f88cab1936197c34d8c93108a31ec71f9340908b19d4362853b1f8a1d2234dc6750d8a1adc34d41f19b2e055c33a8d0d0cae34fc422865f1a0e055c33a8ae31bf2175c2e4857d0c6600d42068537223e49dc9a0887d055233dc6af826f03e2050c1bc8e1301c137e679a8f3895c7197c31981571d5e37e45714e3fa23e341a6fcc65f0c661a9c0ab8e3f2246235a69fc6c50d6e14ec38e4d0d908a00d413982a90cbe18cc0ab92770a6e341e46b9240908b00d435386b702ae398c31e88451c5a341c13991fd0552416c6764d078cae3aec73185c90bae3a9c65ec57d0ad22e42422c6c50cea1a6e29d831b0e3919d634d8485108a3a0433a87951d1919d624286a30c9a055c3d387a50c5e3904203840d0cea19e474590311bf521167e38da90d371a6c4228d9e919b01849de4845890a366c28c8db0905b01346d3469b9b3e233431981570cbe1a6c4168eb31a7e32f470e8c931c32008c6fc868f223e23741e28e29108a21f47428d0d1c6932f66cf869b1a7e3acc416865f119a32f46fc911f1a0e2334319848502ae3b4c34788d521aa3cdc73686571b5e3ef48eb8df69e6f055c01195929a1b195ca108d0c9da738f47248e5110fa50846a34d079b3e233434d882d197a37e40ab8737223e1c5c6834df98cbe18cc0ab936c997b1c5c65e4d3f9d6620b432f88cd0d4e) (q (ReplayFast.packedGroup 6 0x44846df81191a561d9c6598ca31bb60acc75a4cb3823232341598cac994736fc89084851a561d9c18d8c7d025e139463e869326a2236263ed0351d2d1d9e08c8cb30ece3ec4651863900423d1c8a288d70d1a198463e4767996634ac18d889b19120c6c272812f131e1d9c38e4cb3996634ac08c8ddb1d2a3ad4655863f025e0084131883310a20c9401e831b11360ffc24d8d1d1a4a01ac0558d7701c5347616f82e700f2381a659cd2b0636226c72d8d1d1d2a32ac097899119661c7268ecd2b1cb60c6c44d8d1d1bfe3a8463d4dff863613940978dfe9d43396c18d812d1bfe13947fe4e5b8232396c88d8ddc9cb70acc1588cee9bff1c74659898e9a3b128c18d81191f62328c67281292836438441782df21aa347403c8dfe9a3b013468e4d2b8636226c3d397889137046420883ff05a64bbc7e44485a24236a444d8dbf02321e9c2428fb11cb600bc37b8e9b0cbe3a847b586c30c9e3a7c6958e909d4304647d88e5b005e0aa47a3914511ae3dac95f4c7d8f163a82242c89b1b7e365c24286f718f9088e032822298fb36c4896865f09ae1e9c6ec938f11ae451420582a90d86193c63e93910e9131f601785db0ba217242eb8cf71a56339a242cdbf1136365c26b8637063604643d3841107fe121416986c30c9e1bdc63e865f257e489c46b8ccd223233da63ec1191bc2376467944859b7e226c6cb84d70c6e04643d284852256323489e8cb118fa32d488c9590a27b0464646802f0f4e197c95f88d7228a102c15486c30c9e32d46958ca6a257226c6cb912b225b04646c3512b9b7e04bc01184d70c6e1e9c37b8db1257e235c46e911f228a0f140f8840b04ca021404082a902f2012c361864f0bb6174429a80ab2232357c6c08fcf80724342242cd8b09ae18dc18d81190822101c37b831116aa0ba46f08cb1005e12126e7c0992e4247da44dd1211136398c7b581191b9e3994159841106360ffc16a8b4491370c6c8908dbf023244ac31e913d0cb644b47e7889b1f6240d4017954a91373f3c08c84d7226e379444d8dd69f9f0464208831b07fe0b543d387a51bb63a541598bcf09821c747e7862ea25b1e9c3d2912ca27b1e446df51378c7a00bc1599150a2573a5c75a84d70f223ad408c87a70f4a196c75f912b225b1974317512b823237740178d2b1d5144863ca8dbea2370ad46665119805e447c8a281f10e820992889c6551b5d442e09182b32aed44260a29620a1fb047c87050fb86c62d82879c8d7287140c6203840d0eaa40c264ccc990b3e14ca875c441083a08e440283b12b153f161e78fc4a193497486493468463116414e834721d643a411880f528fe0064bc996d6a1cb10241fd8384a1c30ac494a50c381a648b2647cc8f003212ae06681a2812312ac0484003992a000c8d850c18a86141a858c5c321c542b61eb93daa153084c3cf509f87be5c3284ec44321370c8cb4550998a765dea84bc7e710c942560829528a12735248bf9080a11f4d5c45e508b8832422a727d0c7124242d47278612a11b3404237508b879e11ba844c87b08b2553c1e396caa10b40dc7bb82eb0a2d420e2fd8d0ca103107466a4fbf81ce3efa833c45120cd41be7b4970b20dd41fe7e0901b05e63d5a7dfcfbf2c5941c622a89caa0d70ccca44506981ae0b4a821c5492085419e1ea93f09a3f113c68f505b8f8e1a8c3cf43f5844e113c1fa50438d461c8281dc431270535be31e8d6ea06b04647d882b31c493f262088fc8a06715340bc819ea0571f1c34c43db87b643f2813c1a904893b8e2168ee29fdf39bc707472b85661caa686c1051a193f4e05b814e9fa310fc2384fc982320b527e3c427056a08e27e2c5dd2192553a7dec41d10ed3e9620f88769f3f115c3e094ce9f2b45fc2374f4b88c60c5a304c609222e383a79dc11927613cde22d81d127e13cd63a791c49e1f531cac14eff866e520a771c3d5270134e61a3845d1a713b4e2638ee29d8b4394a5f4ec38bf65e5275ec81921cd3aee20f95e49d730d1c1ea845107793ace22a94d69d1b1a8c3914e6fa22e183a734c44d0a2d395639b86949c9f06bc3aa85a69c7f2454a5f4e33917a38be86594be9c3b16b4305459588ba165270cc5eb0c25384619391129bf31d4c3d048f787c24752400c337291503e647b880101f137de31f8f069be70acc2054dad8b8611ca6acc65f2bc534fe45595dc904717b422388229a1b117c8674d0588660a4266cc42d1dfd3356221846e997b55ecab648fb80624eda469c66125cd187e46b853711f61af430f874291032d9453f817714092116031928c8f97047403e47778092049427280808de3012c378472f809e00848df46f1804207f4041469b814a0474737469988625332340cfcd1dc2048c7a8467b8c7a34ca1bdc37b200e3fe42658ff08ce719cc7ca85911fe919ce2c7858d1f350dee1bd8ffb099e3fba1bdc4e109923fca1bcc4c1110237ba165c6391cb907c6017848c82af010c08c958f284d046608c8d9f03e2206c0ab8659008659020abc1f102ae196436885c90bae1604a0b415783e250640f882cb09ea055c38b87a082af07c479d83790d0619ec16584f509ee055c1bd8fd119550dee0f882cb09ee3cec1bc86830cf613a40ab837b0d26235486a86731bf63a1caac8e208ce707c479d865d02ae1f2a1bdc6f1193d0de60f882cb09ea) (ReplayFast.packedGroup 6 0x2dec66e8585077a2dbc6b18d8b0736364a66ec41f00ae36fc08c83ff080e10341c28b610fde1cdc3c195dd077e247c5b7887b19a30f24b5c4ccd8f063ac2664cd8b06fa358a65ccea909c23a5a659ccab099e31f242dc85b225932ae72483631d5d216e42d8d9298fb3a241b18e4098eb103420383bf1c92380cabe8eb0985332e464b8407081a32441df957c968b046420683ff167b0e1c72490fb1d5d1bfe6d487a50f4e1a7437f48d3879a5a8a42dc3631b651fbe08c87ef1b9637941b28d3a8fdf46ac1b183671a8d1d9e2148af88ec72b3c614910318cd1bde5388b0f090b440c596447b823237a41b08d60880b37d43b18f9287534c94242405780ae3332111c5d10bae11ea02bc3a90446101402b8dbf0f221e2c63e86f709ce1fbc7588e030a32198475692311b911bde6df878b0752088c20280570dee146442d46f786361044203831116aa1bdc82f472f809a3b9237bc31b07fe0c745a2870b1f9110161d4822300ae44846df84050a321d9c37b87f10a321cba3b3c31b0822101c188811907fe324465882e90e160b546598b3c8def146408c87910f1631f437b87f111a633ec70a87671bd1234e63e81190cc21a3446b88d3228a31d46e148d38cc2019463e851911ae23548a290d5258648cc6558e5b11a63324a0d826319e6000491d4cc9823237846f286a70e4a221a655c11919c631dc9f1851b1a1131de2ed85d10b92175c67384db19b9234e08c8d7b1bba084ca0d910919dd1bde63e8c91197232c465a86650e4a1a3446b88870e161a9c656440584460ea418d80571b7e234c63b879118fa10147a98f2f023200dc37b8dd31bf61a3446b88d5228a4354a0d92c319c234640a291f28def3d4c01b8f2f063604642ed85d10b92175c2678dd71c061a3446b88d5228a4354a0d8deb1e22339c16f805f0ded2b8e08c8dd705662b8a63bc89b1ea52b8e7898f5291a7088c1d480571b7e1e443c58c7d15c623548d088d31e7a3852469c5d70ba2168446985d70ba2168408c8ae311ae23548a290d518ee374c6fd941b258648cc6708d191aea0514018805f0426026263bd2d5269a380a63ad41b19a1234e64f92d5194d216e08c8d871b72366c6d28639249248f4ac443a9844636fc02b83a90f160c6c83c8c890fde17442eb85a1171636946cd804f023228642c6858f1bd239c46c1944522be33ec311927e880b101464f47ef89ce134c73e4405899e329a1d4c78b108a0ea46dc8da51a6e234c6cb42238446363a1d4c84500c610442ed8407081a175c01b93ab20ca34549b842239b7e1c5c02bcdbf199a015c3c88c7c80af015c6df87ef195633346728d8b009a0f1c08c82232872235c46a88dd228a43541e2888b088a1e2c6f48c77004209947a38083067a59ec42d83a903fe3ac2111cccd0fde32ac6c590f3080a33343f78d8b0cca45141118886880b32ac67287a30eb22e3a111cdbf04461fbc89084051956333402b8d8b0f462e3c33281190d22235446e90d5078a222c36382991d36378463a802104ca3d1c3bb8cc899cb015c6668cab1b7e448411187ef080a04646728de11c1a18e402692fc99cb015c6668cab1b7e0464689804d19da33943c58de89a271fbc6c54ced8cbe0464026828121aa235471d8ce50f223792672c63925f9015e6448ccd195636fc89082230fde10142ed85d10a6a04641ff85d1080e017c6768ce51b1e11dc6b1917d1b16361c02b92ed0c720b7c6d34ceda2ee339609f8d8e999b44846d44caba2423d9c74a8ea709aa138c8288e631956019401b928d199931ceb3d8872880b1c0c7168e25080a138471444058e06389471681191b8e18e46f886650d8a1e443c586911c6a38dc46b88d5228a435420292331a8635b42c288dd078a235486a88d7228a38b408c8dc70c7237c46398c930042222c3bb8f47288e0992664c429288131f608c86390c6a3792571d4390d22198470a484f9ffe13942738e908fdf088c6df87ef0e06363a3f7c2231b1e1fbc242cae300f111ee962884e8447121423d803725c2088a3b3d41b0cca5522397d12d1b6236a4a078cc88447121423d803704461d9c397884519991d9e01b85d1080e5c8468980988e5f31f48908485225a0c6c44d8411080e1e8c39782df06220c3c36280e70a5633941598eb51d06382431c8f0c8e5f4484242912d18fa0c6c44d8ced0e5e1d243b386c50c7234741598d271e06382268ec6390f462f4c57b94e3125220ac9d08f031b1533b663e8223090a11ec01b831b1136176c2e887a30a5e14c436280e70dee396c672cbd328fa2bda111c22308f531f623d85db0ba2466c6df9121090a11ec63e837a999b17242eb932098fb00dc2e885d725fe1cbc3a4930d0f161692427c5a511f11d9e74a8eb50c7e0acc7038d2505ce014c0938325109e21348a287fb24c2098a397c31b0a561c7237bc5d1080e04e46e7447b890a44846df81190ece31f437b847b1f62376c6ee8c8d1ba604bc027957300363e8223dc72f08f61a4c46b88d5228a46847a380010042243464f4ca38cc64e3a397ce951d6a32ac740812f0c7e133439746f78dee1fba63ec11918fa4bbc37b8ca31f6232346e98ccd205a3782651c2b119da339463d8ce1025e49d263ec31b023231f4659812f1946377475a92751d05328e6598e5b007a04641598ddb1ba6013c7d04767890a))) (q (ReplayFast.packedGroup 6 0xfdc16a47ef8d5e1b0a3e5c0491a0515ce8ca85730ea51bfe024801d0f951b3e8018f57024a3b9a359c15d072a1f9c40781c48cc31aa405481270a7e215444e46559aba242c667413d827a47ca308c665009a18e401086110502195404183cb273250e232ac6392405184633285d18c724b8a2c7c04d28921cba255c5f919ad05060a09550893700dc276849c88f704948d8440d807e4eca1ddc06d049e0edc89c436d825e40a216dd5a7246909862f58eec83e315340cf4099806e126a02bc05703e20b6c04c8daf0caa046420683ff070e09845b08daf0caa216a145c0210096020a04cc28b03e2098416d86ff0d12015c08c87a70bb61e942e885c90bae026498d866306da11ec1aa84ab0d0618bc91b86310fde484c02088d523424b1c64084ad1ace3234023805522e20eec0b0820f1a12500c89c44ab8bae176c08c85d10b924c6c1b68dcb0f4a1e7432a90d90ea634ec2b1820726b216ea23dc2db051602642eb85db023217442e4931b06da015c37f81f104c21a241ff840d08f61d542d08c271df61e7223dc2db051602642eb85db023217442e4931b06da1bfc13087a70f4a37a4341862f075318c4983436d8232161c2c6858f1bd240946b3409980ae07c4130811907fe103404c90d9070a2d8437f863900ae0b6c13087a50f4e07c404c86550c5e4364341828b07520db472083611a9d0ea623d8e5281331bfc02b82db03e21a243d387a50132194431786830f39026602b86ff0c720b6c14582610d1202647258e831d7e198c909836311ae23548a291a10f3a099496380011af612b42c390248133046420683ff00ae0e1c37f863905b60a2c0f88261075231f43f786632426010446b88d511ba45148d083c523f64b1c6c983630ac233dc6c08cb500da05841078019095602621d4c119081a0ffc02b838704c22d82145c1f104c21bfc02b811907fe10346eb8e490c720a2c73e921311ae45148c98d5521b22cf2145c1191bae015c0f8826105b60ffc2068daf0caa2cf20f8c2610dfe07c472f9591023211e46eb41f184c20b6c37f80571b7e0ea4896863903e238f472b86632426235c46a88dd228a46841e29193258e15846a58d710b0a326a0f8cd930c72514c0f8861114323a2423c828a8c2318e464f921311ae11e688f8dee83e307c46cd428b91ae56243c18e8a83e34f24a2986390f4a198c733921306aa235c46a911f234207c496385630c22357c3c184790ea6157c327828a8c230ef46b144799a66330a1dec161041e00cc35943a985b623e434282610dfe1a2402b87a70ba2101c3d185d7223a01e45c795390ef22b9c3ce8d852d225acc48a8b61297e2e22145cd5b1a863584330913684c30b6c37f868900ae36fc08c828b0e6e09847b58f531b5e1c2c32d42619b7e015c37f82db077a0a2c39b8119081a0ffc1c3863508f2375c65582611b5e19447548611075238a444d8cf48c2304646eb884f194e14640108ead0d9e197c8a595e284c31a2473e86631f16413caa48e7d09961a247c581191bae176c2e885c90bae47ec1308ce715c62d7a23cc28b0e6e046431a84e7099e138423c8dd31966327c73c8ce31d061c04743865f2bc6235c8a291fb04c23384159855f1c4111e627084e705161cdc34488f908f2184474d879d0ef21b9489346118a32184465844799b5e19442738479195a184465c44798cbe139c3538479109e146c63f95e311aa23ac9b38717192511e63628daf0ca21a241d486110e390ef67248f6d16de13841d490791c890a2e1458e491eda394426d8daf0caa38f2145c479077a0a2c26784e109b62dec4798b8d185236bc78d8f52985319543278e64971b3a7c79f8e6c96f7136c27084cf16f636bc5c686551d823a7a5c6cfd51ed52dee3d387a51ea63a247438655238d23ce14584cf0232197c4798f531d12374c86c8d4f2bc6452c8c948f38516138423c83bd1b5e184474f86551ed5184683c83a991f20ea488e8e7502920764479428b88f20ef408c8dd71d5e18e43088f6b1ea6397c3428daf0a3200bc3278ead1d52197c353828b11da45148fd8f0718ee2d7e2af8e288517018c36682df0515184608c8dd70c721e9c3d2865521b218bc6aa865d2a92464a23cc4e709a6137c7578e7d2226397a1decca7196a133c26d8c9f2226326a16dc6ff00ae36fc08c841107fe103423c8611109e2d7c5b783bd171a32346538cb509b6326c32a90d90e1649fc1c28c83195a31ec16d8b7a971b046420885db07fe17442e4840d0bae139c26f8dd71d5e397c32a90d90e1649fc1c28d551d520b6c6738b7b86c20adc59f4b6f9c92139c64b4b5f9922139c70143bd823210341ff8737070e101c5b78c8d194e0d8c2678c29193e4ac41de8c8507362d7a5b7c119081a0ffc39b838709ce134c6eb8e7d004232ac3678c75105e4ac486a92811af12d1687f8d6a8c231bfc02b811908f236fc6c986111bae380c5a290311999184608c8c891b16361c10488b3206218e46cd8db92562332223ccdbf08f21c5c37f8f671b7e11e438b87030bb61744ad687170ba217243088b8d0f9e367a23cc6ff00ae36fc08c83ff080e103423c8b6f0b0a0e147b18d871b16364c69b92b106c20efcabe8db896df101c20683bd023210441ff8f631ece358c6c78d8b1b261fc4385839b05a6396c5a04479880e015c1ff8479081a) (q (ReplayFast.packedGroup 6 0x98a13fc27f1fd61914010836f1fea17447ab851b200604bc33a45d18246174213fc04d06de3fd413f90130cca185c91d92c3203614ac7ab4617804220ec86a91451c6e506c6fb84bf1e564bbc80b427f804201341b78ff509d61bd44458f5705ce1f2c3f587e9228a43546fb827f202e185c97793e31e55222e1b78ff50a3614ac8018e0d203520be271900e8deb403c2718e3b20051746173836f1fea20bc6fb90170ba2404c37a87072036400c26c8e088ba3199426f85d1111520be026882f106a43541e2923b0f96406c26c8519200538ee1b78ff50a363d5c9fe8f2b1c76392e28c901a9c7719ac9ef436f86de38ec7738e4989a2403a71dc36f1c763fac720c4c3201d38ee6cc8e3a8dfb1bf480d436f9c820dbc7734e419c9239048014e4980423916097925a9c83008471d934d105e37dc71ec707202d38ee8098e4d099e403a71bc639263d0dbe1b78e4d202538d69a78e5c86df248c7ab805f1c6a3cac018934d027220bc1b793951fd538d6420901b2786009c6fb8e2d8dea405a1ded3c9201d0a06338805b077a20ec446828120c6391a714c5a70ce62e2a712d391272e404a710c0651c2b13b404d4e0d825e382639791c32ab1381e32f812f09ca555ca048ff500964b147cd4e038cc63be497388d51f06468446692c71f3537fe10281ff1f06216c7cd476d8eda0d3c1e04dfb8d3a5afa6f8c79b04fa1e826f5c32b21ed18ae12a82530b8618aa6f4c4dd256907be008800d03dd18fe31f91fb267e3b5207ac22f297a03d26f2ca151a5734ac7074de1888617acb7c4ddd81ce06bcaf74ca982d632a448e4ddb883a46026e7c1272cf135d60d790c494c329845068dcf16e20f7c6ba8b97088217b4113841f1bb62e4c6f087371bba21c445d891508e2183430597030b622e1caa987551ad6385c90f89250cc2162c42b4ddd972e11042f690c71242093485a8e1929c61d542c8879b0f3a3ddc38982eb1bb93786aee97dd122a149418d8dddae1a2d5a6edca61141a373c5b88dd38ef25b1a6e7cd75172e298450696191726373ca588a85083a374caa783c916c6375ea898caa9ba7155443888731b0a170c5b74dcf8e6e1d3c5b184192aba57726baca61141a11042f6841f0f7e371c5b88d75195a0f1c1e48b631b971d3cb398caa9b8f1efca9a83df0ee61b5436d96b30f3535d60d781c119862e4a530c44108ce17b46e38a610c161d1ca8b88bd118e2dc4402887b21162d8c1a38dcb1ac210746ba8a849b970f1c0fc91f9216e2a12530c441192e2e4c6e58b632be62a140fdc41d03f6553c100820714c242d20fdc41d10e221cc8638805216a07ec8734dcb8b722e1c2208c97172617b420c83cf195a06bc6619513172d371e39b874f16c6422c43990cb2bb90e9e20c83a69b8711649a54d8787b2361a6dfc4191f8936ce08c9426881b04642064db1885a3aca60bc401182d36be26a8f389b5301347794da780c658aa6d2c11927f50eb608c83ac9b3f04649d94cdb87be336a466c0331199005e2fd8016802b004400a4d3987b234e26cdc4cb20a5365e08c93d09b271934b664d8f87fe3f221f7c42b2db509e61f78278891300b424443a787920e9a3bdc4230ef5362e98a96089b0f1164b484d83a2aa478a6c0d11122e50b3620c82cc85f7046417d4d7b87ca5c4a6bcc3df2dd932863df8ca09aeb2df4220908b1ba22d8a6b8c55518ed35b6220909a9acf5c3453e4d6388ae1f0418b4d619f2a182a6afc3f71a2d356e1e3921699c310746704d55886e41a23fbd3a105d6538a131c0270fee098a6a7cfbf2c5a3d541748f489a9707042d68d289a8f110499b91ca8be31d542f84d43883a11042f68fbd08e20484a0e4d3b88863c22246c4af091934de1ef95669a6716b4a8b4d2b900a22f464147b98f7e1ee2693c5b11a69349619a81509a3b1de490e4d198eaa487268ac8ed0d99344e1e48d09883e492c3d441c3867a070a681cfb71e5a40547ec90111fda33ee1588e7299ef1074b2c965099eb4e84b4d94e2829f17b423781a510e221e405b90c710de093430680e70a76053a679c5eb0f6133be2db860a85cb248443282e50f6133b62f681ea99cf1b1483782eb05d23d8226bc4d7221933969ea841499c30f24b7e96ba99bb3324a5f4cdb83b24a3a66bc80928bd33362d085a30eaa06bc8f54cc9923e21ec8454cc38bf25bfa65cc3612326081c8b14cb5823a3ba22f8c3c90be132ce09a88070c1932c6009800d01b932b6ab5824a99573cd48a48cda994f0d1c1eb8388993f1104190942d03d5326e2d8853d0c1d325e0db85b32a2d324e08393189923117c0828252991b57bc29981af0d8a4312236c31d08d932262ff8c85a19e58c46bb40178aba07742d24015802e0054be64c838b6634d215dc0c30576543a640c41f296611c263fc41d018656541364c7d8bd631ee3ef94be98ef12bc1d54c75853a034408794de98530f9410d4b8d81f21b325bdc41d1d7a42025b7c80521965b6a5afd0c721691ed62fc87b4967b110c571c4192de5286640290cb1aba43bc3d446ed88863442373c6ed0dce18ba202c4d90809242e1d7931091e7008402690d705010e6692a83991bd50236049808d00311236928921c805300a424646758046136433a485b81563f3a427d0cf0c570fdc12146298c520f641a3862b0c464532407c29d220a) (ReplayFast.packedGroup 6 0x403c2678663028a3ed432c8043027a45e4139901f055218d434588d5234237f47cd93a5023646ec16f890b04ff473c7e04157828a133209ed16d04e9020600181451a0e3ed2001c0031eae01f48098f831dce007c0ab813d1fea0acc28d8ee71f8201348099003025e02043f490d51b92191a09ecee702ae3f0403e90131f06007c269813d1c8a400a09ec07d2026134c09e8f83003e01f480995a1201d04f603e901300063d5c0a28fb51f06007c0ab8fc1027a406c31986f9202d04f6332804d00860ba44678e390c663cac80b82d10279055e0018f570b1e01f480981451f6a055c1e288dd229212fc349415780fa404c0a28fb51f06055c801959d22923fd425f900f009e4b2a0abc01f09ca04bcaab8e1f010a3fd47cd8203258a3f7a0a2c0031eae01f48098f830056035431c8fc1028a3b9c27c90170ca2055c46b914528363d1c8c98f2b05523f7c01e813d0fde400c703901a82af3b9c809827f02ae3fd213fcee72026138c295827e89f33b9c06a8fc1202600ac6fb914511ae055c7fa84e3271e197c2c744e389ca146c801415789a6328a0a2d013028a451446b84e302ae13e47fa4157a02e404c295815689c718e43288ce32006397424d8ff4828b506c7a392291e55000e03e901300063ed431c814509c63b9c27684f71fea400c6cd923d1cb9138e0a284bf00063ed403e90131f0600ac3e584e30fd60f1480b914511ba19447a382a90fde09fe80d865f271d05160018fb501aa3f0403e90131f0600ac0a282df05d6406c13f90172382138c77344f98c72198c34644e380fa404c0018fb51f0600ac6fb8835078a1f2c159c4e7201d09fe0018fb501aa3f0403e90131f0600ac0a282eb203619fc16f865128ce12720a2d0fd1e564bbc0a290171fea37dc1598833228a214446b8325024e400c28c81579ab2406a0a2c6630c724bbc80b95491bed000e03e90131f0619640018001004a007c7958ee7028a3f04961883f1126341c7fa8d9b200613dc93f41458cb2010c6db806302ae56d479d8ff5202e19fc80d8dcd229223d425f8fda80071964021807d202636dc0018ee7028a018c0ab8f3b1fea19fc02a901b229212fc4868d7f111e3cac47795b51b9a405a0a2c0031dce01f48098fc1258620fc4498d071fea366c80184f72291000e32c804300fa404c7c18123018e080c0fb8fdf1f36000c7e092c3107e0f1477e8ec880070ebc962806d050e0a347fa82df0cba134c00140c7a29212fc0638ff509d20db480140c7a29212fca2b87e923420124486407d9f0605147ab84e31fae01f47fa80c71f82035412fc4c91f69031e2e98ee7024601249fc84c9007a3ed479582b1014a4b6c052801f0ffa1ffc3fa91450fda031c12f81750dfd01f62718fd71f0609fc80193fd09ea3cac6cc91491dce3ed403e900e899b45247da427f84fe1332275c8e511f913360a2853b26c511ee266847a89c71c4c81141459f060514033805f00d601a47cd8ee71fea3f0400f889f201d05160a2900e84ff1bec811414584fe3ed426481451fe9132602193f8828b09fc7da81451dce36dc6d28fc11f06081400f804d09a2493a0a2cdb71b4a3f0402185d309f2051404e8d9302823fd4a068fd7200613241f285d31fea210480d86fb05cf1d3c3cd427f9f0609fc7e092731fae0b9c80193fd0a3613d47958ff5201e01f47738037028101f6158802b025208140278ea500fa407c3f591451c021e4c7ef42e7a01e3e0c13f8fc105ce49cc7eb84eb09c64e7c77344e3825e138c4be44eb9f0649cc7eb802b097e13e42758ee71fea04bcaab858f9226406a173c10901b509fe06a8fd705ce3fd4295851b2036400c13f813b1e5618fc1b7c709202d0b9e06a8fd7028a3b9c01582e71c9249e2173c205201d0b3e33880d51fae0514773827f099a50ea13fc0d51fae016c80981451dce0084807882f009a09fc3f48f93010637fc795427f81aa3f5c02d9013028a3b9c13f84eb1fea20bc9a6427f80b6404c06a8fd7028a3b9c417864b12fa04ac93f8f2a828b017c09f939480b703547eb805b1e5600f409d81451dce017c13f84bf013509fe02f80d51fae04ec01e86650c721a3c46a934d1c2a3fd20a2c05b1e5603547eb813b01560b3c80b803d0042139474c88d7228a4ffc7a3405b81ce03546da805b1dce0134272812b287e163a02dc1451fea016c31c8e6b203603547eb87032045051601b80d51fae04fc02f8e1481ab0dbc7fa827f1dce03547f585d3202605147ab852b20360ba4173811b0272438479542e781aa3fac13f8ee706de3fd401b8e20828b09fc773836f1fea03547f585d32026051480184ed05ce4b0c87e8127107a3cac42892ef064a0acc80b414584fe3b9c1b78ff501aa3fac2e990130cca18e40a290391ead035606a85d12005035606a8f5706de3fd432380d51eae09fc773836f1fea19ac30b8dd91e5600c409c8e248c8f14ac80d461789aa403a2e8c0d51eae05161b7851b1fe903561b78ff504fe3b9c03285d11e5600c406a811b024e4e4c80140d585ce05148018e592026035430b91b30815185e1598e2c81ab0dbc7fa827f1dce13cc032867700a6039c80d80d50a1a398415482b3202e191c361414584fe3b9c2e88f2b0062014c1b78ff50a32051480d866b247620ec8a2840b0552037c0518d528ba31914158811f014a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5612010c659003a3b9c01384bf003e3fd43318003008236dc6dc816100c2083c8ac80a300423f0404b827304ea508c08d91d906e210541db83bb26223d5c16f8c94804300747738027000605841078021203e18d403084bf003e0ddc7fa40218af61f7200fc01d1dce174c27680272025007600f901300423ed400e84c91fe90076001801f202600847da93f71fbe36dc020802b1f360eb47e08161201e08246dc84d100863d5c033885b21a23cac059801d1c1651843f4858721aa49541c881f304a215e4a0c404380423ed400f90131b6e000c020802b1f360eb47e08671201e13449fb8fdf0412010c7eb8e7f0e2a3cac801801d08f5010eab18123289620fa015c003003e404c80780211f6a4fdc7ef820900ea06bc10f802b0b4e19cc508402b803e404c12f80218042000c00f90130c9601049fc849d1fea13d4801802b1f8219c423d82cf1ead00ae001801f2026403c02093f91fea176480f802b1fbe192c24e84bf24a63e6c33981ff009e4a4c145402b8c8600842b083632855007e0018027097e007c7e0802b1fea198c2ec901f201e010c7da88b3116e08240ff88d51fbe3e6c8d0806d075e31e48b040438006009c807801f1f8200ac7fa8663097e196402186d1283201b47ef85630faa3e6a00fc13d009a009c25f80750006007c7da872f00b613a48078ff50bb2400480f405ba006016c367401f80fa007c001407d804e12fc0018fdf00fa18447eb8fb5027a031c79582c91b2a09dc80f863506fa3e6c42d8085028e50646e880e0810b12fc03a86cf010a0824807413d8cca009c25f813d0005031e00e84bf01033a14807407d804e12fc7ef800300fa3cac0638fc10cca18446d48fb5078a508404040c7803a009c25f802b1fea013ca228fb5008601a40368f571f3607f4063407d804e12fc001815700fa00ae038802a82af3f7c7e086111f6a508480f863506fa3c0c7cd885b1ead01f67fa8fdf00fa406c48981568087010c7eb802b1fea198c01384bf000619643688fdf03663cac00e8129236106ce7fa8663004e12fc0d98f9b201e1f542b194188367000c42d81579eae048c8078ff50cc6009c25f80030412021409ec3c50bb2020646e9343203d01f63318027097e000c80782091e9a235446e91a1078a4b1c9358e0b1f36011c7ab40438086246480d404380563fd43318027097e000c0208db7201e010c7ef82fb1f6a01f479580811f3607fc96391af05150206001804102c208441d7828705be500c34d8f5680fb403c01384bf0006176480f88b7116623546ff91a124d63d5a021c003041222cc7da865923fa56a47959017003a3eaa015c027097e36dc27490030056406c32f80431fae36cc7da8021271e23741e287771eae0c0403c404790b63caa021c02709d2400c015900f0d0a12fc18d836d0006010410481ff1fbe3e6c0b08211075e0064905828f280654ba015c02709d2400c8078685097e000c48c8fd706da08240ff8fdf1f3608441d7852724164e1c8674027804e0f1c344800321b21e72013c0031fbe009c00f8fb4804f3f7c0218fc1004e3b9c02380030082403c0158f9b258a08448af806d075e188c8b0849f0bf615d47b2404783ea22cc1ef911d1fe9010e0138ee70042000c86c901f0c6a013402181f5201e139c9159438808703547eb80271dce0134010800321b2407c31a8689201e139ca1c92fd11ae0e443cb914508ee4d6c132402b89ce07fc50540278006010442292ff251a08547e08f9b008e017c032809f01aa3d5c7fa8fd71cea050c8018f2b0996366c0528027141622340d9924c803f1964368400380063f5c03e90131f0636dc807802b1dce139c0408ff5027a3f7c0ab801f1f6a010c2418db3203e3f0431a92d2803f01f480980031fae02047fa8157201e00ac77384e71f0618e400f92d31f81007e03e901300563b9c31c80031fae02047fa813d1fbe055c7c1900f040a139c00f92c51f3608645058079009613a418086cf2811055e332865f1f82406c0388918827b02047fa807d2026403c0158ee709ce000c7eb8f83027a3ed430893a319723f0432f839120360c0c893413d80fa404c807802b1dce02047fa84e71f0636dc6d98fc127963812040cf83201e00ac773807d2026139c02780811fbe474482e408180fa404c7c1900f00563b9c102801f01023ed40218483203e18d44684081840a22ca015d00f01023ed40158ff500fa404c331813d0c723e0c9d18fdf247e01f48098663006e000c7eb92c71f364bfc9d284f7027e400c6cd8f568057403c0408fb51f0601f480980031fae00dc09e84ed00563f7c1b08b610f3a1d3424d402b80ca026c0a18f2b027e3d5c052809d0c7200ac97f8f9b02b201441ef87cd223a235ca1c8fc0827b00dc0018fd700fa404c25f84cf09c23fd48018065187d020680780031fae01f48098081099e13847fa8d212005020680780811a0e3fd2040c0031fae56bc80b8659006e09d41aa8273055201f480986331f06198c0409003027a3f7c8bc901f0ada051630f9342827b198c3198db5040e1a2c46b88d511b614dc86a91a110c61af493b8d9b0d56406c7ab89131f8249541e98393083e0e62040c07d2026198c32c80031fae47f479580371f0613dc0a4814101363d5c03082c11f35000e0a28fb5283201f4809800302ae13dc80180811fea) (q (ReplayFast.packedGroup 6 0x9c0018feb1b72508480f85690faa3e6c2808ddf26120c2a015cd9328ba19348b486772c763602013c01d1dce000c7f584bf201e135426190031fea009c7da85472f49009e0018feb201e135480180051f82035402d401d810600147e080031fd6008c00e8027107e0f140404027800a3f040018feb0046009c0238888804f00147e0804d00063fac021802b004e3ed48078de7203e50847c182db0c7a38b2021c0431fea009c7da80051f82000c7f5852b203655647eb8e7f1e56403c33d935d202e56a47c14043800a3f040018feb0046010c44a80478fe60202021c00504fd009e00e80270fd600ee88f80031bde3faa015cfc1203641fc9f74027800a3f040018feb003a008c040401d800602147f5400580063fac00e8f83000a3b9c01d8fb5004e3f5c9398f57009200ac7ef80850cdd00ae01d8fb500860014773801d1f06494c03e87931f362214807901f02b2202c458402780763ed40138047000a3b9c0018feb003a3e0c0918f570a363fd4263804f0cde20dc0158fde8077009c0028ee71b6e012c7eb812902463cac7ab803b00d2367a025c027000a3b9c9398e7f1eae04747954027808e1c5402180051dce000c7f5801d1f0600b47eb80271eae012c44487f328ad012e0238e3d000a3b9c00e8f8300063fac31e9235201d009e0238043000a3b9c0018feb003a3e0c016851b1fea131c027807f0fd6447c6f18026808f010c0028ee700063fac00e8f831b6e400c26c804b008e3f7c65b8fb500b2028c0348d9f0076055403a40a3a0060014025804700b20074021815300eb08844984059803a3e0c0018feb000a3b9c80184d90096011c7ef8cb71f6a010c01692731cfe3d5c7958049014a01fc3f587f509120322025d0031dce04bc36792731fad011e0028ee724a63e6c02580031fd61364021801d1f0600b403f87eb223e378c0154043800a3b9c00e8f83040607dc7ef92531f3500160018feb003a3e0c0168db71b2e3ed40218f2b000a3d5c05280472006048402c8fd7264a406c03a80cb056e0dba03ac6450ff223a476a836e80b33d5c79590030242000c7f580a50c8a0ac4131404780063fac0168707202e0adc38a8fd72af2011c3fc8ff511d21464951901a808f000c7f58e411c3500160218f2b00063fac6db8d971f6a018c8ba86792c0a00747c1927312263f5c80d80052006146c3838ff5202e39046b740058562000c7f5812d000a3fd48b484f325365b1c084900f09aa4c9a021c0031fd636dc6cb8fb50c8a018c8ba86792c0a11641c8801d1f0600c403a804324e6244c183813919f24e5c99580971fea12fc0e5900f1f360164023407589f64cb2021cf570062018c33c9605003a400c02180751fea13cc04e83df043501d67cd805100063fac6db8d971f6a191433c9605072200747c184a30982403c023c67310fd010e01880031fd636dc6cb8fb50cf25814031801d1f06494c7ef945b1fea130400183bd1fd500e6992901a803b19e40018db71b7200742c3804300723b9c0319605006645a4807917508b219cc0b0820f119a377c1da80190512433c15185cd0b86173c20a80b50476323c1c091888073010c80180031fd636dc03a802309b200e47cd804b008e3ed49fb840d28423f7c034901f03fa1b3c320807f0fd6447c245404780723e6c0219003008e020e00f8fde808f000c7f584d90046011c01340398086400c33c80031fd636dc0b0925300da502c7ef840d05be3ed4807820900723d5c939885b1fae322c795403980063fac26c80230092049420280831e561fa401c87fb253a0062021c01d00063fac0518ee7008613bc8078ff50ce6013c9298fdf1bd2009a023c48f0de1010e80780a31dce000c7f5801d0b0e23e47fa84c70e0e405c6db867324a601b47ef840d008608247da8f571cf6011a051c01d0b0e13ec8b4900f0b0a19ca03ec0031fd61e4c8078de7203d00ae3c9901e803b007400fc7952045007633c80031fd63f7c00e8ee7003e00ac7ab807d20061b3c26c80a312fa0cc40a940a380063fac26c8049004601e4a058ff51f3607f494b407d80563d5c00e8ee70087000c7f58db700863fd4038840d1f6a01f4042c4dd201d01f638390170092000c7f5871522163f5a021c04300b71c547eb404380063fac26380230f961fa48d0926b0df900ae00f801d1dce000c7f58db700d249cc48980db081a3f5c80d8fb50056400c28d87071fea405c263804f0cd237cc8d184ac8057000c7f584d9025e329200fcfdf1b6e12fc00f8ff500e2403c2068fb500063faca298027a03e00863c79022803f0074773804f097e3f7c0018feb201e12a44468895223e1fcc6f38561203e50847da401d80c600cc8ba82df003a16140b088cd097e13cc00c811b01fa3fd40518f5700aa4a1c254401d80c645d433c960508b236dc6cb8fb51f364f6c1e0801d097e13cc7fa805900063fac25484791119007601980630cf258141a680190812403c0018feb2656027400e8ff522d25b1ca1b94ba803b128c26185a71715000e00e8ee700063664809400380423ed400f8ff5003a3b9c01384f72006000c44988dd0595000e0108fb5003a3b9c01384f72006403c25f801f1fea198c00192c71b363e6c7ab88cd027e04e47eb88831e55008600180212842407a010c027097e007c7fa8663201e00847cd92c71126) (ReplayFast.packedGroup 6 0x454087802f225e1b9416f801b0ed600b40158221012644bc2b1802b043608842cf8031006e00d435a87830f0a340a016c7870f1a1e2c2c187210e361504977802c80370454087802f225e07d4073803b04b21b942aa85f72472168490e8e2b2d8e06bc00e851b00320c3400d804b042601643c887950b064be4977803880b33f6480e8ee91f864014097926c809732ac02583f70806114c11097a500620b4c4bf8f2116d21f3c124978d1f95012e02593bf08120fec027c2a52da24ed4b59869d0f39012e2038411277d00be2aa802f0ef2487402b804b060e17dc017877924720ed41d785550b42146c25b8459022a043c021891100b24be40278ce480b35b4434e80590c5e10549ea83b880b31a743178d81077210e438282e6809f4be43ce916d0c9e1d146c08438809715540178779243a027c2fb85a10a36116408a810f0dca441418884110086038401ccf8912fd00be37285f7007200bc2038411062100be2fb803901ce00ec12c86e50aaa53e4017853b0a365c047b29497035e012c02787070d3a0ee4317404f809201345d08a1316ee2bbc20f88d2809b09242328af080932e0c572882316d900ee2f085f4805f1b940178049021e0454021803a8097114c3e390f52999012608a82590aaa17dc8a4804b247201242d1404ba44644e42c1874f27b9012625b876b0b3e011c2c1803f25923c8cb69949d25f1011e3a5874f1b0250c2021c5550bee08ac2f18027226247d4959857f0a1a16847b29236807709642fb8039021e1b94017809f12fe3e2407080dd101e488cb6092388073155488e8f65274d00be2aa85f7095e48743518505292e185439088cd0f064332016cf2d1fb2408480e90150c6a197c34688d711aa4514475941b0d9a3edc35286530c5d00ae8978dab003100a62aa92fb2a7a3c52013c5e32262433200fcf232591007688e8ef6800b1c8435787228007014405293388003001480980031fd6000426d900e8003001400e80030002141c0008ee700063fac00290130c6e009c3f483c523422374718801e804f0004773801d000a404c0018feb004e146c25784b3201e3d5c0248e771f1e3e0c0fa81ff25763e6a013c0031fd6000477380050056404a011cdad22f900060029013004e3f0433280231fae00740018feb0c6e1a3c78188d711aa3d5c88f934d1fea13c480191970002233c323402780463f5c00e80052026000c7f58db700c600a432e86631fea13c4801900f004e00b480b872b1f6a3cec32b901f26e636ba016c0052026007401486631fea13c4801900f0cbe406c0018feb0d5e1a4c46b911f228a4d0479595b51f6a00bc20585a905525a7480f402980063fac0029013221e000c7f58005202618dc0178fb50d1e235c88f802d1f06508480f8039090d008e0018feb000a404c31b8023200600a434784d7244e235c016802f1e56447c7c18fb50592121c13b901f007315a48074029800a404c332865f00723f02011c01d000a404c0018feb029213c48078e031fe9007600290130d26000c7f5801d1dce008c002901311ae447c0149197200500a60148fd70e2e408a014c8dd078a00ec7fa800300523faa01dc0031fd6007477380052d12404a015d6891fe9007e348801f1fe900a600e8ee700461f2c28d8f56803f0014809865f1c9500768078005202600747fa866300063fac714858525ce3e0a00ec01f1fae403c013801d1f8223e42c395cd00c6000c7f58005202618dc88e80790722027404d81d92d8e42b40848f9b0b4a3d5c028855d10fe00647c1943707f9009e002901300063fac0188033006a3cac7c18fb50ad633ea00fc01d1f8223e42c386852b9a018c0018feb000a404c31b855f05ba447403c8f5707220ff4807801f1f0621f444482ff004e00d47da91931fbe4b147cd805110fd009e03192e500320764010c34d29d9007e01985850032058c2d2401d803a3ed400f90172b5e3f5c0108ff5004e248c7ab4027803e405c002901300063fac31b801d1f6a56bc7eb80211fea364480d80270a3e400a013c0052026000c7f586371c69008600e8fb5003e405cad78fd7006a0014809866500063fac0138f570042050479592272005009e0018feb000a404c31b8e5900a6400c4678e4a803f00747da8005202619940018feb0c6e1a3c46b911f0cf63cac00f8ff50043001480980031fd65e943f881430272400c7eb8e591ead007e0018feb000a4d24809401d800a404c01d88d700064e347f5400580063fac0028fc1003a3b9c01380211f6a03547eb801f1f0600a410a802b251a027c03281431fea3cac8e792451be900ae0028fc100423ed400e8ee700063fac27d84f320060de47fa4029803e3e0c0108fb5004e007477380051f82000c7f58fdf201e00a42798ff511860a047cd4029800a3f047ef801f1f06009c00e8ee70b0a4c8c7cd401f80423ed401380031fd6007c1de8fde8043403c00e8ee700563fd4a2e8027000a3f040018feb00423e0c9fb94210086407c2c385a70c8215a4723806102c2233444694bd223e00a2010c021004e000c7f580471fbe407c32088ad0b0e012a023c01d1dce00ac7fa8027000a3f040018feb22f2011a014c0291e55012e00e8ee7000a3f040158ff5004e000c7f580431f060084023d059203d010e7ef80051f820074773802b1fea19c4a2e8d930866))) (q (ReplayFast.packedGroup 6 0x102e130804f0a2d101e89486e10ed233c4a608d810d3a1c62202c2df2b661b84894845d203a0bac1748f5919a63f0a1ffc31d22c90e862278227218e24841d08864875b10b41a38d6907590fc63aa83d38e6e1e721e2c7c722490ef640d85828777205c48a8fc72ad90ee62f9844f083211c443889210f621ebc33394b719021cec1dbc73f255d0ed63e38fd887670c9c1f191d4875f0fdca3543ad904a24946b596ad0eaa06bc833439986661f621c9d0c307650e060d78cc286fb0d94aee437987ca372a1bbc7750ed618ba1b8c5552e0d0dbe888961486db0f7448843618e6e329a11dc55d0031067611d819d05ce216c6bb806b02850c666649702862711541f386872b850c4629d830daa36437a183c24107ee5492182c0dd007254441d543038ee21ee2180c2012f690bfe2f6841f08821834238812704990bf66af824085f71d0468940ab81560864ad2803100310bc60c889d729ba430c0eb80890431067e3d787b10eaa1b140cf423f8862534a0c5c33d199902be2fd8dd10aaa178c115818b219a11cc2bf823f0e960fdc1ff84930ae645f40579532831717ec2aa818b033a0b9c7499533003212d40a142e78bf615542f1822b04aa433c4279533080e4b0216ec437291d0b6e3aa80dc85a310f46b042cfac5e4832165c7c706664d82160c1d3032230a215bc55d03ba062499742b38db612aa158c32b25f10a961f3905a8517072c0ea90c2850f18ac140c101260109fe22a95c283b7117ca018252819309dc22d85e304a6433c0ed85cf2186032413942778202548a139d131250909be22d8c8884cb10c422a8c8484c71f1c6d841659b62059212fc337224909460d796de806b00d410642498b2235aa11ac77901b9088e23195c2842b21ec84040999fce0264770421390f64972108c1af192508160c19652840710741e792cf1c1d07f635b871883ef0d1cafe41b3895e0eac9e695ef0ab6157437d87312222125490641a38a1e13f428280372a65067e25792832c49058e2c885ee82c3025410c4157812a08720a4c4af1919050e2fd949682830e8c479413f8bfa576209ec34707b25a1c88a93f082731cdc74e412f88860a4c20d8cd6824b0a741fc834d05aa0bc46f54115a18e24843fb40398056178c11584af0071037601585f70bc608ac2aa85a1243a00e625c805700710356b2c8234819716dca5f819f123a16f44378cee8193430c9aa80b4818f17ac2f68b3881670fc415782ad286a08e2051cd650b6e39ba04dc3212305021620d8d3a8107050c15180b4810300640d181a901a25c9203fc437048501f620090f880eb1d7c37640698a7634ea02dc05b00d227940bf8a5680d305d40bc8acc80b72ac451c817718490166392936e809f1adcaaf404d847a08fc1fb804b8b8645f2024c58d20a9011e20c8d46808705acaa640418d8a529201dc5ed193d007e49090c70be6007c1254035902a21d41f5402f835e5a0a016c0c31e5900a686389212d5a007ea5a8d6a803700ac2fb86e50036007c01486a30e2a1c2429a83b92d662964421904c805315542fb80290b4212e490e801b066200d491c9177003e00bc015802d0456178c01cd1f50a1e1434013d6b3004d00b61958331005a1c5c38780410f2d00b60708038805300d400f86e50ed61e2c01680290e3100b62fb801f00360cac198832f006a010c07087870f161dac01585410e1e0ee4317802d0cb6125c01d897f1eb232d479640438f0e1de42aa95f324320fa201dc09b00ca45dca4b402d805a5e0c13740358dca006c00f832b066200ac01a876b007637ec3d08f150e1e01061dc96b2807700d42aa85f70e2e1e0c29a853325f643342be850f095e12e402080df013600e6bd1897e806b1e7c3ce87170e8a1d2c78a402f8dca17dc20385db08221d2429c96550632150438b87150ef2088c3cf401f80360c1417e8115021e0c04195832f06621b940158555005e12bc28d801f0e8a1d3cb5980470f4e0ee402187090e1a10e40708039013e026c8978d79002200dc2bf83530b96105200fc02f0a36006c18282fd022a043c180832b065e0cc43728027003e1e9c31283b90e121c343cb87a101c21de46de80350b06126c6e080399f6e40747e18f2d202a3ba47519004806b44bc025401f821e0454013802f0a3612bc00d830101ce0cac19783310076096437294f90bee0b7c00f87792472077c00c802d01c200d2016cdc1007e160a00fc03b00360cbc12c8331021e045401785230a3612bc18080e706561b9401594f90bee0b7c01692390ed618bc01c86590b0600fc00f946c807348e4198855500720c1417e832f225e015c34e80490afa196c2e5870d1bf6012e93d83e8809315e424b954480731a742c184970ca2026c38c82190f163dd4506402d804e167c016858301c2370401ac0350f3a1c4c3cd4035878e45dc01a87130e1240747968fb70c7e406201ac31b0f2e1c34bb380350f9e3ec476f8fbb1ff618e4273882c806b2e845c1859915dd00be08a810f0036039c197803b04b21b94015855529f217dcb8085a1292e1de40d7802d005e5acc317904d0d3a14bc29d8b95009a0122017c6e52cc60ee2016d12f2271006e372802b0bee00b4084801a805b1554189802d223a0074a4b402d86261de422c9239062a457c60b83fb081e1044027402b8aaa17dc25b8f648037) (q (ReplayFast.packedGroup 6 0x307c2b4c5fb056e0b3cb1f85d30ad1017e02f82548ba7100cb1891d88ba317ec22f90cf22fa0774a0145cb833a16a42dec8bd219652fc62a45a98bd6182c62a85b71499167e2af8ae88b1f1d0459941cd839a00622c2d62f0b09163690a81d7279916160c889d729ba034400c81d7185115fe4ea89bb038626c20cec4370bc601fc0ce847283870f2c0e1457b924215d62a0819e8ae70adcb17963f241a078c2b5d53323b212f22b4c4bd2a650b3e15b82ce8ac30f244bc455f88d6153ea9284012a4e074c0869653040a53b20d9c541036514de2f687e519d904c667680ef026114ae18d871a80d30c6c034452781b2006228fc1c51022002a286c2a3240e5f32283c3d927b50ec62f6844f0762333c096811f2fe113ee20f83092a9d13e63df8cf122521b843b494c10e35138631d84e0842b22f446383090429008e22f829d086e11ac01181db28064c0cb2290ce804707240c1802289ef115427ac7c7299d13ce211823889e3350c87544ef832e086a276ce190f621c9433392ae89d71efcb3944e984821b843df83f70f75132622184c888d710dc23544e58d92138e36384e1a17a49da26ec0d10b8a34b4b2944db885e135a26cc7c329e1135e1f396a089a30c9c47b44cf90a622621b9c80506e504f6219822d068e074422d95292aca5e4409e42c7a4b2543a15ec2bd058e1052266c6e724cd132e31d88fe898f1e948b7449f8886110459d43d58882127a1d3c29f2c950e66217839886bb1b1466542cd825a3c5a137d3750ab24b220ffc8fb01be47cc989405980b22e720fec4371911016652e835d03fa01644c184c703fe14ec29e826f0bfe045caff86e525f64dd42998c6317ae14d425983230a1e0b3463797dd289a1cdc2db8c6b22621602166c7ad059909be4c1826f19fa260c19182a90a7a14ec6058c6f18c610fc92e85eb190221c435b892105db1ec435186c52e8109be1ea8cfd181631bc21f925d0bd65f7464088710c7624843d887af0d921b1c93b8725217907fe4c1826f03fd0b363728ce918dd09be191808519fa31ba0ffc1ff2bfe2d2a0ffc41f130633f40ff8bdf09962eaa0ffc98307aa10dc20f89831a76304c21f925d296e460c43888790e6e16fc437860f0b6e16e46388c690d4637441378c31087e313419e886503fe1d541f4879c83ff0f3c16683a703fe0bb43f144cb864234ea264c43f1825131e0fe8b8082bf1c9439e8897113222843eb87650a9e057a261c5b9041912f62879642892f0c8c042435d94ba07f44c1805906ba33f456982590552315c1ea8c6f26fa10ac2f584432fba5134b3c954d190216dc43882070c762484ad19277097a38621eac32116b50d7667e8ad304b22f5c1ae8c132172317a1aed50f100a22f4439881d108e1df435c94850c76205c1ea80c3085608942f5967919de0ae45fe41fd973a07f412c805883fb597402c8a5d03fa260c13187c706660b2c5cf85eb06ba14ec29e8ad3181611345c586a30e461c8435b86c5277255b21aec5eb0c1a22f44028ad31c1e30b20fec98304c611543e3849708625204b958b9f0bd636ec7db84c30a7614f45eb8b5b089a0a4c0fe8cef191231aa0fec429117622f40fe886521961a8c74e835d184d130e6dd85eb0c1a22f45ad8b4b16ce2dd4251c44d2e5d125e4c18b9f0bd62b4c112842b17ae543ca42877d0186548440b881d0c761ae42db884718160ae6490831f089a0a4c43287b10f5e0ae439486c906ba23fa0fec8bb117a248486587b10f561b140fe405980b22e721dac3cd267501661da84971f32016224fc43d163d01665088983076a125c576849f13a201641958b9f0552260c251853b095a33bc26180e7024e291c8c5967910e2431c4908da719e9130e22093a11c2e2094863882b219621c449495dd2e06422ca7187250c76130693b84eb0e85128e20f88d3053a183445d81c708b22dd202ccc6f0882107c16f88d3094612b43058bd70646427464094b710e21ae486389212d5a3864a7186670d9a23c402c44ad9176231c863887b1b9e4e82251cfa506462d2a24fc3b518ad1276214844f0c1a457445d88bd1242432c6b58e9d0f561c94333863b0d72232a24bc4971669126e29d8406892f260c62b841f0076302a203c7bf080d125620f803a891743ac6a1811f025a5d921eac3232ee90ed65ce83d529a2260c1ea8b35091629941da902b13d10ed6227832f2d92288ca8783b10769122e815848b0f8e51d2245c32f0bda122c5ef8adb2a1e205c863918706da3132245c32f0915123e88088bc88af115c3e094d6890f0d1c6b443d5acba29744c18aed07aa10c43e3948103da3e740da8c4487ab123c1998b3507aa27a45198a651446596ca8743d5891e0ccc59a831b090e2e7a1d6c3d50759121e3e3849503da121c7ce8825036a201455e950f178112563e3845107ba52045a583f9082e10b4a35847b102e2aac7078be8891f2974576848b18262b6c6768825100a383ca418c308917113c3e3948301423f641ee83b103da3e740da8abd1c1e3062244c6a318c5121e9a395eb17e9120e21887d888f7113c113934701de0a4c70b87552a6d05963e0816488f32484aeb447788be07441ef876d050a0f04208d4c10249012eb1790e329ba06442e280d12606012c20081692ca50b86412882710122174170440fabf6461a206c3e52a85) (ReplayFast.packedGroup 6 0x11cc2208081195a12d40d781b5251626ea0c5c0b52be635cc2f18065086e095c8f38473010212d406e85eb2be615543bc85f70602259c4b2896308860f240c54257815e02d625f806504ae5fcc0d480b52ed60b3c3aa857faba215ae22185eb083e5ab46568825078e432caee87372aa50b3e11384430bd6107c70b8d6b243e2494494892b219621bc43d97032bba1834b3c846f0cc2080442b8565128106a64a285b713a902d605a81a9016a019412b97f3088617ac3aa87af125621ec34640b580ca095cbf982cf1a5e02d422185eb083e1d543d7892b10f612f6237974d1261102e495887b124a432c221841f2bba11bc39b83c72ce5095e25f80650816268c30588bb117a231c35190c7219621ec803825701ce12f44e28971128a1d1caee89bb0ec21de400044bd8d4612f412d80d8897b58bc2bf87790ad6079c0ef84bc8aff1a4c3aa856b035e5ab449789671d7625922b5c5a70d2212d4619807e84af268c30588c710f622ec86382572742096c4b3440b80ca1a94697840b138a25142bf89bb2c7602d475d843d079a1dd443c8d091d1e21bc39b86b70c1e14ec30b969f228215aa205c6a51a5e01942f586930c161d54463887b016a1a3212dc4432cf2107c232831b0a76102a06cc9c1297e26a205ac0b501b210dc32e9717048902d600b85fb086e096c2d3951b0d22100c25a8305048a02d4a2146a5aa5a019416780cb0d261d540d4c1a924391a6e182807e8d273444376844913651a3e3478e22881f10dc0c889d7081d1a462e293d88d1f52b4a5840cb928a27544d88179128a275406589b08aff15fc4a2468d930a25dc4bd89310d13110c84546858f1a169a33fc985289a25ea093c67f024e047c7a0467fa532418233dc32116b919de7218d828ceb1e0c3c583888ce70464b094671a13224a2337c443070711341c1466ba8e21024bea90e48cbb066c2b540d981a20362321c64314920f2451e456b83c607742b54653a41a157495983aa8c9f14f463245e18bc228f2326c5c50aba409a323c4b70eea169a322c6c12d8216942ad94c10ea61a5c3cb4643879a0f3c60d464182f2032a31fc60f100e04da31ec5b50c1d036606c95328baf175c2d045d98a7a313a2e3c5c70169139627285d88c73156c39a463788865dca31acec7075518ae49485748c4b12bc04696648c3f07648564611a97e0bfe48a891d123e431c437887b05fd026e20c809a8b3f106466845278aaa00e41d541cd83ae0732256c5b518f9103e122830581a2149a169c5f7075654442d0406585a6167c0328c59060a374401d85ed01ba1d543bc8c2f081e311a01dc41f0076006c51a430585a6167c0328c59060a17b41158a15095a22ec8638ced230e184230bd4c11b021a747af4611981a573c6234305835217b452f85f7060a12b66778c6c860b11042f688bb118e431c43d90b5230e422c0d792f51835019616980650603155418242db8cce5774b81872512110196169859f05b61844b17822b0c2e17b4864841f11a601942568cef1886573c60440658bda5d9430688bb118e039c8638e4f10f642d418080648c2f10dc2c390c90b9628bc29d853d053a29541958eb7095e1a8cb2484fc8c230aa40d485a98bee113c2f685731b0a21c445d908b19de30aa0d4c4370b8a157403f847301b206a22b9d0c90ae617d451d45738b0e172a16dc2d30ae616a4415892905b635aa2d4d3a101ce16a429d853d0292313a2d4c5ed0c1a0dc445d45738b3e0b4c2d488bb218e24849d096ad1ad6538c07387550d8a15cc308853b0a7a14cc2578c4e8ae716a42b988bc8c2306bc2cf962f0b4e0194257836a80cb40447fc87170d020194b7d459f85a6167c3088585086e090430b853d185e31b46328741095e344c5cc8c468c2f10dc12085ed0c1a22f48658b6b297e2e6a308cc590b3f0b4c2cf84370b0a0aa486485870b9614ec29e85f518462f9c25786e50c2a59949e6820f08e517d62fa8127077117d69d08e17104a20ac86589292bba5c0ca7187250e7e1a9c93b86672179172e2f692ab0c1a22ec45e88c7219621ec2e544bda3b212f400c45cb924235acaee97032f6a1c9431d8d51254d167e16984370482113c2c285ed0b3e172c67696ad0c1634445fc81af11761d5414e832b1242169c0e38cf508b244722e5c585086e090462a8c1f0bee16d4a5f8c4f122a12bc6c285d50589167e4128573a19615a662a94bf183d0b4e2b4859f05a62cdc2b985551ba2110c2f589ed1622107c84583cf10e2358449085b91c3234645954573888617ac11589ed0ae62ccc588841f0b6e33bc6b085cb079a573c58d45cb918e21ecbb696788ae7110c2f58419079e35842db8b328ad3167c59182d38ae6172c16985692c5e30ba2b4c569185d0b4e0ce952d086e17cc2e880d9047a00fc16945f39e4e178466e8c6c8bc328d45318a4906425c522e5c573033a54b421b85cb01b258bc11e803f0bc209642ec45e1886e0aa416984e48bb70fa47f045cb8ae617442e585d1033a15a42ecca3b185617ac67788c710f649745f345d3883e34ea2e5c19d2a5a0aa4272c419088617ac2e58c431812296c1e48d130632568c39f873b09c9172e20c84430bd6172c17d8a428b970f3c2db8d608ae70674a9685cb14a6317461d81c30ae630822e5c5cb0ba658bc60f42d3853a0cac16945d38b96)))) (q (q (ReplayFast.packedGroup 6 0x47445d8b991c9e2c641e48b0e83572cac2fa8c22823b17ac2fb8ff90c1a22ec4908e190eaa38ac0d581af03b2166c08e426b84d631b216bc5f7095e1504351966509fa024c1b2832b0e0601aa135c7630c9e16d47fc87170e161c443808fcd2012401c80583210c66186c32f890084b718341c18d0e8367314456091031839050662e8c2122062b22003c061094e074c0d9805729f6019430185e50266001c38b870b0e0215fc32381b3045a17dcb8085a7075636043c18ec70ca609ac16b941f0cb504ce2c28077026626a425689c0826717acbfa860b118e21ec12d40778c9a2752003c0650c06179403084a703a606cc02b86472bfe08b41548587000e17ac25485d917f2183422688bb1182457449088030d8a1b1c36487af279a1d5490d830d0ab6039c32994c11b0209ac38e86311f620c6c09a813300f201dc25e8fa7028240f225ec4bd028240fc2738c4e897b3ea47d184e7217e237a254c0672bfe0dac23244a783a6191c3c4869d0747486c2ad8d8086d74974baa4257878e18da033c5eb10f221bc306853d159610ac42f8c60800f019430185e500c2074c0d980570c8e08b4a7d85f70ec6193c63685b50c1e231c43d80072e02169caf793cd298236043c4810d0ca61c0c663826b2dd20b5a003c1d31f4e06cc02b95ff048e08b4a7d800707be1e2c0339127187642941d1903c800f07d42c39077000e095c8524007873e1874409800684af12e4b6087790b3a47c485085210a4640f412b90a30da63dba033c3c70cf60faa030c5f700ca018425785410d46599427e80370562019c1b2d41909421b041b240678e06025c9e680670a650d9697c82d72cae12f2158c541095e17dc0d99533021a4d920f4c53d0b6a16e453185cb13f5059e59685b713ed0186032856106ca53ec15481e906d601842b987552d821e243b181670bd619c430941e9834e3df42ed805b0e2e1c447e6900701323fc425c851b1ea21a0408f91091e49026626284d301310186032856106ca53ec2fb82a906d615cc3b180610c8e16942ad94c11b021a740b3853b08c9059e15884a880c30aa42b0857300b600040d385f70b0e01842d485a11ef2059c33681e9094e0e4444888931142237477586190e4a1a2c7c0878f1efd16a62cd85a88ae716d42dc8a630ae627ea2d4c7630b522caa254c36b034e60143b1805b083e17ac7bd9755193e2caa1b2d4fb055257fca9685bb0f161e0c25481a71efa3f748068365110116eeaff82a90b75176e0d38f7d1ff214f402d45bbaa5a08b402b81a70bee180c2f284a91efa016c29e8ff90e221c0480385bb0a36453c12a45bb802e17dc2d08ff11d8e1314269920d1fce00dc77044a986d613942f085b90ec5015625491cf094e01547e186691eb24e1c80e42098aaa48743bc8c77095e12fc01585630b0e3b0c0ee81e3202209647fb828f1f86473c44891330b76176c10382091f0a52bc774464d92b6440c4d8458d8bda183441188bb16be26ca2c2c9551392440c4d544df8b0a137c2628ed289bf3fcc26f8edc8b0b3f8c7f484d31db515fe28d9526845f08bcb4641ab843e06ac10d411d823a16d4063860d1176431c2bf8d85166515fe59c90b518b9047608e8b311046310208ec5eb0c1a22ec6c28b2a80c332c40338061023915860d385608acb251c4b1910312d915867f2839b1ef912f69988530873722d44ac894102ea26ba08ecf451da2047478c4257a07a0e6c83b41f7886e0064182818f048902d62b08976807f0b6416b803f23b1020649f8ebb136d01c62f6976280cb53ec032406b8a8212bc2c6406580ca26140fb808100ca02d403580711ae61a3c2f1855504ae0c044b485b9125d095e20f84430bd635243768d61117a1d541e390cb2bba1cdc2be93290f3901c62c38257081e1de40ec8b9919b61a440388e2b0d35103e20797f50979157e22188bb2aaa231a25ec41f088617ac6a48d610aca12f212bc4431fca35243768517117a199c865841f04ae0984aee8391033b1a9c31d872511c501ae0ce85fb016a07dc0408065086e107c2af87791a5e436ca9c81e52516005c7f285c500d65134130830506361adc32682d7007e09122afc06503ee02d4040855f04af107c22185eb1fca35246b084bd118e21ec12b44bd937231f44d342579d760f2449b41f780ca261404095f300ca08ac2c38257016a07dc1c895cf0afe3f9425e457f8456573c69b45659aa222ea0fbc065010257cc0fb44bd9a9222f486584430a2e1bb433395dd289a5c0c39286a70eca5db4483936b2ab5095e04095f300ca02bc0fbc0b50b0a3f946a488c710f6110c20f84bc816b01944df40af87b207da040c4370102090403289850102019405780b504ae12fc0c582cf0afe103e4b6896505f6258a167c7550ef21a4c2f58e19125221bc306892b10f624948658443083e5774b81967908de0a841138e170cc2219c2b289af079226e2150c96d297e258a0c5c5eb12ce0364227857b122902d604080b50316064420683e50eaa0ddc70c82a1124a24ac865887b13ae064421b95dd2e0659e439b86b70636410416c80d1039a023410e40b5816a020212bc4af173102d60328967016a1d540c5d5992e2e103a05ac5eb1c2e35ac073892921320522057c55f0103019421b80b50bc635ccaf9818b138a25144d8841f079e02bc4d1897123ce) (q (ReplayFast.packedGroup 6 0x1e5c3a781a90bd6102c2ba4097823a001c3518178806710cc04b962b2e3a00cc3354179895e02b4099c54125e20ac208ec0072c76015406a90111fca1d3c06cc7970d3a019a06ac09f015902d625793cc80c30c6c38983d3296d015602a801b00c1019e0158d8080c3015400394fb00ca02d406c85eb0886018420e848b0366019c5824061a9f604cc03040b580aa001c21980650bf602d414e845f06561744867896f2782124c6be40b5860602bc79380b500871074b1d874f086600ac30b94c11b02450413495d523ca0e3418d8042816b0c0c03088bb118e248443d811d1c321d542aa921b015e58ec3a7802b02f2185c6c0809f0c9602b43cb4061ac7600ac30b8d810922477430685eb1515015602a8061016a001c219832b01aa123c2458b37166617ac2218d49220218342da89250a76067c5954177888610f4590405580c202d4245841d000e03540bb805b1616110c02a4177800e02d4030806510f221bc43980d50916062c59940d5ac76107421987710f7e0c5c3da82b30802100c21d86d50c5e09a43a694552ac20e3405b83c702d60352030d5ff000e02bc1818f2700ab001c05a8065083a0154463887b08e20c845ab4055883a01840c5892510e611c419081a100aa05dc60641a18c1a17ac5ae418b886620148659087216e02dc0b5818b0a76015435184af2cca13f4a0c803709421d34aef94548317183c2b695dc80c331b42f5860d181214ec030805482f30c0c463887b11762484aff8f27023a05de2f5857482672a9c10988c6823b497455640b580ca2a12030c061033d019e2ba8061a176497202dc3211fa10156327806706d5001e02a801b0aaa001ca7d806500760824a9c80b480ab019408e800729f6015403b81a100b612fc25785410d46141403082cf0315018685485a680b7001c02a97f5202101565be80070b0e016c03084bf095e150435184fd1fee2e6480a941900aa198c7db889311ba4e3a030c00700ca0474099806704ae3f840bb832b1fb211a42f580610a7a37c430687371a7d05de12b85eb06d6183445d88bd1242432c70c87550f36050639b95dc80b7001c2c3805b097e12bc2a086a30a0a13f47fb9015006e0ea4250405b80ca047400381a71f0a53ec2c3805b03d24042099d4fb18da036416f86e5203a186c47788d9202216d43b18f4d0d46405208ec0652bfe001ca7d8133023a050462a8bf902ee074c323825b089a1764627915d0b6a344485387550b4e12e428d8f73118a0bcc822417798aa069c5268f8502ee05e45574133800e01940d081d304b6019400381a103a6191ca7d858502661a7413e83a28343069c1cd8f84823b57fc0038065023a06840e9825b03a6191c2f595ff00ce095c1b5860d1176248470c875524361e7c2ad869d1b010686154952d09c90476a7d8c2f18da04740e98e2f117a068412dc4af0a8231dcb4f96650aba024c90641a18ec6193c31e411daa5a17ca003c065000e068401dd4fb007626fc59485550bee316408e88bb1b0a2c8a08ec60d0bb2544c591403ba9f600ec0d5811d13a6255c4d6896b06e2205c4388915216e0df48404203917a231c43d84fa823b006ca7d80d9023a107424581b3960a2cac190853d1a7506ae00d85f7095e1504351806b2e0213f42489110823b53ec00d80d914e60dc4438811c81b306ac2458b368077006ca7d85f70076268c06c844303661504a89819f128e5bc44b141b381b2110c4d183ab04d61de491c81af040610640d98ae3125e42d43de8cac836724b40d98946840724dc4b181b38b72545a06cc9710882080a01dc01b0aaa53ec2fb803b0bd6110c0d9853b0a7a0364a89819f14e65bc458841b3888617ac30688bb118e361443d89ed023a2b8c588403b8aaa30bc0d5803b15c606cc68e8f268367319432781b2807700ec4ff41ab955a125453c41a1800e06ac2aa9539003653ec03280b58132486c3aa825b12f63c9c05a89850bd6184c495887b08de42040d0425b881e17645c285eb04b5103e5cb85eb0c2624a4495886f10f60dac30640998aaa54e404c89bf07573c9c101826b075610742078ae3127d103e49b89a70b720f3450443ab929e24b44a883cf083216e4504426b927a255459e89aa840725144ad8ae3136102662aa95390132176410185eb189e0e0c30688bb117a22fc4908805102a1ebc3aa970f035e09ac6ae8a4d02ea307a135caaf156a278c1e584c28407314c5298c21159206ce2dc8fee835712bc2a086a30562124c27e40999e4e02642f580d90a7a183445e88c710f6047420e90811a760c841848be6823b497453e40d9883e0364baa8acb14aa308c190820281b317ac3068d3b117a0c844028a2d154a383c5f240999e4e319432786432ee621e4437860f0b72297a030c4430bd6018404c910310be2c3c1d8847081332ac43088a7080c32b3459683b109e1001e032800700c253ec2fb82a905ae02642b2807702661e3c3c4869d0d2e36042ad87351b0a0d3c48a840f01b1026602b86030bca53ec2fb811d165217640d98c550b6a368c7fc8da10e2e1c2c38887011f9a4024803900b0d4e026432f8ff10a22146c2ef8f510a964d9c9bf88f50152214a08ed4fb04d6047429d871108c9047603382570bee06ac29e92ab023a1b141bd852f0f124a0a0d5c06704ae110c2f5841f08e211bc19081ab0c1a) (ReplayFast.packedGroup 6 0x2b0a051cac301463152150c129007626644c38935079a106c846428fa55634ec36282e905d614cc8938f5c849f54b401d89be845f0f1c0eec31b0561070e2a48e8c8367106c2364133826630ea0d0c5090a69066ea5e8d248287178c2fd82e701a6213a091c5fb056e048c06980cd050254cc12a41238bf60adc09182872a660a0406a413398ba070c6104123886a066c11e403b82525d4ca7d803b025231641c185eb178e30d4525915d0c1a22ec4908575149a17ac30688c1100622f486587590cce1d54a8f858717f22b0c62786c708523a743d580dd00f618ec62a8cb3026e226405280ed01821f5c1a1815e807704a4ba394fb1e4e04a4091841f1a7600ea091cf270ba62f646238a5f181a107c75d8293230621c443c85bf10ca21bc19e860f185e16dcaf98c6c81bf24cc75d898a81ab433c20185c7109d013e02795a2813358ec8f0403b97b22b544e98c7f18b100e6893828f0dba14ca015c02b095e00ea015c0d5005600e401dd6650a82027cb0e93c52bdd00e601581b30bee00eca7d80992cee168c2aa8038813300ec06f8515045a53ec02b8123074a0262091c1b329f600e206fc1b3005653ec09180df028600e2091c02b0bee14bc2ea90b30c2a06cc094970125063d943178789054254f438e40df807604a415381b300561b5c0ee824f0226043411694fb00ae17dcb808353082a10e40138038807700ac0d985f70252048ca7d803b0a761c0429c8ec70a1e168c0d7919d2446037c358858d1f2225c42e98966807700ac76694fb024606cc2fb853324a21b142d181af233a291c01d822f06f61d544b4921f1399048e01581b30bee04a448790cf07ee04cc38085391eb6048a099c5f7219e0fdc487802b036604a445785310247143c9c580990071027e35181332cc900ae25781b329f600ac01cc1292ea63c1404f81231db219fc03d81a0805700e401542a1aea61f3c7829056845f037401540cb883e358201dcfe5059e39a4065402b813200ea013c02b004d06ce19c8129800e04a40d9947481230a740484129800e0ccca4182d703660a840038333085e0c5c23f8403045e06cc0038333085e5bacaf6812906050c5e0d5802b0bee155411585e31ae6084cb59857d0b02226c97092ad0c9615e412b85130e350c0e7ec8f5925ae3f0a16bc1b320e2001a166c8bd0563432c15842a1854206cc83580068543001c1999483000e06cc4e58455000e06cc1998129059a268c06582cf05ae182c45d88bd21960a8408a906c85af06cc0038333025206ac7f242cf926a26843208996859b358c0034037806e1282158d49b06e5084e3d39694824f073463b411f823e57840938213059a3da2048c2830562024420a42b1869e0a14208426b811a5cca134ca5f166e1d1c623425b8bee576c3bf963483d307a4636402183be00820f4cc2f0c82297a094c007036651d400381e9036602840d981e9035604a212bc5550e42096c33e8f648253001c0d9842f03d204a434e86970f1a1e4c6c08639080211fa094c5f7000e0f9c04f81b3085e07a4094802b04b6095c38d851908fe5c04201806705aa2e1c32c84de84af1afc12b425b8e46001412bd6c12d661e5a094c00707ce027c0d9842f03d25bac1f196e502523c14340422facae5eb4a504213824e3dc2104c4fd0a0a00dc4e141e98666001a0f3cee91e5a04ac80241d7904a431c40290cb117620c20d9c7c7000d06ae2fb86a30a8212bc39087232e021b74a6041a9a5e637e20d0cb61171e31f45c441298bee0682091ca05141e28547828c7c823f5ca408f8ecf02523c5a08fd7290246047c76541a1acee1914b1396f509721a120c5c28303ce4a3a0bcc7330b42169425c913a812f449c3c486792e36169a032c42b00c9001e0038b7c80cb249441c892880ab33bc88b8d64806713f401b8504800f01940198055012e001a08ec7210e3e1a5ca604097ac763adc36c832b0036360480880970d2e0f9439085411fc90196019800700ca04720a2c41f0abd047675b963b0db20cac14e86030bee006c0568d810bca582c3ba84b70bae4a0c29c822f2591025e06c963b023a025a06cc74d0d3a1e8202fc43d087e2662019c033000e58ec1f2805f01b21a8cb39879f0e9a04763ba8d8081b30f94b1d8cab093203643ba861681b30f94b1d80978f361e7c3a686971b01017e003803300ca017c351817903561a8c0bc82d680bf001c01983e519561264b1d84330bee185c32386dd096e3d940e981d7242a3b1c38587172c4d010e134869f0ea100ce02a800706aa0aa404b80330ac61d3c81080430ef25b0480c92d90c763f0c02f84bf0d464054332814480bf4044b1d809f00ce3ba434e8f1f2029010e3a7963b01b100ce04b901100aa00cc3aa877100bd00ce02a809720223f94019976b0dbe010c0d7856b0351025e00380970eea0474b1d80ad00ce185c248809e823b025c3c58775000e58ec03280ad1b02185cb5a91c92a85025e00380970aaa487406a40978066001c03280d50d4617dc25785412506123427e852f2f5a1c0c1b24043800e58ec021834707b255841f940438dbe06bc01980552cee123429d858d12b900ce003806500aa025c019952d0eaa1dc4808805f1e4e010c4a4405f9fca06a42058e188067001c05685fb0066078c02f4097aa5a0154003811d012e3d2c8088f270d46))) (q (ReplayFast.packedGroup 6 0x9e00383370a8e1f1cb988081004e16e459580670145009e3e3844d0a8e0cdc28b86c5004e1c82040c7c70a8e0cdc1278805219605242dc85b702ce05e4218825f0602520c2018c610102028a0b3c7c70a8e0cdcab681670d6e58ec1f1871f01b244420bccad12a262b2a0b3d56d1c1e1adc0e18c2282ab0f74b7587790f36105c9f24149889a17acbad85170c16039c36288bb19ce14cc01b912682871f1c19b814902862fc20a4c7c7066e114401b8ee304be205c5f38e0f154d050e3a381b50b72431460086c52085036e1ee905a814712bc35181c3000a5e2a040c0d71aaa0b64b6c815480cf17dc3e383990356059c12b869d00ce58ec3b5874502f218e2015c4af005501e62a1969e80670f7401940578f8e404201bc45107ba5bac1fc946a8067007c03c802a805f0f8c3cd402b9242431c2fb82c52d5a35ac2ea802e804f41b417582e91ee6036c822400783f200dca7d80270056283412d8007006616e42db8b2b06023182019c5871a92145c68888bd118e199c865887b2bba5c0c75d819c800f30346328b37083e16e47bb9037063a039c003402b804e00dca7d825b03f200ac29d84af0066015c2f5819f125224ac415886f10f63524677908b010215546a28301162102061478b3280af2cdc20f85ed05b60ed42db8c47046a31b2019d4fb004e12bc015853b006e28bc52f89f9092a1a8cb32814905a624fc019808b01fe08ea013c1f9040e028c02b802713de0202013c22b0bc6149c1be821303c6143c0134081805607e4a7d80a30286081c01b825b1a92231c43d908b06d654b404081231d7630520a1c383020e048c0a181e8840f07e4015853b006e027c52a853d127e5cdc08381231486050c51d82fb14b507e601b841f00562834a7d825b06a6068c1e383cd04120e4c2f581f90b72081c1008acb0c5a2caa0fccd49117a20140fc8aa7210a29ca0fcd0e703f2545c574439395aa319459b85b90bda545c305838d83f2423a104c02b0a7612bc02f86a304121e743bc8b70834711bc4388879124221bc0d1838d18ca2cdc2dc85ed1ac10e362f58d4919de16e463083711655068e29d8587097e12bc02f86a309fa00cc2508631034618142db819f18d90d4e01b8a0d2a5a0d4c1e68b7086a700ac29d809f006e53ec12d8a0d083e11bc43c886f06a62b2c56a85b91a910d4e01b94fb005614ec04f8a0d06a6041c1c190930b722e1a1a9c037083e53ec12d8a0d19ee00ac29d809f172e17ac84985b918c211bcad188730d8a4bec1a943838c9e274a1bfc011072508160c7820480871b04021437d84560e921bdc37f0ce50de63df837886ef16bc8194177888205da1bac12917250ace3df82b286e710b422b436588b218a21a9c42b16dd0d3e31d9122862f110465643038856217a15dc427057508c6219823085e710fc21e8bf085cf0f3c6b042dba06e3774a8b42d7887e110c2208b0a859f106c7bb42b7887e110c4d242a182522642147d7b5040242d212dc43f088630320f2c41d1ac1013e0278e8e826710646b04037805614ec01b813317f229345918c4f089616e4a7d8c590162145caad81e52a2d093e49288251ad6538cb5693a103cb1d5436281af01ce0c32099c02b006e176429d8bf9149a26fc62781070b7234bc61a8133088a316408385eb0c16145c45e86c5100a432c97d81e51586048c0a1856883cb35941f78c54806f017c2579665005614ec35184fd006e18c4526805f0d46079425784bf0b0e068a0f2c5b718a9068e7f8931d260a401a051c02b0a76027e25786a32cca017c051809f09fa00cc45c80370ca25bd206fc44f095e17dc8638921049a092c07381af2b3e494436287b30b55028e2fd84af0d4614c40d1969e80bf15542fb84af0a821a8c90e970109fa12441bb9111216500ae015858729f6017c05180df03ca2b7c2f684410c1a231c43d908b16ba2f9c64392ab0cce17b430688bb218e461c45e90cb0b0e57cc60497032bba1a9c39e872522460dd20f2ca350b9627c206fca2f160a17b4220860d117622f446390c7100a21ec12580df14f9028e5fc805f814600ac02f85eb0c1a22ec57481150ba504fe1e382b080bf028c21f805f29f600ac57885ed2eca183407388bb117a231c863880510f6092c1ff80df1516001e5a68007066a035c79440df883a42dc0fc954e814700aca7d8b2901be14dc4df80a30c1a22ec86396ad035e11348ae807101ce292c3aa86c50a8e0c3206fc02b1645028ea7d8c5880430084861405f8056028c2c3805f13d9028ea7d802b1652294c4fa85f7089a457430680710a6e1b1445d80e71276151c9ba8d8480bf11042f6860d1176431c12588c710f622f4865976501e6089c7d2841f0f525ed4171886d0e4e0d6c359403b8a86567a015c587014604fc06f802b00760e4460685eb2556321c30688ab05b500ee01d805f134a17ac15040dfaa5a00ac09f8129014600ec06f887910de3ebc30640df87fe037a015c02b03ca096c697402b827e00ac7a5413f8146041c697813f2e6a28bc6068bf10bd6340475d413f81465cd40838d2f083e151c1478b968267118c08381328147028c5fc41338dc2151c64c813e8147093c0838d2f2e6a29342a380a30246345c64981431e9e10ec0f18133007245741798fba8147028c62c85eb089a457430686c5117a4bec40290cb07de) (q (ReplayFast.packedGroup 6 0x10dcb17807f047a09dc2e4818923b20c2a00dd5cf0656006a0e1c40907f60e22092c7d3112d04461d391068123024426386c129821b64b03409186560a7422d8437045637ac16a8d8f01a2024420a830f022204920d5c45b03f9068e219819d87b2121a0c5c7c71e5905e6197836c82cf001c5c9415584aa14040a5408b8206022a0a4c44f192d030619b836c81771e7c1e083bf01671a5ca05409d8a8e59aa030c44b192d013e2218035083e55741d080b32ad900d643883bb2d15001e0038a0c8043573c00dc4130181001e00394f9004204a40a4841f0176019c003804f0036353499a81af13de01842f58c47079a00d2030c0612301019e221843d188d013e01081290292107c05d817900ce17ac02781670b6e5134030cd61079a057a027c0330292107c04e80072be600ec027846f10e20fa44908fe11c321d5403040bb800e5c140a4801b000e027405d81e9088617ac010812902aa027c23781a31a01006e00d80068043001ca7c8020813f0f3c5b140218042027a033c179166e311c02fc5ed0769013e2f5841f007611bcad180cb10e221e436285b9124221bc70c860d0eaa14ec02780eb00bd00ee1e780668043001c1988149013a420c0bc80bb083e042400d86e5007607a44f785eb05ce00820bcc44308822cda05dc77908b208ac21a83d906ca0d1cb1d8507031646f431781df1b0e5a1cb4c8019070e0a8c1bd405f8632182c30686b70b7214ec38e86a3165500862f5877921062c4402f8d4919de16e46158c23004202ea0b3cc4311a62cca0afc9b706462ef201ac9d317b23194191803482ab106c20c8bb082a710f42208b1a829300cc5be41438e8e30d204ec143013a05244ab8129152e00dc003815304b229ca0a9c5ed08820ed46b68ab910e221e43bc90c710de42d467781af2d8a2b420a4c09d0286001c09a8259025225ac57c8c7f088610f459b92b71635050e019809d0252001c4df8bc71586543c4028259164617b4a8f94f90a7604de1278c58826b10742f6844103f6182c6b0838d2a2d04767078c1e809f110c2f58c1518460f340274067879a3052027c6a3009d017e45d9089118d00de20d8fb8806700cc815800680671f1c0038037065e00cc09480e11e5a3f64096897e806f001c22987c7065e44943e3800719b2017c197803714be279c51d85eb044a108c30688bd100a432c2798185016e55b498581550d6e0d7c5218e110892518c50f40378f8e336402f832f006e420c033832f00be33643e38037210604a42f5860d117a201405181192a3e2acc320801b15a104664ab8e0f135900de01b8b3715aa30bc2f6951d1c1d00de2f5860d117622f4863880501da00dc8c38c151c1e2ae2076ca731c1e2c42051c0a3152d010640b85eb0081022e045815281d7248486396ad19ea06bcacd409f800e1b941988109013d037608c8090804311642f190c71242071c67a83fb05460a0c8988021048903061ec82308177107c438856b0402553a04ec00706620424372854702a6054405d950d00620272017c459005d00ce0038453065a0f1401940bb821200ea04fc54729cd020608486e529cd01ee5e981090dca00ea019c7c70066001a02fc5f909b100cea3a832d08a6042437285472a5e05440a9803101c500be14e94fc805b089440f950e804f06acb1d8677023a1b7430b4007805e001c013965d1819009e0178a2f000e009c2fb802d160a099460482630c822f9a016c5eb0602113c60485b719de1d1c45d803317e1009e00387c7004e04a40178ba7133e03840168aa6805f28342fb8027000e5974017805f13a602044da8b3704ca098c0f4405f805e17dc013800701d601ec2dc85b70176017c132809f18c1017e599805f165502ee22685eb0a6e4d1c180853b10563184494819e80f703ac22685eb0f8e17dc09485870162182c3aa88bb117e037449088150aea01ec22a852d22fa0f1c0d7820d170d01ee2f5860b117a432c22685170d921b1c4da80b115f22ccc3b38b2b063e3a7439c82610a7a01ec31d834f0c4218fc659890501760304076876502be0d0c3ed40eb8f8e03ac2dc85b7138e017c4e740eb854210a422685eb0b0e02c4305851704c21d5445d88bd0d8e1b2406e90c72196273c74e86410e720d3c4d6890507c61d9429695eb12d500be003965d004e1f1c01780668147383c5d84067825203844e98bd915aa02040618f42805f001c01387c702520384226802f0146019c0a180eb0b722b2c04fc541013d03ae033831f08520a4c22685eb0b0e02c4305851704c222ec45e88c10d8e1b2435d89212196200c2ba8e9d15964774392807b026a188444b813701da03ac45080c10fb608a43b2414394e614dc077853b1eb258740f34067885217ac112950f290a1df4061805500cd028e2f58007004e1f1c4ab8055139e017c4e385b9202100be2f587c702520a8454b805517aa017c5e7853d0b721bac52586090e6e1d540178bb080cf205c40e863b0d72211c15c4027800e5974b988027145e30340a18b04804f001cb98965d066e009c52f8b3708961f1c03380818b7216dc632805f18d9019e59b82692a2e11441ee96eb0ef20942013c547000e5cc42fb83370f8e009c4fc824f02922014865806713ce0c04a418a5b297e28ea033d56d1aba4c2c35b856d03861c7c3918a5b14aa1b1413e8d752471) (ReplayFast.packedGroup 6 0xf1c21e841f0c060ffc18e829310e224846ab8e1900b21d541ce83970f3a1e6c4328713012e37b2141c41f0c065ae4438892114be355c003805884ef1efc371872084e700d428196e3034909a62a4850484cb072cb73425f87be087212dc45928d5095e0738278801b004400681f281ef054c00c405380a61f4407b407393ae01cc04494bc80e7033c4eb81cd2bda01cca5e4169aa4e275c1404101a60617142e1917d04aa100408082811b1205a2121c08f260508fe213829307fe21c41d0842710e221cc863880527425ab484390e700a2031405e81e2842f5aa410b423187be33fa114c34d030e528a106cf312101082e251892483df14ec0a641e98556219207ec0fd07fd05f60ac817d0005078e0b9851e83c33f4c11c41b986be59ea0a5c1b5011e052a0dbc089043d007688e8ec70bee007431a41b59a2e324c20181c9039e4c0ca5e94ba8367110c869414b9926041c0e481cf297a052a075c47901d5051e3628310827704ec0a392fa82db022400c410399560f9404a90dc80e7040c039408b8a86022a0b2c1af2c2d054e14f94ba828727640e089e080171f4c005413990c20f42040c6e30f6e1dbc9df402f805e0202099c42b143104be8648930823f110c40b8805022a562a08ecdc11fd9046621f83c9067a31cc0d94117863a0f2419e812e81fb0e8443840fb84b227e2072c1590ca9032622196f129c6107c27d8471104a0afa02fc42510122fe41498bc6807700ec07d8603000e046402c403b80760324048800701f6045c02f84350f46118c30080fd248e58c4487931503de33acbbf9443054e039433a926680bf017c2f485b30272054c0f18c971635017e6228c57166a0f5420f805e822f045c07d81198192320c45d88c7218e21ec08c8cfd012104662d9813902da42d475d8b1a822f03ec048800715a65cd408b403b800e047c0a18b930b6617a4064809102ca047401d8c15183e107c099403b972616cc2f4803b03720f2c08c859f10f221bc6414119972616cc2f48119137e109464185e3117622f445f88a7219620543d4820d04161cdc627816b0b061604248854b0aae165c3aa84cc807730d4212803b1ac234c41794165828602440b28007172616cc064809103da05b43e08fac8287047c003860300b22d8c6958a84826700ec168411f823a5cd4048411d8192001c0f68091023e16cc0a1816d023a04e40a9803b026505b60dc81b71635050e60a8747162104ce2d985e9026504e60a18b22823f311459a8c2d084a06d41e585ed062e315c08ec7c11f39046662b8c1f06ee315208bcc57026a2cd207dd65d01210326afc809081471efc118409fa19604e2048c0a30456001c08b809f18de320c20f88bb117a231c86390cb10f61774aee95e5166e1cdc623845b012210d41ec8347022252e4b58838717b20dec1ff850d1819024620f95e5188e028c61781e9079e422c06483eb04b6274c048832317b1027e08b80a3000e027c08c8b930b66320c37688bd118e1d7c865887b0dda1d5422185eb083e5134aee8d610e6e0f1c5b8843508ce08ac22d8347220e0444a5c96b1070e0784b25837b01f60a8c7c3925d06462e9a08cc09f000e04640a48ae88233110c2f58b35083e0ed462283d9097631ac2db860b1eee421445d831b2e1a302a04fc44302ce320c463887b083e027c2374117822e316408e8c2f04c6046208ec00718de0ddc63680a3000e1f1c08c8455059608fc12f822882331f1c0518431000e31bc2d98b3704d201841ee96b71819045e05180071726320c45d89211aae2dc411f8b7c8147028c0038a85083e045c5cb841f190622f44028e0f2ca2432c2d984430dda145c3ab875b04c21ea435384ca822f31bc2f58443167a015408b8c45079a3aec68495a30a0621c431d86a7124238643ac875d11fd045e59e8c2d0bd60154635874f088604d459a811117ae00d44908e190eaa03b42dc8489090103b622185eb2302352413088bd100a3f1a051c167190622f486588051176248446385b301da028c1aa826318b22b0c6ab822508563574667956d261630d40b6863b0e6e116c0ce811107f62f1ca8782af0d7226fc06094fd17f1030622680b110da1d5c3ad81248147059c64188bd2196201445d89210b6603b408e87c701462b545598d57084a2ae43d480c107320f7439b811901c21e6c3aa80b1154e0cbc08b811e8147383c6178d57182a03041cc81192a1e028a11dc2a30031047608e8ac281db059c641823b117622f48638921100a383c076824316462cdc216819d04a3355c58d4243990622ec8638d1f00c2316466c8c0c81db03b468f8c2e84772b540a48a72846b15dc2ca94131a7108c61a3845d0ee60f643db80ba845b041c2a38c9325f614cc98a90f100de510a07dc4352d620054be690c30502090c2e180d4819309dc06480fb1aee09cc89883f901a6430cb2594a2845310c422a85e316f24e146c5825281230cac22d8437045a0a740484111886608b422d83d9068e52e4b5883872aca55841bd9115022103f621b80d701f9084e2a3840684131efc78742078876579a100d1cb177103f6923890f03de0a2411e40f586521e8c23090e9053a10cc37994a901fa03d4a5e95872ef907f63df94d483bf077c5ae41fb97860ffc5fb41f9883610645db41e78b66078e1e680ca83bf0ffc5a6407f81ae))))) (q (q (q (ReplayFast.packedGroup 6 0x12e131803918b200e40c4804b0bfe0f940da8129086604f45c98199042227044d9875f1aae249449390cb0fc24c2c6858737035e410412a95d52f220e22108c211033310cc1f281992b1a1d3c6bd9543208232ac200834b0a820dba108c1510b5a31520dac039137e2f1c22685eb0526543ca8f831f036a0aec40b853b0d461adc49083392abe33ca0dac5eb0bb2547a025c26315860f940c894dd009657540188220833722ec49081959aae30d2025c43507ca012cb5341898072098c0b4c03b1499056e3cc93cf231905566ab8a3e82a3113428b80b10d8e1b243ab85eb2a4204ca0a6c89710d6154c285937e826717ac30588bd2196145c215826109c21ea2060c44d0526109c1128d350a2e02c413088bb117a231c363875f0d76219440280c102b6439a091c53d2a3d01660488a26807300e402c8be681af041c2ff8d1719260fdc0e481cf21860dfc06a965280b3035c01c80590246324c2a381c9039e040c8618a7e8247016406b8039020e324c2a381c9039e066c08180b7210e201443983ff167d040e68b84031926346ca5d824281af035cb9a805881af00e403fc0911409010640290cb058100e601c805900fe0a24080804102065cd406b8aab15422aa4556875f1aae249c3f082111a15035e5ad8c0d02060f9402080d7024610cc19a82b08247010408180d7100a42dc0b5841d047202dc1f28d170a8e367468d40d7924a22f46ab8caf17e501fe099800680a710cc111404188b60d1c1eb8cfe80730164b9a803900b2014c02040698866345c0da84011dad014e2198d17036a10040ca826707ca0e12020c04100762852020c03900b20104123807f02460b7406b962f1baa062414385c3050258340aa841f00d20532020c03900b2041cb9b841d087e0cd42a38151016e57d411c80411a9d00e602c80530072040687194dd01a60334080403980b200e4029413382d206540b481d3011e086201cc1071a2e5cecb9c8c9308020fdc0e7822d00722a745ef83e51af617a46b48bdd117a387201cc41f14f617ac21f8547007204cc3628cf32b4624941e38d68826717ac21f92fb26ea353c18d847110e60c0c0998bd4845b345c1fb8401083e10fc18e83ff10e224841168ad507fe21cc1f28d68845b041c2ff8c93039e33cc69d86c50a7614d428794e12606023cbe7405380b2014c0918dd1058a1b14091973704590b1601d843f058a288c5128a210b5a145a162c03b087e0ffc438892119e6297a029c05900a6091e01d89e680a7046c20f81070a8e014c01d8a1e80a717fc112843f048e0c7414983ff198221c44398849100a421c01280bd058a014c3628535000e00ec52e850914be51342f785e90b1221a2029c2f700a60be2162c22502b62192160cfc72e050afe6ed91810836252a0c0c75f1aae22a46854097888631fa02cc059012e06045a742a39aae1d7c4928c87100a04b484340b5888651342d680b483030a8c09e804b06ea0604153cf2716ba0f9405f831b054d0ae621982b1124a22f46ab8d2717dd0a9e2198b5114fa355c15889248547267c67e8c0d08865d1c05fc5eb296e3204b3c863b10e224842764097812e0dd405f897719fa0c842f482a9087e107c8c085ad016a30ba148c2cd195d088e1f2874f1af60a443d0879b06964eba05fc0bf12fd077645e81dd230102d620f85e908e252dc64080b510e102fe02c809700960dd405f8181994210340ca8222816b248405a40bf864210cc1f285e9055210fc0fa841f24ba52dc640918110e216b449080b515aa49744398805087e0c842f4841f230216b4a5b8c810c7621e44388225198235a4843833b017e02e443282990d7a238447388551016219c2a88180816b18ec2f787b10eae130204bc097135a025c02c80b503220b0421a90f1172609042e190db19fa107c21f973f0bd211c48c088710b5a2484147c9d51aae26e205ac05907ca02d465087bf01b102d62339753083e10fc238887110f2248443780b512962654a5b8c81198235242f587b11c3218ec2b686c90d8e1c9447f40b5887e107c238887910de21cc4028871124252dc640863b0d72274c4ab85eb0f6238643648725046e23fa04bc09719fa119c481805b10e22484190843f00b259a46178c150bd61ec42e98d570d8a14ec29e8b931846074c05a409799fa016404b841f064210fc9c482c1086a2e4c12085e9230202be2d68c6c812f0f941908097172602bc21a824121c6170c86d8111051e0a7e3af85ee851f2efc2d6944c822317ac190843f08360ffc8c088710b5a02ce4908d57188502be20f805b10e221cc49088051aae38643aa8f371572543c5de40978bd60c8421f82c1083e016c4388873124220148c1853d0aea4774a878bce80b3025c01d8a2f016624dc02c88bd118e432c43d95dd22ca1cdc088828e80b3180c057805907b2580c4a28d49195e250c4a086a30e9e1e740888755051e17ba059c43f0642497443889211476320435b94b70e6e580c22d84670c060f64057811100b217a48c2853b14be1ec470c86c50eaa5d049f880b322cd025e04b803b1485025e67e809683cf17a421e81e6812f025c144c03b14050a0e2f5843d083e3a3cb5c8d092b4618ec43886a71242386439296a4812f10f401d8283142a0a2414794b70e6e025c500428f86424eb2144c3750ebe17bc1908930812f) (q (ReplayFast.packedGroup 6 0x16d40994255825225ac63f8af8848f001c0be8b370bd6040c21f82f12be607947c88b3322ca51342da88710af62caa081c00702fa0f945918b2918b2112c12382f11a6e2b0c61a842b0a8e093c40290cb21ce4c2c0b58737071603fc62a941900ca075c2b6856f0f5e040c1254247889626fc0f58537105618ac2ec4243889617b430582bf11760454b084237889642147bb831d17b100de2f6800703ea04a401b8c9f12ae273c150823f13a508d64da973f059e0a82111c42b0bda556ca8b860b222e01fa0f2cd4106e90666219841f117a231c6ad82b080b307941e3819880ab17b402a842b0c16083c02c88bc83af10ac0eb420786060ffa0eec115289906ee57d85b515ed06d683d916482fb58ec3df8771056612ac36a80990c5e1a743cb41278d662192081c39f20e903fe0728caa81f3245448e90c708ea092c0b28d5c81cb15542fb84af0a86025427f8493024e143c07f8530817b007c5a7404b80a2012a02cc8050095007e1448039003e0164a4680bc817f0d1c6bd40bd9002027405e85ed017e039464e89a11752304424e94850a7a1cdc34a8c0281cb2e9c04e80bd017e17b440087c7085a0f94072844f020601943d785b50eaa416c3cd966f1339039604e80bd017e17b440089a52a3e521429e87370d2a301a05fc09d154d02f64008af301ca2584535951f290a14f439b86951605027621683e5032213d4b888ef080b30dcc00fc28907ca00e405f843300b22fe416b817d003e02746a080f9066a06d40dd83471af630445548c0f017a0ac449288251ad6164485a41bb88660f945fb8aa117e62fd4158874f05722494aeb9552836b34dc5f840f980720a2405f805917f20b5c0be809d07ca0cd407c85ed08660ac4492882510e642d40da97b481f3350453e409d803e10cc04e80f9068e35ec554848b134103e61538374813b10cc0c8809d0976329c4d0873705fe577204ec37517e25864606401f81f235040dd801f017a16b45a88d3716b5007e1f28aad154234dc55585ad195e40dc28b88bb01ce1b1404e801e837703e46a08a7d0bda107c21983e500ca0c0cbda847106360ac441290b5036b0e7c3d78b5c81f30f941ba80f90b5a32bc1a380bd117a432caee87371c2629f20bec03915bd016601c8289017e0f9456f8059036a35041bc87bf02fa02ec5ac81bb15422fd42d680bc837711045ad85ad2f5506d61f2837506f202ec07c8bf30382126c41140f986ea11040dd405988660f9402c8d4115460de43df817d066a2fec1488bfc80b32b7c1ba80f906f21efc02c8bfa8333107c21981dd0c15016658082070b5a016207cc1af038234e45f640bf851232740da8289007206645a984410bda0f9405f822301f22ea46088c0f2c322fcc1a3822f155200d4863892128d642d46b583f70b2206748d3422f868e10d40c894dd0516085a07cc11b0882107c2f68227045e2eac5d685ad0a9a40dc7bb951704c21bb428b937f00a21a9c3ad80a901f24d9a117c5ed05120f940fa822d182608442da8c05012a1a8cbfe8aab00ca35ac3aa80ad0f3d08b6220841f0bda089c2d68caf1eee032ca8b88bb117a07040de90cb07a25774b8188610e720ab484b422385e234dc1118ba918222aa40278bf28447107c2f68223175a2e94546855f2aba0c0c16195dd1aa2205c11b4223844629f40278b50844717b4556830303bd02fe1448039033206d45a98c0d2ea6110405f42118882107c2f6860b04c21bb428b88bd0abe1aec86592a70e725772107c5ed04c2182c45d88bd074220141578cce83c717b422782270b5a15341308d112ab64dfc35d86b90eae1d6c07484ce836b00e4144819916022bcc58582d703c606d464e8b06836b17ac20f8039051207d40da8b090b5a098437680cb0d761ae43ab875b0ebe221c09c41b58bd6107c1788d3714d62bfc1128065060600d470c90812d160e5c0da41e396023e4405f4199993a2c140cc83e50f7e05f405d81e316b102ee3df83470ee6117405d41e388822d6c0ddc5ad2a2e07045f841b590ca0ab41558cbc8333066464e8bfa83331efc0be8bfd195e22ec86391cb046a2fb209ec4410bda22ec45e90c7100a42d4126813d216d0626351826882fb0f941598cdf09561b5404c413d82fa421a083d0e30b92064411583e1085a11441a3903b057a4dea081c4290bda089c3059521117a20148658d6904721eac19d8347055e26642238808820301fc12640e58bd6597458540bd8866107c22085ed0c163ddc0f2822f117901fe02880e521cd000e2f690c71aa242d412681a516f606ec001406990e214ec06f4059ab7e34a2025c42704da02f4873802503c5000e0128002807300e40258059020201a403f410180b2012c01c810117c6523401c804b00b204045f18d8d17d211544cb8ba302062a7ca87881712420f9c3e3964707f208c45f08d572cba2faa081c04b0072016408084f717c504061318bf880ff5cc45f1405999fa012c03f826300b101fe0258039012228aa025c04b2e620402025c10300fe012c01c948d183d040e081804b12ed040e03f810108aa012c27a87c701c22acc79680c3176104060258039183d01fe025803900fe038e01d965d146d01fe03f804b99fa0624025806987ca040408385ff1a2e151c649806908020fdc081947f01c650cc287820f0a6a02b406c966d27cd) (ReplayFast.packedGroup 6 0x110401a90b52d1611bc12681af00a203d4654821a808710b41f0804281eb109c985956d0e720ab40934089820603d409b8cd9037e2a4c20f80891eed06fe2f6860b117a432c40288bb044e122c2158ccf1792439c3d487ab01721cf42b388690d521af442a88e082c718ec0ad4137820617b407a860b118e21eca908d6d19b22b0a07ac1030236001409b8163153216b42da8a9b152a275c25780f52cc9058e245816329f22e4c2d694d11791058e24585ed19b22f245e685ad0b6a01942278b930aea2f1209bcf99020604dc66c800507ca0b7c0b18b930b5a2b64562818d1ada2aec0aa887082c72b0c56a80df9ada21c42f684970a7614f406f8aca826f040c66c950f102e20142f6951f1f3222f429d848b000a0f940b181371725058e86391cb195e30dc62e8155868e096a081c11b020633640aa410399b2046c08182591f3229cc002950f02c620142d68873172606545918177864605dcb4541958ef2187a0b1cb25012e2ce20aac259020600141f28afb14d206ec57a85ad08562e4c0a28afd0bd6110c181978d08e10516b1d8771028a3e5a081c259020629a466c8a6f064651347cc8a788207040c06197d8828b1a84932410384b22b7207ec3231eed03d604680e107f903ce9858e9d14d102261918a7a810749bc57c407583820c5a036c7372fb5015688e810305190036006969308020d2400681f32d265dc4036925e80871f0cb5b403f9922073c0e48d0d0b9e4254082845f011e4c0c04180548037065462c400581fa0d5400080050652008401d800501fa0d5400080f502c5001607e83550002006c0028355000203f41d98375007608240218dd1007e16b465788bb218e022403a91cb140d010e07e83550002082419583b302520dd401d8433055200140a28155008627840798938808700ec07e835500020824094800505520dd421983b3065605140aa85e90086586407989ea82ab27fc49789f313b20a8c05a407593fe01d44f941458112278c880882481e7122c07940fd86aa00047cc803b14be03f40f284bb02ce05142d88005007627e41ec834706aa000422c856328d6205c52a86a309021d5490f8e17037e06f432a89e6828b001401d80fd03ca12ec4fc8355000233642b1814502a9079601d8163800a00dc4fc40fd86aa00047cc803b000e00141aa800119b203f40b189fe81fb001401d8007028a07941aa800103da11641a383d928d6059c45d80fc83db001c01b81e4828b0d540008cd9000e00144e8803b0c1622ec49089f9089e545c6b581af0eaa141c0798145148507964fd85ad13f9063684e82831aa221c20b1ca6314a629941168a2482b7089c30588bb218e113c28b8d1127425ab435386670eae164c435937f0152142a0aaca5313d611041114143987653e461c413f8cce432c9858725024b432c215956d2616219431d86a7024901ae53c89712a1e2bf201bc03b000e01ac01b40f381e6294209dcad92c322aea081c6830b4d03fe42c88bc81fb00ec6578a5a814346f46c3408b9436355c512407382aa294a02ac23b1e390126836804920e500161aa8259000300ec0008027017a00e41b98eff0f8e0f8c21685870142520423e8333000a10043a796b127ce056c31386230f01001601f8caf1176431c490800513e6355c4ff403f80aa27ea002d1cb19da24e2000c1690076009c05e803901fa040c3a78001083e125409d85b100e60f6425d8005086652e40b5818d142a149408f97031aba1adc49689e5066a022ca5e803e800b17a40028a1f014710fc18e83ff02c65362039c027007603f4000806a808710cc20f9619239607044a289eb104a0c5c19a813e800b289403989ea800300e405e8027007605a407e81030b0e028c3df81ed092a03fc2d881431f3a07042c891991482000419a86a30a92010c0028cbe8287009c01c80bd007605a407e80a302061efc2c381ed1ba23e740e0814300e6286a081c103027605f62d68a0e8277107c21f90851429040e2f480a30f7e107c07f85ad0b62291452b91cb03821a8c412831721960f1cb4295dc81ff125421f85871dde545c18e81c12332084c50d40fd807600e44f640f7acce01fa079ca3f2c32294a044c9f5239628fa035ca432c32297a02aca452c32298a013cb93004e001c4008007017a0224013803902523274a7580fd02520f8422585ed2c761f1c06c80f701fe040c15089cf0bee44440eb806b049a092c4e380f30b6a0152081c5ed03d62094402950f03ae2f5207fc9570a6e17dc888806b23b903de2f689d315aa03dc63640fd8252027207bc1d703d5022601380bd0072001c4008d63025225ac59b8af90bd6113404e8c9d14e62ccca9080650b6a15d45954027804e2e4a039c41d0bda10fc1ff803510e60c0c8638805020242d2034c7bf0dc2101409d8fd8806f00ec52e4027817a00e4081800702fa275c1238069006e34dc07f854701fa0cd401380ad011e022403980f681fb107c2f6823701fa079408f824f216e432caee856d17aa013c62141e598da081c5ec40fd952e2b5455c829301f900de2f68069083e327c00380371bae274a034c5ed087e001c17895f303ca107c11a8c9f139e5cfc4e985b51a7611c403489c6848f001c0be8b370bd6040c21f824714e6095469b854701fe2c6c59980650606067c67987af07fe2cac36486c70eb2))) (q (ReplayFast.packedGroup 6 0x39c0e08bbf0a9a17f42a386e103424dfa04cc44b0131040e1aa800d004e161c00f8005027a01ec20f8c9d0896161c07b8103210a2f0a09ec355001a007c22580270b0e001464e880101ee040c4da898a82730d540068027000a327409d410f821e30da07bc58701ee036209bc0891326122c54c413388560072093c44b0bd226d43059517118e070443d97a107fe262a080c2c72411028618f847a813326d4a8b81c11315010e48a891d218e11d4021407d888217b401a801d16bd010e125801da18e0402006c005193a09640028043086a06441f280a1003a0bc4198800d0435007612c801d000a010c0508127026601f45c98099195e25b458e83231f320a7c59c409981423e64463887b117624840bb89711aae259203ec1270266096400e80050086064421a809912d601f424b8b3680fb14f403e8b2a8267096400e8adc824f007412c800500860274591407198ae01c40878c3a803b0014021801d2a0a438a00ec005008604dc09c80050086028400e8b93168e096409381328273010c002809d014200745c98b47023a04de3df90b129e104ce09985ad188504ce20d815f1eed049e220961923960704863951710e216b40bb89d4823b043c61b89b3187610a40f1410f888e58640e08d3318b901c6b0c819b195e30da00ec04300e200140c88435003a01f407387cf2ec901c600285870086064421a80a1013a04740878071089e111c0a1410f938216d44de807d8d461b942fb8541095e07fcbf74071800a010c04e89d7003a039c08780710c4a176200ec6e501420f9421a801d00fa5a9a08ec0050322026404e83e5086a17b430588bb218e316422785171a225ab49d086c50eaa06bc07385a70d22087412287f10619040eb0c81c101b2545a050c191086a08ac1a384590142329a07cc3d7045d03de2d69619177d03665ee85ad17bd02265e485ad179501ee4c08bcc809f256c56d8079159d000e24584410005010e12c80050112013c0218afb14d2257ca658af51f322bf42f5844300ca1ec4309866700f616b409b81ba80f717ac53480650f6210ac3058261117a1a9c86580f30e7204ca021c04f011200142f6804300f6252c54c8a9d29960cc4549841f07ca03646a4860d195e16d429d8a9b152a025408140d99176157cb868a9080f7013c5ea80f906aa00140fa82df0112013c02180d900fe11042f6806503ae0c0c2d685b5216a5ed40d783c700f635ac3aa839f27b603dc5dd407b80f62f7a07cc355000a07d416f8089009e010c06c807f0bda264c4ca806503ae0c0c2d68d6b216a5ed44c1839f032a262a06cc5ed000a0364a658331179a2f24227806503ae35ac67a96ad0eaa06bc1f293db1772472c5e585a72a3603dcae694c481b333644c640cb8eaa03da021c04f0112001402180cb15322a4c22087bf29f2531c3db8a9b15221d546a540cb86aa0014021846105be07d407c807f01960cc41f287bf0f6e45ac06c876f26ee020207cc5ed1792075ca7c94c704022f2a076c42b100a432cb0090e68197264c2d685b507ca260c0a2898e80ff110421585ed0c1640dca8b88bd100a04f403f404f84b2032c53380cb009e09647cc80ed01f2352459b40f9884e096445e8805219609b43d582b5289a2cda076c0ed000a532c0658259164503b621380cb009e022412c8cd912ce3e6407689708197013c1aa800503ea089c2f6860b117622f486390cb01f210a474e87ab023a532c56184411eee032c85a82ad10ca1c9c0ae83950fce04e208ec04f0bda182c45e90cb011203e421487ab1d3a22ec863822706aa00140fa895919b21ce4093895281f3013c2f6860b117a432c40288bb218e089c1aa8005084e09b49fa816b1d3a1eac39b8fc7055e3ddc07c94cb06620f940e18081023a31642278d110a2e5ab40ac813e801717b430588bb044e545caad886500a2002a08ec4270bda182c45e880521961eac7e3826d055e22ec11384472a2e21941ca9048810311843df94c7010103e602784270bda182c45e880521961eac7e38f7704da0abc74e873727ea05ac45d822701120d5400283e519b20e2c4e081730ade047407c89c4823b1efc08e409987ca58ec3b88f970dde1ba493280990c921e72093c4411eee40dc06590b5045a0ab4028812681f3113c6888517041e04fa027c08904b2001402780f914ea251c2d685b514ee015453840f9809e022412c8b330b5a16d44ae80f915ce04de00283312996025409b89d116762c9c24f80650f621b140569042826f01540024103895e571207cc3310dc61efca7c9043165d013e0278a8481d72b1c02a8ac0809f02247cc804e80ab1a8c04a84af04d1013e66c800507ca17b4113805501d60cc407c8441006a431c85a824d020604dc027970d188504de01a842706aa00140fa8c6700fe16c4402882118e221cc48f81952d1611bcab68c4b055a5982081c5ed088200d4490800507ca03dc3aa8d6b173503e666c8c5481ef0254aa980f90f8903d690f8e1701ee35aa075c9c113aa110401a804f02aa26e202ac355000a0f9421385ed044e07d42d685b500ca075c1818103066201542208035216a5a2c237824d00a203d407c809517163bd40ca80ea80ab33646278cd918ae02543518269066233640ca84b518b25ab467a81af00a9040e2f6830303ae33641aa800507ca109c11381f5137e) (q (ReplayFast.packedGroup 6 0x2ab2060c41908ce46046b08f3307922542044cac91aae2ad200bd7352e6e030412c80172e625cec044408faa4a10040e9952716f605aca76808f043102261128039011231c46248bdb181e045c62d4089844a03640448c5c81b331b462180cb9aae42ec2cf40c184b200e400b8ad92e6e2aec060973b15ad03066ab892b10f6167c06c401784b200e406096bd0846205c402892110e622f40658caf0072005c26480f708de436c0e883c70bce182c2da80f8802f549421d81d32a4e54b401c859f08de07ec1e385eb0c261d5400b821f011f023c14040f9843e02545c540f78b3e2fd41ff8bc081835cecb9b80c115a5022612c973717f630dc044961e81b35cc456240d3879206ca065d73101965cec62b40cb98b25cdc64981af030230d2060cc93035e2b540c08a80817759a4051c9d51372082c14740a1aa5a2e4a04fc5ad172502762d681f08133128cb0f40899792128c61b407d863a29ea038c53d12d501a61a4808c801b07040c0400b80160d540068027007201a42d68b3300fa0de4002406980e20d54006801f00d2002c01385e90072022203ec07100d2002c1aa800507ca00340138039003e026464e85ad164a0c7403e40998bd2022630588c710f60ffc591407d8b622c9459c8b2d087e17bca5b807b8d460fc2038c00510020dcc0028c9d06aa003401380710b5a16c4034800b007200144b68b2d013a1a54b378a7480e3001404e8355001a009c2f4860b117a201445d8921085a01a400580050072007c0358d570f8e0304a328a6c80d3002c1aa800d004e00e400f800500d22bd40388c9d15f501c665788c710f606d2034c06910020012034c00b06aa003401385e90072007c002806915ea3e4421f807115fa107c8c085ad06f22bea038c355001a002c01c806915ea3e4405a802680d3002c1aa800d0072257c034837315f901a60058355000a00340138039003e327404e8afb14d216b40a8400b86aa0014005800d07ca009c03d85b10b5a01a469197fd012a3182034c07b00e201a403e8005001a32741aa80270b5a007c00283e50bd2022420d83ff193e21c486380bb239626e2044c5ad0b6227049048825013e043a03dc07100d201f4080407180d201f41aa80050016064421a83e5001a009c2f48587003e02242d88c9d00f603e4bfe8071012a028c632407b8b5a17a400281272412209486390cb10e20ffc03d811c811301a403e8355000a002c0c88435001a007c22580270bd2161c4da95170c16070445e88c7219621ec1ff80891a4603e40384089936601ee1b08e9c80d301f40058355000a0f94006802700d216c42d6807b1a465ff404a8bd080f70d5400680270b5a00142c3801f193a022424a899280d301ec0058355001a007c2258027000a545c0d78d390132537403490e280f7002c1aa800d004e0014050807b1a4603e407b407b86aa003401380a10b5a01f40058587003e032c25d807b092a2654b0c898a8197036404490c91325028603e8355000a002c0c88435001a007c22583e5004e17a44da95170c1606bc45d80a129ba085c06680d304420d240b640a1932a07744c6407d800a0274005c355001a007c225800507ca009c065800b0142040c2d885ad00fa32745628acd063a52dc39b84ea80fb0d5400680270b5a16c400f800507ca17a42158c9d089607d4021930b0e6e01f4087c4eb18a1040e050800b019604061aa800d003e112c01385e92a2e182c0d781c1118e34e443d83ff186903c634a89c881430014a75800b81960d54006801f004e17a400281f50142040c1c88101001616b4078810f01462b52087c005193a2b12078c355001a009c2d685b1003e112c2f4800503ea10ac021930b0e6e01f40028c9d07ca3144b3980950159002e2f4860b118e21ec1ff800b159210a4062c2610d76056a005c5e90c1622f486588051176112ca8b81bd2ab603c4149842b199e04cc062930b0e72002a080c0a101960d54006801f000a009c0878c9d0b5a112c2f481272412040418f90c72e122b12093c9d501462702087c9b50486254c06089c482070d540068027003e032c05081030b5a00140fa813908563274087807d87fe206403e4103889617a4a8b860b0382231c43d83ff1876030455a40a181960d5400283e5001a009c00f842d02060d1c2288d7b024e16b4400813715b2256421480a0826f10b400283471af604041d689d4824f11441a3842d06aa007c225800507ca009c2f489b52a2e182c0d788bb117a419c75c946b024e06744ad4127836e4de2081c0cb06aa0034013801f000a040c2d68c9d100204ec08089d52c3226e2081c0cb06aa003400f844b004e00144da9517038220044a880c11375032e006800507ca040c05d810306aa003400f844b000a0f9401385e90b0e049c09e85b10b5a04fc20f8c9d03ea03645e881371532032c07a413f86aa0034013813d0206049c0028587193a022209ec103024e0d54006801f089600141f280270bd2182c463887b027a107c84281de827b22f445d834715262f341d7819c824f0d1c1aa800507ca00340138587085a35ec0938d35195e03641d68a98824f11442168347117622f4a35819d1539040e1aa800d003e112c00283e5004e17a42c381f502060de43df965d024e16c42d6808917a22a6420f967300860502093c44b044e17a4aad9517024e) (ReplayFast.packedGroup 6 0x42d4025824c809b107422085ed009a376a00dca7b00362a1a027c3c900e9006e04c841b088217b4113811b03ea006c1ff831d052621c47bb90c7124216d42d690b5049a06bc028805f009e045c3d887af0146219436480b280bf1efc02f95071501017e1138118803702642f6801b218e21c445d859f0c1632bc2da8aa700be2a240ec8ab8803702642f690b5035e006c43888bb0b3e182c65785b5154e017e2f6860d0a762a243728079061a1de455b401b954e42d40d785ed0882093404c841b023607d400d860b195e16d402f8f99009d017e4908051044e1ec43d7866700be219405183a101670d04931405f852a0a5c5c6401b88361104463887b2a9e5a2c2cf83c700be006a049c4410bda42d4049824c8147089c1d08865067e071204cc00b14fd005e19e80168127014429f889d00131fec4068008810b00440188049008901f658495f715fd01b6b5e8bae80cf4fd462a817f183d017e02f8aa707fe57e4548405fa98e2ae2026c60b117a432c40280a28093440c599404580162c4201fca6f161a440c59240318022299a00dc31b151601f46b38a80802333f4007c00f0062006c0078011172617ec0e98307247256046b8803f008a14f42ec91dd012e2f3a022c7550202292a01fc011001e00fc5c985fb03a648e4ac080390eaa006c3bc85eb0cde26dc3d7892b10f6167c4df401b801e006c018cd8d1725006e5ec8011001e2e4c18380b315aa019c62c400f8036004401f94ff2d5e09041fc852907ee064c6e285ff04b2574c867800f007a00c4b9985830f261d143a587910f0e5d4c19c91110092146c390401b807e004400580e100da006c5ec80850a7a2ec45e785ff009a2f1c22a827f2c62003c0cb80930926017c022404d819602ec5de401b807e03840268225084e030404c80c32a1e025c40b818b1092248400d81d108b60f7ca17952917f2039c2268293063e09e4432409981820134112803f0016034c4d6845507ce522c3e3832f2c8e02641fc823081a703042f4803f0022002c4d689bf0886032c4db81d108b60f7c114942f2c525cfc0cb82bf043a16c4aa040c1809a00fc07080b30186019c0c58c5880cf42e463f8c0d285e019a059c03f13090136036803f01c20044059895723ba09fc0cb8093092601140268220816701b456a8011001602cc8ee8ab31586032c55c80bb83a20f7ca948229021a044c1354085807e25ca036cb47007e17a403682252a3e021422a83e729161f1c197964700720fe44c28231013326dc04c899e810b17a4036951f044a00fc00580bb0c1a22f4463880510f626fc9fa826d010a274a05dd51f135901b600880bb07ce1f1cb23841700da0c4c56540bb81662b5424b8ac2816700fc4ab406d8bd216c46f8806d0c0d02ae693899c810b1084221808525ee3352051cfc70f55023e0ed8187043500feb9a803e80bf44bcb99804d84e2160a01fc03f2e72013401f825900be5ce401c8f27044a10945f88bbd05260c7401a886519820d7ca5b405f807e004417e9739157100fe008973b00be096417e8ad318de2f5c01c803f1002315a02fc2590072028c6ab8925011e0cf4224803900220bf405582252e62017a055c8011585028e047973118b1023e00882fd04b200e406583c9067a10f420f8ad5044a09cc5ec404dae6230d201fc225089217ac1e4808f022e069407c80b718161834082803f03dd00b6439859e802f0f24139401199fa005c27b802d002e01340088b92809b013412c8c6d181200e4b3480a317922efc20f832101a5028e0888c54805b013401689ce809b028c12c80b31726005c008d52703a6153c008818f01560132059c0390b5a31f2051c0a3002e13dc62c40a3805a002c0fc80a317265494ac0952d087600e40598b4301ed02ce23380b2814700b412c85ad0bd2119c01c96691e4e028c059c9a52c225c544dd40a3801607e45a19180805b035c00bccfd0182040c0168d8d04b2005c05185eb01662f245fd950f2a3e113440b853b0a7a24840cf8c508167025c5ea40a3823a317200bc10304b200e4211802d1b1a089406080171342264c4ea89c1089a0ffc149811710e620244dc833b08b632ea016c1030182028c12c8039017600b46368b9308aa17fc8be81af2cd202cc5df833d1aae47b418489248167543c0598816805b00e42118c5d17f62f24a95844d0526543c016881706760cf44908c370f5e074422d83df28d102ee12c80390206089406080171342260c05d89928147040c060841d172617a4087803901460474221809701962ea45df805b0642074422d83df10e233047808253124205ac29e810d1c3208745e8875504ca023208ecbdd21723042051c10f0072040c20e82250182005c4d082b713260ffc18e8293014621c443281d108b654a41ef884904ad043e08180c10016043c08e80971766032ca178bbe823b2f7463f843d285e312a087c0c1002e002c4ea89af019650bc4dc410381822a1a080c7790cdd03060608259220600e207cc443083a089445d88bd118e2484402887b1c3208e4840968b072e07a2060c0c101f2363456140f984b200e407c809f18f903e656d80d99c6632ba060c5ff21b6096401c80d90832119c00b80c11e6603de76284708183036407b8b9312b625442f5859f018221c42da89210aea255207bc5e90b5a030206cc43f0886)))) (q (q (ReplayFast.packedGroup 6 0xf4b2e8008807b0044573800901521f1c1f38df10e6e00f448e8e9c807b00240158dc5002211d4437803d00e2183201ec5eb00d500ae01e8b49007a01140548079001200ac21883e70f8e3e7ca408fe1169a2d0404294be8057002402b806d0b6a16b45c98d6300fa440c0158a9480fb440c54e406d80fa015e2f680090016262454781d719da02f422984d7065e0fec02b860b0c1a32bc076853b176a59741278bd880af22ec0e38081176d0116022803d80ae002400583e7007a10c47cf806d0f8e52047f0972b1f6e10a45cd8b6506c61ea45b980859aa22452036c05700222baa01ec05701520024008800b012601b42f6803d2a3e14f4a4287370d2a318201ec03d2cba2b6201ec4290f8e0f9c01e853d159a0214b39406d962629d4a879485100a1cdcb2e88bd0d2a031c306853d00d9024e1f3896d0f8e024c6b18077018a3a7439b8df101e103162f68915123a431c490886f27425ab46b594e30c1a039c0d78755028d024e4d784211726024cb2e8076812717b41f38093139203c4042d05b0e6e1d54042405780ae02a4004801100160f9c82d86950f8e1d5439b80c5086213d47cf869928ca10ec36580cd08521ea448a90c712421ebc5788ced16b903364ba897712ba25e421487a90526089c48b40c580ae002434a87c700160f9c35181a90cae1cdc82d87550152119c00881f508521ea448a891b123a24844528475018a2e4c6b180cd2a1e29cc06fcd6b15a9033621486950e6e1ea448e8475122a24841f3905b0eaa26b44b58d6b2d7a256a062c5ad0a9a41f4855902f277615c2015d4bf0056245202bc0a90012004400583e700ae16d406284311f3e1f1c34c8fe12e563edc5b08b5515ce2e3c4be842906ae0a4c1fa40c58022015c2da85ad00120f9c00587c71726358c3b186f7018a38fc86389212d5a35ac0d787550f361e7c34e87530e5a4b72062c00b1845030e56783832a3d015e02b800881532004004409d8bda03fc3054085968a1ea203ec5ed18f501b62428a7080bf05fc04e40558d46430201ec5ed0a6e1272004cb7d00122d1a018c5eb0061002604280090022017c57485ed0b0e106c01e89cf193e01f460494f918d900f6005805f00222ba4004803d0012004457494bf05fe25fa01ec5ed0b0e106c4d68c9f00fa02f4a7c8c2e8013017c004803d0022017c574822700da01542fc80a903fa53e46218119181102a62fc844103fa53e43a094b71a260c745f8405580be0044574806d1722161c02a85ed083601d410885b5297e1d0448a85252aba5f746008c3d0636427a03acc65297e16d43ef406d801630ac03a800b0b0e08442da8055184500f60c98e23250a00f4066868f039a058202fc009015213a406184410152002c02f8c6b185a1d0468994b7188a0c74a638c0a80bf089c0fa800b018a01b43df80df1812046402f40df8f7e531c3db85f1188503161168c2a8187004400580c5166902a6042801113a2030c5c9841b03ea037c5c88441044e32bc2a685ad117621a411b90370a2e1bb405486670131037e0368c6c81af012c43840c38022002c0618b3501a732bc57540c59622036459940c3917a432caee858f162103062f489bd0b62182a04cc6ad0d9a214c47a407d8646110464086bb083635b443894b70bda248464f8e1919e6063439292a680db036411640358dca09ba018c4431ac100260048b7c802f113c2258bfe80130024018806d0916005c4b9400980da00c42f6800901ce110412690c700690106a87896a802f00c400480170bda039c220824d104a431c438804109f601e2020c441083a01042384017802e01160088af8802f004401880090212011404c822500fa2c146e3843f002e2c6a04cc01100620024084804505ae0894582831d07fe330443981b9296d01f604c8873117a167c1ff807d195e2c1a04cc41d044a201418490b72d7a2c1c21f831d013252da059c1cb045100c600480e7002200c453985ed08820934863887101662a5a018c00901ce00c42f68441049a431c438810914f60ffc55340b39ada2522051d4bf157500260048b7c8107249441288bd0036182a004c0110012028c059848b15f2122c008808301c23cb43df848b012e2bc2059c00912fd028e00880b314e6028c54b85ed0836327c7cc8aa6814700440598a73152e028c56a40b380122522051c3230bda106c22091811ada21c486390b51242386406f8591172502661af8272801300245be40938b620312004c009010b2984036c01115d1019e1ef81d5043900fe20e83170b220832004c00918aa0024005803f00da208448f8568807f00fc2d685b5001203aa01fc009007e17b4005860b117a20140338009007e17b430588bd100a002c0368ac2807f0044005803e80cf2b140338bc880db019c036404ba18e248400dc2492d59002608d81f5010a006c025807901262d24001c41d088217b4b5e817f102e201408f8cc1218e000c45e90b5049a32bc192805100122132049d10317ba1efca7d950722522f6c2f88bbe80f3002c5d8404b8036012c8818b9080bf541c621404d8b3e000c4384017883a005a025c01b001630ac0fa800b009a16d42d68079009608fc2f6860d017a0cc429d841d023607d4611805f012a205c0f04079801630b403ad4fb185d017e86380030125012e22085ed117622f407c90c7100a) (q (ReplayFast.packedGroup 6 0x1d2062c0a500c2038a052c0090412002403080bd018a0292061c0610185031620f809e8187125458840a580120184b2e89a9161a126c29b4061807633f40304093887a02a2030c02d0f7e029420c806129f6541c5c9809f0012030c049409f8f7e44a43b48cf10dc2101ca608d81013e14ec34e852b10ed030e2f48419009e27842458938814b53ec5c987bf2b6659740b48009080e40442a085b1198901860168060813b001c5c9406199fa018203fd13500110186030807f01270024017407f80c200243df809300fe10642f6809d29f62e4c02795071485018603f841900c2027e1ba85e904121efcb2e95b3080e10ec29d976d230501861ba85e9012600ec10487bf00fe1064027809f092a01841048dc717e1027e3df807f2a0e0dd42f48419009e08244cc849b00f1027620c83cf1b7e0c5c1c08b928127001c03f84190f7e2e4c2f48f992b6644a4a83843b012600241c78f9d001217a401d91992e8602560be918081271efc89487692b6610ec67886e1080e53046c0853b0d3a14ac8c1407f805a01fa009c013001101fe0038b9300fe024cb2e81688127178c0048193086e09143df84072b6644a46788541198a1da413e85b11b0213e47c6874b059242bc1b3902e812303644e0407facba01fc040c007172632bc62a407facba16f2003c0070252002203ec009143a54844f140758016002451d406b86ea0022030d50714510166030896280ab41c4004401380b2060c102805500260c1202cc46b2b86100421b823d09ba11ca02ac5ff031e060c102920d01a901462f19726808f108c1aa825d10362dfc023404d86564412023c369030901068e581c1044e106402383c9067a0102024c5b30bd2182c463887b1a5605243448a6e8037107c00d402f807627b2016c02b00762832015c8010005007605e910317f5000e5be8003005e002200cc4410b62349c10182228007000c00c401b808a035c0644003803a14ec2208081083a002419a802d0036000c04a8189013a12bc04f8b908007006c0048213066a11042f68081000600ac0248c6d185e06642da860a809311042f682330ec6319c01385ad00b100ae03a8c6c804b02f48818c108007006c00e8081083a00f40fa811b004a0114001802b004e16b42d88c60805730ac2da8c228007020420e80450a76002419a802d007a07d408d800318c2032426a887110e6045418496fd2832411a012c0bd0006302200dc01d0a76002419a802d042601ac22080810036025402a86a3031200ac24884b109663604897874525e6055caa980ad035e1d5485a921f104a0c245b5401b8012084c19a801d0882020408d8cab003600946328c2f018602a44398d270b3e31bc6e98c46804b32ac00483350a76020420e8045004a308c06185b1049e30b2012c0c310e6032200dcc0d017a07d4026801b17e201246e98d271815006e05e804d088217b40fa8bef01860124b788dd3104a182c00d8c04803b1104040841d0bda08940fa811b2eca3ef430688bb117a231c8638805219621ec85a9087216e0b0c0288159004a029402482e300f24c2c00e88650e721f5c1ca8344809322f440290b71176431c85a90cb088210742f680a9261601242b6801c80931104054807e805b1104040841d0bda0f1cbae950b034900660048335001200bc004814b1646006404080090296084c01685e90bd6031c0139103162900b6004814b010200b404a80550312506425796fd117a1474305402d809202f45888027012216c42d68b2c8033158c004814b0102084c00c85e90bd6274401380931ba62c54061802d1641006604080090296084c16b806b00fa025402a81890922124c25884b31b0200643a2835101660f0c3aa80c515c210cc6bd40c586aa5bc413a861319c22c8203ec2d7083a030c655887308de11c45828b371622107411280c500fa205c48a88a3216d03161ac835b2921030e004880521965bf485b930b22924842054c423117a5bbc463409d813a0594a8b40939676039459c4091887e0162042c42b01e902060048335150a3aacba7407d889a0b92017c547066a00ba03cc4410bda089c20c976510ee183417188bd118e2024865887b2bba0d6caa7407188b253ca00bc441002d00f6154803c80030d54000402786aa009a00fc355003d01b60fa809080d7033c0a9403b83ea00ea02bc32b08ed011621f908480831114170402b883a053a008ce55261500260158041007a004457c85ed0012371454b80a913220f9c351869520b61cdc3aa930b122a2474863892110de07ac6b5860d174e2f6429d832f04ed010601e801115f217b4004802b1b8a2a5c0548041179e18341f387c7117a50f46f84041932214f45e7403d8056010401e800907ce0114400869520b61cdc3aa94851d3a245486389211ad6274c6e38d632f0d011600483e70056010401e8dc50d2a416c39b87552cba3a7448a892101bd0106022803d008202a42f68009005637141f380572a1e521440b873712421f1c3cd87551ad6597406140578152271c022c009015200f4020802b07ce1f1c6f887371d3a24744378d271726358c2f6891502460dc44c24041808200240158dc515050106054803d0bda00240158dc507ce1f1c6f887371d3a2474437860d0a7a255a01ec011001200ac6e280a9007a299c34a873701e6247423a8040807b) (ReplayFast.packedGroup 6 0x2e4c21280d900ba018c0d58a4d00b60c840088871190214ec29e89210d6e0bb452a40638236001c5c98a4d0196290a02ec11b000e2e4c52784190642025202ac0010026014e016893e80673634019403f800601b40008039084a00fc001802d000e02945c9803d0bd2014c021843f00aa016c190801110e221cc43d8c81296e460456a88050e761cfc1128cc1199e05ec0b8835f017204ac090886505321af447087c91192215413d84a50b82162c02e4055800600b44c2405380021f1c02a40438006316201fc03f00fe029201fc0010072000c0168007172603646364011887e026a000c02d00022c140008011005d00a60018028804f31fc013401793ea34ac58640118022000400b8043007e11340048375025200f4001806306660f9c1cc87c700a629cc58d8b111aae1d7c4928a4b100a0c24667812d2095018e53980271645010e000896a807f00241ba803f0085009e22685e9064249742f78ddb016a21cc3ab875b0b123784a9886c7004d00fe06988bb117a231c490887b1aae497401f8399163500fe01f8a6f03462c5a021c3750bd2251c4b68caf01b2019445e89631aae10cc0ce896480230004008802e807f2c3406c8b248023005c22685eb002200040048437007e178c0c9805100860c8492e94b70ba621c439b853b1242160482687b10b9a0d72021cdc5164500fe004837500122ccc65788c710f64974a468b22805301b44ff40178002000c59b40118002000c008806d125d0046000800312e21134006807f12d900360048375000625c421b8caf0b5a036445e8d1112c6432c3af819107ca52344b294b90282259a000c001051200040b380170002003405f8ced105624a42f6844b0f621b1c0778e170cce20941138757136a05242c48857004e279a006c001017e02740a4893e8003005c0048375000200340209619154e2fc4245839917f10036000800906ea005c0068227089633b4412800906ea03bc70b875b0eae20ac49485ed0f621b1c4da858910ae009c24a8755218e22ec64d8010804f432c4028ccf2616009cab6401195960a94561400d99da431c45d8c9b19da2094865800315aa00340088c64800300241ba80170bda000c00080bd129a2694b0c801b13320c241ef8399133600fc7ee401b8bda020a000c001002e0074004801b00120dd4225961903ea158c2f680290856010c9858737135a34144db4029929e10cc03a401b86ea58644ab89b700360e644df401d8006261200bc001003a0a2405e85e30bda000c0048dc503260dd421b8017048a034401480412c3201143068bf101660c14033808d2ea9011621285ed117622f4490804b21961ec43d782610f521d6c3ab83b68083000c5ae4029801210dc2f18193048a03441ba85ed00062694b0c899907be02cc1828067011a018c4ce80290b6234f200ec09d003a00240208ced01de431c45d8c9b017e385c3aa8009000600ec01b8a55092a036c5264041803a002400fc03b127d00760008003003a37141cc8036803b000401d801d02d204bc05f401d807610dc22585ed00a202dc00f8ced01de003441490c71c2e586442588bb193600741908c9f0b3204c41f68419010e0bd200ec43700a203440c98c35003a313a00fc01f004a010420f844b008a012c2d88871212211c2020c43700a203440c985e30d46149420f84650f52011429d873700961604438855919aa0c1404683c7043a01bcae24025ac3210dc02880d1032626cc1ef80b3060a019c0468063018200a445d401f886e014406885870006271400f89b11af6014c05680691955007e21b805101a2064c001807900820e0c4dd801d81660c140468066801b000c24a8c58800302bc000800d017a007c01280771552122c00e807b0012069c51881750f8e3e1203dc375085e0cccb0c87d917e501de05e807706ea0024320910313b901de05e805f00b1009600180251559003600080af19da26d4412800d01020062013c0b90c76133a00cc00318d9003686585ad0b6e009c1ba800901da52fc4ef4001815e000405e89a122062532000c0af00ee0034000895903ea00241ba961913720f7c1cc89c10036006429295dd010a01ec4e4400d815e01dc006800900010036227822706ea32bc00685ad117622f4463955b2a2e02c428b811510f606f43ad875705de03648b2812512a20e644a940778bda000c03b89d512b6002c219802703ae32bc8e588bd033a26ea057c0c5000e2e4c05780811812036405e4081800e2e4cb0c8ced018626d486380090b5a21c445d8c4324ba0e6404040af800602bc05e80d9182102be00180af136903160038b93018a03240008009291a031a000c007172600ec000894101b224da064c0bd01b22682063c9cf000e2e4c65785ad1176045477789be818b001c5c98003017e27544d2800901b232bc2d6844b086e26c445e95170322432c0e089bb020e329c0a089c4818700ec0be89b4817f00ec052c00314bd027e20c805a80eb02fc4a84061889e17b411385ad0a9a3444aad851726fe1d6c074809880b302f406c8aa88007018403a8f99014a107c02c800b2cba0014001809e814b018405e805900165974002800306ea57e41bc80811176431c0528ced16450296bc2896680b3018402c80759a6200e202cc02d1f32018403a8061017a031405283750186016449b40758076))) (q (q (ReplayFast.packedGroup 6 0x55b465e891510d2029c04c401580260024000801d002a136c021401580120004001848b2bfe2cda009c011001e16c401f8425001a2a0c351800900020cac007800d2bfe150497c86b70f5624540258a72802300b40098011004e00642f580230c1622ec45e8921100a383c0128017002a000c6ab808b2a1e24e2012c5eb0c1622f44028e0f118e21ec45d8921001a000c01e8309212601f40398374804700540098011003217ac30588bb1242009c0068d5713c205240118a6c8033004c0088027004a0064013800d000600ec4f5402580260044013802502ce000c6958d351492024c5294025801a109400189eb157e2b240f383750049009e013800f1a6a22f4402818521960c243bd930b0e6e0d7c0238fb2804f009c00785e9001a182c45d89211aae2a02013c00f0bd20024006800100062afc30588bb118e248443d859f09b6022200cc0170066059a00bc00100620dd2008c01102f20002008c0190bd600a4008860b042a17ac30588bd100a383c865800d084a000449d807d04c24c2c1ba873f02b6096400b4011805200640138019005200dc00685eb084a004c2b189e304c2182c45e90cb0f521cfc39d803917260044a968a6e805301040008009053a00642f5800d08b20f7c01484430656182c376851711761d54362970d00e25cb418a8a670216015a014c01300320f7c00080090bd6003430588bb06565c3453781d109de023a00cc03f008a00d4024837517260064a96848b005101260018de4806b000c4a289c5006a34ac0504045807e01060078d35117a0f7c1848fdc807f00340018a8a807b24ec2cf8938807300340008259009100de006802712a500d60018945026a25c2019c0030bd234ac4a29521144900c6193842f091e34d2013c419001a00c41e789da804b003400082590006256c54e80fd14f100660068003159227145e695210002000c12c8b288027001c5c985e90c16006400984430152003406c8a86802700040068007172617a430588bd0032009c00488bb1242355c8658025002610bc19391010145009e0038b9300760152012c0071726036462a401981b2006200ac00f02cd004e00083db00110036001806d001900462f5860b11762484863822727425ab4a718d6b01d206c433386a7029900360098005140a00340098001000600dc07d400d8026059c0068013002a004401284430bd6000416f8a1f0646426cbee8c810bde21c439f873b0d721d6c49088871a2a1ec2012c0130002293419784828047096400040158006297c009c013000200240118ae880270034113800f0bd2000401e82df0026113cb0c8025002a4aac64397650c1a009c333875701d222ec86396ad037a164c43486ad0d9a23b43f3829b083e219200ac025002a003c009801b21965864004800105be14ec03086e5188657742f181931ae609bc8764027801e113c2f4800105be01143064025802a0024000800f0026586426d8c34802b0024008c0110001004e0018b96802310dc1158c750dca0cac14e8459098e013414280dd29820b52006c02d126208ac0008009001e0a7401184db002200940198443002a258cae789650ebe292c195800d0a7605bc009896c802b00940008009001e136c008829d086e04a40019619006a01446b98027134e0cac1f2874f195635ec00a955308020d2cae38cf8806b003c0129619000208ac004802309b6004401980352b9e26da01ac01b219617a44d7841f0f561ea42d68162806726a44b395cf2c3226ca012c0010012136c008800f00460a741158003136225c44e295cf088226ec8e581c11056545c411832b125216b429d816f051e004e01a8d448023004400080090046003c00980cb004a009c4b280010012003c009841906aa0044012843703260a7416f801b21960ee43d587a906361adc39b83bd05a9009e004843700a203440c985e300020a7422c80b303ee019c195964c804b00cc0074013802200040048023001e024401289668023003c2f480010012008c14e8437000625c421280d913aa178c6e2819300a22714068804f065626ec22c80b303ee5934033400f801200ac1ba4001800601b400880010006004c01f973106ea001c0078a328027004400980270511004e02980590082004400080390512004c5fc8443019602a45f88c9b01763002009c01300222a9a020c01100810166000802d00a6004c00880390006266c4a68935134a110c0658999017602a405540538026004400080390006016401f973106ea003c4ee9103146100fe00980110002000c01f811b06ea003c0298a34807f00b401f405980260004008803900b2017c6044013800601b40008013002228ba029c003001e285c4ee8097145500fe008806b12690046001806d141a0044013d48d0011004601f844d00a6017402d801102ce009c4f3405d949a016e029811b007e11342f58001007200f4004837516fa0c8404f97dd190217bc438873b0e7e1d6c49084e30f61014e0088053005600241ba803f089a17ac000803900b6017406580631a9218342d8853b00ca378436289b708b607440599615032e389c12f406592a202ec4aa40638152252202ec02b137d016e015800906ea000401c803381b2273a008c001002200cc5c9843108aa00e40098c8900ab036452d40118002004c02a811b007e11342f58039000e) (ReplayFast.packedGroup 3 0x1c4d64011800e003453f4007805a00540098011000200ec0038b930b62005c00c8a550d46007450f80970efa293435b86e50f8e06b200ec03b00020cac00e8a4d085e0e64880961f14850076000848b2bfe00ba00cc013003d005e01d800d13cd005605f80138012000426d8013002a005c008800f0b6216b4000800906560064065848b1bc21b14aff800116662c6c59583df01661a1c6e14019801200040098015002e0cacaff800f1e162c8c1ef801b07625b0a00bc0090002136c008800f0b62271c0048001065600440098015044a003c2f482df0d4626fc2218de108ca5bc43d786c50a76199c2c4871d0d6e)) (q (ReplayFast.packedGroup 2 0x1c00580050002003419580090006003c2199619003644045404009800e002c01080008007001c000800b0866000c01f832b220220940108af1000e0014007802b001600042688003239626ec2458c3a800f00b4001806d0012001c51d40098002002426d80110012004c0038001183e122caff8b108027) (ReplayFast.packedGroup 1 0x2a28b95000209640038005001e002c000843300060cac0048011001a44044928250801b00440068a728023)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42158 : (runProg 6 (evenMask 217) (s42158,get4 s42158 0) p42158).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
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
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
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
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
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
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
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
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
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
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h38 h46 h56 h62 h64 h80 h84 h102 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u17 := (R (R (R (R Z4277 u20 20) u38 38) u84 84) u102 102)
  have u81 := (R (R (R (R Z4278 u20 20) u38 38) u84 84) u102 102)
  have u33 := (R (R (R (R Z4279 u20 20) u38 38) u84 84) u102 102)
  have u97 := (R (R (R (R Z4280 u20 20) u38 38) u84 84) u102 102)
  have good : Claims4 f s42158 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3390,(R (R Z7465 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z575,(R (R Z4937 u20 20) u84 84),Z575,Z575⟩,⟨(R u93 Z1489 93),(R (R Z5542 u38 38) u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2424 109),(R Z6422 u108 108),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R Z164 u20 20),Z3633,(R Z7740 u64 64),(R Z164 u20 20)⟩,⟨(R (R Z960 u17 17) u20 20),(R (R Z5076 u20 20) u84 84),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R Z1657 u80 80),Z5962,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2615 113),Z6580,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z331,Z3848,Z331,Z331⟩,⟨Z1180,Z5224,Z1180,Z1180⟩,⟨Z1867,Z6106,Z1867,Z1867⟩,⟨(R u120 Z2874 120),(R Z6849 u108 108),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z483,(R (R Z4792 u20 20) u84 84),Z483,Z483⟩,⟨Z1352,(R (R Z5367 u20 20) u84 84),Z1352,Z1352⟩,⟨(R Z2185 u108 108),Z6284,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3051,(R (R Z7199 u16 16) u80 80),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3458,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u1 Z38 1)⟩,⟨(R (R Z617 u80 80) u108 108),Z4959,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1505 29),Z5607,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6460,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3691,(R Z7798 u108 108),(R Z193 u84 84)⟩,⟨(R u93 Z1077 93),Z5103,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1763 u97 97) u102 102),Z5998,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u124 Z2668 124),Z6624,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z357,Z3880,Z357,Z357⟩,⟨Z1209,Z5257,Z1209,Z1209⟩,⟨(R u103 Z2015 103),(R Z6144 u108 108),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u120 Z2891 120),(R (R Z6935 u16 16) u80 80),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z505,Z4819,Z505,Z505⟩,⟨Z1376,(R (R Z5411 u20 20) u84 84),Z1376,Z1376⟩,⟨(R Z2236 u108 108),(R (R (R Z6321 u16 16) u80 80) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7318,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3506,(R Z7611 u64 64),(R u65 Z70 65)⟩,⟨(R Z720 u80 80),Z4992,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1556 29),Z5671,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2530 49),Z6500,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z259,Z3761,Z259,Z259⟩,⟨Z1127,Z5138,Z1127,Z1127⟩,⟨Z1819,Z6034,Z1819,Z1819⟩,⟨(R u120 Z2773 120),Z6692,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z386,Z4744,Z386,Z386⟩,⟨(R u29 Z1261 29),(R (R Z5315 u20 20) u84 84),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u120 (R u103 Z2062 103) 120),Z6186,(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u62 Z2965 62),(R Z7015 u64 64),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z531,Z4852,Z531,Z531⟩,⟨Z1409,Z5448,Z1409,Z1409⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),Z6350,(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨(R u124 Z3297 124),(R (R Z7421 u16 16) u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3582,(R Z7666 u64 64),(R u65 Z116 65)⟩,⟨(R (R Z905 u17 17) u20 20),Z5036,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R u93 Z1594 93),(R (R Z5754 u38 38) u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2577 49),Z6546,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z297 u102 102),Z3810,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1149,(R (R Z5195 u20 20) u84 84),Z1149,Z1149⟩,⟨Z1835,Z6068,Z1835,Z1835⟩,⟨(R u120 (R u103 Z2821 103) 120),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4770,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1321,(R (R Z5342 u20 20) u84 84),Z1321,Z1321⟩,⟨(R Z2133 u97 97),Z6228,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R Z3021 u60 60),(R Z7106 u64 64),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z555,Z4909,Z555,Z555⟩,⟨Z1451,Z5509,Z1451,Z1451⟩,⟨(R u109 Z2356 109),Z6388,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3333,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3403,(R (R (R Z7469 u16 16) u80 80) u108 108),(R u1 Z12 1)⟩,⟨Z585,(R (R Z4941 u20 20) u84 84),Z585,Z585⟩,⟨(R u93 Z1493 93),(R (R Z5552 u38 38) u102 102),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2457 u16 16) u46 46),Z6432,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩⟩,⟨⟨Z172,Z3641,(R (R Z7753 u64 64) u108 108),Z172⟩,⟨(R (R Z984 u81 81) u84 84),(R (R Z5082 u20 20) u84 84),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R (R Z1734 u33 33) u38 38),(R (R Z5972 u16 16) u80 80),(R (R Z1734 u33 33) u38 38),(R (R Z1734 u33 33) u38 38)⟩,⟨Z2628,Z6592,Z2628,Z2628⟩⟩,⟨⟨(R u103 Z336 103),Z3854,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1190,Z5229,Z1190,Z1190⟩,⟨Z1871,Z6116,Z1871,Z1871⟩,⟨(R u120 Z2879 120),(R Z6863 u108 108),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z491,Z4800,Z491,Z491⟩,⟨Z1356,(R (R Z5375 u20 20) u84 84),Z1356,Z1356⟩,⟨Z2192,(R (R Z6298 u16 16) u80 80),Z2192,Z2192⟩,⟨(R u124 Z3083 124),(R Z7231 u108 108),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3464,(R Z7530 u64 64),(R u1 Z42 1)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4967,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5616,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2511 113),(R Z6468 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3719,(R Z7816 u64 64),(R u1 Z207 1)⟩,⟨Z1095,Z5108,Z1095,Z1095⟩,⟨(R (R Z1787 u33 33) u39 39),Z6006,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u49 Z2687 49),(R Z6636 u108 108),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z365,Z3885,Z365,Z365⟩,⟨Z1230,Z5267,Z1230,Z1230⟩,⟨(R u103 Z2021 103),Z6154,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u49 Z2908 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z509,Z4827,Z509,Z509⟩,⟨Z1383,Z5424,Z1383,Z1383⟩,⟨(R Z2240 u108 108),(R (R Z6328 u16 16) u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),Z7371,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3536,(R Z7636 u108 108),(R u1 Z89 1)⟩,⟨(R Z746 u16 16),Z5001,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1566 29),Z5687,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2550 113),(R Z6508 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3765,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1133,Z5147,Z1133,Z1133⟩,⟨Z1823,(R (R Z6044 u16 16) u80 80),Z1823,Z1823⟩,⟨Z2805,Z6719,Z2805,Z2805⟩⟩,⟨⟨Z398,(R (R Z4752 u20 20) u84 84),Z398,Z398⟩,⟨(R u93 Z1286 93),(R (R Z5320 u20 20) u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u120 Z2075 120),Z6194,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z2982,(R (R Z7069 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨Z539,Z4861,Z539,Z539⟩,⟨Z1414,Z5457,Z1414,Z1414⟩,⟨(R u109 Z2316 109),Z6358,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3317,(R (R Z7425 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3594,(R Z7670 u108 108),(R u65 Z126 65)⟩,⟨Z927,Z5058,Z927,Z927⟩,⟨Z1617,Z5778,Z1617,Z1617⟩,⟨(R u49 Z2587 49),Z6556,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z302,Z3816,Z302,Z302⟩,⟨Z1155,(R (R (R (R Z5199 u20 20) u38 38) u84 84) u102 102),Z1155,Z1155⟩,⟨Z1845,(R Z6076 u108 108),Z1845,Z1845⟩,⟨Z2828,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2828,Z2828⟩⟩,⟨⟨Z455,Z4774,Z455,Z455⟩,⟨Z1328,(R (R Z5347 u20 20) u84 84),Z1328,Z1328⟩,⟨Z2150,Z6242,Z2150,Z2150⟩,⟨(R u124 Z3026 124),(R Z7117 u64 64),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z559,Z4915,Z559,Z559⟩,⟨(R Z1460 u84 84),Z5515,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2383 45),Z6396,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3351,(R (R Z7447 u16 16) u80 80),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3427,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R u65 Z21 65)⟩,⟨Z594,(R (R Z4946 u20 20) u84 84),Z594,Z594⟩,⟨(R u93 Z1497 93),Z5571,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6440,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z180,Z3647,(R Z7769 u108 108),Z180⟩,⟨Z1042,Z5090,Z1042,Z1042⟩,⟨Z1752,Z5980,Z1752,Z1752⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6604 u108 108),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z343,Z3866,Z343,Z343⟩,⟨Z1196,(R (R Z5238 u38 38) u102 102),Z1196,Z1196⟩,⟨(R u103 Z2004 103),Z6126,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u120 Z2883 120),(R Z6880 u64 64),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z497,(R (R Z4804 u38 38) u102 102),Z497,Z497⟩,⟨Z1360,(R (R (R (R Z5383 u20 20) u38 38) u84 84) u102 102),Z1360,Z1360⟩,⟨Z2199,(R (R Z6306 u16 16) u80 80),Z2199,Z2199⟩,⟨(R u124 Z3091 124),(R (R Z7295 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3489,Z7570,(R u65 Z62 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4972,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1529 93),Z5642,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2522,Z6478,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z232 65),Z3733,(R Z7847 u64 64),(R u65 Z232 65)⟩,⟨Z1107,Z5117,Z1107,Z1107⟩,⟨(R u103 Z1797 103),Z6016,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2714 113),(R Z6648 u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4735 u20 20) u84 84),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u120 Z1237 120),Z5276,(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨(R u103 Z2025 103),Z6170,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u113 Z2934 113),Z6971,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z513,Z4837,Z513,Z513⟩,⟨Z1395,(R (R Z5434 u38 38) u102 102),Z1395,Z1395⟩,⟨Z2247,(R (R Z6336 u16 16) u80 80),Z2247,Z2247⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7403 u16 16) u80 80),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3547,(R Z7651 u64 64),(R u1 Z99 1)⟩,⟨Z768,Z5006,Z768,Z768⟩,⟨(R u93 Z1580 93),Z5710,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2554 113),Z6524,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z281,Z3773,Z281,Z281⟩,⟨Z1140,(R (R Z5158 u38 38) u102 102),Z1140,Z1140⟩,⟨Z1827,Z6052,Z1827,Z1827⟩,⟨(R (R Z2812 u39 39) u56 56),(R (R Z6749 u16 16) u80 80),(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩⟩,⟨⟨(R Z403 u80 80),Z4756,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u93 Z1299 93),(R (R Z5328 u20 20) u84 84),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2096 45),Z6202,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2992,(R (R (R Z7075 u16 16) u80 80) u108 108),Z2992,Z2992⟩⟩,⟨⟨Z544,(R (R Z4870 u38 38) u102 102),Z544,Z544⟩,⟨(R (R Z1437 u20 20) u60 60),Z5466,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2320 109),Z6366,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3321,(R (R Z7429 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3614,(R Z7686 u64 64),(R u65 Z130 65)⟩,⟨(R (R Z931 u81 81) u84 84),Z5063,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5842,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2591 49),Z6564,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z314,Z3822,Z314,Z314⟩,⟨Z1165,(R (R Z5207 u20 20) u84 84),Z1165,Z1165⟩,⟨Z1851,Z6086,Z1851,Z1851⟩,⟨(R u103 Z2832 103),(R Z6817 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z465,Z4783,Z465,Z465⟩,⟨Z1341,(R (R (R (R Z5354 u20 20) u38 38) u84 84) u102 102),Z1341,Z1341⟩,⟨(R Z2159 u46 46),Z6256,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 Z3031 124),(R Z7151 u64 64),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z563,Z4923,Z563,Z563⟩,⟨(R u29 Z1474 29),(R (R Z5523 u38 38) u102 102),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2395 45),Z6404,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3357,(R (R (R Z7454 u16 16) u80 80) u108 108),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3452,(R (R (R Z7482 u16 16) u64 64) u80 80),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z613 u80 80) u108 108),Z4953,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1501 29),Z5592,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2492 49),Z6452,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z189,Z3665,(R Z7790 u64 64),Z189⟩,⟨(R u29 Z1057 29),Z5095,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R Z1759 u97 97) u102 102),Z5990,(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨(R u120 Z2660 120),Z6614,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z347,Z3875,Z347,Z347⟩,⟨Z1200,Z5248,Z1200,Z1200⟩,⟨(R u103 Z2009 103),Z6136,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u120 Z2887 120),(R (R Z6902 u16 16) u80 80),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z501,Z4814,Z501,Z501⟩,⟨Z1365,(R (R Z5397 u20 20) u84 84),Z1365,Z1365⟩,⟨Z2229,(R (R Z6314 u16 16) u80 80),Z2229,Z2229⟩,⟨(R u124 Z3100 124),(R (R (R Z7300 u16 16) u80 80) u108 108),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3498,(R Z7596 u64 64),(R u65 Z66 65)⟩,⟨(R (R Z695 u16 16) u46 46),Z4981,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R Z1552 u126 126),Z5657,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2526 49),(R Z6492 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z249,Z3756,Z249,Z249⟩,⟨Z1116,(R (R Z5129 u38 38) u102 102),Z1116,Z1116⟩,⟨(R u103 Z1809 103),Z6024,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u62 Z2743 62),Z6660,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z380,Z4739,Z380,Z380⟩,⟨(R Z1248 u84 84),Z5297,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u103 Z2029 103),Z6178,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u62 Z2952 62),Z6978,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z522,Z4842,Z522,Z522⟩,⟨Z1405,Z5443,Z1405,Z1405⟩,⟨Z2260,(R (R Z6344 u16 16) u80 80),Z2260,Z2260⟩,⟨Z3260,(R (R Z7411 u16 16) u80 80),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3566,Z7661,(R u1 Z103 1)⟩,⟨(R Z774 u80 80),Z5020,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1590 93),(R (R Z5724 u38 38) u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2558 113),Z6538,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z290,Z3795,Z290,Z290⟩,⟨Z1145,Z5177,Z1145,Z1145⟩,⟨Z1831,Z6060,Z1831,Z1831⟩,⟨(R u120 Z2817 120),(R (R Z6781 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4761,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1310,(R (R Z5333 u20 20) u84 84),Z1310,Z1310⟩,⟨(R u109 Z2116 109),Z6212,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3012,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3012,Z3012⟩⟩,⟨⟨Z548,Z4904,Z548,Z548⟩,⟨(R u124 Z1443 124),(R (R Z5480 u38 38) u102 102),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2324 109),Z6378,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3326,(R (R (R Z7433 u16 16) u64 64) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z148,Z3618,(R Z7711 u64 64),Z148⟩,⟨Z936,Z5072,Z936,Z936⟩,⟨(R Z1653 u80 80),Z5954,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2605 113),Z6572,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3830,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1172,(R (R Z5213 u38 38) u102 102),Z1172,Z1172⟩,⟨Z1860,Z6094,Z1860,Z1860⟩,⟨(R u120 Z2869 120),(R Z6828 u64 64),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z475,(R (R Z4787 u20 20) u84 84),Z475,Z475⟩,⟨Z1347,(R (R Z5362 u20 20) u84 84),Z1347,Z1347⟩,⟨Z2180,(R Z6268 u108 108),Z2180,Z2180⟩,⟨(R u124 Z3035 124),(R (R Z7193 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z568,(R (R Z4928 u38 38) u102 102),Z568,Z568⟩,⟨(R u93 Z1485 93),(R (R Z5533 u38 38) u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2420 109),Z6414,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3378,(R (R (R Z7461 u16 16) u80 80) u108 108),Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3395,(R (R Z7466 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z579,(R (R Z4938 u20 20) u84 84),Z579,Z579⟩,⟨(R u93 Z1490 93),Z5544,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2435,(R Z6424 u108 108),Z2435,Z2435⟩⟩,⟨⟨(R Z165 u20 20),Z3635,(R Z7741 u108 108),(R Z165 u20 20)⟩,⟨Z979,(R (R Z5078 u20 20) u84 84),Z979,Z979⟩,⟨(R Z1658 u80 80),Z5964,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2616 113),Z6584,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3850,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1181,Z5225,Z1181,Z1181⟩,⟨(R Z1868 u108 108),(R (R Z6110 u16 16) u80 80),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u120 Z2875 120),(R Z6855 u64 64),(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨Z486,(R (R Z4793 u20 20) u84 84),Z486,Z486⟩,⟨Z1353,(R (R Z5368 u20 20) u84 84),Z1353,Z1353⟩,⟨(R Z2186 u108 108),Z6288,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3079 124),(R (R Z7200 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3460,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u1 Z39 1)⟩,⟨Z618,Z4960,Z618,Z618⟩,⟨(R u29 Z1506 29),(R (R Z5608 u38 38) u102 102),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2506 113),Z6462,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z194,Z3703,(R Z7799 u108 108),Z194⟩,⟨(R u93 Z1082 93),Z5104,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1765,Z6000,Z1765,Z1765⟩,⟨(R u124 (R u120 Z2671 120) 124),(R Z6626 u64 64),(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨Z359,Z3881,Z359,Z359⟩,⟨Z1215,(R (R Z5259 u38 38) u102 102),Z1215,Z1215⟩,⟨(R u103 Z2016 103),Z6146,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u120 Z2892 120),(R (R Z6938 u16 16) u80 80),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z506,Z4820,Z506,Z506⟩,⟨Z1380,Z5418,Z1380,Z1380⟩,⟨(R Z2237 u108 108),(R (R (R Z6322 u16 16) u80 80) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7324,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3519,(R Z7614 u108 108),(R u65 Z71 65)⟩,⟨(R Z721 u80 80),(R (R Z4993 u38 38) u102 102),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1557 29),(R (R Z5673 u38 38) u102 102),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2531 49),Z6502,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z261,Z3762,Z261,Z261⟩,⟨Z1128,(R (R Z5139 u38 38) u102 102),Z1128,Z1128⟩,⟨Z1820,Z6036,Z1820,Z1820⟩,⟨(R (R Z2785 u102 102) u126 126),Z6696,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z391,Z4745,Z391,Z391⟩,⟨(R u29 Z1266 29),(R (R Z5316 u20 20) u84 84),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u103 Z2063 103),Z6188,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R Z2970 u60 60),(R (R Z7021 u64 64) u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z535,Z4853,Z535,Z535⟩,⟨Z1410,Z5453,Z1410,Z1410⟩,⟨(R u109 Z2313 109),Z6352,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u120 Z3299 120),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3585,(R Z7667 u108 108),(R u65 Z117 65)⟩,⟨(R (R Z906 u17 17) u20 20),Z5041,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u93 Z1595 93),(R (R Z5755 u38 38) u102 102),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2578 49),Z6548,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z298 u102 102),Z3811,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1151,(R (R Z5196 u20 20) u84 84),Z1151,Z1151⟩,⟨Z1836,Z6070,Z1836,Z1836⟩,⟨(R u120 Z2822 120),(R (R Z6787 u16 16) u80 80),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4771,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1322,(R (R (R (R Z5343 u20 20) u38 38) u84 84) u102 102),Z1322,Z1322⟩,⟨Z2136,(R (R Z6236 u16 16) u80 80),Z2136,Z2136⟩,⟨(R Z3022 u60 60),Z7107,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z556,Z4910,Z556,Z556⟩,⟨(R u124 Z1452 124),Z5510,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2362 109),Z6390,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3337,(R (R Z7444 u16 16) u80 80),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3417,(R (R (R Z7470 u16 16) u80 80) u108 108),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z588 u16 16),(R (R Z4942 u20 20) u84 84),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1494 93),(R (R Z5553 u38 38) u102 102),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z6434,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z174,Z3642,(R Z7762 u64 64),Z174⟩,⟨(R (R Z985 u81 81) u84 84),(R (R Z5087 u20 20) u84 84),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R (R Z1735 u33 33) u38 38),Z5974,(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6596,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z340,Z3855,Z340,Z340⟩,⟨Z1191,Z5234,Z1191,Z1191⟩,⟨(R (R (R Z1894 u33 33) u38 38) u39 39),Z6118,(R (R (R Z1894 u33 33) u38 38) u39 39),(R (R (R Z1894 u33 33) u38 38) u39 39)⟩,⟨(R u120 Z2880 120),(R Z6865 u108 108),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z492,Z4801,Z492,Z492⟩,⟨Z1357,(R (R Z5376 u20 20) u84 84),Z1357,Z1357⟩,⟨Z2193,(R (R Z6300 u16 16) u80 80),Z2193,Z2193⟩,⟨(R u124 Z3085 124),(R Z7256 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3465,(R Z7538 u64 64),(R u1 Z43 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4968,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5618 u38 38) u102 102),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2512 113),Z6470,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3722,(R (R Z7822 u64 64) u108 108),(R u65 Z221 65)⟩,⟨Z1098,Z5109,Z1098,Z1098⟩,⟨(R (R Z1788 u33 33) u39 39),Z6008,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u49 Z2688 49),(R Z6638 u108 108),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z366,Z3886,Z366,Z366⟩,⟨(R u120 Z1231 120),(R (R Z5268 u38 38) u102 102),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u103 Z2022 103),Z6156,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2921 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z510,Z4828,Z510,Z510⟩,⟨Z1388,Z5425,Z1388,Z1388⟩,⟨Z2241,(R (R Z6330 u16 16) u80 80),Z2241,Z2241⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R Z7376 u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3540,(R Z7642 u64 64),(R u1 Z90 1)⟩,⟨(R Z747 u16 16),Z5002,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1567 29),Z5692,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2551 113),Z6516,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3767,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1134,(R (R Z5148 u38 38) u102 102),Z1134,Z1134⟩,⟨Z1824,Z6046,Z1824,Z1824⟩,⟨(R (R Z2808 u39 39) u56 56),(R Z6730 u64 64),(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩,⟨⟨(R Z400 u80 80),Z4753,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u93 Z1287 93),(R (R Z5321 u20 20) u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2083,Z6196,Z2083,Z2083⟩,⟨(R u124 Z2986 124),(R (R Z7070 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z541,Z4862,Z541,Z541⟩,⟨Z1416,Z5458,Z1416,Z1416⟩,⟨(R u109 Z2317 109),Z6360,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3318,(R (R Z7426 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3595,(R Z7671 u108 108),(R u65 Z127 65)⟩,⟨Z928,Z5059,Z928,Z928⟩,⟨(R Z1627 u16 16),(R (R Z5796 u38 38) u102 102),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2588 49),Z6558,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z303,Z3818,Z303,Z303⟩,⟨Z1158,(R (R Z5201 u20 20) u84 84),Z1158,Z1158⟩,⟨Z1847,Z6078,Z1847,Z1847⟩,⟨(R u103 Z2829 103),(R Z6805 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z459,(R (R Z4775 u38 38) u102 102),Z459,Z459⟩,⟨Z1330,(R (R Z5351 u20 20) u84 84),Z1330,Z1330⟩,⟨Z2151,Z6246,Z2151,Z2151⟩,⟨(R u124 Z3028 124),(R Z7121 u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z560,Z4920,Z560,Z560⟩,⟨(R u29 Z1468 29),Z5520,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2385 45),(R Z6398 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3352,(R (R Z7451 u16 16) u80 80),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3430,(R (R Z7477 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z599,(R (R Z4947 u20 20) u84 84),Z599,Z599⟩,⟨(R u93 Z1498 93),Z5576,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6442,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z182,Z3649,(R Z7775 u64 64),Z182⟩,⟨(R u29 Z1044 29),Z5091,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1753,Z5984,Z1753,Z1753⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6606,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u103 Z344 103),Z3868,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1197,Z5240,Z1197,Z1197⟩,⟨(R u103 Z2006 103),Z6130,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u120 Z2884 120),(R Z6882 u64 64),(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨Z498,Z4806,Z498,Z498⟩,⟨Z1362,(R (R (R (R Z5384 u20 20) u38 38) u84 84) u102 102),Z1362,Z1362⟩,⟨Z2205,(R (R Z6308 u16 16) u80 80),Z2205,Z2205⟩,⟨(R u124 Z3093 124),(R (R Z7296 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3491,(R Z7571 u108 108),(R u65 Z63 65)⟩,⟨Z671,Z4973,Z671,Z671⟩,⟨(R u93 Z1531 93),Z5653,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2523 49),Z6480,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3735,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1108,(R (R Z5118 u38 38) u102 102),Z1108,Z1108⟩,⟨(R u103 Z1798 103),Z6018,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2720 113),(R (R Z6652 u64 64) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4736,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u120 Z1242 120),(R (R Z5278 u38 38) u102 102),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u103 Z2026 103),Z6172,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u113 Z2939 113),Z6972,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z515,Z4838,Z515,Z515⟩,⟨Z1396,Z5436,Z1396,Z1396⟩,⟨Z2249,(R (R Z6340 u16 16) u80 80),Z2249,Z2249⟩,⟨(R Z3237 u61 61),(R (R (R Z7404 u16 16) u80 80) u108 108),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3555,(R Z7653 u108 108),(R u1 Z100 1)⟩,⟨(R Z771 u80 80),Z5011,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1581 93),Z5716,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2555 113),Z6528,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z284,Z3774,Z284,Z284⟩,⟨Z1142,(R (R Z5159 u38 38) u102 102),Z1142,Z1142⟩,⟨Z1828,Z6054,Z1828,Z1828⟩,⟨(R Z2813 u39 39),(R Z6763 u64 64),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R Z404 u80 80),Z4757,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1304 u81 81),(R (R Z5329 u20 20) u84 84),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R Z2107 u33 33),(R Z6206 u108 108),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R Z2997 u126 126),(R (R Z7076 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z545,(R (R Z4875 u38 38) u102 102),Z545,Z545⟩,⟨(R (R Z1439 u20 20) u60 60),Z5472,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2321 109),Z6368,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3323,(R (R Z7430 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z139,Z3615,(R Z7687 u64 64),Z139⟩,⟨(R (R Z932 u81 81) u84 84),(R (R Z5064 u38 38) u102 102),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5906,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2602 113),(R Z6566 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z317,Z3823,Z317,Z317⟩,⟨Z1167,Z5208,Z1167,Z1167⟩,⟨Z1854,Z6088,Z1854,Z1854⟩,⟨(R u103 Z2833 103),Z6818,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z466,(R (R Z4784 u20 20) u84 84),Z466,Z466⟩,⟨Z1343,(R (R Z5356 u20 20) u84 84),Z1343,Z1343⟩,⟨Z2170,Z6258,Z2170,Z2170⟩,⟨(R u124 Z3032 124),(R (R Z7157 u64 64) u108 108),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z564,Z4925,Z564,Z564⟩,⟨(R u29 Z1477 29),Z5525,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2398 45),Z6408,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3359,(R (R Z7455 u16 16) u80 80),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3454,(R (R Z7484 u16 16) u80 80),Z35⟩,⟨(R (R Z614 u80 80) u108 108),Z4954,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1502 29),Z5597,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2495 49),Z6454,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3668,(R Z7793 u64 64),(R Z190 u84 84)⟩,⟨(R Z1065 u17 17),Z5096,(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨(R (R Z1760 u97 97) u102 102),Z5992,(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨(R u124 Z2662 124),Z6616,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z353,Z3876,Z353,Z353⟩,⟨Z1201,(R (R Z5249 u38 38) u102 102),Z1201,Z1201⟩,⟨(R u103 Z2010 103),Z6138,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u120 Z2888 120),(R (R Z6932 u16 16) u80 80),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨Z502,Z4815,Z502,Z502⟩,⟨Z1368,(R (R Z5402 u20 20) u84 84),Z1368,Z1368⟩,⟨Z2230,(R (R Z6316 u16 16) u80 80),Z2230,Z2230⟩,⟨(R u124 (R Z3101 u108 108) 124),(R (R Z7305 u16 16) u80 80),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3500,(R Z7604 u64 64),(R u65 Z67 65)⟩,⟨Z714,(R (R Z4982 u38 38) u102 102),Z714,Z714⟩,⟨Z1553,Z5662,Z1553,Z1553⟩,⟨(R u49 Z2527 49),Z6494,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z250,Z3758,Z250,Z250⟩,⟨Z1119,Z5131,Z1119,Z1119⟩,⟨(R u103 Z1810 103),(R Z6026 u64 64),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u62 Z2752 62),Z6664,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z382,Z4740,Z382,Z382⟩,⟨Z1254,Z5302,Z1254,Z1254⟩,⟨Z2030,Z6180,Z2030,Z2030⟩,⟨(R u62 Z2953 62),Z6979,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z524,Z4848,Z524,Z524⟩,⟨Z1406,Z5444,Z1406,Z1406⟩,⟨(R Z2266 u60 60),(R (R (R Z6345 u16 16) u64 64) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3261,(R (R Z7415 u16 16) u80 80),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3574,Z7663,(R u1 Z104 1)⟩,⟨Z776,(R (R Z5022 u38 38) u102 102),Z776,Z776⟩,⟨(R u93 Z1591 93),Z5732,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2574,Z6540,Z2574,Z2574⟩⟩,⟨⟨Z294,Z3797,Z294,Z294⟩,⟨Z1146,Z5182,Z1146,Z1146⟩,⟨Z1832,Z6062,Z1832,Z1832⟩,⟨(R u120 Z2818 120),(R (R Z6783 u16 16) u80 80),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u1 Z414 1),Z4767,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1311,(R (R Z5334 u20 20) u84 84),Z1311,Z1311⟩,⟨(R u109 Z2121 109),Z6216,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3016,Z7095,Z3016,Z3016⟩⟩,⟨⟨Z550,(R (R Z4905 u20 20) u84 84),Z550,Z550⟩,⟨Z1445,Z5488,Z1445,Z1445⟩,⟨(R u109 Z2325 109),Z6380,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3327,(R (R Z7436 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z159,Z3619,(R Z7714 u108 108),Z159⟩,⟨Z955,(R (R Z5073 u20 20) u84 84),Z955,Z955⟩,⟨Z1654,Z5956,Z1654,Z1654⟩,⟨(R u113 Z2612 113),(R Z6574 u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z328,Z3843,Z328,Z328⟩,⟨Z1175,Z5215,Z1175,Z1175⟩,⟨Z1863,Z6096,Z1863,Z1863⟩,⟨(R u120 Z2871 120),(R Z6832 u108 108),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z476,(R (R Z4788 u20 20) u84 84),Z476,Z476⟩,⟨Z1348,(R (R Z5363 u20 20) u84 84),Z1348,Z1348⟩,⟨Z2182,Z6276,Z2182,Z2182⟩,⟨Z3038,(R (R Z7194 u16 16) u80 80),Z3038,Z3038⟩⟩,⟨⟨Z569,Z4930,Z569,Z569⟩,⟨(R u93 Z1486 93),Z5535,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2421 109),Z6416,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3382,(R (R Z7462 u16 16) u80 80),Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3397,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u1 Z8 1)⟩,⟨Z580,(R (R Z4939 u20 20) u84 84),Z580,Z580⟩,⟨(R u93 Z1491 93),Z5545,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2440,Z6426,Z2440,Z2440⟩⟩,⟨⟨(R Z166 u20 20),Z3637,(R Z7747 u64 64),(R Z166 u20 20)⟩,⟨Z980,(R (R (R (R Z5079 u20 20) u38 38) u84 84) u102 102),Z980,Z980⟩,⟨Z1712,Z5968,Z1712,Z1712⟩,⟨(R u113 Z2617 113),Z6586,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z334,Z3852,Z334,Z334⟩,⟨Z1182,(R (R Z5226 u38 38) u102 102),Z1182,Z1182⟩,⟨(R Z1869 u108 108),(R (R Z6112 u16 16) u80 80),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u120 Z2877 120),(R Z6856 u108 108),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z488,(R (R Z4798 u20 20) u84 84),Z488,Z488⟩,⟨Z1354,(R (R Z5372 u20 20) u84 84),Z1354,Z1354⟩,⟨(R Z2188 u108 108),(R (R Z6294 u16 16) u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3080 124),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3462,(R Z7505 u108 108),(R u1 Z40 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4965,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5610,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2507 113),Z6464,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3710,(R Z7801 u108 108),(R u1 Z195 1)⟩,⟨(R u93 Z1083 93),Z5105,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1785,(R Z6002 u108 108),Z1785,Z1785⟩,⟨Z2681,(R Z6630 u108 108),Z2681,Z2681⟩⟩,⟨⟨Z360,Z3882,Z360,Z360⟩,⟨(R (R Z1224 u20 20) u56 56),Z5261,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u103 Z2019 103),Z6148,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u49 Z2895 49),(R (R (R Z6939 u16 16) u80 80) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z507,Z4825,Z507,Z507⟩,⟨Z1381,Z5419,Z1381,Z1381⟩,⟨(R Z2238 u108 108),(R (R (R Z6324 u16 16) u80 80) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7342 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨Z87,Z3527,(R (R Z7617 u64 64) u108 108),Z87⟩,⟨Z722,Z4995,Z722,Z722⟩,⟨(R u29 Z1564 29),(R (R Z5674 u38 38) u102 102),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2532 49),Z6504,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z264,Z3763,Z264,Z264⟩,⟨Z1131,Z5141,Z1131,Z1131⟩,⟨Z1821,Z6038,Z1821,Z1821⟩,⟨Z2787,(R Z6708 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z392,Z4750,Z392,Z392⟩,⟨(R Z1278 u17 17),(R (R Z5317 u20 20) u84 84),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R u120 (R u103 Z2064 103) 120),Z6190,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨(R u124 Z2975 124),(R (R Z7038 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z536,Z4858,Z536,Z536⟩,⟨Z1411,Z5454,Z1411,Z1411⟩,⟨(R u109 Z2314 109),Z6354,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 (R u120 Z3307 120) 124),(R (R Z7423 u16 16) u80 80),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3589,(R Z7668 u108 108),(R u65 Z118 65)⟩,⟨(R (R Z907 u17 17) u20 20),Z5046,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨Z1604,(R (R Z5760 u38 38) u102 102),Z1604,Z1604⟩,⟨(R u49 Z2579 49),Z6552,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z299 u102 102),Z3813,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1152,(R (R Z5197 u20 20) u84 84),Z1152,Z1152⟩,⟨Z1837,Z6072,Z1837,Z1837⟩,⟨(R u120 (R u103 Z2823 103) 120),(R (R Z6789 u16 16) u80 80),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4772,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1323,(R (R Z5345 u20 20) u84 84),Z1323,Z1323⟩,⟨Z2139,Z6238,Z2139,Z2139⟩,⟨(R Z3023 u60 60),Z7110,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z557,Z4911,Z557,Z557⟩,⟨(R u124 Z1455 124),Z5511,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R (R Z2381 u102 102) u126 126),Z6392,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3339,(R (R Z7445 u16 16) u80 80),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3422,(R (R (R Z7471 u16 16) u80 80) u108 108),(R u65 Z19 65)⟩,⟨(R Z590 u16 16),(R (R (R (R Z4943 u20 20) u38 38) u84 84) u102 102),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1495 93),(R (R Z5558 u38 38) u102 102),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6436,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z176,Z3644,(R Z7765 u64 64),Z176⟩,⟨(R (R Z986 u81 81) u84 84),Z5088,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R Z1736 u33 33),Z5976,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z6600 u64 64),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u103 Z341 103),Z3857,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1193,Z5236,Z1193,Z1193⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6120,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u120 Z2881 120),(R (R Z6868 u64 64) u108 108),(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨Z495,Z4802,Z495,Z495⟩,⟨Z1358,(R (R Z5377 u20 20) u84 84),Z1358,Z1358⟩,⟨Z2197,(R (R Z6302 u16 16) u80 80),Z2197,Z2197⟩,⟨(R u124 Z3087 124),(R (R Z7277 u64 64) u108 108),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3467,(R Z7550 u108 108),(R u1 Z44 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4969,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1527 93),(R (R Z5619 u38 38) u102 102),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2515 113),Z6472,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3726,(R (R Z7826 u64 64) u108 108),(R u65 Z226 65)⟩,⟨Z1099,Z5114,Z1099,Z1099⟩,⟨(R Z1789 u33 33),Z6012,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2693 49),(R Z6640 u108 108),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z369,Z4733,Z369,Z369⟩,⟨Z1235,Z5270,Z1235,Z1235⟩,⟨(R u103 Z2023 103),Z6160,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u113 Z2927 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z511,(R (R Z4829 u38 38) u102 102),Z511,Z511⟩,⟨Z1391,Z5430,Z1391,Z1391⟩,⟨Z2243,(R (R Z6332 u16 16) u80 80),Z2243,Z2243⟩,⟨Z3211,(R (R Z7382 u64 64) u108 108),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3545,Z7644,(R u1 Z91 1)⟩,⟨(R Z748 u16 16),(R (R Z5003 u38 38) u102 102),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1568 29),Z5697,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2552 113),Z6518,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z275,Z3769,Z275,Z275⟩,⟨Z1135,Z5150,Z1135,Z1135⟩,⟨Z1825,Z6048,Z1825,Z1825⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z6733 u16 16) u80 80),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R Z401 u80 80),Z4754,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1292 93),(R (R Z5326 u20 20) u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2084 45),Z6198,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2987 124),(R (R Z7072 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z542,Z4867,Z542,Z542⟩,⟨Z1419,Z5463,Z1419,Z1419⟩,⟨(R u109 Z2318 109),Z6362,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3319,(R (R (R Z7427 u16 16) u80 80) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3596,(R (R Z7672 u64 64) u108 108),(R u65 Z128 65)⟩,⟨Z929,Z5061,Z929,Z929⟩,⟨(R Z1628 u64 64),(R (R Z5801 u38 38) u102 102),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2589 49),Z6560,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z306,Z3820,Z306,Z306⟩,⟨Z1160,(R (R Z5202 u20 20) u84 84),Z1160,Z1160⟩,⟨Z1848,Z6080,Z1848,Z1848⟩,⟨(R u103 Z2830 103),Z6806,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z460,Z4777,Z460,Z460⟩,⟨Z1335,(R (R Z5352 u20 20) u84 84),Z1335,Z1335⟩,⟨Z2152,Z6248,Z2152,Z2152⟩,⟨(R u124 Z3029 124),(R Z7136 u64 64),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z561,(R (R Z4921 u20 20) u84 84),Z561,Z561⟩,⟨(R u29 Z1470 29),Z5521,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2386 45),Z6401,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3353,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3434,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z25 65)⟩,⟨Z605,(R (R Z4951 u20 20) u84 84),Z605,Z605⟩,⟨(R u93 Z1499 93),(R (R Z5589 u38 38) u102 102),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6444,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z185,Z3651,(R Z7776 u108 108),Z185⟩,⟨(R u29 Z1050 29),Z5092,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1754,Z5986,Z1754,Z1754⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6608,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u103 Z345 103),Z3873,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1198,Z5246,Z1198,Z1198⟩,⟨(R u103 Z2007 103),Z6132,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u120 Z2885 120),(R (R Z6886 u16 16) u80 80),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z499,Z4812,Z499,Z499⟩,⟨Z1363,(R (R (R (R Z5385 u20 20) u38 38) u84 84) u102 102),Z1363,Z1363⟩,⟨Z2209,(R (R Z6310 u16 16) u80 80),Z2209,Z2209⟩,⟨(R u124 Z3096 124),(R (R Z7298 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3495,(R Z7577 u64 64),(R u65 Z64 65)⟩,⟨(R Z692 u16 16),Z4978,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1532 93),(R (R Z5654 u38 38) u102 102),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2524 49),Z6484,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z244,Z3739,Z244,Z244⟩,⟨Z1111,Z5127,Z1111,Z1111⟩,⟨Z1800,Z6020,Z1800,Z1800⟩,⟨Z2731,Z6656,Z2731,Z2731⟩⟩,⟨⟨(R Z378 u16 16),Z4737,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u120 Z1243 120),(R (R Z5279 u38 38) u102 102),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u103 Z2027 103),(R (R Z6174 u16 16) u80 80),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2942,(R Z6975 u108 108),Z2942,Z2942⟩⟩,⟨⟨Z518,Z4839,Z518,Z518⟩,⟨Z1400,Z5437,Z1400,Z1400⟩,⟨Z2253,(R (R Z6341 u16 16) u80 80),Z2253,Z2253⟩,⟨Z3258,(R (R Z7409 u16 16) u80 80),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3559,(R Z7659 u64 64),(R u1 Z101 1)⟩,⟨(R Z772 u80 80),(R (R Z5012 u38 38) u102 102),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1582 93),(R (R Z5718 u38 38) u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2556 113),Z6534,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z285,Z3793,Z285,Z285⟩,⟨Z1143,(R (R Z5164 u38 38) u102 102),Z1143,Z1143⟩,⟨Z1829,Z6056,Z1829,Z1829⟩,⟨(R u120 Z2815 120),(R Z6778 u64 64),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z405 u80 80),Z4758,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1307,(R (R Z5330 u20 20) u84 84),Z1307,Z1307⟩,⟨(R u109 Z2110 109),(R Z6208 u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2999,(R (R Z7078 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z546,Z4888,Z546,Z546⟩,⟨Z1440,(R (R Z5474 u38 38) u102 102),Z1440,Z1440⟩,⟨(R u109 Z2322 109),(R Z6374 u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3324,(R (R Z7431 u16 16) u80 80),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z141,Z3616,(R Z7690 u108 108),Z141⟩,⟨(R (R Z933 u81 81) u84 84),Z5066,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5938,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2603 113),(R Z6568 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z321,Z3824,Z321,Z321⟩,⟨Z1169,Z5211,Z1169,Z1169⟩,⟨Z1856,Z6090,Z1856,Z1856⟩,⟨(R u120 Z2867 120),Z6821,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z471,(R (R Z4785 u20 20) u84 84),Z471,Z471⟩,⟨Z1344,(R (R Z5357 u20 20) u84 84),Z1344,Z1344⟩,⟨Z2171,Z6260,Z2171,Z2171⟩,⟨(R u124 Z3033 124),(R (R Z7173 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z565,Z4926,Z565,Z565⟩,⟨(R (R u29 Z1483 29) u61 61),Z5526,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6410,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3373,(R (R Z7459 u16 16) u80 80),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3455,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u1 Z36 1)⟩,⟨(R Z615 u108 108),Z4955,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 Z1503 29),Z5598,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2496 49),Z6456,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3689,(R Z7795 u64 64),(R Z191 u84 84)⟩,⟨(R u93 Z1070 93),Z5101,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1761 u97 97) u102 102),Z5994,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6618,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z354,Z3878,Z354,Z354⟩,⟨Z1203,Z5251,Z1203,Z1203⟩,⟨(R u103 Z2012 103),Z6140,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u120 Z2889 120),(R (R Z6933 u16 16) u80 80),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z503,Z4816,Z503,Z503⟩,⟨Z1369,(R (R Z5403 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2232,(R (R Z6318 u16 16) u80 80),Z2232,Z2232⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3501,(R Z7605 u108 108),(R u65 Z68 65)⟩,⟨(R Z718 u80 80),Z4990,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1554 29),(R (R Z5663 u38 38) u102 102),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2528 49),Z6496,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z255,Z3759,Z255,Z255⟩,⟨Z1122,Z5132,Z1122,Z1122⟩,⟨(R Z1815 u97 97),(R Z6028 u64 64),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R (R Z2757 u38 38) u56 56),Z6676,(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨Z383,Z4741,Z383,Z383⟩,⟨(R u29 Z1255 29),(R (R Z5313 u20 20) u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2048,Z6182,Z2048,Z2048⟩,⟨(R u62 Z2963 62),(R Z6981 u64 64),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z525,Z4849,Z525,Z525⟩,⟨Z1407,(R (R Z5445 u38 38) u102 102),Z1407,Z1407⟩,⟨(R u45 Z2302 45),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3263,(R (R (R Z7416 u16 16) u80 80) u108 108),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z113,Z3575,Z7664,Z113⟩,⟨Z883,(R (R Z5023 u38 38) u102 102),Z883,Z883⟩,⟨(R u93 Z1592 93),Z5737,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2575,(R Z6542 u108 108),Z2575,Z2575⟩⟩,⟨⟨(R Z295 u102 102),Z3799,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1147,(R (R Z5193 u20 20) u84 84),Z1147,Z1147⟩,⟨Z1833,Z6064,Z1833,Z1833⟩,⟨(R u120 (R u103 Z2819 103) 120),(R (R Z6784 u16 16) u80 80),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4768 u20 20) u84 84),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1316,(R (R Z5339 u20 20) u84 84),Z1316,Z1316⟩,⟨(R u109 Z2122 109),Z6218,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3017,Z7099,Z3017,Z3017⟩⟩,⟨⟨Z551,Z4907,Z551,Z551⟩,⟨(R u124 Z1446 124),Z5493,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2326 109),Z6384,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3328,(R (R (R Z7437 u16 16) u80 80) u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3620,(R (R Z7717 u64 64) u108 108),(R Z162 u20 20)⟩,⟨(R (R Z957 u17 17) u20 20),(R (R Z5074 u20 20) u84 84),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R Z1655 u80 80),Z5958,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2613 113),(R Z6576 u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z329,Z3845,Z329,Z329⟩,⟨Z1177,Z5221,Z1177,Z1177⟩,⟨(R Z1865 u108 108),(R Z6098 u64 64),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u120 Z2872 120),(R Z6841 u108 108),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z477,(R (R Z4789 u20 20) u84 84),Z477,Z477⟩,⟨Z1349,(R (R (R (R Z5364 u20 20) u38 38) u84 84) u102 102),Z1349,Z1349⟩,⟨(R Z2183 u108 108),Z6278,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3043,(R (R (R Z7195 u16 16) u80 80) u108 108),Z3043,Z3043⟩⟩,⟨⟨Z573,Z4931,Z573,Z573⟩,⟨(R u93 Z1487 93),Z5536,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6418,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3384,(R (R Z7463 u16 16) u80 80),Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3399,(R (R (R Z7468 u16 16) u80 80) u108 108),(R u1 Z9 1)⟩,⟨Z581,(R (R Z4940 u20 20) u84 84),Z581,Z581⟩,⟨(R u93 Z1492 93),Z5550,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2456 u46 46) u64 64),Z6428,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩⟩,⟨⟨(R Z167 u20 20),Z3639,(R Z7748 u108 108),(R Z167 u20 20)⟩,⟨(R (R Z983 u81 81) u84 84),(R (R Z5081 u20 20) u84 84),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R (R Z1733 u33 33) u38 38),(R (R Z5970 u16 16) u80 80),(R (R Z1733 u33 33) u38 38),(R (R Z1733 u33 33) u38 38)⟩,⟨Z2626,Z6588,Z2626,Z2626⟩⟩,⟨⟨(R u103 Z335 103),Z3853,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1186,Z5228,Z1186,Z1186⟩,⟨(R Z1870 u108 108),Z6114,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u120 Z2878 120),(R Z6862 u64 64),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z489,Z4799,Z489,Z489⟩,⟨Z1355,(R (R (R (R Z5373 u20 20) u38 38) u84 84) u102 102),Z1355,Z1355⟩,⟨Z2189,(R (R Z6296 u16 16) u80 80),Z2189,Z2189⟩,⟨(R u124 Z3082 124),Z7230,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3463,(R Z7511 u64 64),(R u1 Z41 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4966,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1508 29),Z5611,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2508 113),(R Z6466 u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3716,(R (R Z7802 u64 64) u108 108),(R u1 Z201 1)⟩,⟨(R Z1091 u81 81),(R (R Z5106 u38 38) u102 102),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R (R Z1786 u33 33) u39 39),(R Z6004 u108 108),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u49 Z2682 49),(R Z6632 u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z363,Z3883,Z363,Z363⟩,⟨Z1229,Z5262,Z1229,Z1229⟩,⟨(R u103 Z2020 103),Z6152,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u49 Z2902 49),(R (R Z6940 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z508,Z4826,Z508,Z508⟩,⟨Z1382,(R (R Z5422 u38 38) u102 102),Z1382,Z1382⟩,⟨(R Z2239 u108 108),(R (R Z6326 u16 16) u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7370 u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨Z88,Z3531,Z7633,Z88⟩,⟨Z724,Z4996,Z724,Z724⟩,⟨(R u29 Z1565 29),(R (R Z5679 u38 38) u102 102),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2549 113),(R Z6506 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z268,Z3764,Z268,Z268⟩,⟨Z1132,Z5142,Z1132,Z1132⟩,⟨Z1822,(R (R Z6042 u16 16) u80 80),Z1822,Z1822⟩,⟨Z2802,(R (R Z6716 u16 16) u80 80),Z2802,Z2802⟩⟩,⟨⟨Z395,Z4751,Z395,Z395⟩,⟨(R u93 Z1281 93),(R (R (R (R Z5318 u20 20) u38 38) u84 84) u102 102),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u120 (R u103 Z2066 103) 120),Z6192,(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨(R u124 Z2976 124),(R (R Z7053 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z537,(R (R Z4859 u38 38) u102 102),Z537,Z537⟩,⟨Z1413,(R (R Z5455 u38 38) u102 102),Z1413,Z1413⟩,⟨(R u109 Z2315 109),Z6356,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 (R u120 Z3308 120) 124),(R (R Z7424 u16 16) u80 80),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3591,(R Z7669 u108 108),(R u65 Z125 65)⟩,⟨Z926,(R (R Z5057 u20 20) u84 84),Z926,Z926⟩,⟨Z1606,Z5773,Z1606,Z1606⟩,⟨(R u49 Z2586 49),Z6554,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z300,Z3814,Z300,Z300⟩,⟨Z1154,(R (R Z5198 u20 20) u84 84),Z1154,Z1154⟩,⟨Z1838,(R Z6074 u108 108),Z1838,Z1838⟩,⟨(R u103 Z2827 103),(R (R Z6791 u16 16) u80 80),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u65 Z447 65),Z4773,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1327,(R (R Z5346 u20 20) u84 84),Z1327,Z1327⟩,⟨Z2146,Z6240,Z2146,Z2146⟩,⟨(R Z3024 u60 60),(R Z7111 u108 108),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z558,(R (R Z4912 u38 38) u102 102),Z558,Z558⟩,⟨(R u124 Z1458 124),(R (R Z5512 u38 38) u102 102),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2382,Z6394,Z2382,Z2382⟩,⟨Z3340,(R (R (R Z7446 u16 16) u80 80) u108 108),Z3340,Z3340⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3424,(R (R (R Z7472 u16 16) u80 80) u108 108),(R u65 Z20 65)⟩,⟨Z593,(R (R Z4945 u20 20) u84 84),Z593,Z593⟩,⟨(R u93 Z1496 93),Z5566,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6438,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z178,Z3645,(R Z7767 u64 64),Z178⟩,⟨(R Z988 u81 81),Z5089,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z1737 u33 33) u38 38),Z5978,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6602 u108 108),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u103 Z342 103),Z3861,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1195,Z5237,Z1195,Z1195⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6122,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u120 Z2882 120),(R Z6877 u64 64),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z496,Z4803,Z496,Z496⟩,⟨Z1359,(R (R Z5381 u20 20) u84 84),Z1359,Z1359⟩,⟨Z2198,(R (R Z6304 u16 16) u80 80),Z2198,Z2198⟩,⟨(R u124 Z3089 124),(R Z7291 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3488,(R (R Z7551 u64 64) u108 108),(R u1 Z45 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4970 u38 38) u102 102),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1528 93),(R (R Z5624 u38 38) u102 102),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6476,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3729,(R (R Z7831 u64 64) u108 108),(R u65 Z227 65)⟩,⟨Z1105,Z5116,Z1105,Z1105⟩,⟨(R u103 Z1796 103),Z6014,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2708 113),(R Z6644 u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z372,Z4734,Z372,Z372⟩,⟨(R u120 Z1236 120),Z5271,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u103 Z2024 103),Z6162,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u113 Z2933 113),Z6959,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z512,Z4831,Z512,Z512⟩,⟨Z1394,Z5432,Z1394,Z1394⟩,⟨Z2246,(R (R Z6334 u16 16) u80 80),Z2246,Z2246⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7399 u16 16) u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3546,(R Z7645 u108 108),(R u1 Z92 1)⟩,⟨Z767,Z5005,Z767,Z767⟩,⟨(R u29 Z1569 29),(R (R Z5708 u38 38) u102 102),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2553 113),Z6520,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z276,Z3771,Z276,Z276⟩,⟨Z1137,Z5156,Z1137,Z1137⟩,⟨Z1826,Z6050,Z1826,Z1826⟩,⟨(R (R Z2811 u39 39) u56 56),(R Z6747 u64 64),(R (R Z2811 u39 39) u56 56),(R (R Z2811 u39 39) u56 56)⟩⟩,⟨⟨Z402,Z4755,Z402,Z402⟩,⟨(R u93 Z1293 93),(R (R Z5327 u20 20) u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2090 45),Z6200,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u124 Z2988 124),(R (R Z7074 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z543,(R (R Z4869 u38 38) u102 102),Z543,Z543⟩,⟨Z1425,(R (R Z5464 u38 38) u102 102),Z1425,Z1425⟩,⟨(R u109 Z2319 109),Z6364,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3320,(R (R Z7428 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3613,(R Z7684 u64 64),(R u65 Z129 65)⟩,⟨(R (R Z930 u81 81) u84 84),Z5062,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5806 u38 38) u102 102),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2590 49),Z6562,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z308,Z3821,Z308,Z308⟩,⟨Z1164,(R (R Z5203 u20 20) u84 84),Z1164,Z1164⟩,⟨Z1850,Z6084,Z1850,Z1850⟩,⟨Z2831,(R Z6811 u108 108),Z2831,Z2831⟩⟩,⟨⟨Z463,Z4778,Z463,Z463⟩,⟨Z1336,(R (R Z5353 u20 20) u84 84),Z1336,Z1336⟩,⟨Z2156,Z6254,Z2156,Z2156⟩,⟨(R u124 Z3030 124),(R Z7145 u108 108),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z562,Z4922,Z562,Z562⟩,⟨(R u29 Z1473 29),Z5522,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2394 45),Z6402,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3355,(R (R Z7453 u16 16) u80 80),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3451,(R (R Z7481 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z612 u80 80),Z4952,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1500,Z5591,Z1500,Z1500⟩,⟨(R u49 Z2490 49),(R Z6446 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3661,(R (R Z7781 u64 64) u108 108),(R Z188 u84 84)⟩,⟨(R u29 Z1051 29),(R (R Z5093 u38 38) u102 102),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1758,Z5988,Z1758,Z1758⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6612,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨(R u103 Z346 103),Z3874,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1199,Z5247,Z1199,Z1199⟩,⟨(R u103 Z2008 103),Z6134,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u120 Z2886 120),(R Z6900 u64 64),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z500,Z4813,Z500,Z500⟩,⟨Z1364,(R (R (R (R Z5389 u20 20) u38 38) u84 84) u102 102),Z1364,Z1364⟩,⟨Z2212,(R (R Z6312 u16 16) u80 80),Z2212,Z2212⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z7299 u16 16) u80 80),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3496,(R Z7581 u108 108),(R u65 Z65 65)⟩,⟨(R (R Z694 u16 16) u46 46),Z4980,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1534 93),Z5656,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2525 49),Z6488,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z247,Z3741,Z247,Z247⟩,⟨Z1114,Z5128,Z1114,Z1114⟩,⟨(R u103 Z1808 103),Z6022,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2734,Z6658,Z2734,Z2734⟩⟩,⟨⟨(R Z379 u16 16),Z4738,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u120 Z1247 120),(R (R Z5284 u38 38) u102 102),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u103 Z2028 103),(R (R Z6176 u16 16) u80 80),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2946,Z6976,Z2946,Z2946⟩⟩,⟨⟨Z519,(R (R Z4840 u38 38) u102 102),Z519,Z519⟩,⟨Z1403,Z5442,Z1403,Z1403⟩,⟨Z2255,(R (R Z6342 u16 16) u80 80),Z2255,Z2255⟩,⟨Z3259,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3560,(R Z7660 u108 108),(R u1 Z102 1)⟩,⟨(R Z773 u80 80),Z5014,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1583 93),(R (R Z5719 u38 38) u102 102),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2557 113),Z6536,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z287,Z3794,Z287,Z287⟩,⟨Z1144,Z5172,Z1144,Z1144⟩,⟨Z1830,Z6058,Z1830,Z1830⟩,⟨(R u120 (R u103 Z2816 103) 120),(R (R Z6780 u16 16) u80 80),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨Z406,(R (R Z4759 u38 38) u102 102),Z406,Z406⟩,⟨Z1309,(R (R (R (R Z5331 u20 20) u38 38) u84 84) u102 102),Z1309,Z1309⟩,⟨(R u109 Z2115 109),Z6210,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3011,(R (R Z7080 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨Z547,Z4893,Z547,Z547⟩,⟨Z1442,(R (R Z5475 u38 38) u102 102),Z1442,Z1442⟩,⟨(R u109 Z2323 109),(R Z6376 u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3325,(R (R Z7432 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z146,Z3617,(R Z7705 u108 108),Z146⟩,⟨(R Z934 u81 81),Z5067,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1650,Z5946,Z1650,Z1650⟩,⟨(R u113 Z2604 113),Z6570,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3825,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1170,Z5212,Z1170,Z1170⟩,⟨Z1857,Z6092,Z1857,Z1857⟩,⟨(R u120 Z2868 120),(R Z6822 u108 108),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z472,(R (R Z4786 u20 20) u84 84),Z472,Z472⟩,⟨Z1345,(R (R Z5358 u20 20) u84 84),Z1345,Z1345⟩,⟨Z2179,Z6262,Z2179,Z2179⟩,⟨(R u124 Z3034 124),(R (R Z7191 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z567,Z4927,Z567,Z567⟩,⟨(R u93 Z1484 93),Z5531,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6412,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3375,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3456,(R (R Z7486 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R (R Z616 u80 80) u108 108),(R (R Z4957 u38 38) u102 102),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5599 u38 38) u102 102),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2499 49),Z6458,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3690,(R Z7797 u108 108),(R Z192 u84 84)⟩,⟨(R u93 Z1076 93),Z5102,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1762 u97 97),Z5996,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u120 Z2666 120),Z6620,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z356,Z3879,Z356,Z356⟩,⟨Z1204,Z5252,Z1204,Z1204⟩,⟨(R u103 Z2013 103),(R Z6142 u108 108),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u120 Z2890 120),(R (R Z6934 u16 16) u80 80),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z504,(R (R Z4817 u38 38) u102 102),Z504,Z504⟩,⟨Z1370,(R (R Z5407 u20 20) u84 84),Z1370,Z1370⟩,⟨Z2235,(R (R Z6320 u16 16) u80 80),Z2235,Z2235⟩,⟨(R u124 (R Z3103 u108 108) 124),(R Z7313 u108 108),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3505,Z7606,(R u65 Z69 65)⟩,⟨(R Z719 u80 80),Z4991,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1555 29),Z5666,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2529 49),Z6498,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z258,Z3760,Z258,Z258⟩,⟨Z1124,Z5137,Z1124,Z1124⟩,⟨Z1818,Z6030,Z1818,Z1818⟩,⟨(R u120 Z2764 120),Z6680,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z385,(R (R Z4742 u38 38) u102 102),Z385,Z385⟩,⟨(R u29 Z1260 29),(R (R Z5314 u20 20) u84 84),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R (R Z2053 u38 38) u39 39) u56 56),Z6184,(R (R (R Z2053 u38 38) u39 39) u56 56),(R (R (R Z2053 u38 38) u39 39) u56 56)⟩,⟨(R u62 Z2964 62),(R Z7008 u64 64),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z530,(R (R Z4850 u38 38) u102 102),Z530,Z530⟩,⟨Z1408,Z5447,Z1408,Z1408⟩,⟨(R u45 Z2305 45),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 (R u120 Z3295 120) 124),(R (R Z7419 u16 16) u80 80),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3581,Z7665,(R u65 Z115 65)⟩,⟨(R (R Z904 u17 17) u20 20),(R (R Z5028 u38 38) u102 102),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R u93 Z1593 93),Z5742,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2576 49),(R Z6544 u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z296 u102 102),Z3800,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1148,(R (R Z5194 u20 20) u84 84),Z1148,Z1148⟩,⟨Z1834,Z6066,Z1834,Z1834⟩,⟨(R u120 Z2820 120),(R (R Z6785 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z429,Z4769,Z429,Z429⟩,⟨Z1317,(R (R Z5340 u20 20) u84 84),Z1317,Z1317⟩,⟨(R u109 Z2128 109),Z6224,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3018,(R Z7100 u108 108),Z3018,Z3018⟩⟩,⟨⟨Z554,Z4908,Z554,Z554⟩,⟨(R u124 Z1449 124),Z5498,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2328 109),Z6386,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3331,(R (R Z7442 u16 16) u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z163,Z3632,(R Z7734 u108 108),Z163⟩,⟨(R (R Z959 u17 17) u20 20),(R (R Z5075 u20 20) u84 84),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R Z1656 u80 80),Z5960,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2614 113),Z6578,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3847,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1179,Z5223,Z1179,Z1179⟩,⟨(R Z1866 u108 108),Z6102,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u120 Z2873 120),(R Z6847 u64 64),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z478,(R (R (R (R Z4790 u20 20) u38 38) u84 84) u102 102),Z478,Z478⟩,⟨Z1350,(R (R Z5366 u20 20) u84 84),Z1350,Z1350⟩,⟨(R Z2184 u108 108),Z6282,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3044,(R (R Z7196 u16 16) u80 80),Z3044,Z3044⟩⟩,⟨⟨Z574,Z4936,Z574,Z574⟩,⟨(R u93 Z1488 93),Z5541,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6420,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3385,(R (R Z7464 u16 16) u80 80),Z3385,Z3385⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42158 ok42158)
