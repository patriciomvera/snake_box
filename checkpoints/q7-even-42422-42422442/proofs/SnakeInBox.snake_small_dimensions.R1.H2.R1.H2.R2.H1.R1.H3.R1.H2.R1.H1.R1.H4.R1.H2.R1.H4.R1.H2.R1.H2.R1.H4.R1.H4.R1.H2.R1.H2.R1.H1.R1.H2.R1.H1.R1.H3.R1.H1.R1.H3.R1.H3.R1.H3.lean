import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s32841 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506557) (lf 1099008059235991600) (lf 57349)) (node (lf 999903581552459918) (lf 6420241640352802766872) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953567420) (lf 9298167915131978907694) (lf 12953567420) (lf 12953567420)) (node (lf 16040943819) (lf 1071984265065775208) (lf 16040943819) (lf 16040943819))) (node (node (lf 1122313) (lf 14362001475) (lf 1122313) (lf 1122313)) (node (lf 1044928033423917192) (lf 15033761888) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13758931085) (lf 1130511267736879112) (lf 13758931085) (lf 13758931085)) (node (lf 1135041812513980596) (lf 9003083039456151584776) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 96216999387271) (lf 100066497511478) (lf 96216999387271) (lf 96216999387271)) (node (lf 11215908654132681342992) (lf 14362214486) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6510272537) (lf 1130511268542185492) (lf 6510272537) (lf 6510272537)) (node (lf 3482023) (lf 675621310113693716) (lf 3482023) (lf 3482023))) (node (node (lf 84023517546408279781031942) (lf 1008898685172187152) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3825639449) (lf 918839888374759488) (lf 3825639449) (lf 3825639449)) (node (lf 1990885) (lf 1130538757541249062) (lf 1990885) (lf 1990885)) (node (lf 3408193) (lf 107756703383584) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1204363) (lf 783715955024183312) (lf 1108013059601662008) (lf 1204363)) (node (lf 1351843) (lf 7084369463003828371480) (lf 1351843) (lf 1351843)) (node (lf 46734412128261) (lf 8265006136212335362102) (lf 46734412128261) (lf 46734412128261)) (node (lf 130307497500845) (lf 1130537662861443182) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10268778629) (lf 864780749256523806) (lf 10268778629) (lf 10268778629)) (node (lf 26941055082509) (lf 105564793733166) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101173905) (lf 698139315498287116) (lf 15101173905) (lf 15101173905)) (node (lf 1112522164304265398) (lf 1098955282677235724) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 26940249612303) (lf 1135012667535679552) (lf 26940249612303) (lf 26940249612303)) (node (lf 64324987412517) (lf 7527046288075924013086) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810587) (lf 1044920335768289302) (lf 1810587) (lf 1810587)) (node (lf 3490065) (lf 82466593570838) (lf 3490065) (lf 3490065))) (node (node (lf 118209782145159) (lf 9297942718657935556624) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056383) (lf 7527055302971760164908) (lf 2056383) (lf 2056383)) (node (lf 7047258181) (lf 134150821412912) (lf 7047258181) (lf 7047258181)) (node (lf 3375437) (lf 1108013059601661984) (lf 3375437) (lf 3375437)))) (node (node (node (lf 10000343173) (lf 10201096216) (lf 9076861042636729712710) (lf 10000343173)) (node (lf 6641602578041397330052) (lf 954846689524039704) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14430036103) (lf 105560633098304) (lf 14430036103) (lf 14430036103)) (node (lf 131407344877742) (lf 639585916024897544) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1155085) (lf 13087604848) (lf 1155085) (lf 1155085)) (node (lf 8707709974640019669132) (lf 138550545711156) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 134704470319301) (lf 1071941932861472780) (lf 134704470319301) (lf 134704470319301)) (node (lf 1711436585663037500) (lf 9076861010750892507148) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 12013707411) (lf 756688309945827344) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 9298023791147809767454) (lf 1499191) (lf 1499191)) (node (lf 8389369941) (lf 138004279394336) (lf 8389369941) (lf 8389369941)) (node (lf 3309861) (lf 140747555143702) (lf 3309861) (lf 3309861))) (node (node (lf 31338296188949) (lf 1008885488885170192) (lf 31338296188949) (lf 31338296188949)) (node (lf 12953559213) (lf 7896071249239915102252) (lf 12953559213) (lf 12953559213)) (node (lf 15369543845) (lf 138005084799032) (lf 15369543845) (lf 15369543845)) (node (lf 3408225) (lf 1107975676205924388) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2617368583) (lf 13087653934) (lf 2617368583) (lf 2617368583)) (node (lf 100616656707719) (lf 112160789856286) (lf 100616656707719) (lf 100616656707719)) (node (lf 13758980235) (lf 698134917183275016) (lf 13758980235) (lf 13758980235)) (node (lf 16577880275) (lf 74770549047304) (lf 16577880275) (lf 16577880275))) (node (node (lf 918828891648401546) (lf 1135001675037114412) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 855780147877691534) (lf 13690847308) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 65426780905495) (lf 891797947900542990) (lf 65426780905495) (lf 65426780905495)) (node (lf 141304224555201) (lf 1098956382188994574) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 117110136316053) (lf 9664315408) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802505322663) (lf 1008900885806055468) (lf 135802505322663) (lf 135802505322663)) (node (lf 778319) (lf 1098968479434702884) (lf 778319) (lf 778319)) (node (lf 3244337) (lf 1107975676205760544) (lf 3244337) (lf 3244337))) (node (node (lf 1269787) (lf 756691609017630744) (lf 1269787) (lf 1269787)) (node (lf 12953575607) (lf 7896026214343152943150) (lf 12953575607) (lf 12953575607)) (node (lf 16040911047) (lf 1130538759554515012) (lf 16040911047) (lf 16040911047)) (node (lf 3309933) (lf 107756703383600) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 155655) (lf 3408255) (lf 1108016358136594480) (lf 155655)) (node (lf 53328528793625) (lf 8264916047727113371672) (lf 53328528793625) (lf 53328528793625)) (node (lf 17181450430) (lf 864790089736650804) (lf 17181450430) (lf 17181450430)) (node (lf 62129722712141) (lf 1108013062084804712) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1188963496369373188) (lf 15033983072) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1400875) (lf 98967589650476) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 1130531058946473992) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023543) (lf 639588116658765836) (lf 2023543) (lf 2023543))) (node (node (lf 6420178585566483398790) (lf 100066497790006) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1466419) (lf 16912449648) (lf 1466419) (lf 1466419)) (node (lf 794649) (lf 1130531059751780372) (lf 794649) (lf 794649)) (node (lf 3178761) (lf 1107966880112705556) (lf 3178761) (lf 3178761))) (node (node (lf 87421443301511) (lf 7084324422609508073488) (lf 87421443301511) (lf 87421443301511)) (node (lf 499755) (lf 105564391473216) (lf 499755) (lf 499755)) (node (lf 1990887) (lf 16844783664) (lf 1990887) (lf 1990887)) (node (lf 3547567) (lf 130849266139168) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 864780748316999696) (lf 1108016358136594488) (lf 7158066364012550996100)) (node (lf 1351717) (lf 8264961083723387158552) (lf 1351717) (lf 1351717)) (node (lf 97926681115943859833552900) (lf 7896125297933001785398) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1067481769849749676) (lf 1130538762775740532) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11342585993) (lf 963877533244899358) (lf 11342585993) (lf 11342585993)) (node (lf 90673421238059478307651620) (lf 117659421818926) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5704933395) (lf 738675560435449868) (lf 5704933395) (lf 5704933395)) (node (lf 7986815033) (lf 76969572433932) (lf 7986815033) (lf 7986815033))) (node (node (lf 26940249612297) (lf 112163273179212) (lf 26940249612297) (lf 26940249612297)) (node (lf 64324987297813) (lf 783713201815928862) (lf 64324987297813) (lf 64324987297813)) (node (lf 1826971) (lf 1130534358420930582) (lf 1826971) (lf 1826971)) (node (lf 3162391) (lf 1107967979624333334) (lf 3162391) (lf 3162391))) (node (node (lf 7896026202252887867526) (lf 864770298527350800) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1400987) (lf 7084360466799689891884) (lf 1400987) (lf 1400987)) (node (lf 7852564549) (lf 17181925424) (lf 7852564549) (lf 7852564549)) (node (lf 3359055) (lf 1108015258624950304) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11074117765) (lf 774708756306296856) (lf 9076897090125446414440) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 1134990677303214104) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13356277897) (lf 1008911877164236864) (lf 13356277897) (lf 13356277897)) (node (lf 62129856946281) (lf 9002650693891923230728) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9887797105876965343236) (lf 810742501865848876) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 61026184060967) (lf 116560447045686) (lf 61026184060967) (lf 61026184060967)) (node (lf 121510330671253) (lf 1130538755796418572) (lf 121510330671253) (lf 121510330671253)) (node (lf 141304224719037) (lf 78068547059726) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 7748434236364146507923) (lf 7526956208386795044880) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424767508503) (lf 954849988058923038) (lf 65424767508503) (lf 65424767508503)) (node (lf 16980386013) (lf 135247849324571) (lf 16980386013) (lf 16980386013)) (node (lf 3227943) (lf 9076843001849941131286) (lf 3227943) (lf 3227943))) (node (node (lf 3825410069) (lf 94568200896536) (lf 3825410069) (lf 3825410069)) (node (lf 16980091053) (lf 918828889500385324) (lf 16980091053) (lf 16980091053)) (node (lf 7047274567) (lf 17181925432) (lf 7047274567) (lf 7047274567)) (node (lf 3539297) (lf 9076861023945032040484) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4765048839) (lf 12214362166) (lf 4765048839) (lf 4765048839)) (node (lf 127005875364007) (lf 123155906297886) (lf 127005875364007) (lf 127005875364007)) (node (lf 42336231399437) (lf 698139315229851656) (lf 42336231399437) (lf 42336231399437)) (node (lf 7852679221) (lf 1107960283042938888) (lf 7852679221) (lf 7852679221))) (node (node (lf 25840603766799) (lf 107214061289518) (lf 25840603766799) (lf 25840603766799)) (node (lf 1071961176664227982) (lf 13691125836) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804653068487) (lf 1071941932995690510) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304157438144) (lf 1071934784022183950) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 954862087250813074) (lf 9664593936) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1107989974220161174) (lf 918829992770109486) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101321375) (lf 137999849816102) (lf 15101321375) (lf 15101321375)) (node (lf 3424565) (lf 1062940778772611104) (lf 3424565) (lf 3424565))) (node (node (lf 1302683) (lf 7526983234382605828120) (lf 1302683) (lf 1302683)) (node (lf 12819292319) (lf 8265006131814288850990) (lf 12819292319) (lf 12819292319)) (node (lf 15503777959) (lf 1062958374113345606) (lf 15503777959) (lf 15503777959)) (node (lf 3457393) (lf 130849266139184) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1138821) (lf 3539327) (lf 891820483057057848) (lf 1138821)) (node (lf 35736342700049) (lf 783709903281045528) (lf 35736342700049) (lf 35736342700049)) (node (lf 614467) (lf 918833287546896436) (lf 614467) (lf 614467)) (node (lf 62129722466349) (lf 1071986464089030764) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9731907719) (lf 16912769148) (lf 9731907719) (lf 9731907719)) (node (lf 15772000427) (lf 11543363628) (lf 15772000427) (lf 15772000427)) (node (lf 12322920488879339946054) (lf 1130534357481406472) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7986667575) (lf 8781289767206029213708) (lf 7986667575) (lf 7986667575))) (node (node (lf 783713206245908614) (lf 918841539252813888) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12282405043) (lf 864783498035593246) (lf 12282405043) (lf 12282405043)) (node (lf 761883) (lf 1130534358286712852) (lf 761883) (lf 761883)) (node (lf 3326217) (lf 1044916484390125588) (lf 3326217) (lf 3326217))) (node (node (lf 118207768879239) (lf 774698308261478416) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564861) (lf 11275206734) (lf 1564861) (lf 1564861)) (node (lf 1925315) (lf 138001997414448) (lf 1925315) (lf 1925315)) (node (lf 3260741) (lf 1062957271447273504) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483101701) (lf 107212048023568) (lf 140753998102584) (lf 2483101701)) (node (lf 10773348927598900822020) (lf 7822284261949826400280) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 117111747289221) (lf 963870383332311094) (lf 117111747289221) (lf 117111747289221)) (node (lf 1957999) (lf 5239505895649074839560) (lf 1957999) (lf 1957999))) (node (node (lf 1006739467) (lf 1134996726899245086) (lf 1006739467) (lf 1006739467)) (node (lf 130303739125925) (lf 100067638165556) (lf 130303739125925) (lf 130303739125925)) (node (lf 16309215443) (lf 85221546852364) (lf 16309215443) (lf 16309215443)) (node (lf 958521) (lf 1098955282677366796) (lf 958521) (lf 958521))) (node (node (lf 79724190736521) (lf 10939662414) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702322573461) (lf 9297942726354516951070) (lf 134702322573461) (lf 134702322573461)) (node (lf 2056395) (lf 137999849668640) (lf 2056395) (lf 2056395)) (node (lf 3473695) (lf 7305658333195195957270) (lf 3473695) (lf 3473695))) (node (node (lf 13745439023113) (lf 918813494055895056) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548349) (lf 9297969755648862617644) (lf 1548349) (lf 1548349)) (node (lf 16443580645) (lf 138001997414456) (lf 16443580645) (lf 16443580645)) (node (lf 3211609) (lf 140753461166112) (lf 3211609) (lf 3211609)))) (node (node (node (lf 13221798021) (lf 10603749406) (lf 9076897092324469669996) (lf 13221798021)) (node (lf 10846928735012479320070) (lf 1008889886931681304) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1908933) (lf 1008923970718318670) (lf 1908933) (lf 1908933)) (node (lf 1657386792662171752) (lf 666607515399782408) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 112711552835723) (lf 918828892922937388) (lf 112711552835723) (lf 112711552835723)) (node (lf 34637770711055) (lf 138550679928886) (lf 34637770711055) (lf 34637770711055)) (node (lf 1098999269653364884) (lf 1130485979371716622) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9445872513900345000124) (lf 1098956382188863502) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10182981059645284720658) (lf 86871082516496) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 34638307581975) (lf 1008893185466564638) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826911) (lf 90170355744804) (lf 1826911) (lf 1826911)) (node (lf 3391789) (lf 1153052356557783062) (lf 3391789) (lf 3391789))) (node (node (lf 3825410057) (lf 105563317338136) (lf 3825410057) (lf 3825410057)) (node (lf 4362592287) (lf 8265105209906579554348) (lf 4362592287) (lf 4362592287)) (node (lf 7986798663) (lf 1130531062973005892) (lf 7986798663) (lf 7986798663)) (node (lf 3178857) (lf 1107976775717486630) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13355786375) (lf 13691543628) (lf 13355786375) (lf 13355786375)) (node (lf 8486322021408760414342) (lf 11678318638) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12249124496039062568972) (lf 738675560167014408) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7852433461) (lf 1062924286098276360) (lf 7852433461) (lf 7852433461))) (node (node (lf 43433863536651) (lf 1135002774548742190) (lf 43433863536651) (lf 43433863536651)) (node (lf 62125695688749) (lf 15033172046) (lf 62125695688749) (lf 62125695688749)) (node (lf 999917328870719638) (lf 1130538755930636302) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3187075) (lf 9003056021156922195982) (lf 3187075) (lf 3187075))) (node (node (lf 1237015) (lf 6641539514444890226704) (lf 1237015) (lf 1237015)) (node (lf 35737953558581) (lf 819754099502661684) (lf 35737953558581) (lf 35737953558581)) (node (lf 1585320401457348640) (lf 1130512369261789222) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3522871) (lf 3758489632) (lf 3522871) (lf 3522871))) (node (node (lf 18144022421519) (lf 8264852997332330070040) (lf 18144022421519) (lf 18144022421519)) (node (lf 35738356228129) (lf 963865983540903982) (lf 35738356228129) (lf 35738356228129)) (node (lf 15638257833) (lf 1098987171132375110) (lf 15638257833) (lf 15638257833)) (node (lf 3449251) (lf 1044942872669356080) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138823) (lf 9664225296) (lf 1098987168514752568) (lf 1138823)) (node (lf 10625612834976808763408) (lf 6715425574329711493144) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1663171) (lf 1008905280094470196) (lf 1663171) (lf 1663171)) (node (lf 139104127639725) (lf 1108015258624950299) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 84122371432581) (lf 878296495940796446) (lf 84122371432581) (lf 84122371432581)) (node (lf 8633859947400709554314) (lf 11543642156) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12322920488879339913230) (lf 1130538755527983112) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 135805928259766) (lf 738667307118886924) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 18143082831885) (lf 1008911880586788928) (lf 18143082831885) (lf 18143082831885)) (node (lf 16308953267) (lf 963862689837924382) (lf 16308953267) (lf 16308953267)) (node (lf 12765570287955020955674) (lf 137998776074262) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3244301) (lf 1107966880112902164) (lf 3244301) (lf 3244301))) (node (node (lf 118209782145171) (lf 7527055287578597376016) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056381) (lf 123156577517664) (lf 2056381) (lf 2056381)) (node (lf 8929278100447367282850) (lf 138004547862576) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211591) (lf 1107994367903711264) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483200005) (lf 1134996725959720976) (lf 8781695123058330501190) (lf 2483200005)) (node (lf 125905692598437) (lf 918817892102406168) (lf 125905692598437) (lf 125905692598437)) (node (lf 12027736546106338197510) (lf 918839884616663104) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449927727) (lf 8707493781512778776584) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476787339) (lf 107213927809068) (lf 11476787339) (lf 11476787339)) (node (lf 846771849111306380) (lf 116560312827956) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6241820741) (lf 891797947766325260) (lf 6241820741) (lf 6241820741)) (node (lf 2056435) (lf 1098955282677432332) (lf 2056435) (lf 2056435))) (node (node (lf 79724123619464) (lf 123156241973344) (lf 79724123619464) (lf 79724123619464)) (node (lf 1098981675319574692) (lf 864777995108745246) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510321749) (lf 107762541953056) (lf 6510321749) (lf 6510321749)) (node (lf 3244321) (lf 140747555078166) (lf 3244321) (lf 3244321))) (node (node (lf 31337759301641) (lf 954842291477528592) (lf 31337759301641) (lf 31337759301641)) (node (lf 4094074925) (lf 7896026213243641315372) (lf 4094074925) (lf 4094074925)) (node (lf 15906676933) (lf 138004547862584) (lf 15906676933) (lf 15906676933)) (node (lf 3490139) (lf 1044925280483147812) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1543577607) (lf 11544059948) (lf 1543577607) (lf 1543577607)) (node (lf 88859811120685952352403462) (lf 95668115193886) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 138546787516494) (lf 1663051) (lf 1663051)) (node (lf 1990771) (lf 7305586267904576503816) (lf 1990771) (lf 1990771))) (node (node (lf 112711552835717) (lf 963864889196724268) (lf 112711552835717) (lf 112711552835717)) (node (lf 91277957943850287122169870) (lf 117660629778496) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5839151175) (lf 1130494775464869902) (lf 5839151175) (lf 5839151175)) (node (lf 210014640652350) (lf 8781397854696597929998) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 117108257235091) (lf 98965710602256) (lf 117108257235091) (lf 117108257235091)) (node (lf 93696104703966975552176150) (lf 810742502201393196) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510338079) (lf 1130512369127571492) (lf 6510338079) (lf 6510338079)) (node (lf 3506479) (lf 90163174998048) (lf 3506479) (lf 3506479))) (node (node (lf 10268885140) (lf 117657945423896) (lf 10268885140) (lf 10268885140)) (node (lf 516151) (lf 7822230230848925761582) (lf 516151) (lf 516151)) (node (lf 16577798375) (lf 1130534361507938372) (lf 16577798375) (lf 16577798375)) (node (lf 3391851) (lf 9076861025044543668262) (lf 3391851) (lf 3391851)))) (node (node (node (lf 11208417415) (lf 639043) (lf 11208417415) (lf 11208417415)) (node (lf 128104447402121) (lf 13691584588) (lf 128104447402121) (lf 128104447402121)) (node (lf 13758980237) (lf 137997836484616) (lf 13758980237) (lf 13758980237)) (node (lf 139104664461493) (lf 1071931485487300616) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 81605370723237347941498886) (lf 963869287243235380) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 35737416605713) (lf 123159530176596) (lf 35737416605713) (lf 35737416605713)) (node (lf 9076798001593970114710) (lf 85222083657748) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293443) (lf 9076870019049658892302) (lf 3293443) (lf 3293443))) (node (node (lf 47832447000599) (lf 774711504548495376) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362543159) (lf 1135006073419169844) (lf 4362543159) (lf 4362543159)) (node (lf 843877) (lf 1071947981182058534) (lf 843877) (lf 843877)) (node (lf 3506491) (lf 130849266073632) (lf 3506491) (lf 3506491))) (node (node (lf 105014031999119) (lf 864783497632940056) (lf 105014031999119) (lf 105014031999119)) (node (lf 11806208975238779568160) (lf 7896161322331974303790) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13355938164705535279146) (lf 140750777180230) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3391869) (lf 1071984262045827120) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 90117) (lf 3539325) (lf 1108015258624950320) (lf 90117)) (node (lf 8191210140077751713934) (lf 7084324427007554584600) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140750441922748) (lf 7084369478396991160372) (lf 140750441922748) (lf 140750441922748)) (node (lf 15772246187) (lf 1130534363923857512) (lf 15772246187) (lf 15772246187))) (node (node (lf 9739988966106397196292) (lf 14362894422) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1044928033423917192) (lf 1376368) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15906480269) (lf 891797947497889800) (lf 15906480269) (lf 15906480269)) (node (lf 1135041812513849524) (lf 1153056753664835592) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 96217938927759) (lf 963870386754863158) (lf 96217938927759) (lf 96217938927759)) (node (lf 11216124826914795126800) (lf 138552827412566) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 712729) (lf 891797948303196180) (lf 712729) (lf 712729)) (node (lf 3514795) (lf 1153003977911222292) (lf 3514795) (lf 3514795))) (node (node (lf 87421443301523) (lf 6420241635954756255760) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362543129) (lf 105564391194688) (lf 4362543129) (lf 4362543129)) (node (lf 1876163) (lf 140748629696550) (lf 1876163) (lf 1876163)) (node (lf 3473729) (lf 108856349229088) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1335435) (lf 878297594512916496) (lf 1071986461069115448) (lf 1335435)) (node (lf 1368227) (lf 7527091320773662916632) (lf 1368227) (lf 1368227)) (node (lf 11953868503918561476612) (lf 864791191529979958) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 139104127393965) (lf 1108016360619688046) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11342520453) (lf 878307491057238046) (lf 11342520453) (lf 11342520453)) (node (lf 59926672416805) (lf 112161863598126) (lf 59926672416805) (lf 59926672416805)) (node (lf 1843345) (lf 698140415009931276) (lf 1843345) (lf 1843345)) (node (lf 974965) (lf 1107962482066194444) (lf 974965) (lf 974965))) (node (node (lf 18143082815497) (lf 1135014321366990912) (lf 18143082815497) (lf 18143082815497)) (node (lf 31339638464533) (lf 8264916051025648255006) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827027) (lf 1130531059885998102) (lf 1827027) (lf 1827027)) (node (lf 3522835) (lf 82467130441750) (lf 3522835) (lf 3522835))) (node (node (lf 6715326495144419672198) (lf 6715425569931664982032) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1466539) (lf 783720898397323308) (lf 1466539) (lf 1466539)) (node (lf 7047258149) (lf 138005084799024) (lf 7047258149) (lf 7047258149)) (node (lf 3391821) (lf 140753058463776) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11074084997) (lf 13087473688) (lf 8781713156148537688168) (lf 11074084997)) (node (lf 8412526040113757855906) (lf 963853888912998424) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1035945575395639430) (lf 8265105220901695832128) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040935598) (lf 639585917635510280) (lf 16040935598) (lf 16040935598))) (node (node (lf 42334217707533) (lf 138549740724348) (lf 42334217707533) (lf 42334217707533)) (node (lf 1062952877763625100) (lf 105565330604086) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 117112149942421) (lf 1098963530625744908) (lf 117112149942421) (lf 117112149942421)) (node (lf 1711436585662906428) (lf 1153056753933271052) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 14161191059) (lf 6346364587667236257808) (lf 14161191059) (lf 14161191059)) (node (lf 31339772796967) (lf 8265060166213724373022) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389369933) (lf 129752774836256) (lf 8389369933) (lf 8389369933)) (node (lf 3326245) (lf 1153029266813255702) (lf 3326245) (lf 3326245))) (node (node (lf 2214797333) (lf 1134986279256981520) (lf 2214797333) (lf 2214797333)) (node (lf 16980123837) (lf 8265006130714777223212) (lf 16980123837) (lf 16980123837)) (node (lf 9003074085041038983332) (lf 135247849521179) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3473761) (lf 8560181053094384680996) (lf 3473761) (lf 3473761)))) (node (node (node (lf 4764852231) (lf 12080930868) (lf 4764852231) (lf 4764852231)) (node (lf 127005875314855) (lf 10603839518) (lf 127005875314855) (lf 127005875314855)) (node (lf 15772246155) (lf 1130480481410842632) (lf 15772246155) (lf 15772246155)) (node (lf 16309182643) (lf 1062924286098145288) (lf 16309182643) (lf 16309182643))) (node (node (lf 918828891447050372) (lf 810743601377476654) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1071961176664260774) (lf 116561923440716) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804116164807) (lf 1044920335231418382) (lf 135804116164807) (lf 135804116164807)) (node (lf 17249042656) (lf 1107963581577953294) (lf 17249042656) (lf 17249042656))) (node (node (lf 117110136283269) (lf 116557896908816) (lf 117110136283269) (lf 117110136283269)) (node (lf 135801968320663) (lf 94569275195436) (lf 135801968320663) (lf 135801968320663)) (node (lf 6375989279) (lf 1107975678689460260) (lf 6375989279) (lf 6375989279)) (node (lf 3309873) (lf 140748494503968) (lf 3309873) (lf 3309873))) (node (node (lf 253979) (lf 6346391613663047041048) (lf 253979) (lf 253979)) (node (lf 12953575599) (lf 8264961095818015064110) (lf 12953575599) (lf 12953575599)) (node (lf 16040911015) (lf 140750642962500) (lf 16040911015) (lf 16040911015)) (node (lf 3285391) (lf 108856349229104) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548871) (lf 3441023) (lf 140753461166128) (lf 548871)) (node (lf 35736342749201) (lf 9297933715856727310360) (lf 35736342749201) (lf 35736342749201)) (node (lf 17181450428) (lf 8265006135112823734324) (lf 17181450428) (lf 17181450428)) (node (lf 62129722662957) (lf 1130538761970434152) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 1188963496839159814) (lf 1335408) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 3154485291) (lf 100067101294636) (lf 3154485291) (lf 3154485291)) (node (lf 61028197556295) (lf 1062934733338279944) (lf 61028197556295) (lf 61028197556295)) (node (lf 974935) (lf 7305550241306580729868) (lf 974935) (lf 974935))) (node (node (lf 711647915559436422) (lf 107214598438966) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 3691421747) (lf 774711505488019486) (lf 3691421747) (lf 3691421747)) (node (lf 1549291054145634328) (lf 1062934734143586324) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 3211529) (lf 140747420729364) (lf 3211529) (lf 3211529))) (node (node (lf 100615985504407) (lf 7527046280379342618640) (lf 100615985504407) (lf 100615985504407)) (node (lf 516147) (lf 1008918477992099916) (lf 516147) (lf 516147)) (node (lf 1892547) (lf 107762541953072) (lf 1892547) (lf 1892547)) (node (lf 3178821) (lf 134148203675680) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1089541) (lf 878307490117713936) (lf 140753461166136) (lf 1089541)) (node (lf 55528894341157) (lf 9297978751853001097240) (lf 55528894341157) (lf 55528894341157)) (node (lf 14295867589) (lf 8265060179407863906358) (lf 14295867589) (lf 14295867589)) (node (lf 1135037413930401964) (lf 140754334679156) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 11342651529) (lf 1008895937332641822) (lf 11342651529) (lf 11342651529)) (node (lf 90673421184014633310388236) (lf 123156980039726) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14430150867) (lf 747682759690207244) (lf 14430150867) (lf 14430150867)) (node (lf 974905) (lf 1044912086343614476) (lf 974905) (lf 974905))) (node (node (lf 10035244966473436872716) (lf 1135019267223158860) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 93091568025198314593337364) (lf 7895990176750040891422) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728715) (lf 1130538756467507222) (lf 1728715) (lf 1728715)) (node (lf 3359007) (lf 140747554947094) (lf 3359007) (lf 3359007))) (node (node (lf 7896026205551489900678) (lf 7896071233846752313360) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 2056363) (lf 7527082324569524437036) (lf 2056363) (lf 2056363)) (node (lf 7852564517) (lf 107762541953080) (lf 7852564517) (lf 7852564517)) (node (lf 3408207) (lf 140753326932000) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13221601413) (lf 810737553325326360) (lf 9003083094431732973676) (lf 13221601413)) (node (lf 1368103) (lf 7896161310237346398232) (lf 1368103) (lf 1368103)) (node (lf 1908935) (lf 1135019264605536332) (lf 1908935) (lf 1908935)) (node (lf 62129856946225) (lf 9076437670186895654920) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 81000834017446539126980612) (lf 810742495423397932) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 61026184060943) (lf 117659958689846) (lf 61026184060943) (lf 61026184060943)) (node (lf 134704470204565) (lf 140747891376140) (lf 134704470204565) (lf 134704470204565)) (node (lf 141304224653533) (lf 78069083930638) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1220629) (lf 684626313432203280) (lf 1220629) (lf 1220629)) (node (lf 30239992635415) (lf 1008893184392675358) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832804045) (lf 17181138976) (lf 14832804045) (lf 14832804045)) (node (lf 3309863) (lf 1153049058022850582) (lf 3309863) (lf 3309863))) (node (node (lf 31338296188937) (lf 95667712540696) (lf 31338296188937) (lf 31338296188937)) (node (lf 1564735) (lf 1008900880974069804) (lf 1564735) (lf 1564735)) (node (lf 7047274535) (lf 891820488761327684) (lf 7047274535) (lf 7047274535)) (node (lf 3162467) (lf 1153056755543883812) (lf 3162467) (lf 3162467)))) (node (node (node (lf 9597689991) (lf 12886237248) (lf 9597689991) (lf 9597689991)) (node (lf 6715398561535624495238) (lf 10604118046) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 59928551661581) (lf 1130484879457419272) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389566549) (lf 140746615422984) (lf 8389566549) (lf 8389566549))) (node (node (lf 43432789811215) (lf 1008901984982138926) (lf 43432789811215) (lf 43432789811215)) (node (lf 8781505959233624260750) (lf 138552156323916) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804653068439) (lf 1130534357884059662) (lf 135804653068439) (lf 135804653068439)) (node (lf 17248813248) (lf 1098956382189060110) (lf 17248813248) (lf 17248813248))) (node (node (lf 7822230218758660702340) (lf 138548129792016) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1107986125593821334) (lf 95668786544686) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14967038111) (lf 882796796832153638) (lf 14967038111) (lf 14967038111)) (node (lf 3359031) (lf 1071947978161569824) (lf 3359031) (lf 3359031))) (node (node (lf 1269907) (lf 711652309242986520) (lf 1269907) (lf 1269907)) (node (lf 12819226783) (lf 864786793483468846) (lf 12819226783) (lf 12819226783)) (node (lf 1908841) (lf 1130533262130511942) (lf 1908841) (lf 1908841)) (node (lf 3482023) (lf 134148203675696) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204357) (lf 734170311808974864) (lf 1044943972181000248) (lf 1204357)) (node (lf 53328528744465) (lf 7895990173451506008088) (lf 53328528744465) (lf 53328528744465)) (node (lf 680003) (lf 9298077846437966217268) (lf 680003) (lf 680003)) (node (lf 68726792233005) (lf 1130534364192292972) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 92919001325703) (lf 16912449603) (lf 92919001325703) (lf 92919001325703)) (node (lf 11745452171) (lf 116559775957036) (lf 11745452171) (lf 11745452171)) (node (lf 12322848423038629232654) (lf 1098963530357309448) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 135805995245751) (lf 666609712812425228) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 783713206178758790) (lf 105564055650368) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12148170899) (lf 918826693564137502) (lf 12148170899) (lf 12148170899)) (node (lf 778315) (lf 747682760361295894) (lf 778315) (lf 778315)) (node (lf 3457291) (lf 1107966880112836628) (lf 3457291) (lf 3457291))) (node (node (lf 118209782161559) (lf 9297933711458680799248) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548467) (lf 963886879764824148) (lf 1548467) (lf 1548467)) (node (lf 1925283) (lf 127553751547952) (lf 1925283) (lf 1925283)) (node (lf 3293509) (lf 1107993268392067104) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630585349) (lf 89619862257680) (lf 8560181070686570725444) (lf 4630585349)) (node (lf 88255274414894044026257412) (lf 8265006119719660945432) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670172895966150788) (lf 9298122883533751631926) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7584211023) (lf 630578716770140168) (lf 7584211023) (lf 7584211023))) (node (node (lf 80396297311661228071944203) (lf 1134993975838007326) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 103915460010125) (lf 105565196386356) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430134419) (lf 137998104985612) (lf 14430134419) (lf 14430134419)) (node (lf 860217) (lf 1107962482066325516) (lf 860217) (lf 860217))) (node (node (lf 9731956877) (lf 13087146062) (lf 9731956877) (lf 9731956877)) (node (lf 134702859460757) (lf 8264952079822667284510) (lf 134702859460757) (lf 134702859460757)) (node (lf 1663131) (lf 10402267168) (lf 1663131) (lf 1663131)) (node (lf 3490079) (lf 82467130572822) (lf 3490079) (lf 3490079))) (node (node (lf 1677910037) (lf 8265060158517142978576) (lf 1677910037) (lf 1677910037)) (node (lf 4362575925) (lf 7084369473998944649260) (lf 4362575925) (lf 4362575925)) (node (lf 15638241477) (lf 127553751547960) (lf 15638241477) (lf 15638241477)) (node (lf 3359067) (lf 1108019656671526944) (lf 3359067) (lf 3359067)))) (node (node (node (lf 7231862348606289805445) (lf 13087522846) (lf 9076897093423981297774) (lf 7231862348606289805445)) (node (lf 10847144912193109418018) (lf 1134990677303492632) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1613961) (lf 117655261069390) (lf 1613961) (lf 1613961)) (node (lf 13577312605488510992432) (lf 675614713043927048) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 95117487743109) (lf 918841537910636588) (lf 95117487743109) (lf 95117487743109)) (node (lf 61026049777679) (lf 112163071557696) (lf 61026049777679) (lf 61026049777679)) (node (lf 1098995421161226388) (lf 85221680873486) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9445872513899808129212) (lf 1107963581577822222) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 83418980840614172431630340) (lf 11275468816) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424633159703) (lf 9298167906335885885470) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510338135) (lf 90170355810340) (lf 6510338135) (lf 6510338135)) (node (lf 3359023) (lf 9076897045045469675542) (lf 3359023) (lf 3359023))) (node (node (lf 84122774184073) (lf 112160387203096) (lf 84122774184073) (lf 84122774184073)) (node (lf 532543) (lf 1008900882047959084) (lf 532543) (lf 532543)) (node (lf 7986798631) (lf 1062957274601717828) (lf 7986798631) (lf 7986798631)) (node (lf 3211625) (lf 140748628820006) (lf 3211625) (lf 3211625)))) (node (node (node (lf 10134610055) (lf 13690830915) (lf 10134610055) (lf 10134610055)) (node (lf 8486322024707295297670) (lf 12080971828) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12249124504285601153036) (lf 747682759421771784) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104664576213) (lf 1071931485487235080) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 43432789794823) (lf 1135014320159031342) (lf 43432789794823) (lf 43432789794823)) (node (lf 35737416622097) (lf 917582) (lf 35737416622097) (lf 35737416622097)) (node (lf 1108007568553951382) (lf 85222083526676) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3195139) (lf 9076842997451894620174) (lf 3195139) (lf 3195139))) (node (node (lf 17044108140563) (lf 7084261372214724771856) (lf 17044108140563) (lf 17044108140563)) (node (lf 31339772813337) (lf 864790095776448564) (lf 31339772813337) (lf 31339772813337)) (node (lf 17248821471) (lf 1044926383417786406) (lf 17248821471) (lf 17248821471)) (node (lf 3359035) (lf 108856349163552) (lf 3359035) (lf 3359035))) (node (node (lf 86441664369572614550798358) (lf 711652311524687896) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35737953509409) (lf 1008901980485697582) (lf 35737953509409) (lf 35737953509409)) (node (lf 15638241449) (lf 1130537660177088582) (lf 15638241449) (lf 15638241449)) (node (lf 3187075) (lf 1044943972181000240) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204359) (lf 13087408144) (lf 1107994367903711288) (lf 1204359)) (node (lf 10625756950164884619280) (lf 7084360455804573614104) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1728707) (lf 1135006070466281524) (lf 1728707) (lf 1728707)) (node (lf 130307900154029) (lf 1108015261108060268) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 92918464454789) (lf 783715955963707422) (lf 92918464454789) (lf 92918464454789)) (node (lf 1417261) (lf 138550008840236) (lf 1417261) (lf 1417261)) (node (lf 100949364644899552838074382) (lf 140747891343368) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 135805928128694) (lf 76969035431948) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 26939175854093) (lf 105564055928896) (lf 26939175854093) (lf 26939175854093)) (node (lf 16308920467) (lf 1008898686111711262) (lf 16308920467) (lf 16308920467)) (node (lf 1827037) (lf 1130511268676403222) (lf 1827037) (lf 1827037)) (node (lf 3293453) (lf 8560181044298291658772) (lf 3293453) (lf 3293453))) (node (node (lf 100615985488007) (lf 783705505234534416) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564851) (lf 138549740404848) (lf 1564851) (lf 1564851)) (node (lf 1876069) (lf 130849266073627) (lf 1876069) (lf 1876069)) (node (lf 3227975) (lf 140750776483872) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630683653) (lf 1135014318145765392) (lf 9003056051943247773766) (lf 4630683653)) (node (lf 99517145063557) (lf 8265060162915189489688) (lf 99517145063557) (lf 99517145063557)) (node (lf 12027736550504384708614) (lf 954868679756595264) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449731119) (lf 8781280757807751200776) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624270987) (lf 95668787241006) (lf 13624270987) (lf 13624270987)) (node (lf 1062952877763674276) (lf 117659824472116) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7852433477) (lf 1044920335097200652) (lf 7852433477) (lf 7852433477)) (node (lf 2056427) (lf 8707908114877520871436) (lf 2056427) (lf 2056427))) (node (node (lf 1204243) (lf 138549404860528) (lf 1204243) (lf 1204243)) (node (lf 1098981675319574676) (lf 7822284265248361283614) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6510321741) (lf 108862053597216) (lf 6510321741) (lf 6510321741)) (node (lf 3178789) (lf 891795194289520662) (lf 3178789) (lf 3178789))) (node (node (lf 1677910025) (lf 79172354031632) (lf 1677910025) (lf 1677910025)) (node (lf 8389107765) (lf 8264961094718503436332) (lf 8389107765) (lf 8389107765)) (node (lf 15906676901) (lf 130852286480440) (lf 15906676901) (lf 15906676901)) (node (lf 3539291) (lf 1098968476816900132) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2617319431) (lf 13087637548) (lf 2617319431) (lf 2617319431)) (node (lf 100617059377319) (lf 98966650126366) (lf 100617059377319) (lf 100617059377319)) (node (lf 5302231115) (lf 1135023662652325972) (lf 5302231115) (lf 5302231115)) (node (lf 16577896691) (lf 9076473698983914684424) (lf 16577896691) (lf 16577896691))) (node (node (lf 774698310208405636) (lf 1008900885470511148) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 91277957943850287122137102) (lf 123158187999296) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7986667591) (lf 85221681004558) (lf 7986667591) (lf 7986667591)) (node (lf 210014640521278) (lf 1153012773601722382) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 117110136283283) (lf 100065222246416) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104730989123407757334) (lf 864785697729937452) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6376054863) (lf 1044925283906158628) (lf 6376054863) (lf 6376054863)) (node (lf 3522863) (lf 90163711868960) (lf 3522863) (lf 3522863))) (node (node (lf 84122707067016) (lf 123155503644696) (lf 84122707067016) (lf 84122707067016)) (node (lf 4228243487) (lf 8264952088618760306734) (lf 4228243487) (lf 4228243487)) (node (lf 15638257863) (lf 1098986071620747332) (lf 15638257863) (lf 15638257863)) (node (lf 3457387) (lf 9076870032243798425638) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13355901063) (lf 1597518) (lf 13355901063) (lf 13355901063)) (node (lf 128104447385737) (lf 1376334) (lf 128104447385737) (lf 128104447385737)) (node (lf 112713566560397) (lf 85221278416904) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104664330421) (lf 8781695088973470040072) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 87420906365067) (lf 1008905283517022260) (lf 87420906365067) (lf 87420906365067)) (node (lf 62126769446957) (lf 14227996756) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510272597) (lf 85222083723284) (lf 6510272597) (lf 6510272597)) (node (lf 3350935) (lf 1153052356020912142) (lf 3350935) (lf 3350935))) (node (node (lf 47832446984211) (lf 783718703803252752) (lf 47832446984211) (lf 47832446984211)) (node (lf 3825655833) (lf 864791195288076342) (lf 3825655833) (lf 3825655833)) (node (lf 106994141370981130044981282) (lf 1130534359494672422) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522875) (lf 134148203610144) (lf 3522875) (lf 3522875))) (node (node (lf 855771350710796430) (lf 92369177919512) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11806208975238779502624) (lf 8265105211006091182126) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 16040960235) (lf 140754334302278) (lf 16040960235) (lf 16040960235)) (node (lf 3416479) (lf 1099005860212703280) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 155653) (lf 3359103) (lf 140753326932016) (lf 155653)) (node (lf 18144022437905) (lf 774702704026288152) (lf 18144022437905) (lf 18144022437905)) (node (lf 140750441922748) (lf 8264961099116549947444) (lf 140750441922748) (lf 140750441922748)) (node (lf 9224444023324234301610) (lf 1099005862830047336) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9739988966106397196292) (lf 15033720928) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127554691580040) (lf 16912810108) (lf 127554691580040) (lf 127554691580040)) (node (lf 121509793800333) (lf 1130512367248523272) (lf 121509793800333) (lf 121509793800333)) (node (lf 1103514964915290292) (lf 5534662810227242549260) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 96217938911371) (lf 963877534855512118) (lf 96217938911371) (lf 96217938911371)) (node (lf 11216124835161333678096) (lf 15033303136) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 794709) (lf 1130512368053829652) (lf 794709) (lf 794709)) (node (lf 3547567) (lf 81367618813972) (lf 3547567) (lf 3547567))) (node (node (lf 100615582834835) (lf 6641602564839673528336) (lf 100615582834835) (lf 100615582834835)) (node (lf 516157) (lf 954868685393788992) (lf 516157) (lf 516157)) (node (lf 1876131) (lf 140754334040102) (lf 1876131) (lf 1876131)) (node (lf 3506497) (lf 127550328602656) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597579) (lf 810737552788455440) (lf 1099008059235991608) (lf 1597579)) (node (lf 1400995) (lf 819738700300075032) (lf 1400995) (lf 1400995)) (node (lf 11953940561512599404548) (lf 9298023804341949300790) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1135037413930598604) (lf 1130538762373087342) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 92919001391241) (lf 89620801503262) (lf 92919001391241) (lf 92919001391241)) (node (lf 59926672416781) (lf 11677581358) (lf 59926672416781) (lf 59926672416781)) (node (lf 15034056848) (lf 1130485979237498892) (lf 15034056848) (lf 15034056848)) (node (lf 7986913337) (lf 738667308461096972) (lf 7986913337) (lf 7986913337))) (node (node (lf 26939175837705) (lf 112163272900684) (lf 26939175837705) (lf 26939175837705)) (node (lf 64325255864357) (lf 774706004842872862) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827019) (lf 1062934734277804054) (lf 1827019) (lf 1827019)) (node (lf 3195157) (lf 891795194289324054) (lf 3195157) (lf 3195157))) (node (node (lf 7895918115861830975622) (lf 7822230214356251344912) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466523) (lf 8264925065921484406828) (lf 1466523) (lf 1466523)) (node (lf 7315693637) (lf 135250333057072) (lf 7315693637) (lf 7315693637)) (node (lf 3457357) (lf 1071986461069115424) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221568645) (lf 878288798956634136) (lf 9076861061328427384936) (lf 13221568645)) (node (lf 8412490009117514285188) (lf 1008889885857792024) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630405) (lf 963875880890449984) (lf 1630405) (lf 1630405)) (node (lf 16040902830) (lf 8707502788712033533960) (lf 16040902830) (lf 16040902830))) (node (node (lf 42334217674757) (lf 783720904101576748) (lf 42334217674757) (lf 42334217674757)) (node (lf 1433647) (lf 112162400469046) (lf 1433647) (lf 1433647)) (node (lf 134704470319253) (lf 1130537656284774412) (lf 134704470319253) (lf 134704470319253)) (node (lf 1711436585126035516) (lf 675618012652552206) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 12013723795) (lf 6715299469142098378768) (lf 12013723795) (lf 12013723795)) (node (lf 31339772698647) (lf 918821192918990878) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101305045) (lf 130852286480416) (lf 15101305045) (lf 15101305045)) (node (lf 3162407) (lf 8560181045397803286550) (lf 3162407) (lf 3162407))) (node (node (lf 31337759285257) (lf 86871619387416) (lf 31337759285257) (lf 31337759285257)) (node (lf 12685058221) (lf 918828887218683948) (lf 12685058221) (lf 12685058221)) (node (lf 1892455) (lf 138005219033144) (lf 1892455) (lf 1892455)) (node (lf 3490145) (lf 8781713118765142343716) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2617434119) (lf 13087703092) (lf 2617434119) (lf 2617434119)) (node (lf 127004935774343) (lf 116558836432926) (lf 127004935774343) (lf 127004935774343)) (node (lf 1053954476615417994) (lf 698136016694919176) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9224480056519836713138) (lf 1071931485487104008) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 918828891648401540) (lf 819750800632234030) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1071952929991475342) (lf 117661435084876) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 118211661586583) (lf 1130531059349127182) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249042624) (lf 140747018207246) (lf 17249042624) (lf 17249042624))) (node (node (lf 810731505810817156) (lf 117657408552976) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 855784546461073558) (lf 1135001675372658732) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 778271) (lf 140748495478820) (lf 778271) (lf 778271)) (node (lf 3326257) (lf 91262686642208) (lf 3326257) (lf 3326257))) (node (node (lf 221203) (lf 6420178589958019465240) (lf 221203) (lf 221203)) (node (lf 12953575583) (lf 819750797209681966) (lf 12953575583) (lf 12953575583)) (node (lf 16577781959) (lf 1044943975603830854) (lf 16577781959) (lf 16577781959)) (node (lf 3375473) (lf 127550328602672) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473791) (lf 1108019656671526960) (lf 77978150488493595035746308)) (node (lf 53328528793617) (lf 7084333434206809341976) (lf 53328528793617) (lf 53328528793617)) (node (lf 565315) (lf 9298023803242437673012) (lf 565315) (lf 565315)) (node (lf 68727060930637) (lf 140753058881640) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1188963496839159812) (lf 917571) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 11745468587) (lf 105564659515436) (lf 11745468587) (lf 11745468587)) (node (lf 61029271330887) (lf 1071931485487063048) (lf 61029271330887) (lf 61029271330887)) (node (lf 974903) (lf 8559928838321111941132) (lf 974903) (lf 974903))) (node (node (lf 783705509597364358) (lf 1135007172595253302) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3691405331) (lf 783718704742776862) (lf 3691405331) (lf 3691405331)) (node (lf 778333) (lf 1130533258775068692) (lf 778333) (lf 778333)) (node (lf 3227913) (lf 8707601874500905631764) (lf 3227913) (lf 3227913))) (node (node (lf 118208171548823) (lf 774698305979777040) (lf 118208171548823) (lf 118208171548823)) (node (lf 417835) (lf 1135019267558703180) (lf 417835) (lf 417835)) (node (lf 1892515) (lf 138001863180336) (lf 1892515) (lf 1892515)) (node (lf 3195205) (lf 135247849521184) (lf 3195205) (lf 3195205)))) (node (node (node (lf 872488965) (lf 918841536031588368) (lf 1108019656671526968) (lf 872488965)) (node (lf 10773132750418740527108) (lf 7527136356769936703512) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14295801989) (lf 1008906378532208694) (lf 14295801989) (lf 14295801989)) (node (lf 9298226494919463764140) (lf 140753998405750) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 6198790635083801870468) (lf 86868935335966) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 90673421238059478307651596) (lf 11677859886) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16309199059) (lf 1130494775330652172) (lf 16309199059) (lf 16309199059)) (node (lf 958569) (lf 1062926485121531916) (lf 958569) (lf 958569))) (node (node (lf 10035244966473436872712) (lf 1135019269370642508) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 93091568007182266614972436) (lf 8264925058224903012382) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 2056403) (lf 90170355646496) (lf 2056403) (lf 2056403)) (node (lf 3408159) (lf 1153011674626949142) (lf 3408159) (lf 3408159))) (node (node (lf 7896026205551422750854) (lf 8265006115321614434320) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056347) (lf 8264952087519248678956) (lf 2056347) (lf 2056347)) (node (lf 6778560549) (lf 138001863180344) (lf 6778560549) (lf 6778560549)) (node (lf 3457359) (lf 1099009158747635744) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11074183301) (lf 819744752580083736) (lf 9076870070726705397868) (lf 11074183301)) (node (lf 30239724199943) (lf 8265096191712208519192) (lf 30239724199943) (lf 30239724199943)) (node (lf 1630345) (lf 1008918474234003532) (lf 1630345) (lf 1630345)) (node (lf 62129856913457) (lf 5534689829625983565832) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 95117487743115) (lf 819749701120606252) (lf 95117487743115) (lf 95117487743115)) (node (lf 25841409253391) (lf 123157516910646) (lf 25841409253391) (lf 25841409253391)) (node (lf 1098999269653364932) (lf 698139315632504846) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141304224653501) (lf 1062927584633028622) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 29138736029715) (lf 7822104113566684741648) (lf 29138736029715) (lf 29138736029715)) (node (lf 65424633258023) (lf 86868935426078) (lf 65424633258023) (lf 65424633258023)) (node (lf 16980353237) (lf 17181925408) (lf 16980353237) (lf 16980353237)) (node (lf 3326247) (lf 9076861016248450646038) (lf 3326247) (lf 3326247))) (node (node (lf 2214797321) (lf 98966247473176) (lf 2214797321) (lf 2214797321)) (node (lf 4362592311) (lf 94565516820524) (lf 4362592311) (lf 4362592311)) (node (lf 7449927751) (lf 1130512371275055172) (lf 7449927751) (lf 7449927751)) (node (lf 3195235) (lf 91263223595046) (lf 3195235) (lf 3195235)))) (node (node (node (lf 10134560903) (lf 12885450816) (lf 10134560903) (lf 10134560903)) (node (lf 8486322024707362447522) (lf 138549069316126) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12249124504285601153092) (lf 698140414741495816) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 8389566517) (lf 7305658325498614562824) (lf 8389566517) (lf 8389566517))) (node (node (lf 43433863553039) (lf 95668451278894) (lf 43433863553039) (lf 43433863553039)) (node (lf 35737416622125) (lf 14227767374) (lf 35737416622125) (lf 35737416622125)) (node (lf 135804116066455) (lf 1098963530759962638) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304157438144) (lf 1107963581578018830) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 954862087049461892) (lf 756691608480759824) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1107989974220062870) (lf 1008901985317683246) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1843297) (lf 1130511269750145062) (lf 1843297) (lf 1843297)) (node (lf 3408183) (lf 1107976775717404704) (lf 3408183) (lf 3408183))) (node (node (lf 1269899) (lf 7822131139562495524888) (lf 1269899) (lf 1269899)) (node (lf 864796144030826654) (lf 918829986730311726) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7584161895) (lf 1071965573368102982) (lf 7584161895) (lf 7584161895)) (node (lf 3252619) (lf 135247849521200) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335429) (lf 9663963152) (lf 1062958370958917688) (lf 1335429)) (node (lf 53330676293657) (lf 8264925054926368129048) (lf 53330676293657) (lf 53330676293657)) (node (lf 1614019) (lf 1008905279020580916) (lf 1614019) (lf 1614019)) (node (lf 110016382146554406048989228) (lf 1099008061853302892) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10268778631) (lf 16913031292) (lf 10268778631) (lf 10268778631)) (node (lf 15772016811) (lf 117659287601196) (lf 15772016811) (lf 15772016811)) (node (lf 12322920480632667160590) (lf 1130537656016338952) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 135805189939383) (lf 8707529812508821061644) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1187857) (lf 105558351306816) (lf 1187857) (lf 1187857)) (node (lf 16308936883) (lf 92369580572702) (lf 16308936883) (lf 16308936883)) (node (lf 778267) (lf 1130494776001740822) (lf 778267) (lf 778267)) (node (lf 3178765) (lf 891794094777892884) (lf 3178765) (lf 3178765))) (node (node (lf 100615985488019) (lf 6641611572038928285712) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548459) (lf 116559507750996) (lf 1548459) (lf 1548459)) (node (lf 1990851) (lf 138004279394352) (lf 1990851) (lf 1990851)) (node (lf 3342661) (lf 140750642249760) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483134469) (lf 79172353941520) (lf 9002902928456405270596) (lf 2483134469)) (node (lf 99517413531813) (lf 864774698855563288) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 1008906379606097974) (lf 1630279) (lf 1630279)) (node (lf 7584210991) (lf 630578718380752904) (lf 7584210991) (lf 7584210991))) (node (node (lf 9597722763) (lf 1135014319085289502) (lf 9597722763) (lf 9597722763)) (node (lf 130304812884133) (lf 112162266251316) (lf 130304812884133) (lf 130304812884133)) (node (lf 8929188018558074372242) (lf 882790748511567884) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1693418338862825528) (lf 1044912086343680012) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 9731956873) (lf 138551552344142) (lf 9731956873) (lf 9731956873)) (node (lf 134702322458773) (lf 8264961087021922041886) (lf 134702322458773) (lf 134702322458773)) (node (lf 9224371956932425629850) (lf 10402332704) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3522847) (lf 891795194289455126) (lf 3522847) (lf 3522847))) (node (node (lf 18143619768329) (lf 918813496337596432) (lf 18143619768329) (lf 18143619768329)) (node (lf 4362575917) (lf 7527091331768779194412) (lf 4362575917) (lf 4362575917)) (node (lf 15638241445) (lf 138004279394360) (lf 15638241445) (lf 15638241445)) (node (lf 3391835) (lf 140753998102560) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1105927) (lf 1376419) (lf 1153056760509939822) (lf 1105927)) (node (lf 10847144907794593103878) (lf 11275583518) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1908873) (lf 123152819290190) (lf 1908873) (lf 1908873)) (node (lf 1657386792662171696) (lf 6124994647185017716744) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 112709673787525) (lf 94568939372588) (lf 112709673787525) (lf 112709673787525)) (node (lf 91276186993368266130636814) (lf 12885540928) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1098999269653250196) (lf 738675560569667598) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9335178535360133824700) (lf 140747018076174) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10182981059645284720644) (lf 94567664025616) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 93696104730989123407855654) (lf 1134993975838375966) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510338127) (lf 882795697320525860) (lf 6510338127) (lf 6510338127)) (node (lf 3408175) (lf 1153055655092715542) (lf 3408175) (lf 3408175))) (node (node (lf 84122707067016) (lf 10201186328) (lf 84122707067016) (lf 84122707067016)) (node (lf 4228309039) (lf 9298167914032467279916) (lf 4228309039) (lf 4228309039)) (node (lf 6912794663) (lf 1130533261996294212) (lf 6912794663) (lf 6912794663)) (node (lf 3309929) (lf 891803990382542886) (lf 3309929) (lf 3309929)))) (node (node (node (lf 11208351879) (lf 13691805772) (lf 11208351879) (lf 11208351879)) (node (lf 92919941079177) (lf 12215189558) (lf 92919941079177) (lf 92919941079177)) (node (lf 12249124504285601103884) (lf 1130494775062216712) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 139104664576181) (lf 1098953083654111240) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 43433863536647) (lf 819754099167117364) (lf 43433863536647) (lf 43433863536647)) (node (lf 62126769446959) (lf 16912449614) (lf 62126769446959) (lf 62126769446959)) (node (lf 1108003719927611542) (lf 738675560972320788) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3219847) (lf 9076861011850404134926) (lf 3219847) (lf 3219847))) (node (node (lf 30238650343447) (lf 7822131135164449013776) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825655861) (lf 954862088324022324) (lf 3825655861) (lf 3825655861)) (node (lf 17248821469) (lf 1130531060959739942) (lf 17248821469) (lf 17248821469)) (node (lf 3391803) (lf 127550328537120) (lf 3391803) (lf 3391803))) (node (node (lf 86441664369572614550798350) (lf 810740302104395800) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 96716463925156082222497824) (lf 95665028448302) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 128108541542568) (lf 1107994370387132486) (lf 128108541542568) (lf 128108541542568)) (node (lf 3219847) (lf 1107994367903711280) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335431) (lf 774708755769425936) (lf 1071984262045827128) (lf 1335431)) (node (lf 303139) (lf 7896017195049270280216) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 864791189248278582) (lf 1613893) (lf 1613893)) (node (lf 139104127590605) (lf 1130538762238869612) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9731907717) (lf 819744752982736926) (lf 9731907717) (lf 9731907717)) (node (lf 26941055131685) (lf 98967723868206) (lf 26941055131685) (lf 26941055131685)) (node (lf 1843405) (lf 140754333794312) (lf 1843405) (lf 1843405)) (node (lf 1112522164304265398) (lf 76969572302860) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 18143082831881) (lf 105560633008192) (lf 18143082831881) (lf 18143082831881)) (node (lf 8929043885775664726162) (lf 92369580851230) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1810643) (lf 891797948437413910) (lf 1810643) (lf 1810643)) (node (lf 3244303) (lf 9003074038853966594068) (lf 3244303) (lf 3244303))) (node (node (lf 118208171532423) (lf 7822203192758487072784) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564843) (lf 6641611587432091074604) (lf 1564843) (lf 1564843)) (node (lf 7315726437) (lf 130852286480432) (lf 7315726437) (lf 7315726437)) (node (lf 3293511) (lf 1071984262045827104) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630814725) (lf 10200834072) (lf 9076843028238220197958) (lf 4630814725)) (node (lf 99517413499013) (lf 918817894384107544) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821735768159698950) (lf 963875879145553984) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040935654) (lf 9002641686692668473352) (lf 16040935654) (lf 16040935654))) (node (node (lf 13624500363) (lf 98967322124340) (lf 13624500363) (lf 13624500363)) (node (lf 1062944631225090188) (lf 123157382692916) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5704818709) (lf 1130531059214909452) (lf 5704818709) (lf 5704818709)) (node (lf 2072701) (lf 9003056020057410568204) (lf 2072701) (lf 2072701))) (node (node (lf 82814444134824463330082835) (lf 138551552344176) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1098977826827436180) (lf 8265006123018195828766) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8389402717) (lf 138001997414432) (lf 8389402717) (lf 8389402717)) (node (lf 3195173) (lf 1071939182068695062) (lf 3195173) (lf 3195173))) (node (node (lf 3825410071) (lf 1134986279256702992) (lf 3825410071) (lf 3825410071)) (node (lf 8389107757) (lf 819749697698054188) (lf 8389107757) (lf 8389107757)) (node (lf 16443547845) (lf 138004682096696) (lf 16443547845) (lf 16443547845)) (node (lf 3318163) (lf 891802890870915108) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764803079) (lf 11678277678) (lf 4764803079) (lf 4764803079)) (node (lf 96218610196615) (lf 100066161770526) (lf 96218610196615) (lf 96218610196615)) (node (lf 5302214667) (lf 1008923971792142422) (lf 5302214667) (lf 5302214667)) (node (lf 16443662547) (lf 1153003977105915912) (lf 16443662547) (lf 16443662547))) (node (node (lf 918813498284261508) (lf 94568939651116) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 91277957943849737030778894) (lf 12885819456) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5839052823) (lf 85221681070094) (lf 5839052823) (lf 5839052823)) (node (lf 210014103650366) (lf 78069084061710) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 99516071190661) (lf 105562780467216) (lf 99516071190661) (lf 99516071190661)) (node (lf 135801968418983) (lf 918828893258481708) (lf 135801968418983) (lf 135801968418983)) (node (lf 778327) (lf 1062939682415673380) (lf 778327) (lf 778327)) (node (lf 3178801) (lf 1062939679260966944) (lf 3178801) (lf 3178801))) (node (node (lf 10268885128) (lf 10201464856) (lf 10268885128) (lf 10268885128)) (node (lf 516143) (lf 7084369475098456277038) (lf 516143) (lf 516143)) (node (lf 15638257831) (lf 1130537660042870852) (lf 15638257831) (lf 15638257831)) (node (lf 3195245) (lf 1153052357631524902) (lf 3195245) (lf 3195245)))) (node (node (node (lf 13356032135) (lf 14228414548) (lf 13356032135) (lf 13356032135)) (node (lf 92919873962120) (lf 14228455508) (lf 92919873962120) (lf 92919873962120)) (node (lf 130305886871693) (lf 137997836550152) (lf 130305886871693) (lf 130305886871693)) (node (lf 134705544077493) (lf 8781713103371979554824) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 96216999387275) (lf 98966986162228) (lf 96216999387275) (lf 96216999387275)) (node (lf 62125695672337) (lf 138552693194836) (lf 62125695672337) (lf 62125695672337)) (node (lf 712789) (lf 137998641856532) (lf 712789) (lf 712789)) (node (lf 3416479) (lf 9076897040647423164430) (lf 3416479) (lf 3416479))) (node (node (lf 30238650327047) (lf 864783497096069136) (lf 30238650327047) (lf 30238650327047)) (node (lf 35737953542169) (lf 963870387090407478) (lf 35737953542169) (lf 35737953542169)) (node (lf 1892581) (lf 1130537658029604902) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 135247849455648) (lf 3350935) (lf 3350935))) (node (node (lf 999886538786652302) (lf 954855490180513816) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11806208975238511067168) (lf 963865985285799982) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15906726091) (lf 1062977065811017832) (lf 15906726091) (lf 15906726091)) (node (lf 3441021) (lf 1108013059601662000) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 90119) (lf 3383707) (lf 1099009158747635760) (lf 90119)) (node (lf 35736342749209) (lf 7895981166252251250712) (lf 35736342749209) (lf 35736342749209)) (node (lf 140750441922748) (lf 7527136372163099492404) (lf 140750441922748) (lf 140750441922748)) (node (lf 1941613) (lf 1130537662458789992) (lf 1941613) (lf 1941613))) (node (node (lf 1188959098322862084) (lf 15033172035) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 127554691563656) (lf 95669054717996) (lf 127554691563656) (lf 127554691563656)) (node (lf 130305886822541) (lf 1044920334828765192) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135041811574325428) (lf 639588115048153100) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 96217938911367) (lf 1008906383028650038) (lf 96217938911367) (lf 96217938911367)) (node (lf 11216124835161333661712) (lf 138553498501216) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 696345) (lf 1044920335634071572) (lf 696345) (lf 696345)) (node (lf 3383707) (lf 1098959680723746836) (lf 3383707) (lf 3383707))) (node (node (lf 118207768879251) (lf 6715389541134645952528) (lf 118207768879251) (lf 118207768879251)) (node (lf 499763) (lf 1008911880922333248) (lf 499763) (lf 499763)) (node (lf 1925351) (lf 10402332720) (lf 1925351) (lf 1925351)) (node (lf 3522881) (lf 129749620293664) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335443) (lf 819744752043212816) (lf 1108015258624950328) (lf 1335443)) (node (lf 1466531) (lf 7896026202248525037592) (lf 1466531) (lf 1466531)) (node (lf 11953940565910645915652) (lf 7822338321638029361206) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1135037413930598572) (lf 140753461534830) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10268844169) (lf 107212987547678) (lf 10268844169) (lf 10268844169)) (node (lf 59926403915789) (lf 116559910174766) (lf 59926403915789) (lf 59926403915789)) (node (lf 5839167571) (lf 85221546655756) (lf 5839167571) (lf 5839167571)) (node (lf 974953) (lf 9002749775282748817420) (lf 974953) (lf 974953))) (node (node (lf 26940249612301) (lf 112161125695564) (lf 26940249612301) (lf 26940249612301)) (node (lf 64325255864341) (lf 9297933719155262193694) (lf 64325255864341) (lf 64325255864341)) (node (lf 2056415) (lf 1071941933532561430) (lf 2056415) (lf 2056415)) (node (lf 3277077) (lf 1071939182068498454) (lf 3277077) (lf 3277077))) (node (node (lf 7896026205551489900690) (lf 9297969740255699828752) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 2056371) (lf 783720900679024684) (lf 2056371) (lf 2056371)) (node (lf 7315693605) (lf 138005219033136) (lf 7315693605) (lf 7315693605)) (node (lf 3490125) (lf 1099008059235991584) (lf 3490125) (lf 3490125)))) (node (node (node (lf 10000375941) (lf 92369916723224) (lf 9076870068527682142312) (lf 10000375941)) (node (lf 8412526037914533249156) (lf 83570400542744) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15637995717) (lf 9298122889031309770816) (lf 15637995717) (lf 15637995717)) (node (lf 131407344877742) (lf 8781289765007005958152) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 9887652990688889487364) (lf 878297596391964716) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941189316623) (lf 12214452278) (lf 26941189316623) (lf 26941189316623)) (node (lf 134705007206597) (lf 1107970729880502284) (lf 134705007206597) (lf 134705007206597)) (node (lf 141304224719085) (lf 747675606019473422) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14161207443) (lf 7084234350616960499728) (lf 14161207443) (lf 14161207443)) (node (lf 65424767508519) (lf 9298077834343338311710) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101305037) (lf 138005084799008) (lf 15101305037) (lf 15101305037)) (node (lf 3211559) (lf 1153030366324899862) (lf 3211559) (lf 3211559))) (node (node (lf 1677893641) (lf 11275534360) (lf 1677893641) (lf 1677893641)) (node (lf 16980091061) (lf 8265060173910305767468) (lf 16980091061) (lf 16980091061)) (node (lf 7449944167) (lf 17181139000) (lf 7449944167) (lf 7449944167)) (node (lf 3514795) (lf 9003074047650059616292) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764917767) (lf 12215148598) (lf 4764917767) (lf 4764917767)) (node (lf 100617059360903) (lf 117658348077086) (lf 100617059360903) (lf 100617059360903)) (node (lf 1679437) (lf 1130481580922486792) (lf 1679437) (lf 1679437)) (node (lf 2007157) (lf 1098953083653980168) (lf 2007157) (lf 2007157))) (node (node (lf 1171471) (lf 878301994572759086) (lf 1171471) (lf 1171471)) (node (lf 1071961176664260750) (lf 123158993305676) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804116164759) (lf 1062934733740933134) (lf 135804116164759) (lf 135804116164759)) (node (lf 141304157438144) (lf 1044913185855307790) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 954846693886673028) (lf 123154966773776) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1107989974220161190) (lf 864786797241565230) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101321431) (lf 91269867372582) (lf 15101321431) (lf 15101321431)) (node (lf 3391797) (lf 91263223513120) (lf 3391797) (lf 3391797))) (node (node (lf 221195) (lf 7084261376612771282968) (lf 221195) (lf 221195)) (node (lf 12819292335) (lf 7896071250339426730030) (lf 12819292335) (lf 12819292335)) (node (lf 16577781927) (lf 1130531063107223622) (lf 16577781927) (lf 16577781927)) (node (lf 3408241) (lf 129749620293680) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1106053) (lf 3506559) (lf 140753998102576) (lf 1106053)) (node (lf 53330676293663) (lf 7527055291976643887128) (lf 53330676293663) (lf 53330676293663)) (node (lf 581699) (lf 8265060178308352278580) (lf 581699) (lf 581699)) (node (lf 68727060930605) (lf 140754334580840) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 92918464454791) (lf 1597552) (lf 92918464454791) (lf 92918464454791)) (node (lf 11611234443) (lf 112161729380396) (lf 11611234443) (lf 11611234443)) (node (lf 61028197523471) (lf 1071941932593037320) (lf 61028197523471) (lf 61028197523471)) (node (lf 7986667575) (lf 8707502790911056789516) (lf 7986667575) (lf 7986667575))) (node (node (lf 783713206245908618) (lf 918839882200670272) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 7717969971) (lf 819747501761806366) (lf 7717969971) (lf 7717969971)) (node (lf 761931) (lf 1071941933398343700) (lf 761931) (lf 761931)) (node (lf 3293449) (lf 81367618945044) (lf 3293449) (lf 3293449))) (node (node (lf 100615582834823) (lf 8264916043329066860560) (lf 100615582834823) (lf 100615582834823)) (node (lf 11584834534455200006170) (lf 123156577386574) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1990891) (lf 108862053597232) (lf 1990891) (lf 1990891)) (node (lf 3227973) (lf 17180327968) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1409359877) (lf 79170072240144) (lf 140753863868472) (lf 1409359877)) (node (lf 10773348923200854310916) (lf 864774696573861912) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15369543813) (lf 8265105215404137693238) (lf 15369543813) (lf 15369543813)) (node (lf 1135037413527748780) (lf 140754334695542) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1138699) (lf 107212987826206) (lf 1138699) (lf 1138699)) (node (lf 90673421238059478307602444) (lf 138550143057966) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14295916691) (lf 85221546786828) (lf 14295916691) (lf 14295916691)) (node (lf 7852597305) (lf 1071933684510490636) (lf 7852597305) (lf 7852597305))) (node (node (lf 10035244966473436856328) (lf 117660831105102) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 134702322573477) (lf 783713204097630238) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728667) (lf 91269867290656) (lf 1728667) (lf 1728667)) (node (lf 3440927) (lf 747680004737122326) (lf 3440927) (lf 3440927))) (node (node (lf 1253401) (lf 864770300809052176) (lf 1253401) (lf 1253401)) (node (lf 9224227824150015983770) (lf 810742498443296812) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15906709733) (lf 108862053597240) (lf 15906709733) (lf 15906709733)) (node (lf 3539279) (lf 1108016358136594464) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13221666949) (lf 10940039198) (lf 1153052362329145452) (lf 13221666949)) (node (lf 56628540203047) (lf 8265105198911463276568) (lf 56628540203047) (lf 56628540203047)) (node (lf 15637995657) (lf 9298167931624653324364) (lf 15637995657) (lf 15637995657)) (node (lf 62129722695729) (lf 666607513789169672) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 112709673787531) (lf 864785697394393132) (lf 112709673787531) (lf 112709673787531)) (node (lf 61026049810471) (lf 12214730806) (lf 61026049810471) (lf 61026049810471)) (node (lf 990909030104334484) (lf 698140415144149006) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9445872513900345131228) (lf 1071934784021987342) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 46732801155093) (lf 684626315713904656) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424633258007) (lf 1134993975838097438) (lf 65424633258007) (lf 65424633258007)) (node (lf 16980353229) (lf 747687708499165220) (lf 16980353229) (lf 16980353229)) (node (lf 3375405) (lf 1153051257046138902) (lf 3375405) (lf 3375405))) (node (node (lf 3825475609) (lf 100065759117336) (lf 3825475609) (lf 3825475609)) (node (lf 4362592303) (lf 1135001672419491884) (lf 4362592303) (lf 4362592303)) (node (lf 7449927719) (lf 1044942876092203076) (lf 7449927719) (lf 7449927719)) (node (lf 3309923) (lf 1044926379994775590) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11208302727) (lf 13087801408) (lf 11208302727) (lf 11208302727)) (node (lf 8486285992611741450374) (lf 11544100908) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12249052438445024641036) (lf 85221278220296) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7852564533) (lf 74770549178376) (lf 7852564533) (lf 7852564533))) (node (node (lf 43432789794827) (lf 107214061568046) (lf 43432789794827) (lf 43432789794827)) (node (lf 26941189365777) (lf 14362001486) (lf 26941189365777) (lf 26941189365777)) (node (lf 1108007568553951430) (lf 1107970730014720014) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3162371) (lf 8781541969884674048014) (lf 3162371) (lf 3162371))) (node (node (lf 954862087250813060) (lf 6420178585559972954128) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9076653868811560468630) (lf 95668786823214) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321697) (lf 891803996086911014) (lf 6510321697) (lf 6510321697)) (node (lf 3424567) (lf 140748628738080) (lf 3424567) (lf 3424567))) (node (node (lf 1302559) (lf 7895918115857467949080) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 8265060175009817395246) (lf 1581121) (lf 1581121)) (node (lf 1621357445551800420) (lf 1130534361642156102) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3424633) (lf 17180327984) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1597573) (lf 10939924496) (lf 1071965570347876408) (lf 1597573)) (node (lf 53330676293649) (lf 783709905562746904) (lf 53330676293649) (lf 53330676293649)) (node (lf 1630403) (lf 8265105214304626065460) (lf 1630403) (lf 1630403)) (node (lf 139104127639757) (lf 1130537662727225452) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11342520455) (lf 774708756708950046) (lf 11342520455) (lf 11342520455)) (node (lf 15771984011) (lf 123156845821996) (lf 15771984011) (lf 15771984011)) (node (lf 12322920488879339945998) (lf 1107970729612066824) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 135805928259798) (lf 1153003977374351372) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 9346855575561) (lf 107215269249088) (lf 9346855575561) (lf 9346855575561)) (node (lf 12282388627) (lf 954855490583167006) (lf 12282388627) (lf 12282388627)) (node (lf 614427) (lf 85222217875478) (lf 614427) (lf 614427)) (node (lf 3195149) (lf 1062930883168108564) (lf 3195149) (lf 3195149))) (node (node (lf 118208171532435) (lf 7084333429808762830864) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548443) (lf 1135023665605214292) (lf 1548443) (lf 1548443)) (node (lf 1990819) (lf 129752774836272) (lf 1990819) (lf 1990819)) (node (lf 3162439) (lf 1044943972181000224) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630618117) (lf 107212048302096) (lf 9076861041537218084932) (lf 4630618117)) (node (lf 95119098552453) (lf 9298023787849274884120) (lf 95119098552453) (lf 95119098552453)) (node (lf 47834057990151) (lf 7896125303430559924288) (lf 47834057990151) (lf 47834057990151)) (node (lf 62129856700463) (lf 7305541231908302716936) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 13624254603) (lf 94569275613228) (lf 13624254603) (lf 13624254603)) (node (lf 130303739076749) (lf 12080234548) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 1130511268005314572) (lf 1744981) (lf 1744981)) (node (lf 2072827) (lf 1062926485121597452) (lf 2072827) (lf 2072827))) (node (node (lf 9731940489) (lf 117660831318102) (lf 9731940489) (lf 9731940489)) (node (lf 846776247694688404) (lf 7527136360068471586846) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1810525) (lf 16844783648) (lf 1810525) (lf 1810525)) (node (lf 3178785) (lf 1107967979624464406) (lf 3178785) (lf 3178785))) (node (node (lf 2214797335) (lf 9298077826646756917264) (lf 2214797335) (lf 2214797335)) (node (lf 8389140541) (lf 819749695416352812) (lf 8389140541) (lf 8389140541)) (node (lf 16443613413) (lf 129752774836280) (lf 16443613413) (lf 16443613413)) (node (lf 3473755) (lf 90163711967268) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1006706695) (lf 1597608) (lf 1153056760912593012) (lf 1006706695)) (node (lf 10847144912192639614982) (lf 94568603549726) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 127556637982856) (lf 1135030259721961550) (lf 127556637982856) (lf 127556637982856)) (node (lf 1657386792662138928) (lf 675614714654539784) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 112711552868493) (lf 107213927071788) (lf 112711552868493) (lf 112711552868493)) (node (lf 91277957943850287122169894) (lf 116561118134336) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1761367) (lf 747682759824424974) (lf 1761367) (lf 1761367)) (node (lf 210014640652382) (lf 747675606690611214) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 99516071190675) (lf 95667175669776) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730989123407855638) (lf 783720904437121068) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 794719) (lf 891802896575283236) (lf 794719) (lf 794719)) (node (lf 3457327) (lf 1153056754604359702) (lf 3457327) (lf 3457327))) (node (node (lf 84122707067016) (lf 116558433779736) (lf 84122707067016) (lf 84122707067016)) (node (lf 4228309023) (lf 6715425586424339398702) (lf 4228309023) (lf 4228309023)) (node (lf 16040927463) (lf 1071964473856475204) (lf 16040927463) (lf 16040927463)) (node (lf 3342697) (lf 8560181054193896308774) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13355835527) (lf 1335374) (lf 13355835527) (lf 13355835527)) (node (lf 128104447402149) (lf 12886278208) (lf 128104447402149) (lf 128104447402149)) (node (lf 15906480331) (lf 85221278351368) (lf 15906480331) (lf 15906480331)) (node (lf 139104664461525) (lf 1107960283043069960) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 43433863667727) (lf 98966985883700) (lf 43433863667727) (lf 43433863667727)) (node (lf 62125695688721) (lf 117661971955796) (lf 62125695688721) (lf 62125695688721)) (node (lf 1108007568553853078) (lf 1130494775867523092) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3227907) (lf 9003083042754686468110) (lf 3227907) (lf 3227907))) (node (node (lf 47830836387863) (lf 9297870661063897497616) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953558553) (lf 1008905283852566580) (lf 35737953558553) (lf 35737953558553)) (node (lf 140752589668572) (lf 1062940781927301158) (lf 140752589668572) (lf 140752589668572)) (node (lf 3473723) (lf 129749620228128) (lf 3473723) (lf 3473723))) (node (node (lf 86441664369572064459407374) (lf 819747501359153176) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11806208975238779568176) (lf 1135002771931119662) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7449976939) (lf 1130538759688732742) (lf 7449976939) (lf 7449976939)) (node (lf 3375485) (lf 1062977062656868400) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1597575) (lf 878296495001272336) (lf 1099005860212703288) (lf 1597575)) (node (lf 319523) (lf 8264952076524132401176) (lf 319523) (lf 319523)) (node (lf 55531042086981) (lf 7896071254737473241142) (lf 55531042086981) (lf 55531042086981)) (node (lf 139104127590573) (lf 1099009161364930670) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 92919001325701) (lf 878301993499017246) (lf 92919001325701) (lf 92919001325701)) (node (lf 33538393350181) (lf 100067235512366) (lf 33538393350181) (lf 33538393350181)) (node (lf 1679505) (lf 698136016963354636) (lf 1679505) (lf 1679505)) (node (lf 135805122822326) (lf 1062926485121400844) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 26939175854089) (lf 107215269527616) (lf 26939175854089) (lf 26939175854089)) (node (lf 1482805) (lf 1134999475678314526) (lf 1482805) (lf 1482805)) (node (lf 2056413) (lf 1130512368188047382) (lf 2056413) (lf 2056413)) (node (lf 3457297) (lf 9076861015148939018260) (lf 3457297) (lf 3457297))) (node (node (lf 118209782210711) (lf 783705507516235792) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564827) (lf 6715398563727063498796) (lf 1564827) (lf 1564827)) (node (lf 7852597349) (lf 138004682096688) (lf 7852597349) (lf 7852597349)) (node (lf 3342663) (lf 1099005860212703264) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9463472261) (lf 10939990040) (lf 8781713137456840015942) (lf 9463472261)) (node (lf 125905692565637) (lf 9298077831044803428376) (lf 125905692565637) (lf 125905692565637)) (node (lf 15503909063) (lf 1008911876090347584) (lf 15503909063) (lf 15503909063)) (node (lf 131407344877742) (lf 9076428662987640897544) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7453250302387237781643) (lf 100066833752118) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062952877763674252) (lf 12080513076) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 64327135043605) (lf 1062934733606715404) (lf 64327135043605) (lf 64327135043605)) (node (lf 1711436585663037532) (lf 9003074034455920082956) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10134659219) (lf 83572547584016) (lf 10134659219) (lf 10134659219)) (node (lf 1098981675319459988) (lf 864777997390446622) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6241820749) (lf 127553751547936) (lf 6241820749) (lf 6241820749)) (node (lf 3227941) (lf 1107967979624529942) (lf 3227941) (lf 3227941))) (node (node (lf 18143619751945) (lf 9298113855443775946768) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953559221) (lf 864785691690139692) (lf 12953559221) (lf 12953559221)) (node (lf 16443547813) (lf 134150821412920) (lf 16443547813) (lf 16443547813)) (node (lf 3375457) (lf 1062939679261130788) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1543626759) (lf 11677491246) (lf 1543626759) (lf 1543626759)) (node (lf 127005338443943) (lf 105563719991326) (lf 127005338443943) (lf 127005338443943)) (node (lf 15772262603) (lf 1135030259722092640) (lf 15772262603) (lf 15772262603)) (node (lf 16443662515) (lf 74770012176392) (lf 16443662515) (lf 16443662515))) (node (node (lf 7527046280383705464964) (lf 107213927350316) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131403384938639) (lf 138551351017536) (lf 131403384938639) (lf 131403384938639)) (node (lf 7986667543) (lf 882790748645785614) (lf 7986667543) (lf 7986667543)) (node (lf 1720439936224313406) (lf 1071934784022118414) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 117108257235077) (lf 112159850332176) (lf 117108257235077) (lf 117108257235077)) (node (lf 135801968418967) (lf 94569274916908) (lf 135801968418967) (lf 135801968418967)) (node (lf 6376054815) (lf 1071946881670430756) (lf 6376054815) (lf 6376054815)) (node (lf 3211569) (lf 1098968476816801824) (lf 3211569) (lf 3211569))) (node (node (lf 10268868744) (lf 138548666662936) (lf 10268868744) (lf 10268868744)) (node (lf 516127) (lf 819750794927980590) (lf 516127) (lf 516127)) (node (lf 16577847527) (lf 1107993270875504708) (lf 16577847527) (lf 16577847527)) (node (lf 3244397) (lf 9076897053841562697766) (lf 3244397) (lf 3244397)))) (node (node (node (lf 7305658333200028598407) (lf 14362632278) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 127554691580068) (lf 14362673238) (lf 127554691580068) (lf 127554691580068)) (node (lf 15906480325) (lf 882790748243132424) (lf 15906480325) (lf 15906480325)) (node (lf 1135041812513980628) (lf 9076861008551869251592) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 87420906365063) (lf 1135006073083625524) (lf 87420906365063) (lf 87420906365063)) (node (lf 62126769446929) (lf 123159664394326) (lf 62126769446929) (lf 62126769446929)) (node (lf 794711) (lf 882790749048438804) (lf 794711) (lf 794711)) (node (lf 3449251) (lf 1153056754067488782) (lf 3449251) (lf 3449251))) (node (node (lf 47832447049751) (lf 963862688898400272) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362543157) (lf 1008906383364194358) (lf 4362543157) (lf 4362543157)) (node (lf 1925349) (lf 1107976778201088038) (lf 1925349) (lf 1925349)) (node (lf 3375425) (lf 17180262432) (lf 3375425) (lf 3375425))) (node (node (lf 999903581552459926) (lf 1008898685709058072) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11806208974138999439392) (lf 1008901981559586862) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 15906726059) (lf 1130533264412213352) (lf 15906726059) (lf 15906726059)) (node (lf 3473789) (lf 140753058463792) (lf 3473789) (lf 3473789)))))))
set_option maxRecDepth 524288 in
private def p32841 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x69275acebd1d723ad28e4c57d0afe18fa773cee70d5a3baa778c6b30d623bc2746c6b31d19471e3d187fb0f55471628289d68faf1df43eb51c38662059275ec6b30d623af275cc6ad1d7108be10e8035054e08ba8e0c65b21b146fe05a810881bf02d406f469f8d6e1b9a34dc69b0b121a7a8dec6230dc546ee11182738bce09ca8dcc63b142d46de31b9150a36b0e7415d51b18dea46c23bdc811071e1e243bd51b386ae202c3b7c7f10edd46c64ed820514d146be2be863ea35b46b48d78217041a279a8d7d1ad13e2082c51951ad840a084c1088b3ca3571a6434b836309e146a61f1863e8da71b4c10b821313a1469e8d38211041627128d3c9d1040a297a8d2c0b501b9468e0f680dca28f02d40855145a28a451a8d0c225051e00a28bfc05d22fd467e1a38256a33b0f8c200519b858a19028ccc01d0b31465e2ea8439881e10e28cac6ad0d6640b28c9c5e10c79464620780690875463e18883aea31b088c2f18598a317016c02e8fd6a313095c8c3d0a50e11269e1628642934b461c4d3866b1349461e3368671137d4616043873d8e7a460e3fa870a8ec31fb43b051818bde095485287d08ebb1fcc3ae517f881e10e48bec0870f2f1e5c3f98708a2f7006c010810aa2f30a3417051778b321ae43308534a2eb175c2fa5173843a43ec11947ef879e0fda37fc6ff0fdd45c629e86be884b1034212516f8fe61e5a8b6c21d045d45ae1708640a2d3097432051658d7245928b3c7190e7d459632e853480730c8c2d180390461458e33d86d0a2c304fc0b3515f83fe0fac32140e5831a15ac10140e181c2004407250a787d2429a8aec1e307ae05d40f9515b83c60f6c07b81f4a27b0f3c89e51598cee19cc2cc51578d161b5a8aac3bd0c261b128a9c57107f611d63e287c70f0907fe0f481fe88e311c42878474a2a3150c306907ea29f27741028a6a8deb084c10689c48da7276c1088ada8817153c369416f8d6e1b44369865b0b6e16620b4c169002605ba204c40b07221022379c00d0dea1bca8a6c0b708f2037a221c07b0885452e2b886dd229341bc3df4443882e13b42f28442a28f3f943558ffca28b1acc3538fec9e43017409181251e423dca89cc5a3045d3c86092812300b23c84092812300b6015420b8f650bd244e2263c36909e60c44255816c898313042638534a28716c42fa514186320eba89fc31106cd44f61db83fa9de744ec77986b31dd944ee35586a71dcd44e622584431eea13b43538f7ca26f10541108051005144d62558534a2670a3415c47258fea1c92675cceb19d214d2898d12f0fa51e4e3de8792a25f1fd439e512d86e227d23a1c13f009a0cd40b546fb8df61d0a05fc1ed017d44ae05d810aa25317842f482e2a23708dc01447058e6a15c438287c88e57446c39551278c620b9a892c7010e61425e2ab863309321b743d6d0970f59448e2fd863ca243179c138511f844609ca88ec13f0345446e40387bea23305640af8028a22f163c3405115851a0b9a889c54b099d444620b8442a21f43f42b8510d882e17a4221510b844617a413951098f1e1c663f687188fc70f0c20347a9900e1ea2393c7e30e4d1f7e3f687dea20f196c33f5105a1ee142a881c6b70da544063fa878ca1ff17a4138400b801600042d28615084a1f7c3f6878e8e031c043d647518ff61d4287ed07d0f8143ee3c987bd0e8143e61e090c2a1ef1e343fa87b0a1eb06340ee50f3851a42d2878c1e903da042a877c66d07761b0a876c8050ca943ae37f876f06ad43a62ef863ca1cf0a341714621851a188411c82baa1cb15f434c50e38d5a1ac47c250e19f161acc7cf50df8b12163c31e50dd8afa15fc31e50db8ac2423a86cc5df0d31435e31990d121ab195c402c805100e1f923f4c7010fd1434e83787f6a1a3158431986d6a19f0f0420050cd86fe0fda865c36f21930e8c17550c7844a089c1d750c5a1820fe2861c28d057d430683086dca0cb18cc83250bf88c214d285ec6b70792188c36a50ab879a42aa85dc70707f142e6380871f02551c8638383f68e071c0c39050b7878a0a3411a90b509060aea85ac235078a0ae2859c10704011d9e3fd8766a163106420d8534a15f10c401447f9876e0f4417d860f0ff142b6188906b851a0f141d747f986fe19b41fb86c10e0f41f43c046fd877a183c32a87e50fce1c1c37e87a90ff21b14286906aa1570c2c1ab50a982c2077a853c1e9031607fa852c7f30e89428607b90a0a1471b6c322d06107f9190e32185870c89428631b8ece822303ac839410f821e0064088509f902242761fb87878e0a1e1a3adc7050eb5426e31a868d0db1426631985610d1a1b5a3e5c5610db91bc637887cb0af5425e3f5880ca12b1b7416c880d0eaf1fac3ab50938c6a42462b286dca11f18cc36e508d82c20762845c63705161954844c2d90fca1d4e4038752a10f04fc014508583d20802841c4ab09a1420611d8282a0ff195436287e720fb1fec3fc507b80d6042a83cc1e305fe0f441fd81f520ef1dfc83ac8070e5541ce2b181e30c660f7c36e81f520e3203c399c7c70e6541be4038804a0db0e4c1b3506b8a1e125a834c3bf0801419e1e282baa0cb0f4c2b086dd20c70fec830c805100e1dfa1ffc5550ae10ff61ff838507f9417e0f1855907a207ca82ec0ab03bd416e1bb83cd07f9416630283a90a69) (ReplayFast.packedGroup 6 0xd040d4527182b6052292ec65b24b949be2d48426a4a3095c242843aa47f05e421d40f98b421fea006c00d01f11d261638748a45b07ec1f483eb04d5486e1f281faa40302dc06e51fd897a470a8fbc5d9240d1c762bc8424801b1c7400651f5a3ee10ea8f3c2fb20c947762b481fc9f7b3f0c3598fbc9ab3355c6ac8534a1970f9c86551c3a2ca168401d87d32202109a8d5c06124a146062e58254a2cb16842f75163890a48123a6c74d232d455e86f925ca27315a484250e38bae448a3a4c0f90e9209523a6c79f0e9a0952870c5e304dd42ce0349200a15742c48b2508b8bce46aa83cc2f12115416602d91dc900f082c83c47fb8b9646023fac59d247d1fce2e691fc8fe31aec82c47eda1c643823f5c05724a11f6e325921a8fb3016c90147cf882a479a3e3c06923e9138620784e08f8b01a491647bd8282470a3ddc21d22711ee635b91628f6f15748ab41f583c607d2119c21d046508b610e822c846308741184423881a108a214c40d08511ed61b890aa83ef078c0fb41f383c607ca12cc21f04b1094610f82508877103c21d4255843e0952129c21f04a51e261f590b2887b103c21e413d8f1204f23b8c7890ee11cd63c487348e471f1c39147a78f8e1f123bec7c70f4d1d963be87648e231df438846f98f7a1be23cec7bd0f391c6e3de871a8bf31fac2fc40b38fd602ca3d2c7eb0f491c7e3f5871e8ed31fc43b447b38ff61eca389c7fb0e251bde3fd86f68f471fec3d14775900e1dd23b5c8070ed51ce63f687388e2f1fd438b46ef8fe61bba2fcc7db0bf11ece3ec85f88af71f3c2bd45198f7614623bbc7b70a311dd63d985188e471ee428c47138f6a14621c7c777071d1bde3ba838e827b1c8c09e40b38e2602ca006c6f700191bbe377800c8df31be400651ed8d8e16dc8f6523180c648c2902c0692409475611091d4845f169c117519780d2465a072c1e901c9102e35b840aa2b7158c8ad526d87c6433a0a4c1eb0291199635c86648533089414c426f844609ba136c22304d9119620c8464a0bf083c82f424984420922123c221048d090e1108242848b0884122426b844609aa219c4150865181635d86048da31adc36846cf8d6e1b3a18ec227063912d620d84b48483088412041fd83d207f2101c1e9040507ee0f481fa8dab1adc36a512180f24482885c07d221542f62a790bca4d70e8c1ce8366a4d31a344ad5267895613ba932c18300510b0e19883ae857b0af41ca82c28ef314641c787790f71498e01d91e4a4c3008406d525f8bf61892856c3e721591de63e3877882d70c7c0b5474d8efa1d3292ec5df0d2d460610f82c90c9a46028a5c5572295448611183632241479620685a123c9494e2079252a2cb459429a81470969443603e910ca3a7050c29a44c98992474a213c40d084d095e10f8256a4b70f1c1d751fd843e48c416991fca4b3177c8e85257822e021a139c07904460d8c13951838b6e460a92ac02f038e0222929c4dd087547be10f91eea4a3172c901524f816e14d2926c0772221492e2d085c70c9a17ba924c5e70d2d491e2fe8534a48b17ec921c6c70c491f5e38887d70bdd49063eb8710a47f193c2f752158f1a0222274c4e9242948f62a584d08fbb1fd43ee521b854a1694235921aa4771d1418152398042044a3aec21f0eb948de152846b01951dce4038773071d48d610f811f058e022c8c3825082a712f401d8152a407087c90152338b5e0232918c5cd091e10e2917c3f3043148b61a29204a1ff196c34c44d5844643fa269c4d30a3a135290ec069243948ae1e082b8a45316c48ba479b81f21c743cd52278b6248962ec85f4a44714ac29284ee8ebb095418287458eba1d12910c1930d2d487e1f0836507261002394c78b0fe61ca290ec5d1090a174e10f85d2a43717dc30a52198b1616340145217858a04328fac40f06a613849028485a3ea1e7223dc48508f614d290ac4e30a69484e02e85d0a423197c1d7520f8d8e1b921aec35d06c20eba3e6c7f50f9a15ea138c22304e1483601080e2a33f087c02d85d38ba6467a046c5fb0c51022e04580010119482e2068033084d47ae8f58624a307196c363867e8f1b460c3c65209806613da903c65b0d2d481610f85d504ad462610f81b9068a46240455203858e0952900c40f043e175412b843b0682135c34e51ff858a044a8fec79d23ea09528fdc04722c1174620785d109b610ea8fcc4d70d3547de8808798a3eb1ef43a551f18bbe47c486c51f38bbe1a848f8c58f0c8d47be1648254a3db189c8f5c58f0cfd13de20685a90976109a27ac4f50a4613da8f4c4ab09e5479e32d85bd0b31479625e8426a3c70d4c19f44e18ba2138421d470f81120db63de870e86d70dac1cd836c8073087401c433f843e0cfa3a4c7490e3b1fb438e51e18026003c0d151df801e06928eec21f04aa461c044433f8b96019412b433d867e0e4c19e51db83c6155c1ef86db20e207ca87fc07d21fd47660c68ba98ad613ca343c687181a0ef45d44687876e0ecc1da8bb0835707440e38f04834f06ac00d81a68d0704fc0b2462f8d0e1604341462b8c5e15fc31551d785160b628eac5c10491474e26185348dfb18cc17e86fca3a317ec31f51cf8c661bf28e6c0b501b5472e32d86809de3196c2de868084030e5c1c8856904013b9e1f383649d7b3bc47734eb9827e)) (q (ReplayFast.packedGroup 6 0x41340b58ef51fb2016c8288fc90062037c043870b225e1de470c8ec125964c6c2d692fb2089386670c816b0ef201dc05a8133021938669548e7f209a05ac77a8fd900b641447e4803101be021c38490a50e1644bc8808779058a460412a9003208a15e4965844722da3b0481b829b016a4ca42128f1f08ce011c07140dfa09a05ac3bc92a91cfe41447e480311dea3f6402d811508961114822903725be3c7c70c82c52302400c3a38125220244bc760804701bd38660b58779022a01dc9548e7f021a02d496b8ec08ef34104826816b1dea3f642ea92a91cfe41447e4803100b6039c3bc904525fa45fc04393150e161c2489790a50f7648148c083d520f11de6826816b24de4aa473f90511f923bd47ec8e1908a240dc97e84b98baa00c402d917f010e1c2c3849101225e42948b78425084e45b4118920504aa10ec22d84a709720ee418583d50516156c3bc526fa0a23f242d19045209a166c8ba5051a5263c7c98f9051255239fc826816b1dea3f6402d926f20824cb43569044a65b4aa473f8447206e409c993c03303a24c7690a84f6a52749bc820904d0bc24a4c81b931d25ea411298ed2a91cfe41340b58ef51fb2016c96fc02f24aa1e348f25293a63a49be8269293241a411225fc4bf24dd494626b834124a14a4e96f8f1f263e4a4a96fd2df209a05ac77a8fd90baa4aa473f802f134e4162984c53f092e1c043bb52ef8baa016c04492d18e1245bc92950e18f3a494a77ac07521c105ae9548e7f1dea015c968903700664bbc0438709214a05ac7ec9309264d4cae18f8230a61305ac7ec85d50b964104225904485a3163c34242cd8b4600c42e580570e161c2489790a50f7608c43f5918104ae0c2c1dc82cd05a21dcc3a782aca5a34aa473f8ef525a24c240b58fd9255239fc77a8709214a114482287eb20054ca601792aca64f480c80152efa5de3bd2992c11f25b94bee2239036a5df4aa49688e7ea5bb1f6470ece1d0e9505ae0b59026a54716ac1948083252b1cf41184e1d86da021a0b5ce1d252a41149548e7f1dea400c08f805725463f2401892ef0e1644040b58f4d037211449949037063e0c8c2d68f1f265a05a20b5d2a91cfe4b7494a9045255239fc80192a31f9200c477a8057023e4bbc385912f25d641448808e1d26520c7c1918f1f027e05ac7609327259505ae9958047206e16b40b552f38ad64212951d295208a4c948264e1da52a411497d81af255239fc77a9003023e015c0198e1d20a2020c385910109ed48362da91749c3b06bc94a90451dea400c90682771f924ca49548e7f00663bd402b9003023e06bc94a9045010a1c2c880912f241a09dc7e485ad084a119c81392cb1d8245b414d83231e3e3874023801901c54836914904c9c3b4a548228e1d1c3648342d692f2a41b0c7c9548e7f00663bd402b9003023e06bc94a9045010a1c2c89791011c3a386c2138425096e119c9568f1f008e4a8c7e4916d053648340b6532da55239fc01984b7084d197e32f831ca657011c265816ca6534aa473f8031023e015c041870b225e08c4993c5ad25f54c962da827722e94c8e023816ca6431724929531f809a16fc19a8246a63b11148205309a5524c2473f531b8b464b2a98cc5c100a210ca98bc3e120d14c562e480312627168c983531180660222987c14309694c362c7857f0d094c2e2d185c70c9a4adc9655257805a015c92b504da09a4a5a984d2df01154c1e3eb8086a60b119c21252dfa5524b7c73f52fda55239fc97e8fa8a607074404553018902469297fc5a125f14bf60949002a09b4aa473f9003209a04a47d440df8b5a10948b684670536037a826d04d25f7114481b504da09a112c82085cd255239fc02e90031c3200cc8bf8087091612343858709220244bc852916f23de10ec7ec92f71f9216b496592f9884e109429f84a708e61e943bb52f78bba09dc97ac5b50be94bce7e48049254709dc95151ef8b9e47ba978c5cf0fb14bae19292eaa5df4aa40438e7ea5db16b421252db8b9e00b408b92daa5d716ac11852e9a5be0222973c45f0c094b961888368a5c7112c82052e1897a4a9a96fc1cd1f514b760e58fa8a5b70b4c96cc087230e095296bc1231f514b562f4826ea5a700b408b8796a5a304747d4479780ae1e5a967c5dd0be91e5e918879701094b360358131016a485a965c035054245b2964c03b064608c2963c065068a095a962c5bf048d4b0e18883e706d14b0628d84f2a57f0f1486152bd82c2420a95dc18702914ae61f19068a56f44bc95ac7d30bdd4ace39f8719018d4ac601e85ad255a0c8c37dc7950df608c2957c1d322c14ab625e8426a5570a8495352a988aa4a5a953c5ad22da43ec21352a583e22542951c5dd0b6a4a86138826f048e42b4122529f8782100494ec39d057d4a6e2e08244a533010c1205297a08a4a56359902682d700f42138231096e05aa949c6ad20a14a4602d9254a4e7429490b9205004249ca90bc5d500d2429490b8254a1c30b7c870525380ce494a947c3e108051e6e031923105961e6a946c311066d4a2e2f3826ea5130a542cc52878d9218ba942c4cb08654a0e2c38624a5030f94203527f8bae4742884c5a5016200dc15280cb2212109293ed0dd22e949ee2eb92798b5e17d293bc5e1222149d62a284ce944f06f41a484df144d1f3e2fd87cea4e7) (ReplayFast.packedGroup 6 0xa8c1528ca9044200a41528417197207b40f582a3195244dc65a8cab2812502e03485d527fe31840199406a81316442c583a9073e45aaa03c1ed03d2044c87882c5022a4b62a02c2450442160c0145401872e0ea415f9400a8070f441fc48d383d607b446888d3005122660f488d711a6226407b8cdf08d6327aa00c1eb03da216442d8028a7ff04d487853fb83d607b465f93fb005208846ae82a1072e0ea415f8858a7fb11242238280a7f70e5c1d482bf27ea35dc65f863103da07a420a84171ba637a401b85d500d24fec6ae82a10b5a45b49fe873aa7f735dc20b8de900d2175420a8dd3006e160c0f681e9048a4fec6fe827b19160494043870927fb429490191ff84aa47fc67353fb9aee105c6f480690baa10546e98037075207841cf85a127ee4fec3c9879d084e109421c843b0a7e11a4253855b0e261eac24b80e7058e0b8443053fb80d217540f681e90e9646ac12a8ce7058a4fe609a8108a7ef17ac14253f583d607b411185e300524fce2c8863ca7e310546e985ad054200dc20b8de9117209e49f48c8aa7df207c20b8de90f7622e43a080a906da322c9f6c05d010d4fae95b87baa7d3017479053e78b06105c20a93e7054a216a9f3c1eb196a32e465485a5048a09d413b8cb118c232ec019805d0c9e17242f787d30faa44041b68427011212dc0d781c502ce3282463c1eb03da231c4628028a7cb0a8c65453e3822a43c29f0c02b008601346308ca10bde1f541b693df038a32c29efc1ed03d2022c1a881150216327a3dcc54d078e1ee29dfc217277d4f762dc85b7099942ee29e90bb0d894f6e35d86010a694f66112822305c14f5e10a893e833b065c0ce8028a7ab12ac26753d3866a4ee29e8c29305cd4f3e29d8472a79b19d433c8598a7830a2c07693c0a7970fa42b5819f03fd4f262c4857d0d094f1e1f4818b03f54f162b5818d03f94f0e2b5818d03fd4f0617783dd0c764252157c3e9033607ea155c2af07120aaa9dfc20d14bd4ef612d82e4a77717f4232538d87be4e329dcc5bf04914ede12e827c85d3098413e42e585d20e7417253b58c0e440a9b4c55f26d14ece12d836aa763096c935d26b05c54ebe2da8248a75b181c9bf53ab8c1e4ea617d937ea74f18ec16c53a5a0c21b6a9c9c549272509b62f3826ca74714f487753a1896605229cfc3c30dc24a3a9cec3c322054e6e1e186e1080d4e3e2b283df0d224e3a9ccc07504d542461ef9090a72f1b8c204509387b6424a9cac0f70eb70b643ad849685a30b4431453938dc2440a9c8c5430d891dee346830b0ef61b6a99ac2f126694e3e0bf86df271b41c40fb512781ce449a3acc2d90e661d629c5c545204d4e260a581dea70f177c31f42ad85160bc415651558a8645529c2c3f720c2436a239c45b08e54e0e17d93818c224dfe1e9937d8c661584876537b84ce3b9a9bcc6f90af54dde1e983f6a6eb0f4c9a6c55d26994dce345932f87a61b6a3f3c3e10801144e87686550a264cbc3f35371846a0c4c19b536fa0de4db62ab9040a6d7157c837936987be4d329b0c0d326c14d9e837908f8ac60f7c8475365846a0cda9b1c6350db94d860668028a6bf08d413e47218e421b0a9aec565208140de1fb877f20de40da9adc60d07ee4d6638386c4a6af18cc8765355900a19423b4c30b0ed14d4e12583548ed30eec3b453518ede1cba9a7c4af02914d3634586daa6971fdc87747fd857216ec123476986561da43fe86c2a693024c0ee534784e60a129a2c23526824d0e36382baa68308d419c533f8782414299ec4ab09e14cee22d8496a673058419d533780ea00a299ac63521d93b062c08ec0a667035c15f533180f64472876d0ed0db94cbe3d18472a65b449424b52fd8ad2429a97dc3c320a1400e1f59002a5d30f7c36d92e3a0e207d296bc7ad09214aa62b0929788b648ba949c63b0db949be404925ba0fa43ba843d08715e548e65c8863b16dd48be36e87ad092d46d68da84008a83150433586c2a42f1a3482a50878c762ab283cd0d30d851df63be880ea0a30f8c203504d8d221b6a822c56120830f6481bc68d0db5409e2b38576a007040c89c4fd982060b9a3adc75b0f5d3f263098b089f53029409c4f4d8efa2002798c4650a693bd62db86811d83163c3124241809a090275cc1710d120da2736c25b05c1396638f87309cab3ae472c806900ce395272cceb91cda019472c4eb980b2016c02e8f3088bb16b4965438f83a63ae21a8c057023e020a14fc1c525921cf4045417b8a3a131485540b3843a103c3858709225e42948b7916d240a10e421d829f053a0d441a5817b071e1bcc22e80b29cff01cc84340dfa52e114406f4e198baa09520b5c6850cfe0c4492d40dfa0064aa473f9037006605ac828904101be01d40398fd91e9a17549688e1881bf4aa473f9045206e00cc06f8fc90b5a3c8477a8ec09e434b2c09291849deb40dc8289041255239fc019904502d6413405a8ef502661c2490b810d05be3f6206fd03720a241049548e7f00664a5c06f904502d609dc77a8fd9204e1c2438685d5214a45bc39c92c704aa095c21d8f4d058a0d0426b8f2103de3ea40e58129245d41462259296a08b4a5c9548e7f00ba4b8a790c073247206b278fc031024a461498d4ef5a5524ba473f4e19a55239fc02c81bb01111de60448f210115037e80192a91cfe))) (q (q (ReplayFast.packedGroup 6 0x372c23584248fc30a94299852103da07a422284890fc21fc408982df27ce373c3ee8d6a8fe30a9466f8ce308d6193c5e447e1824a0c1c6e786b31b551f7602d85cb280d1cfe3a0836d0ef11c5e38b85a725961d041b6800b113200ac0f681e908963c8492b805d00b633843ee8d6e8e2f0494152889900560e5c1d482bf0a6607ac290852f03da1c5c39f87e1226e01342da823b09121fc4547846b1b5635ac67f81c500b6020c38490a50ba6377c32d84cf0d091fc6290853309120e5c36a8a8f08d636ac6ed8cff064e2ebc3068bb08fc300ac6a7805b024a1f842288d550b4a10943c680868e7f0494152800b072e0ea415f897924520e5c29086d516ca2d8c306849f16b91c5e0058899072e0ea415f873f0e2e48342eb826f058a04941528397074a1fc438692290ec20ce4180837f16b11c5e00582770e2e234e0f681e90fbb0b7c0894717824a0a9444c802b19aa02c43ee870b0e2e032c3f0c46b08a235523eec0570056021a39fc73f04ee354a39fc00b0bae4bd46a9430788d6442204dc7e10f261092005c3a9073e0c1c17382c511320e5c15f81ed03d2002c469802b0136192c39f8c61008a010c65a93e519521694181916d225e1d7a39fc64b054a0c0c3af87dd225e1f6c11786f18de201440228c708de331fc0218d54813714cc2908cc1191e0a9402284891bae11ac5ae809b1315002e18382c5113200ac00593e50de2169c8b6873f0ec22e84181864f0c963804660844b27d237b25d0c3a9073e4f8c173400b87520e7c18382e305ce22641cb82bf0a6607ac29081ed03d244dc244800b11a70454085400b809a07b40f59137058a00ac0058ba10c9607b40f59137010e1c2c38691010ec2234a5d0ccc11bae0a942358b5d0476096c5d58bb506ea36ea005c1ed03d644dc003800b01161c2c38691010e2e1d845d08cc1246e375a5d0c64b11a70c0c1528745996a32842d29328801707b40f5913700161d123b1c1c51b5d002e0e8864b0bee32c46d582a508d6002a3a2d2411a1d1bc601593e51952357c092864b06061d7c3b187dd06da1f6c6aa804f19ea1de431cc1c51aa50c1e3a28ba10de218e46388125072e0ea415f889911a6192c9f28d530fe21c343b0830707e634b23f8c02b03a21de2378c63917420e5c1d482bf11321d14469864b27ca07b40f4822f0e7e1d849f886f102263192378c6390e8a2e8409293e503da07a4089839707520afc09c89548c732e841cb83a9057e22643a288d327ca148429485330a5e1fc40158ca918c2169c8b6873b214a18e4655865980b647ba31cc5f70c9632a42d3802b22da44bc3e9873b043a005400b8397074a4fd465d85dd196218e465a840d27f21bc432c85990b62330c19c8325175d4fe62e688cb889632e231cccb11952087400a8017072e0e9402785b319420cdc2cc83230cb2232c5ce86390de14fd62e385ee97430e5c1d482bf11321d1446993e517424fd464f82cb150d4fd60f681e927f12e86290853311320114244839707520afc3a288d30c964f940f681e9174208bc39f87df0ec21f6c9f893f919bd4fc6165811b06052e8602281ed03d235542358ba116ba0b2c04d810919a9234e9f28d5f198200ac117874106da234c022804f191e343c29985290a4214bc0f681e924820d449f0c11319d549060df8d4491a73304299852109124f9c6eb4745872e0ea415f853303d614840f6913709121d146eb93ef1981231e1528a8e8e8b148429981ed03d644dc2448899009a010c1cb83a9057e192c3a288d3196a318465085a5118e32ac13785c50bba4f8465d48d3854a192c5b147458c96013402181ed03d644dc01588d3054a4fbc63f8cff024a49046b582c90b9e016c181874504a949060f681eb226e09dc6d58dcf038a171c3fa92410ef14fbe15293e788d62a3a469c64b009a010c0f681eb226e32d46308ca10b4a231c65582771976171c9f048c78592173c02d82550e8e44049944899872e0ea415f81eb073e07b49fa8899044208a489b93fb281200a4a0088c7054a4f9c6608cab05c6192c16488ee918f105c1d4839f197e38446e98de9118e0b8c6bb82c910c1231e2e6803704ea09dc6458dfd024a0174043864d2482459244cd3f5072e0ea415f81eb073e07b4469940511320b8c111802927ca216a44cd3e503d607b40f488c7282222647088d5d05920b2c01a8d7719ce088c0848029022a4fbc9f88dfc9133231c0f681e9022607ac0f6940f044600a420a8898a823231c0f681e919820b2c0898c9ea7cb50449f28cbea80b234c9fa839707520afc29981eb073e14840f68489082a00a411182e3281a503c4639411280a32faa08c2a1054a3572a07d40f05960b1c6bc540f8a6614a4290852f19ae0b24675540d83da07a408948d3a7ea0e5c1d482bf0a6607ac1cf852103da07a46cb8caf1b3a354446982a709121054014822305c6359c46382d327fb044c66d53f5872e0ea415f853303d614840f681e927ea365c65794091aa20a9c4698489082a00a411188971ace22dc9fe822f1b1e1cec2ea8069214a0954162811311aa03dc66d48d39aa20a9c0f581ed11a611ac6c584150052088c2298451050222daa04ccaf1b2e14cc0f5852103da088489b80290912362c2358874a80b32ac64f8ca9058e0a8c46353fb83d607b4a0253f5a7f64fd40f581ed2802) (ReplayFast.packedGroup 6 0x32c5d082e68197119c01b826f281a09dc6328c710162046c15085ad2596459c0654ba1893e43c25accc9b18f61b1c3588c92913322640038351001232ec643802d024a321c89185c50bc2178c8c58d73010e1c24a0388ca92f301349e948cba14a1f6467148c780ba45f49094899a1c6001a253c2770be911a6253846926110c160f4830514d6083c58247f1822604e23f0cdcb0fae35523eec129024a329a3ebc05d26291e6e08f8125193d1d8e03487fa8ebf02c408d8745891e1e6a39fc5e30c791bbe2ef912286a3002400383a903d60e5c0f683510dde318463f85b9226e0ae4638930b191e17ec3568c9319361b1c313471b83a236aa38bc04f0d051bbe0048007075207ac1cb81ed0d661ab43538dab226e0ae438b86ef1b7d1c5e6638d631e3e4c2c02d80571c4635fc4698cee8ddf07b40f59137082a1c5c8c18ccb1aca3c7c985805b0ddd1c5e6e386c70b7210540f581ed0c4e18ac2c990ae86a31acc1a88c7a8e2b1c542f185df1afd1c5671185e71af10d4600480070d661c5c01986a70d5a1684385836d22021f54213924b09fa1c6c2e285c90b9600cc2d08427096e0d4420b87148e370db43ea924b006616843859101084e12dc39f870922de1c6438d83508e7f388c71391831c3d1c6e2f085fb082e0db43ea924b0e12429438591010b421c5402d919b04a91c6602e843a8e2f00cc6588779039a34d238ac033241210942138467096e1c548918e1e8e2b16dc3778e23248a38b2377c5b70cb6460c7138d83085f17ec8c643519bea37e48c18df0801300246c986b31b0d0b4620a841708ad08ce2c38628845f16842d18d8b00a2354210ec6c707520e5c8f6862f018f08f415c4009995e07b40f58009018e00a420a8d8b006e105c6c785910016001c2d783a9072e087415c8d510c5216b423384250f2a1c4422a8c771b0e08b602e81be843b105c6c784151b1600dc2ca845518ee01742fa82771b0e359c0df921d0e123694852916f216506fe0e8808881930ca443140c7995e08846a88035072e0ea415c8593000e16bc314846704423544228844b1b16363c2d680c70f161092063c2231ace01a42ea81eb03d242948b792530876345c26b81ad06824812005c1eb03da4862004c00908aa31da004c0090bae001c2d78015002e17ec2cc84511b1600ac657844b1b1e002c042c05d0e161c24880916f241217446d0865b1b4900262288d8b08aa31dc01580070b5e32bc1d483970012013415c8d510b5a002c3859101225e482421284270462368423384b7063e0b42005c779039a34ca004c4511b16115463b8d9d195e0ea41cf85210a5e33e402984cf097a29f413b8d6705c600242258d8e801301a40f681e925b64ff2003c8990012365c65780071b16011463b804f19f2071c0288d5100561cfc1174007801232bc6cb88990b4a11ac00582a71aa2010c63b802b084a1e3c3ca87190e22031c00381231a65001e04280070191031e0268cf9008631dc0df8d3280171484299841d091200246578d9708d60e5c1d482bf151d002644c839707520afc0058cbf045a374c0048c8b00864f9421780c706a105361918b58818f37a40218d5d0b5a08740208d0b081a00ac058811b00c6255406380990e2a1c6c4e486ef0e820534119442f801600242268c8a86a34ffc673400980160e5c1d482bf113208b46e98cbf00560d446ae804d1a1600246fe842f0e2e1bc47084717a81a0b7c3ee8d768de319342e391fc885f002c1cb83a9057e22641168dd3005632fc1a88d5d009a00246fe8d0b19ce0c1e02b92de8013374c1a88d5d0b6a342c183870b0e121c948528009089637a40a98d77048709dc967415383da07a42ea87d923fd00262da800900b635dc13b82431b6e0c7c0e2815286a3049422e874106da0d446fe844b27da37a21a8c45d0e820db40929257010e4c2c673805b1c22503416f8d76845b32fc02893e504590c1e0e38778845b0114645812500a235740278d0b005610bc21683030e161c24897916f22da08b498d85ab063e37f470a84471bd2484c342865b1c350c0e0e3808a801722641cb83a9057e14cc290800b06060c1c022848927de1bc422a844d1b9e372c2d38350860f226400583030a66148438b841d08d6122418347178de231fc2d38451088a321c64183518c9e172495b822e860f2264005839707520afc4638303805631840228043008232d49f28ca919420c0c22a8cba86071eec041c7410f264792005c89900560c0c0058cb9010632ec2ce835127ca32a4183874106da11149ef8cb50a0e4a9a1a8c02b03d607b489b804d196a32848f281c70f2a1c449ef40838606232c005c303001622640418c9f0056047c02e80870e16440489783511952169c183435183d607b489b804d0e890c1e9f2916d1951020e9f1805d0056503416282df1956329c2ea825528161d2c65a836d009e020c0df8ca08607002c44c802b072e0ea415f81250e2e0c0c02e830706a2338ca0682df1ae61754a03435180ba193c2ce85c9260d0c1e09282a5005602c41a883071b9e01446ad92b3045d0c1e092830686a3193c2ce85c90fae495a181c02b0fc204941528de50c9e1fc4385875f06060b144bc804f1a065034670876306a125e629985210912372c2358bc88fe3167429981eb0a52148429781ed220244bc1178d59226e)) (q (ReplayFast.packedGroup 6 0x16b401e81e117f212e40438c611aee1c2c14d80792202326c0044bf999f6339c03990f08f1b1e3492a400799e6374c0a98d5d007a001c5fc8089039a350a5fcccb51a16054c6ae8cf31ba616b401e81eb0e1644048978427046212dc18f816d26462fe2003ccb51a16105c02a805b1aee324c0238006996b054c6ae844b1bfa33cc6e985ad007a071c95692df0f2a015402b871119ce4f8c045415399e6374c6618dfd08aa112c6458de9006601746978cb5263e36dc13b81d102a6022265accc31bfa1154645844b1bd201746798dd30066342c69a827724aa054e6cb8d770e1232d485281529a6b330c6fe85b51b6e1aac9128e1a9a5f38543588db6997f0b1465f4cfb823e365a679c45119db37f4661c6b31b6d32fe8528254996b01542ea80831a4a01cc9928ce69953012c24091a299430ea41cb81ed01ba038402482ba993711446e9803301c2119c9764c9383d607b4111807d005131862d6803d230a45b25fcc00f000d2ef62b281f4973f37b44fecd27010635e24c3d07707f122e603e92d4913315949ae907122b90d46004835118ca01d4639807318da31ec1a28c6118ee226464582a5072e0ea415f83a5073e0d94005898702022e7c5de82f508022eca44cc00906a2319403b8c8300ea31cc2ea807318da31dc02a88b9191e22648f748b9a1c622e24c4c2c9247647ba45cc00906a2319403a8c7318ee318445c82c9191e0b14643807318da01dc1d4839713120afc64582a50c9e2a624c4cc830bf61f1c32085df192d22e6632807518e601dc64185d500e631b402a8255113343843a5435180120d4403c8c6d01ce002c0f48139254a31ba1a8c0e718ee0ea41cf8c7305c20b1c005813912ad020e0dd92ee8017002c0048083195e048c08c8c7700d6336a041c129024e0484630806b193d002e0048d33194e046c0928cd300d631ba004c8990016114c04180ab00120e5c1cf81e90802469c653811b06a122660058453010602a405181eb03da226440b80289133002c22980830152206a42bc03d0b5a226422e4351a7fe334a041c8550016002442b804301060d446548127013a254a1a8c00b10ae0e5c1d48043057229bc020800906a20a84650435181060e5c1d4800b10ae010c15c8041001226240508cb50a4214bc26781c3097a27f2041c00b10ae01040158351001222e46538d3919e6020c98d48b9808634b242bc1eb03da215c014435197f222e465d800907520e5c11080150572356c150835097f322e465d800b00120ea40f5839703da215c01480430572356c4c4c2a114dd22e622a800a913343ec21248239a5e0b246a2479b9a9e0b1c66a47619a9e46ac6ad474987520e7c4c4435183d607b445b88b90051087664d86c71925032e29983a90a520e7c290852f03da07a417193e080a7074467d400b86a2002444c800b19763804643802d024a014c065821d1ae6016c182ce1d23dd087620b812503d607b41118029009e01346e78d5b08ba1d041b6808b039a34fa065c05306a2002c6438d070a4214bc22284cf001232ec2228dcf097a032c6ad81c7024a00b4045870b220212fc70281ed03d6105c1108029000e087470640cb805a4aaa029c3510016002465d889907520e7c6f28053058a0b9c7008de50b9a321c02e8125005a34fc8bf90f10946021c38687610c660c12029c351001622647008009197607b40f4875f0226338a005c8990012001c1d48397073e16bc02982b901963184647800b0896320c2fa827705c61d7ca068c648017323c0f681eb226e0ea41cf85dd0bb617640058c7305c601341648c69192e320c63f85290a4214bc27784cf097a136c5fc40cb8012032c3cd83a911320e7c17381ed03d60e5c02982b9226e260c29985290a4214bc65f85c50bba176ca078ba110461d245b78b6b0c6633aa65fc00901960ea444c839f05ce208c137940f14e12e866558d791ade1d7c66b48239132032c004879b07520e7c17381ed03d60e5c02982b9044208dc13b8029281e04e4411498985c650324c1c02d006632d2065c3970752014c15c80070b5e22640f683a9073e07a4089824305c5014e44c84510196014c00483a9073e127c5d082e70f362f2438dc71b1306262417889ae93070bb417a89908e37260c38d899e97930e7c1cb8400976b445c31347dd87fe4d9c3df471b85f6265a029c007176a07b40f585af0c5216442c9802900561144065889900120ea41cf805304860b8c225940d0f361f745e4870b0e1244048b78cbf24121c6a65fcdf11c3e48c46764bc9810e4c0c02e8dae8fbb022c38591010fba32d49048cc28fbb1f749048dd71b964b4c66f47dd9be2387c9698cec80a7001c2908397176a07b40f585af0c5216442c98029005611440658009074a14bc0298339099a05a40d787dd195235546b087790f1a48223eec7dd08962f24981870b225e4bac6ed845d19852ed60f681eb000e16bc31485910b2600a4015862b08a2032c44c800907520e7c0f486c708962ed4a0682e304862f24085811526063594665870b225e11746f14bc9996236bc6d58d5300ba16b47904bb5827214a4003862b0d8e14842bb84a48e93015c96e40cb9132323c630800907520e7c0658c7305c6173ca068c650162046c030874916b3123c2258c828197002444c80070b5e31845ac862b0c4e161c63f83a9073e) (q (ReplayFast.packedGroup 6 0x21c39e87ba8363001c2fd81b1090608ba0d8c049008e012c00780c10a6614a4290852f0536034c0d89101225e1eec6ac8d5502a604a469641b1891a07ac0f4870b0f32021c044811f025206bc69d85c90876135c87881a5199a06c4667448d83da07a402e805b00ae35bc67082df021108be0248047009603040708115045e1c2c043805d1b96340c6ab85a1053e36ba117c007225e08bc67f8d550b4608c431483290b6e376a117d101000e054c68184bf1be216dc314415383c201742e4808722fe1c248b787e10875032e00381ed1b1e0174065848b010e1c2c880912f091a120c071804b008e08bc6c58cf9084e12fc25b8da123da054a246c00705360adc3dd8d50891707b45cf40cb80ba001c0f68115019600ac01980dd090e362a065c115000e326c08a85c9018207840258049045e362c6a880cb01c20a6c3dd873b0e8245bc3c984390876109422d855b25fd032e2418006800701fc0038003022a032c6c78d9d00ba326c01585c90182001c0f0804b0092362c6a8848301c20a6c3dd873b0e8245bc3c9848a8197045400385330a521484297811f019612346758c9b001e43c2246c5c9000e1934246848323460384015804b00920a6c6aa85a327d512362e4805d01820784019924b0fa61f44880916f091710e421d848d09164bfa065c0071bda120c64d8ca901c200ac0248dcb0536355c92591310f75000e03f80cb04461fac00187d71bda171c3268989249616843e987d522020db42138087011612dc02c81af1a3a36bc0e291fb1a05262600381eb03da372c20a804b0052262402a93128faf030400381e103da01742e4917f010e1c2c384836d220244bc8b787d508761f5c5d087e11bae327c24387bb19470a6c07147e18ab616843f084249743156c06081e1009601246eb8d5f0b424bb43f0c45b25f11f5e003864d091e492c3eb8745009601243f04745890607b45d0813301b9000e111800703d607b40158003006600c464f864d13121d145d08075005210543f08083856e020a4c4c5330a52148429781ed1ab226246e54c9f83da375c4c48d5e974307b466f898919a91fae065807f000e07b43f58d77173f00ac5cf47eb80ea0c1609990f0819701fc1d4839f05c60c1402d80cb1b1e36743f987eb19b52e7e01980311b1635444c4c487056e038a3f5c1e90266043a377c05b001e00aca0340cb860a016c03f80c103c21bbc3f5800f005601240438d5f059a032a3f5c6ef00b6030400381e103da120c64d80e302660adc6748d5f00620b3404346ef80b6001c0f6864d23de26243a5829b06da021c0158082860b01fc00381ed1ace35bc6bc864d0fae353c0dac2b70092020e24180e280ff002400580551ac201fc03a8073036a0c140418cab1ade344c01685c925a2021a041c00900fe01d40da8d61060a01cc02a800b0b96020c0168ca3231232c2041c00900e6015400580870e1242948c086ef0592363c0418d168ddf002403a8073173d0c1600480550016364c65d8d731c0200b418241b580fe001c2fd800900e601d46b0805500161fac0da8cb91ade347401680870e1242948c091e3058a4e1c6fa41b58016002402a8d6100fe01d403980070bf61fac5d086ef03692e8601680870e1242948b793211a26269c8c047eb9bca32ec6b98d21005a17543e380871c121c2465f9386836b328c65587c7198d01fe6b0807f1bca1acc6d7407f9ac2002402a800b00fe17243f58079036a00b4043917f0e1245bc5d09253199d2e860048079000e123c9908d431a4d06d62e48c9f19464b440da47eb8b92002402a800707520e7c1708ba1005a32bc64f8cab0fd61fcc3a58cc10f3a17ec21d938709b6331a5d0c39f07520b8400480550016001c29985290a4214bc0438709214a2e8466d8cd723de33ac463925919dd2e8600480550016021c384916f214a0e7c1d482e1000e48c45d08d9d0bf64e1c4638da4974346ac3218ba09b2f1684212407f801201540058d931976338c01680870e12429403f8d2100f235cc3afc5d50fb101fe6c98ce3197600246b0808102e201fc3af8e010bc6360e89180068f9f1f3c7024d7f99aa48c46af4d779b1e336c6c98d9d0b8e3596247917e9ac7173c8f7825505a6336a6b0c39f001201dc1d4807d05c201ec02a800b000e19042228d611b3a359c66d92db195d35866b08ce919c6335c07c8cde9ac306d4384836d214a1f546ae87eb25e238026aecd731af2492c6b541b58116495c0da4d53a21e1b12320c5fb0bc219026a1c5e3224534e65d08d669a6b1b8c24e862499cf0124673447f8b72013c697847f086534be26586ad1ac106d665381b5194534962f191d09a1704740918c9e99f7064c0ec4cf383a602b2676cc9b0015339e2dd82b70489330e437820f111132d60f48853041621ba64dc4832345322e007803f001112e68d3893e82a70e5c290862b0c5216dc3684007800e322c22a8cec800f33cc6e981531aba16b401e84b90e16440421384b70e1245bc89780071bd2020422b92092426385470d85b10cb62fe69958684897312e408a80071bd201746798dd302a6357401e80868973001c6f4805d19e6374c0a98d5d007a14a429784b91a4a13c40dd80890102001c67984571bd2374c3858709220245bc90492131c2a47dc70d44b98102001c67984571bd201746e981531aba) (ReplayFast.packedGroup 6 0x54c004800b00aa021c38490a5045e01d46b791ef21c637b2117c52903c21484299852f000e000c04684511b96054c65c80850106002c0048055010e1c2c897845d1ab21c2485285af045e37b46b182431add054e00381ed0906326c09980e3022a338415b80571aae00c4043870b220207b4630815325d907860038003011a0784041c031006607b42288983010635520f0c05d011a000c00381ed03c20b342288483193604cc071811505360adc043870922de35fc6308cdf2462375a181c27719cd0b3600185d71b050a7e00f919883c3001c00190e303c108be2eb85fb07520e7c8b5927b0bae17ec8b4800883c3017400580870e1245bc8528009010a001c00185af045e07842ee8079053e15e42e68cc11e42129c6bf429f80ba021c384916f22fe10ec14f84dd1a4d0a7e24784dd199d08be02e800b010e1c248b790a5001201d4039822f08760a7c8f784dd1a250a7e004807500e627f2117c5cd0baa35e20f0c4351a72503c70c4085800e02340f08d8f00ba000c2d781ed08a2362c04284831936038c08a829b056e1232042c0331b1e0174294852f0012002c04388c70e1202146d290a522de176485985f51ace098403c84f10d3907860f0807719b60e7c20b808d19260ea41708d6700b6000c2ed8007053e32bc96d822e853f078403d8d1703760e7c20b808d19260ea403b82e11ace016c00185db000e122c0448709214a358c117d1d11b39078620b808d1926359c02d80030012111c31c8d8a82a7119c651408d82a607840468d8e83c3003c004804702a633e40248d510096362c015805d053e361a0a9c00f00120124023804b005602340a981e1045e01741668303038a0c14044829f0e1245bc6bf43059bae337c08f87968607003c00480470056343c1818ccd0b9a3592166cdbb19ba06c62e681b0853f01fc0e2870f0e8108be6e58d031aae33846d785ad023e0a7a0f0c00f060a00220dac20f1389054e00181530bba360a0a9c153011a001c00190e3001e35bc0158d790e92173466b81b1823e35920a9c08d001e000c003824b00b6438c3a4940f02a61c2485291ef04aa17546f64153801e0024023802b010e02240e38302819717543a6408d8896000a03fc5ad2591014e4ac814f127d00e63ca87110115000e03f80031b2600e46e78033011a35cc0d88de500a6054c2ea805b010e1bbc465870880a7000c0468d7300b601fc6c98081000e014c0658d5a8363000c0468d7300b601fc6c980391b9e00cc00381ed0362003c03b822f00a6338c0438d5b0e161c2415b9101214a038c90184670e3906c620b800300fe07ac0f681b11ab608840248028836301fc04680031ae6364c02d80391b9e00cc0d880870e1644042d68053008e4ab4683408d800601fc6c980391b9e023420b8c9300fa011c0248d071ab616b40d8829f1b6506c608a811f21e2338a046c00703da379404681b51ab5023602e80391b9e014c0238d07011a054e0948d3e811b16b402e8033010e1c2c88092ac80a700e46e785ad0066001c0f6822f010e3184385829b22024c140714039800e07ac0f684150096121c07191a305360adc08a8d5b006200e46b98223192600a46f2805500ea01e40438ce31a421c2c384912f22de45b491884e10b56380470487150f9d00e6018811500b6021c3858709225e42948b685790fb204cc671400380fe02040038003082e00e401580330062324c22281528073000c03f800700a606c401c86f10362001c24184171926234c02580470092337c6c58cff1aaa015c08f8087038e1c2c951912f011a376a01cc07f0006014c20b81e11926012c02380491b16375c326803883c301fc0018053036211146b5830500b6362c66f811f010e362ca0783068363001c24180c103c207b4007805500fa01dc07191a3056e04542228d55010e35ac1668cde80a7000c03f800707520e7c0f6841d00a606c4007805500ee0b8424186411936038c08a829b056e021c6308d510f360c1a0d8c053000601fc00381b10de30ea41cf8641060a0b820d8c0530b421074001841700fe06c46b3805b0c72011c96f8cf88c73001c24181eb03da326c01480e3022a088414d848d98c235420d8c305281e06c402b830708ff047c04343078e120db485287d5230235720d8ccd70362016c3fd40538006105c03f807d1926011c029811508fe047c18390f1199911fe08a807d21e2336c08e8d32860f0c1c03e811f0de206c2183c41719260124023807d11a60c0c08a80070906038414d830725c23352181ccf9023e3332029c07f0006105c6498049008e17a42d0800700a60c0c67c924b2246343a181c3030e164404931408d8f7616dc14d808c836314cc29485210a5e0c1467540538fa61f54880912f06da109c0458053036218e201ccd5519fe168c6eb85c70bde1f4c89780391b5506c60a7823082a73554065c28519cd000e03f8007000617ec0658153005600cc018802f000e07b424180e3056e355467a85b91a5e10ca0a9c0070362054c117c1151935054e0d880c1000e07b4117805d010e1c2c880912f0906038c23f829b0f76054c3a2447f80ba021c38490a50e1644bc88080070bf60304290852f03da038c14d82b70f76054c3b08d550446178c20a85b90866189423f915909a108be00381ed0906326c09980e319c20a6c15b80571aae))))) (q (q (q (ReplayFast.packedGroup 6 0xfbc6b14d8f8aba1f826c5c3eb20d50b6e31d82da9b0f05d41ab4d838aca457216dc0ed05b5358e6b18c929aff0f341bb83f89af34f2c52749ff93fe0ddc5bf4d77876e1b0a34fc69f1a9935ce28a86da9adf1a243784d6b876a2a5a6b3ca970fb22bc26b2cd5d1ac70bfc5824d618c863de26afc6350c863ec26aec6eb1efd0b3e16786d89ab715845f94d59846a0af2683cc6d01d6341a6abc3c726893556858816e9aa31bac7c74d4f822a1292630c67b18c1350e12d841c9a7714742784d398ac24a4a697c06b00e6075a696c3d118d933861e883fb0efe41d467049fd93fa20420aac4d509e905460c8844109e900160aa800502a1349e3788d25a0e207ca690c6f11d7207ca68ec3eb01c9345e1138cb09a1f0f4c6874d13a122449c5de4c938dd23dfa16ac34b05a91c0e2b28c92869b0d3416b412d8e0604b2687c7f71006148629089fc9a1706249324c9f876e327c1fd4cd599aa2ffa683d0b90e61340e0c1934e99ff043c76442cf871a0b3c1aa4cf987b607d267ad07d0d8933be0f5831320d533060838cc096b345547a68b5899db0de45664ceb847a4692674d085016a320a671c67f067533866368af099bf0e0c1bc8a2899bb0de45bf4cdba0ee0fea66bc33d00a2134a5acc5430c262d6266ac0e916a1333e1bc8b34999b0e8c1ca83a91951331e1d18395067133060828028997f02ac1434cbb9f1e1acc7d14cb9809a091265ac60f178d32c618980288eb3456c1ed8758995f05846304b6185f22d82381c7030f09326e1718c9b05cd32ae14982ea9953431c94483ae86130c241d1835504960baa653cc2d01d62cd2651c2f305f22e9264fc78120fa0d6264dc07504e1325e18a83ae992703a40fa4c8f875e431c14885989917322c5f980eb1659322e07480ed1695321e4c3915c990707fc8428073021931fe025843298ef00840d44c7385e62db2638c6610b310a6605c829898db03ac2b181f498d30bfc17c8bd298c310ac2694ba19a9642b25cfc2f322792d660618472965712b42664b1985224b9a4fec78707f126263c383fa93070fa41d7497f82fe157c0f9497b8c1a4e42474c29308b9234e14682ba91970f7499a417b8a5605ea463c3b7217506fe02d81be8fe700f495347eb80b648d23f0c3dd26c50236102808c85d3024c17447d98ac24f023ebc21727ad1de62b292e8805b00b43bc47cf878a4d023ddc03b255901860309202827b079409e46f18aca1bc22e8c3d90ba11e6e01e92ec8f2f01a470c438f80da0e3a270c06709c11e261f291388ec31a9c8ca474d83d21e22194c5bb06510b3619882cc82a716f40a9405180a24a6a3a4c3c327251d1602891d48e7b0f949e1471d8a7615c238ac5690aed1c3e2ab93568de30f7c36d46ef878e058433d833a8c73096c77345d18aba41322bcc55d07a61a2c9d2851887eb0ed417c83f48a43159483a906f03e60d2436d451987060ff21a6d06f0dba1b6428a834d0ee512fe1ce83910575129e0fa8e59025912362af817703e5122e17a87ee88bb0f9c736444788b614fc28c441d83160fa41b2435b85c60b9c05a933686b30edc2a043518c46102a194c049056e0922183c5b7085d0c1601985a10b920c14044870b0e1244048b7842709fa1c62182c5c900661684283850323ea109a181c35b07160d62166c1410cbd087602d918082a7013c94240f9807a16b421340918b6e47aa046c20912cd020e6858ca7022e334a015c0730359000e046800301060d4400383a9073e120c07c82e1043a321c0488c83082e324c222802b008e012463f815318d231c407084bd05364a9a048c00301060874046839f01f24f640488351086a0c140f581ed05a200a210ec007011a0ea41cf80f905ce17ec170800301060d4424185af06061144919862518e231fc14d803d254e12ec10e40f981220234001808306a2001c07c82cd0bba0c0c8e88c7b06a2114463f8c710446319463b81eb03da323c1658b5911d24ac4014804718d10b3607c82230122000c041808d18ca31dc1a88c87059a323c165864d0b8e0c1c6418417192611140238c7f23fa31a2183c1eb03da10d424788e900520c160258456859b03e4692800681f302440018083011a319463b800718e60b1c03080f9060a320a07ccc7306a231dc22286f118fe323c07c844b190d0246041800306a2001c0078c6f03da120c07182b7003e02346328c7707520e7c0f48091059a320c649807b08960b84636828103e22c32166c0030106023463283a90a520e7c29781e9086a0b34170807904ba31b427884dd03e22c62166c0070006020c63b808d18ca024402a82cd00f231cc182c7f31c32323c3a585fb0f3a4e1c2e88c96859b10d4294852f03d231b427884dd03e22caa048c2c505960b1c6478d2518e50236001808306a2001c046800f0266326a046c00301060d440f491470006020c09983508107020c645800701220232041cc8b000e020c046c08d0011020e64580070a5214bc038806f012e0254035806d09e2020c1cf83a905c207a44bd894112da25fc0bb8d171a260b1c6674243996a206a117c0d70c49032e03480ca83c301a43f9415380060d442d08007090600ac023804901a631a4638862b043a12fc19486fa811b04dc64d4085807a16b48b64083822a33b2001c0030896001c001808d010611440f080851b96) (ReplayFast.packedGroup 6 0x4c06e52f9a0ea41bc68952dd87ea49b46ad46d78c621b5a969c6e3267d448e1d991849d73190c76f4d5b9ab62aac1ee8a690e061ccc407930a9ab74be475c8d6315b6356c5ed8c0505e64b4a6add2dd0766448c5f183710d1a4ac43bf906f1ab64cba891c3b305e60fec3bf906f159a448c1bf851525d30c2c97452d386f24b4a75ccaab25f20f7456d8d63157a0bcc1d983fb0efe41bc6e58eb8a6270bcc7bf530b9a722bc2984c3bb12f54c1e110822304fd3066321902a94a3294460c4dbf9b7e2ffc982c63317e536fe31a8dbea60700fc06e52ff82f22ed297cc3f525eb0f9486752f1862e0da2977c3e50782101a974c68d059d4b26964877ea30b0f4c96d509b8efe41bc9a64ce18d1a426a1faca971ac60fd455e8adb07720be48c28ce114d146161fa8adb05f2358c55e83b915b60f4c1fd877f20de2bc42b0932f230a4d3475c52d3a1463052645c27f25a60a12519c37f070228ca528cc4906fa29421fac3f51ace322a84dc3d906ea0c2c0f185650de21de43bd880b01ce0a243b7935305c1359e1f18ca3878610021faca9707ea359c17e909b17fd176e2ed859887eb2a5c9748ca315560fd456d5123a30a4cba1facd63157a0dfc1e7828b07ea448c3bf52ed86f2301285cc3e921714986023926126454ba69708c8aa5c7181c308840b15cd4b861e18db2a5bb0f741ec8be299ff098c1414ca784b6432a645d2dd15022a5c6458a6924d6329a645c1151556322c1778cfea4d70f9c12d92e10e66203c37890910d1218c493552e187be15945de81f301ce05c496fd2df08b9359e5348aab19160a2c6b38b04a5bf0e8c31c52dd960e4e5c6b18abd152e2b6c17c837f07fa1dfc3c0906f20fa43bc2868adb07a641049a68eb915994b6e1bf83f8a5ab0c5c31c52d380864ee25dac3d90d2246cc2e8441d8b6e2ed2137d3c7031609bc20e52b7857216ec95b52d184ce0b82965c317075d4b2683a8bbca56f010c1234d21a0ea41bc69083a31a254ace2d885f50b121a02958c3cd07f1344e1ef8d12a55b0c2c404880b0ece1dbc19581b306ad4aae020816492ff0f5c4bf52a78afa1a02952c14506394a8e0bf855f06ae4d440f9529b8b621a02949c013003602b2945c2bf057601249625289889a13c2942c023002a037293dc049008e0cda704c68d1c11480e61092031891449e8c291270efd49961e990daa4b30ed415450a3879a1a342b090a2a4af003c0b352558676013419c51ff85ce0b8c03a9146994f29a48ff8c5501d6329a929c025002e036a922c56507be07ca920d2cf05c548ee1e3867b246f153436a4bbd87be2ef286bc68d21ad48d62188163222548a66168c3f06ee291290cd19900860cda6b2c5b10cfe16242fa4cdf99be2b6a6b1cd6520d2358c1f18d649957162c2ef8cab005148363098c4ca4070f649be8c3ea1f7039c87d51ff82222bc2634cc6917860bf462451fd87a615841fc9061208141ee17182e5052641ea8fdc63101ce0b928fac58f0b0e1a728f5c4ab23cb10ac88951e18dd23fba8eac22504460b8a7dbcfe71f6e0a9c75451d1a1220f7c2b292e2a3330cdc8988244a32b16ec31347738956152c21584cc869f41bc1a7863121210d3e1eb81e320ea41bc5de834f01ce1dcc14482e6a15f42bc172419b83360654014518ba30201e41704d438622350a8c4c3d718d90d3e1ec85650de20d3c0f94c978d72325a8c2c68d1599460617382e10bc609c289ac54b226945fe007810ca2fb196c872867ea2d70ed41fd4d218aca0f7c83a906f1a4144c619b85bf0675260e18889829947328c8988be88eb30a2c3ac516984fe0a1c037911ea2cf0f7c63651378082059a891c753224544c617982ef1785386e70d8b2c891b203c399848ca24f41bc3784405880a0ce21a6c3dd0ea60d326b3c75915e1358e5558d631acd448e8708af0849f0f4c1fd424d849e09349bc511780e6068a167c3d520de1dac1678772a21f177488f510980d602b287dc56b040543861ee80ed274d42ee1ee82d98c6a0b6285cc56b033e080a859c5e50d311d6631b8758a15f179c34c509b85ee0bbc5e9426f84de0da2835c52d0a3e133a826c2ff07f93c7e37587b88a270bdc1ee86350a253bfe37591029d734f2c57f4e6da37e003c8d24da19be200fc6d04e598ac248ba4ffc9ff170d358e6b18d659aca2b6a716c18f26f50cbe1d1832f057531ce6398b869ac70f146b18a810802388e1e2839b073a4d142044e1f87aa426a70ec58b27e5329e3bc868d194d386e0888bf2880b0e6c2024d278d1205c46934dc78bb2371c34c4e198d1a40c270ac68b0ef1358e9cb8d629a4b0f7c2b28d25212138467b783471f1d38363198fb09c131a2c6174ca7966a30d46168ca720e5364e1ef8d929c0b0c441b24e019dfe403c08f8e829ac7358c56d4dfd83fe01cc8424df99eca3b241698f789beb1b8c2034df1807e02b26f6c67f067137a603681a29bcb1a343bc4de38c763eba6efd06f0db109be2f3807504dd376e2ec86989b9f373c5f14dd7a3c201b40564dd38abe0f7c2e8817f1a49373e61a8d9d1669372e1ee934c9b8f16042fa4dbf8c7631526ddc68d1f6936761ed8d9c9b6f01b40d44d93851a0b8487380e70c62364c5de4db387ca10026d7c06f251536ae03782709b4b0f948344da1803203726cec6350e06364e83890909ac7)) (q (ReplayFast.packedGroup 6 0x2b4c1078a60836b06d463f8a5f036b08540da4c7f841227422dcc5b918fd2c3e5888379161d38ce08f811b1c654cd61da83b71535292e2848a4aa64b030c5304a4b89fe1414525532193ee0de44fc52ed8ada1f5c369895ca5d3063427852e380e601d470252dda77e2574107895096170be45854cb1a18e32c41d74f6b85960b1c7b552d58f4e15c2951c5890afa19fa6f6c221044e37b24f6c5090a0a27b26f6c5970b0a37b294bc55907a248be2b8872b03e944c61e68354946314242828a3099c744c4671412d825a0ff263bc01918ed344e8379075051a0f9c689520d8abe05fc0fb51e187a6427c9a6517f9b0e0c2c7e5876ca2ef1f84869897a8eab18d42b281e306160f641788fcb0516202439687550dbe07cc1a982d6a2af434c362414b8cce052a85bc30b1f95384610e9187252135362df8680853f353414f859898e316ec124402b98e200aa5bfcc71222d2dde5bf8b7706e22e1a519ca331c22302a72fce9b1cbe045c76450b1807e469284ec01122fd350e008800f0215349e02180ac98e3008400d810898d342c46388534853f0a7c0128108978702ac13e423b8476027c13e46cf87ae4a8a16dc56101da349a0cec2db033a0d446a7419d98d2067458282ff0812473c90683d305b62a5c6b58bc307d64f0c578937d21b6181c971861110220f1c5738787157a153c1fb86cf06e22b346a18a80978731a45e18b04a0af15348814d438316350c12d93b323ee322a815c1e314d135ce07393c699ab415c9a542db85b62c1a5e1c2ff1ae50b6e204819d239e2f0c9068b0508120b6c6348cd5150133764088cdd2139335617f83eb278647846a78cd5159a0dc485b8abc99ab062c13f825b22ae0daa16dc2db18d2190c6df8ced20550b6e9068b0503160fa49e390a701ce15446df8c6907a61b744068757101241f417f83b715562bc416d922f0496143c70286c30cda2af2634c40915b52f0e0ce8409160a2f0c634917704160f4c591860f19a9497e0c292d4a2ef31a459e83df22ed473e56d820b14d12f0e2048b05239e497c5e15203a13e17425e1cc691786183c90151cf881231a49068b05278e039c8e7925f952e4eac57851cf9786473c61f52298ac218cc94b520d833a10243695177978630fc307937ca24f05fc5da44a781d2129a381c3dd0e054496892933aa1c715ac8f44d2187ce34826e7c60f1b9d3f4e1698fd29c230fbc7084d738c8636fc80542cfa0de35cc16750c5876e1b1282bc3bb0a2b41bc97485152081360e2f291768e5f360c3978e838ede3a0a7e5c28b07721bda741c68d1b0d373e33686c09b0f0c2c1b98d869a4f18ec99d414b82960caa66ad37d169512361ef848d269932d683e897a989f0f9c12d83df0aca18e469383668643373c66a8de516a10aa63a886f706420aa25e9cbd3189e2f543088c5e97a72f4c3068cb497a748345e9435187920d42708ca330706287a700c23707e936ee318827e9b530f241d744898a9610ac2444d5b8b7618926a6c023003a0422528c50d24b524e61b98356923315fc3404621808e05921fac0d9057106760ce8a8085bf0f24311928b217906761fa8d5b25ba06746b18a6905660b7c55e436fa0c24d7216fcd6305be29a41ef8adb0766449c1fc42df85be4bb460542df86fe0dd461042b384b60f9c6c9427f84b60f9c873423987a643120cec3f504720f241c98d5b25ba09fc15986e907d60a340ce911508ba0b84566825f04ea437c34c868d06dd067611b831b0dd20fac0828939159a0b7c8738e1d21be067216fc939159a1ba41f58d6305bd0dbe528900e84ff0fd46ad92dd04720f2448c836f057a0fac31090e721c609fa310cd631ab60fd496e8239079224641c98939159a1ba41f582df85be1882528ce83024a3b0a49cc3eb04b618e41b390e7033e455a48cc6e907d60a346b1911508ba437486f8acd0d0243646b1868d20623f2c82b8379064a302a1b7c3f50472356c18d92dd07921ba41c983eb020a0dbc566891921ce387486f932103391fce25e87f29233356c16f92dd07ea08e41c983c90dd20dbc56683eb1ac618863108dbb27861a6a1b7c10506360fac08a825b21ce38749e5915706de066c06c84a4833b3dbc7c78e11068a3ed479585df033a1a82310cf8f1f6248a43198a5086370fac2c685930c7a475211cc3f51ab6188486182390c46353a11cc3f51ab60a3431090c307d636a41fa8d5b25ba1bac1468621057208dc1108d4d11120fac0f48cc1063608e499a90e6847308e41108115264a1292310c3f50c424b7437583511a9d188696e86e71ab60fac0f483f5051a246492f893911a636a4469888903d20fac3738919051a353c566862101b2186c660831b264a166487385df1b7524e61fa8d5b25ba1b9c0f483eb1232497c1468939222a0b8413a90df21b22b343468e0092730fd411b8d5b25ba045437381e907d6246492f8889051a24e466090e706364cd686c92dd0dce36ec566525f87d6096c87390dd1a9a08dc06c925f11a535361468d4d07d60a3412d845d062e439c70e8cc0a6570bfc8324da9a22a0b842fd825f0c7924e6083810507d607a41468239046e0374014831b26492466863891912720bfc6d44d4d87d607a46a683aea64b0a3412f82df0b32186c973431b8d720c6c1d75321846e00fc13e53158b1a164c31e530b8042) (q (ReplayFast.packedGroup 6 0x13cc0558a2680c7105c35d86b9044216642df8d7c800309d4000844d285d00060f08ce5214a1ae400080632356095c1a084370c9a179427686a08c9b45bc85291ef04ae0d0412a82c50d361aec26b843b135110de0f0916f086e37142268db10d221f6a21bc1e1214a174c678844d1bee02ac8b787db09ae02a48ea4063800209d40f08ce522de11346b8843b09ae10dc4cb8062886f35a41d583990a4e0e8417192311af6336432684011a6204d41f9810f19d232b409389ae80c709d4a154001a852110ca14800104ea339469a87d322021aec0318069086e1d0c16489a9a70e37ba3a1d42107320e84200943307e6073ca1b443787560e8417185df082a37342d08427096e498c27b8d051be6074c3a1406384ea50a467286bb07560e8403190e905c5018e5bf8d7128420e641d084012866018c66c80a9021e0fcc9e58527074233a46568127135610dc4d44b7f9ae2018c66c94210732149c1d0840128660fcc0e780ab01522dfc4a3812719d232b2a1bc0ab141950a613a844d284250a403494358d5237daa19cd3d00d234c2a10cdb100d235a235fc6670c0e1afa0f0c27b03c23654672c6b31b1107863e8827504f634d46da8d75089a379c90e827b04ea1f4469a8d75089a379c2ea80691c16508412a874b0f3a1f6c26b81e1132f177ca1941e19aea0eac1d082e31c060784672806b026a043405a8cbd1b6a0e641d084011a82049c1f98996a8671ae434b54318afa1a5aa10c27b1c1609d46ba86bb058a0b249c38e02882b1aec35c8221082a17042cc4d358d7614c41d685270a3e088469a84171b7217046c194269b731aec6dc8dad2496464c6de4db9882e1aec29886b9075a149c28f82211b72360c2cc85e1284250b63548de0a843492c3548e24a2cb384c9258dd49b7316ec2df8db90b9635f63578d7c9b731fd43578e169a6b5084a1686b3285e1aec35b8dad22ca193c86e8dc91a6a36e2a17c5c90b9635c2a16c6bb0d72088420a85c10b32177ca13542b9ad250a63548d80a84f1acca12c6a71b89508e3598db0a84350843598dbca843492c22986b31b59507e16480caa46345bc85291ab1af648c46b852c987864b22a0ec2a322d9506e29a801908c9270e3068d52936b506c4e186131369506e308860f136d506631a914aa82f0f442ac91528eb303dc3ac54158ab214f4917540981d64a5a958c37925614fb62b483e503fd4fa601985a5084d10a62d68428a6730d048529204a5ab00c4043519180b6021a3edc5d52321026e235803701361f6a72bc1b71cad495e96a932ea29315642b891490de145ce2b3933c93f7152c2664429a2e610a24f0c01b24ad25064f089fb02222502202c3bf08092d963088b64a5931b8436850838a8a420a923d3dd0c4a1aec92351db86164bfa655d2c907f932a617d916a98c30c4499c4ba987821f9a30ec3b705f6183c9ac916a8a5314a44ae83d327da4fa430e86070c4625a44aa82fb0e1e258230ec52912ba14e44b193ed27d215b491d895907660dfc4b0896912ba0f4c86d86eb10220d443c389550a6f0bec1fb45298a72258ca0984ab0a521a24346895b0a6e25440cf8ba88a6f4fb4a09896912c218cc294868907861434287908f07be203472c870101ee12444ab8435281213d2294c9690a5243444b04529901e1ccc40687010a72258ca0984ab27da4fa44b485370786187435b88171036143428789610c66124424b842b23ca10d407384cd0ce615bc284893f0e7a057c0ac895118c2476c8ad817112ae13d427883e30a5232a42ec85e71956025422b541389fe2592a08c37107ed503e2b686eaa5cf0dfc8f046778c2e4b9a30ec61d0cee1b5296dc3b325b53186287855912c231844ab915b0c6e03dc9964c618a72258c25593e923ca142449f815927da318429b842b099a197c9358952a81b15b4a05c6eb06a15026407873307be07bc2ab817103e6467496e540787be07da630c16118c10c1602e8304845b00c4116520d87ae4832681c1591a0534e61ee8d38a80b151438a52738752000c3038397057d02ce03480b2a3ab01cc939435ba3aa0d6a3bdc3d90ef5354e29e8d5297bb0f645ee5401938e140453f53ff94aa08244e353fd877a1b0a9fdd15515194d169a2886a99eb0edc67a436b8d2e0daa95dc50514c93a1e0ab92ba9987330c4294e5f8a7629e2720c5bd086533e60748cf89c6717a42cc45b99cbe38cc72081251d0d121e24385b8852f0a5c30253f9878e1b5296ad2d5101d4fd62ab932ea7e70e6c1c88338a7e3155c1e991528287050c0b353e784424f9a675c3c5057633ac15f53ef87a6452a9f6c53d12d502362b6808ca4e312bc93853e98a76257a4c1c1e913051d76164875ca7cf089415d496d92da2c42585c3b7049d25b6585896ca57712cc95d53e5a7ca2a341798a86a7cb0be41778aa0a74f4e9c4a953e3832638129f0c5b10b6a0ce23aec5cf0eb94f7e98c8338a7af0f841f1910aa7a714ec29c8ae2811b46c4046856d23622542046c08d127d4f063468aca865f0f1419753a7841a29529c9c27309dd4e460b0905ca66f088499b40d581aa00a2938c31324e14aee18992baa6f74d9c107937989fe2b629b3c4ff14cd4d8e1e883faa6af49ec06e53518a7a14ec5754c8f878a323a9a5ca77041e29529a2c20f109d4d0629e853915f94cde111827c98ff) (ReplayFast.packedGroup 6 0x12ee01b859d0136072c000924b0fa61f443ea9101214a0db427084bb18c632cc01987191b2e329429882c5059222e46564531806e181c0008221043a32b431691210b7e17dc3518cc489c3492c3e991010b8e00dc32480010a3e14b49f491c318d64c7c2668b948977492c3e991010002138493184bb18d64c7c64a44e1800200dc324924b006618c40e587d506da13841d583a10a6222e42f484d500fa47fc9e591108a6318c41d583a105c648e227bc62d19ed13861d583a1022a04cc8c8808705ce015c45c8cd8839707146e6924b0fa644040e28dcd0002072c931931f1a09072e6d88dcd07320e8428f852d1be6133469e840109760fcc5c24037838a00dc6f586b709c212743718dfa806f000435d86b90442105c01681cb1ba237fc67385bb197a18b42cc8d95006e35d42e285e11c060b241d68423889a32221d6c12500b64b620e5c6bb23260eb40e282211baa16ec0e589ae875b088421183ad22ca16ec3168db8875b105c35d8531075a149c28f82211b3216ec6c186a71b4d108e3e991010b42113427b85bb09c2108c2338033084913de00092630d5a1852270c6bb0d6e356a0e2c4e10d4213dc21a80010a4e147c2968dd109c2133470384bb08ae1cfc0e284f11a4613745c9473f9b6a381c1cc83a71a120cec1938b74838b010c957402f80ba00bc0e2808889c316fc27045db926e18cc49744f789ee1a8c27b85b509c21aac6e044f78bb616d400084e10e7e00cc27b92251b4e037c7148ce7241233249678795024a360438891908e7f10d435c85270a5a37842ec908b11ce35b227bc5b500024894303852d0a3e16d427084cd0bb600046d38e29097617d42eb8b950c9600046ec8e131c4a00cc2d292130f32440427b87bb1c424c7c688464d9076183441646159a1a4c7c70b45f79bc2037c2358cc88bb711542da80010bb632542fa85d90d4632622edc5b509c3000435c86b7263e41ac33f443da36202344b341e18da64bb44b341cb8d5236b201cc5f70c921852016c2210b6a176a000c43d09c2078413b802d0072379c6c88db100020c146f781cb249510f601c802d1b22193400040398002078413b82210c5a16fc21e80388e3301640dc9310887b1c6421e8d948e331c640948d470d5e34da38ccd890d5e368a352c6bb0c9218f46cf403983c209dc00082210c5a16fc27086a1006636d470381d1007213da350c6b30b831ab46e044e18b8200b40f08277044237346d68dd10c5a16fc27045c1805a078413b82210b82105431685e71b6250d46f3464d825234f20e5c7d506da022c0e58d3c8c5b1aec35c84171c6513863578ddc88471aec35b91950c4a0adc2338c63006e365a016c02d000300043268c9c860b1aec39f402d83c209dc0168db5060a16fc194c6b11c0d0c160f08277005a36d402e84350d72149c29683051ba20ca470386a52116382a194c03303c209dc6da86bb0d721adc6a6867f046a0cd425b8d09038a0224385910127d2108c6ff84670c590c160f082771b6a10542f386ab1c1500b635981e1005a10542f39424805b26a418281d1108a37746c685c900ba00b42708718805b1e7c3ce87110faa022401687f5005e32dc6ea8d01066a0ca2270c4d703c2138468d942d0d72179c1b186a089c3135c35c84e124923782422c6af13511fae3568ddc8e8704a46a344f98e1245bc8fc87da887b04a46a041e183c2000414241e18be208842da85db087a26a40f086bb0d7210542cc84f91b9a00cc6b88d9102e21ae43a186890d2e1a640cf8193068207443f588450de21d2e2b2938c8e8735c46fb919f0ba71d2c1b681be89f313e42e9921d0c9a36122e9c3ab0742369c6c08e1d05c623bc71244f98d720e641d086b70d2e1a6426b834109f2094c6c244f9a2c61f6a21ec997135200041108c890b6a176c642874318ea17540348c7907560e841d385d90bae0d9c64c82e31922174c1a382c90e962f9427c879d09ae18cc21e47438bb6321463a86bb0d7216643a18c9911cf175403486b90d2e494434c474398f231d435d83a1074e1a241b388e70e85176e35d86b9082e176a4d7c6bb0a620eb4293851f1bc2373420b8d829357485490549a98c9a3722477c2c9283e18cc47748e787560e8431882c905c61a34473499780024fda482c6bb23251d0e31e8c9083c3000414285f103c113e63458be083c308841d383a106ca000414285b5026a1aec35c8599082e0e9c1d0836503c219346c285270a5a105c27c8e2f068e1a2c482464d873210de1d086b704a7100437241e19ad234646d887c71b8904d635c8dda80cf4b748e7896680c706d44ed8a69040e2b6a000c27b0002018c2268de680c7000413d81e1214a36d413a8d751b2a018c691916f00d217543cb92050fb647bc03082c5068210dc26b91f31c05018e35d8065258e0d148f785c504a2466c701400183c2429413a86bb07420e9c672800106ca018c2e591ab00ce1ae4293852d1a32334403581351a56113468f84f100d21a848f785df1a5104d6293852d0d120d1c90e84f304a6347c16492771a51019e03292c723c609548f78dbd1b8a0b149c3406384ea0e9c1d0800106ca0784672916f07561ae42938d1500c650bc6b8806709c210ec6c084d70d42177c171923119b204d40ff810e80c7000413a8d151ad20e9c1d083650a4e14b403185e51b02)))) (q (q (ReplayFast.packedGroup 6 0x137c441488f88361a2c454483b8b2220ec8b3893490f7206c1e985910feb0be48b5441b8fea160c20b841b09fe20b4441486f87d2062c972486185f647822c8c583002e105c20d8243198620b42c8481f82064f1a40dc01710dd1fd612188888c5b040c1f591148b2b41d4837905f0fea4cba2c5c3eb1fb10b4646f926511ad00962b585c4803f0f4c20b932f0d1213d40b8905f114e436c457401785a221ec447862d10c2005c1e087e71036007c01281130c6a162c2ca86991c3a105c7778ed91df24874774481b8c5a218440d8861002e0f043f3887b115e18d444f8e1d0b16165434c868d103d1fc607387f090f70f9443d492987c24b92492c5570fc124461ee94188c5b005c93680170b16007c316490b9dca3f4c80548a387c6439a44ac8431dc521ee867801690b7414c7ef82c92019210e7e882d32011207e80482c71fb5206e07b887a8fe33dac6fc47eb8aae15c22c1c8430486142444444a7925218cc492429f853e207a00bc2431112005c5ca429f81d6235a00bc2d1002e129c1f282431112244414f44a785a2005c12188890b061654834840107861a0425389110e7a1646121888909fe220a253c01710360f0c430885b112a1fac17788a2853f206c92985910b16160c2ca829f10a616e42ac808110c2216c17784a685a3359c1684017802e0b466308408802f0b44052801f002e00941e1919d1b66127c3f8464da6da242a168c0a70c9a0b423f8c0e30fe131ae30888ca98c3090c3714b958a12210a5c9c3dd0c7603b472c49238756248a5c2c0eb1c292dfe8699154944f0e641d589af80020ae24d4c20d0e05265e1df928e927b092414345c58206171249bd157212124ce1e88ca8925f000c699864f1a7d24b617e86549247000415d491f870a25ea48bc00107560e6415d4911903608344294905876e25ea479c53d076e505a477c31123311f0e3d287c291cf496c3e048c18aaa156445348758a7621d2253c3db094d22e634680de916b000495048a38cda3dea383c707280521161e9884490cb02940ea48458766426c8c248318dd60672390c3b70e4120b62b592e890570c441b2c3e106c91fd60b8868909e91fae1df88648fab189474f427b84f6091a3a1c7431c760474748474382460464723464d8b16160c2fa46258c4a048c0948eac8c4b39c40938e388c2b046408e8e388bd339140918e8e8b83030c74f459d8ace13ba121c4a30e8616442c1849d0486189444785c11222248c3068007122e16442c5863d0c66413c709859c8b8312742e082ff07a617a4496893508b618cc9bf8e590c9a039c076913907d623ca2f4c87b076e0bfc319915110e91706415882d107620c41db897b0fee106683792648487128c3a1841908361adc2a48243123e20dc49985c1115e07a42f445c1803e00940f7820b01d6042c66985c0848721ec31985910b1618f42a486b709461d0c00f8419083600943ea82430a6a16742b4810b1df61854415891701d6228a3eacfb11a8a16723a1c74308111f4e1ef937c8c9b24f449684a30c9a183449a88b50f3b116c31983df01d639623a1c74308020e7c1d0859c8e870e5c1cc859c8e7f159c278472987ae1cba38cc3e525e51a961ce84008d430f8c8bc462d9752447a30ac81b0416214a2fbc2a3010917a62b485348b8f0fac9e14429807a10a22e2c3eb210917062c8858b0c7a128c20b801f0832106c012859d0a6a3e6c7d88569091e042c76a459d8832106c2b985750a6913e618883c526c913de17a913c89770fac0ff4407877e101a211c1c10009105610489dc846717ec2ff82e6837315f4119405980b206e212bd0a522de48fc12b41b9806206e4044435b8cf63182194c3bd0c1e14f436242538b6e1b1c8e541cb83963c9426f8f988397137426d8f28838b169ca0e4181a6962a0209dc409080201f61e186e2806f17ec8d78624805b15249644001800200b403e931f088a1144229841507320e8435b803704a604ea01bccfd1b6a31f46d894270bce35a401b929082771acc707409b8dc638aa03ec02d08a201f42e08db480fb00b422886a1065100de384933909f100b60e281cb006e00b42118de6805b00b422a8c84806f072c0e2807d1bce07146d880370bb21aac6fb4037838a16d401b80010d761ae411085991b222304325863d1bdd01f601681cb120a380c6e88033006e169420b800107560e841108d95013632f402484bb117217a426a807d0c5a0b9c1ad9111068216fc09991470276135c0cc8e0703de348c02c81810e52482225dcdb51b2a380c6ba85cf0592074482c41cb838a072c25d8dcd120a376225dc1cb097613da298c06d19e513de0e294230d7611348c98c90897712ec04084e18bd6115a25dc41703961aec35c8221097617142cc85bf0d4112ee2f580370b3a12ec88087d30bde193c35285e5228912ee01b859d0976193c2f787d506da00cc90492630bee07440df808b09ee1d0a25dc4170d761ae41108d9f0bc248242cc85bf1b45072e01b859d0c92171c0e584bb09c2363463c8d89006614c42f791010faa0db43569263037e368c27bc001044216fc98f84f68bef00046d68dc124c64c7c67e45318b8e19242ce92b489c307146c844bb838a11346c841cb839611340e585c7006e19242ce8221097632042f787d1214a13846b6862d0b7e1faa270c2c90439) (ReplayFast.packedGroup 6 0x2122154c9070412213214ec63112160b2c1648eda8193199c04d83e107ca0f2c1118221064600b406488c9112e233446d868d26da202c45b876f1b0e2f0c42440c98cce0c8c04d839101920a7436a40c98646165c04d83e10b1a1a6430380c8853b1534431867110f903261f283e107c6199c01680c90796164c2c691a90aae0a7448488f5113a239417887e10772078c14582a910110a762ab82210d1a4db4406875705b20dd46e1829c85b3088c47188fd05160bc442182d8853b1a341dc83750ef63fb414e8fc0819322ac48388eb019223ea193c28b07721dea191c09b196e0f941f083e3064619b4431432391fe22c448688f101930ee40f1856505161dea04dc0c90d6e0e646fa809b20d2161406486b70b26189c193849d06450c9e2c285970d6e1a0470b8d9919a60bf42518838813741a42c2859701921adc340859311c232dc04d862711ba385c306849d11a1026e83485850b2e032435b8681196e026a153c58d0b0a17d4071c0a9266d0326064801500460074112822707860ebc00480e3093e3362064c5850b2e03246748859064e0efc34080150442008c15388910c1e334a1b2c45309a50a9e153813701b50c9e6748225003a089c1d78009026e3362191c3231276184449543238c26183c49342a786460a9c1528fba86473a9c1518eb08193000c86383bf01924cdc1939337117a16341118597044e0c8a064c003218e0efc66d88750192205a0e0cfbf1fce0a8475b40c98b26161400a80270b2e08840e08327260e0294313929b02ca40947df80c91e2d0c9e2c985850b2e22f446186810cda189c81241c18b1a088c2cb822703824c1c45e832387020dd442388bf06ca48841b341c18b2616142cb86272536029c00a8027044205940e08cf110c5070611081c110960c8c1938fc690eb33a443a885499e33c5c78e83251e1921d61df85930446005411285970442008c9838cf1253621d406d81311eee3e1c7ae8f691f4e0b847668325058e238a674c223044209f442a4cdb99b633a2678c59310ea33ca674c0150046045406d8cf119d133ce2cb82211d3e3e1c7ae8cb3253623241928fa699d3088474f8cb310b1336e00190c7077e0054011811501b616142cb868119b633c4674812719a63afa678c5930b0a189a674ccdb0b0a165c3408cd32001336e2c285970d020054011811501b6164c3138cdb2002218c672c66d1121336e2c985850c4e165c340812705fa32dc75f4cd9802a007401180db0011334e47e866d127520e641c866d1049334631183c927cd33360e181cd039e3942664c1c3039a06dc72649138ad2007401191dd03fe0fac08648a1923622840888912998b0454660884e92630be417f88dc8c2b237449887d911d917a630a85e89987029499b43658446089c1b2487190b2030c4384cc190d6082c40b4cbd85463a6a1b5c58d0446165c1b54cb7919219b44704cb399623d741508f7699630a9c1528f58995b213c0758876994b0f9c1754939861624e264ec09f046e09f24dac67b2579264e12d913e93231aac3519024931726d44c589910c1a264a491c2e7085e0b82183c3110b2a1ae40008923060e0ce264cc019001e037264ac3e52735261e4c381f299233e343538f84991f0f441798cdb19f132261f591388cef0a5433b4c8587d6040c0fd4c81a0ee456a63ec3b325cd1fbe17687ee98f3459c39583fe98eb4fb45f8878898c30edc9ac83fa8b070a342c14c53851a44542c1c2e12186160c15c471789a21c5c2664c1b8ad21d32608c63b25510ad683a915a85630ac415a83ae86930d241a28fd0868f3cdc1a38f2e97fb028404a802897e302d402380169763177c88185fb02dd11fe02b847e975f17ec2f085988b7b159c93344878096121c21985bd0da92eae2fe80b708c9005e00b8e7e972b005c64749f5802e345a49ac0171961066e00b819a91bf005c68548d7802e3302460c017199910be00b842e860f005c18348af802e4462454c0172799229e00b9360913f005c8d0488f802e4632444c01722b105be00b816e8b33005c2cc4029802e00a213dc04304f51e363c69328910718bc77884ce90f721ec4418bab0c1a2eba441c6130c1e304243dcc131762184460d48758b5e189a429c05b25a920ee14f8a96906f193c2d2803d05464faa40dc81b0c7618cc5fe481b97e218d4629464d895613322edc017057e0aec05a911a8b2b005c1f3828d062242b467781ed24e649ec01492e325a10b461d18395066d03561688a96819f005c06780d48b2316444fc837f13e916461c0838316e5160e00b85bb085d129e00991de883731fc5734417952e184458242d194ae083c546429f94ae08244e44243870e0fe200fcd3920e2456a00bc81b07a6090c444841b1182007c29e853b002e1ccc40793f50dba0b4427f85da802f090c444801f0b06206c82f84a70a7a005c37583d30836230420b829f0efe41bc2ca93f50dba137c2ed45838836214a253c24310ea222214fc591177a206c1e9849f10760d4414f8ca910f620da168c01704861bac40d83d31112106c46085910b06105c34484f502e2064c441905f0b2a1ccc3bf880f0dba193425389330c660b441a889349107106c346889e803f090c444881b083623042c885710f7e41d4837801f1036090c444841b118216442b887bf20de4fd483a888f20be)) (q (ReplayFast.packedGroup 6 0xc261cd83088c8b083c94b463f8772373a297c379214500d601a8f2082f714bc0bd4627a77e473a30ac3d71b0d165e1d588c087db503c1b58351041e2a0c1f6877f20de423c53d4593863219922c6c20d1506044453d45859a421dfa24bc3d10fe90fb65378a83126629da1b5c53d15090d4e25784ce86370f3c286850f092e1d6c3d7838913110ad615a87be859f0c5c0c28ee685930f243119332844f0dd4113429d853a3bec1638fdc845f1adc6d440278012009a113c30b1769080634682ce83f318ec7d840e38b2616141128221057208bc9f340a98fe202a200ec2f50c6e402a004c00901c62152004c009102d005617a86452125002600e8009022a1adc112822703f20054164820103d20fac1d783b110d6222c832887684030d4c100888b109e15641b5831b07da32b4403431b81820894110831b10e10fb61a983b519a221621b5c115003a00240fc801506a6213c1e88d0710ed0d4e00e886a8593002400e81f90b26163431f836b0dd63ec2100c009110907e6442821710d502a67638ecf05923b22011c2ff26f9005600a802307da185405440dba0c2146200ec0db06a500260fc8009273e0074011811502164c541008223044a32921f6c22504420d4c054831b87920ae2004d315003a008c08a81f90216036c35b8223044a089c18d800905ca0d4c1f68da901510d4e112822107860ae404d431ba62a0074011811503f2042c111822506360bac1f18cc5109e222c43b8cad20e50c6e0fc831b06a61d24303888b0b2e1f4c43b4597913622941ee937c86a73314450431ba62a0074011811502160fbc100ccc506a507e606d8115122615242b485770dc207e42c98585044a007411080230636043410086d50572127431441f9a62a07a408a86b70b1a088c1128597044e088436386c905820ebc05483eb07d207e434c886710ba1a3444a40db822a005401180db0c2b334406e436b90ba18d444543539116217442790a110ed0d3631a8d2486474dbc3bf42d9a0de4fd2165c19f21c5009e013883f0596140c43f42cb87de0b2c16c86e527150b66013883f0a0e21f2165c027107e142444240278646219c165868d004d0b2e191858d0b2e1a62013c0270646219c1bc8891079a06bc1f7822704423f041a6831f059612dc2558161067a0cdc78c8667078a001442c87250f620b648ec853d268a231c151872085b312dc26b850a859722442c2859710fa19fc16540278646219c1bc858d0b2e1a7443f868f20620b641f786e7004e3e321a6c5850b2e1a044318ce52059009e191886710fe1a3c2c685970d3a0fbc2c2801d004e0d4c0d6884f02fe0d340b0868110c633947a9435387de1b94a02434d803a009c0f78cc1035a0d2605381d686470c8c43f81930692218c672837f0b0a165c34083ef0dca40ba1a4c223044e08847028391066e05846f643478a7a083c1db837f0e0e43ba191c323109e4bf427f88848647135c1b581710abe0f4444883b707de0c8c431837f130e330466188548647135c19184fd10f90c8e2c682230b2e089c1108161066e0e4434b836685b3219c43f887d112216342c285970cfe1a741bc868f059719ac81642a799663a7c6588cbd1d3105f629e8d7682272ef48fd909082130a2c31a834c81930f4c8609184815302a4498881d05f620ca054c82912360bf4467409b8b2e026c1f0858d0d32032405483e50722088c1138221066e042442a9337022605f415383471e650a9e1a983491f9905f67f683491e6d044e00e802703a6068a084c855260e026c1f182a70212044c46282fd1041044e17882f71039042630a88328193026c1f088668153026c1f080a9019222fa054c09b07c20f8c06488e502fa088c1109337178602a408440c982261af4064809b07c60f842c9858d0b0a165c31f86990d02164c2c286bd0c4e0b2c46288ed0c1e22e2165c2230d1a216a154c53d27f905f604d83e5109d044e04d83e5109e026c154817d02260426013809b07c200741f281a307c6008c08483cb0b1a165c34c82cb119a209c42682ef01d2081476442cb84460b2c07482d905de232442482050e5d0b6676b8ee306a63b12165c1e3104a2074409868d22fd05f604d83e110ce165c04d83e10b1a1a640f1856502260b2c1f1801d00460f9408483cb07de088c16c8825103a1a341ba830b1f9620243b68e1f0dbe0d5c1aa863102fa1d7444a42d98b2e026c1f0858d0d32044c16583e3003a008c1f2810901d20b6417b82ef11b90b663468ee28597026c1f1822304422f0c45d41138136044c154c3e310b9044e04d83e102260b6415482cb003e2402165c02707c200741f281a30b2e163434c83cb0596212c34681751e510b2e0f1830b1f961cbc42442a999860b6404d83e1117e026c1e588bd03c60c8a089c2d903c6026c1f183e107ca0f2c15488390596165c2c686990b26161400e8023005a1b84342938b0c8e044c4218901120618ec07b868b1df1210e0f1830b1f96235419388d8907316142cb88ff11ea00b43708685271623dc47c83278c7603dc9c742a990c6078c04d83e107960aa404d83e10796330c45f832386163f2c45b42cb91c242dc48642a983c60aa485b82ca85b3159404d83e10796202416c88f50d1a1b7c31d88f685b3026c1f084a3101215940f182d926da219a16cc8db064e241a165c8db0412) (q (ReplayFast.packedGroup 6 0x21b437087350e2a2142206c40d081e104424a8921121e2454236891c892b21e44398495081a103c20888b3115a11b62a1860d0c66158423691c70921125624a863311191256206840f08221e24449888d01ce150c3068495238e11b23bbc6331cb11cd639a84a3105e20d42b2840f0822423c31992d68e6b15943bb8549081e10443e9887909261ebc39a8bbd041621b437090270f251f4e07588788f8b18cc43c47bb876e500a3cdc2ff0a8618346304795a0ea1ccc3bf880f28061aac99747779126159424e84a30eee150c439477783c6104c20887770e0221e420784110922124c075863310691e4e1e18881241a4a3c43447638ad64cf23afc3bf231d1d763ae80ed01d22d323aecbf501d62cba3adc66727f91d6618382028e83012401445db8bb6143c5c9473b8822104c38947118cae201484846fb86f20dec1ba8a1a8de7152436a4537876a14da36bc53d24de4db207cc03d01f119661f393b087470f8431c93b304b60e8c34486d705c5191e1e983b70a7a0fe435586b120f24fd2320c18b278e075407d80ff04ad176e1ee863b2295174e1da93f08b57137c26d8f3a8b4f073473c4599873643222cac7850f4e155c29e85708b0b499431993548ab7435486d45259e76136c79f4137826e42c2254c1311be1120e2db85fd044100260048758832b00240ca447f80122fc2234c00917f9111e0048bae875b00245d8436d801231d21a1c0090b290c9600485da819f002406740178012005a18dc00918d1066e004819a8633002446f43078012235a158c0090c8d095e00488ae84ab002445442458012229a112c009111105be004816e844300242cc4029801200a210fc2b1048903e607c85ad0df5038e90886d081370f7484a40278d1e00ba004c009004e038c435809b0782088411282bb043e120c94240e3804e21ac04d83c101c508b6345900884471a64017421f844a0884915809a843b320489e41c58c1e04f20dfc63701ee0c6c32241b1a2ba41dc82d413d8a7a41fa099c0f701e30a2c85d40b38a7a0ffa058c68b005d02be3768faa810f0fac1174085847a27d202fc06f008616fc45a400d80be02c4006407f8092469202cc0c1027100be01780b2806b1b1c048402f84aa3e340178f6d043a3e4c01985d3005e3db410e8f93006600d402c8794806b04cc0178f6d043a3e4c01980350f3e016638881be806b00bc7b6920506861e5c16287c5006a3d843ed919700b2037c93f8de280b3016c10e8f930066087c2d293e9084a016438581be80b3156c7948221043a3e4c2068d49083e1eec7848059009a1bcc05780f1002e3b4a02cc4a9027a111a01ac087005f00bc784821d1f2608b413b8f610b5a09e47348f8d1efa088c2258f9900ba00d475180590e1644bc03f4059843a3e4c019847f00b2095a03fc21d1f2608b413b8f610b5a3df413c8e6908963e6402e80351d4600cc0e2808501be0a6c241923306323ebc0d88ed2805f08747c9822d04f239a47c682771ec201fc3a0836d005e04ca116c5dd043a3e4c22a8e6908963e6402e8f8d264e450c7d940318b5600c411683252529095e7948bf11da5021e0438f6c843b1144059c3071f41021e7be80871cd202cc2268f98810f087412b8f930b5a016c0598f990b9620dc04387fb01be0b143208fae84af02cc2228f98843b095c7d0408780b6172c10e90a5010d095e059813388963e62059c0b30266095622a8e68826702cc2ea8069006204cc7518035024a0eb42d38525058a037c93f8fae826700c405984511f2616b409987090e761e2c23f916d0f363b4c14d8467063104ce2ea8069214a47bc12a89a71f5d02ce0348fa10b4604cc7348035016504ce7d085a30ec63524099931b0e761d04852916f0f2646ac8cb87db08a6156c7c9885708d203e2099cfa101673a8c2d185d500d235242c28e690062021c852875f043a3b4c1628133016a04340398f2904ae02cc04440878062168c384873b0fa2021c8b682fd0bdd16162d185d50b0a1cec3c587d10bde193c06f8fb508a63e4c01e808501f208c414d84b70ce247b47d94585a14a4b348d58ed28a4b214c8c38658863304cc07043078d663e32182c0331355099e019931c832b07ac4539272813b0a3422e809d200642e49e3940115010276146845d032a295404e83e727b20a34170826706320c143ae9273075e0ec488a830708ba29cc1bf8585280506561f393d9051a0b841338319060a1d7493983af0782117453b409d87ce4f6414682e104ce0c64182875d24e60ebc1e0911504d2117409c809d20061d6c04c8195057a08cc31e4195a1ba22d204ec28d08ba0f9c170826702724f640c085c5245a14940ca80bf013a00a23aec3e7222a0a349ec82e104ce0c6418288a703d60ebc1e080d7060e18c43ac845d150a29dc53c8a7314f60f4c2a1856124de1b723adc9c714aa081c53b430587ce0a34170830522290c661f38393062e0c644538c528eb30f9c14682e104ce1adc1e48759114e07ac965475987921adc1f3828d24e645046294307878a0c1a1f6ce5f07de0fb2158c00105611cbe2ab93728e4307a46c5470785e21d6234ec37323b505ee291817a8a630104298464d8a8a19321adc3c706b51a062b294068b2f0e742cb447d88fa2eaa13dc5b504f5186e30d8b188ccb0dd4956424d843e0932323c6b71aa9) (ReplayFast.packedGroup 6 0x295405581dd050a09cc8a2487f830e00a243cc66727e521c61ed885d81ee30420f0c85d07d64f0c2b6926d03c121a6284893e90bb4bd442e48678d1a46cc9b6485d90ba085c97693c501ce4f0c1e5818d0ad62b7410b850515ae4cf421a909715a9217697693c501ce4f2c4ab895d12b60de49b6855710221e1c4b4863505ea21742454863909a036c99f856d109a0e4c1a8887f10cd2136426839301b6259454a83c310e24674554485f87861f9a426c39301b61b844b28aff17521a6c9e0802f25ea21da168c2d126860cf22ebc235216a0af43638cc68557175c17240db92ca036c155887915b11f2e34d93c11d850aae15580db12ca1f2c97e884d15962bbc1e6849d16022b9422d82db0eee218c554484d987a127462292fd183e30dc22d83d90eee2e4c0738c8917cd1f2e56c821113b1036e5808ad912ca036c1e98aef0c661f2a06dcad912ca0aac17f8aef01b614bc42640db81b621a2426cacb25fa27623e1c0eb0ac6459c31991248c171f0c23842ab92ca0aac621885f12ca0aac62e8c4305fe358c60b83b310990aae4b282ab042e2b62155cb010726259456c82ff0556221454a42aba81621fc4108aee8457182c11582aa910b0ed48328aee910318dc8eb46618cc2051c25a487f8a762b92426d06518a11eb630f861904410e4e4b28393109a1eb243ec68d183d213642683c1233a0e4c4b28b0105ee2aa243cc20b14cd1eb63d68b0090ef083453348738d1a2df242fc21715fd21361c9896510be2b62423c10f1dc50e4e1c98b028df301b40d645c19932451a1c9c3930b821be44b2884d10e6299c58083df15de03ac423908e90e71e2497e80e715de2b2c580904507b2211e3bb88090a1e41f495c8846909b0e4c2e086f912ca21345548a6701d2043c5548aef0c763ae2426c3e50f124bf45548b0101ce2b2c70f880d0eae03c48678a948df32b642e0839312ca21341e98aef14ce1584075820b0df207d2426c3b725fa0f4c5658aef06f2212684f90448df341dc585439395fe21341f7884907c61be42e08965041a299c8348abb0dae2b2c0c587e7278e14141c98107020a2bdc681802902be0762427c7a707fd213657f8ad912ca085c58582171099212637c8ad915fe25941068aa910e6299c1f283c120d21f9c55d86d715951be64278c9315fe14f41f190690fd621243e0457b8df215ea43ac8e707fd1cae1ff872b231121ce54a88718fb22bba433c867160121b657280c31529213e371884e90cf2bfc4888aa890c7039c644485d8712026a2e0cb0313b221742e08965152a219c3bf906f10c5219e17c82110a311f2e43390710f962bba431c869160121762e0885d12ca0844431486ba0de21a69328aee90cf299c6368aee90c70edc5778a7f0ac20e0c39d82391b762b2a42fc2ff160121762e08aa912ca08445cf877f20de103669c8aee801b1034006424d881a09322bdc40d0af51f3620687cc8df3103437c485b81ce05c48ee45c193b2170456c47ad85fa2a522e0c7ad0b8212743d645c196022594572860d10b6299c102885d15ca259454a862b01c2170242ecd9d15520f8c14692f90fee25ec1dd92b91575216e3c480e715de2166319856108b6215e99d87770f560e1465a48558c6a214e30682f722a219541c4838521111ffe22884cc8f4b06ec79547a18c1a150c23987a10f4a41bc3ff891f21b511d623a80b290a314ec2e9484f8c86206c7d8484d8a7a1e143d383ff15dd174e17c85d28f5b213457f42db8f5a0b6a426c50913b107161de81c490970ddc6434849a0fa211e8778aba90870c44137426ba73209ac03c921a908341bc6b7483f87d632240ff8183060d20e62a090d326d920de2b1863701ee44948ad48358aae116c8ad80f70c764cb2419c3d305ea418c3f0482f851a09fc22e863101ce4cea2cac3d3076a34e4176906289ef165427b482985ea0f3c8a948278c764fba325c64b27dd208631993ee88eb11d432348198f92204e3c39122837f0bd40df47c5a0ea05f21fcc3db01ee50520bec77f0fee0fe4358817c8eeb0c44627473b876e410483092b08d874be43bf450d8dc24cfa24dc595161511b607393c483370a4c0cd44138bfa440a208c2250ee5103e35186c2881b204c236840d09fe2204446850d0f8a1cf442883df0935103643c84ff1102155420685710f7e1ea441380e720de1f1420984111a721dd442f81e31a3a2142206c40f10da085c107881910a21034414440f8aaa1f14207873b03c620ba207c8090f5634e4413840f10be039c31883e305ce0e543f38820905f214439e882989fe2202402c3b325611f1628488408f5b1c044068d388dbb18543b78804881f103c20885550921126e20784110f8a1b744068701092221e2206c40d110e155c2078411042a0094420885f278a039c43c863b1a721eb424d4827881e1044412c555092520869b68868903b03fc07d8028902f0fac18381fa855f03fc1574813881a221a403c6e90339201640586f088db11b443647fb8a921b842bb47f18ace47a2218c257005210c426747db8cf642f23e9ccf51011009e1a0802688db22341e9846d10f11e4e17a83b7236d1cd61ab8303070e0b1c1fb440d911a21e420683d308d91c5621693d4804f1a6c013446da1b61eb4236449587ba3962236c561081e10443198490881b1cd424e840d0a92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14245168a0d145e21c44f3448185e2195214ec5090aae22cc2b68a2d141a2884517863b26da116c72c8871101a28c407389e70e0212ac2b58491210a07f421a8391090213bc8f886eb146a0a7438786070c1a415c51b4687937618d44cd44298c6a310214bc9b10c2626320f0c463052d067e0928e6081974cd4214868680e3067c93680708007000c47a927280e307840658952808b01c402280ac903314ec48841e1833e07842044481a2164e4a0f0c1e1033e0f04240461b87ca20620f0c493033e0f042b681e1120e09d4200839d237a0aea0f0c493033e032c0f0856d0e32190c30d86e3217a20b42158882920f067c06581e10e3214a432180a9133e25bc481c7dd1335032e0658409033d240677893d491ff155499d48fda6da2892065c19f24da032a03fc28d078201fa47dc6cb0c323cc247bc003001623d63038ca091c703b458a476384ae077a065c19f0782032c240cdb3021d032e0cf8719019612022c6c6331421147628e851b09e112962c090e48903163452a40cb833e0f0420083e5021e0f841ce839b03c215b437186431aae12947008623217a186c15f82bb01a212043b180ab089a09d406547638ada1b8c44188a70ec523562a684ab27aa133409f86c711a901160228041099d01c603680712679220e112843f0be2115a2c9c4b10b251a4e11a82d08b271a4c2c94819878215ac38c8dfd03fe065c84e889f06491ca67688f7b023e399a268c88309a1032e065872905ee2a940888a588e5327745358acf0e522afa3b1c763114a14e440c476393da15642b887bf20ea1d8a46cc4f509624362065cdf91eca3de47b98ec9091e032a03fd0f900fe0aea457c0e9115d23260228e40918308dc89947fd851a0f043fe90f8835706ac72781c91cc122ee2be9282915f03ac5fb48a790fe0772376c2bf0b760ae2214c3bb15bd0fd64fd83352225067ea07819f07ea1ee4214849287eb1bb44ae88bb281e1bb40cf81e10ada124c1a8934107ea232452f869f1a961efc856906f18f222ba1fac4930dda22ec0cf8a31051a0f1474388a7047a0fd245dd40f0dda0784249835126822b744888aa0914f15ac0c68758856b0ad41ff48918a9a26d2416c8c11175204e0ad91e480f712ac277807b23d11bb6409819f09261f6c214c467095612dc0cf831f03c20a6c2b686ed0ee610ac7ca842923ca0cd47b148198bb62a9a409c493056207842b686eb06a24d041ff87c90f0e191c4108b088f5f1a3454f47638a0a29944d48aa6892715b4252447585e62ab2158c50515d9067e0cf82b112b911662aa845b09250ac61588459033e078440c85550a5215c222cc19f12c1104e2828962856325640cfc1e10562067c56a8a5f11ea31e42b6853b28162b4a0cfc4750aaa15ac0f4841309560ac40f0856d11ea1adc2a6853508b2502c569853b0ae21efc83787a926da067c561447585622b52209c2b105b3141456b419fa172067c07388fb0ec50ac60f082b105b20ecc20991230efe41d4696932b14d5104e1d9837f0ada298c2ac834728062bd43c287a711fa15c216cc56d156e296ca04853d0a762b04a058ab4856315ac0f481e10ada224423a88a709560b6435b83c90a9a14d43d7882d23b21794375841305611ebe9e588d885b312ac2aa856d0dce238c41691d9086a179434488f72172039c16c850f0926204c3d748f78d1243fc3b9935105b30b641ff48a783c2224423a88f70ada1bac47188a706a24f4c8ec83ff0d120b6616c87be91ef4d0447b4475912215ac0f481e10ada11d456086b70a0a2ae4255854d0a6a11641e985db153a0fac55f86eb0eee238c07380e491f710d4412489183c215b455b88fb15ea224447ec53b28162b82448c1e111222ada47dc53d21de204c40148f595662b7c47a8ad491f341dc96d48f790320ffa47ad3a321fa02ca478d2db156d23b629e8ade91d7044457648e785e629c2453c3c90a3a12c436888a72205021e146808691cb0f9c47048e3a796238637d8f8e91bf155c92b48dd885a115a46dc3b712d5236637d8d5080a7014c4b148d787a24b6a46ac2bf057a013444f48d181ee2672467c073223923362ac922e918f1804462c0bb08c91bee46386fb118923261ff85710ab214145a448c78df6231a0ccc1a1033200a2463c38306fe2862462ca210702300a461c37b16f5230628289b9003e267245fc633267514861e987bf0a421f2245ec51d258122ee2828974916f1414284894c916b0f4c459c3dd17b91d661f58758916300842598f30915f4db460e48ad83264b0a049c23501264eda455c7c90f0e4b6a43fc19110fd22a62828c3a914f187c34248a58a12141452048a1862e08ba44ec43509e9224640c87ea911711942c785870d3122262b583eb210a07fc0cb830684e7141459d41e184e607842b68067112225ac445895911124e9a445c88b04e60f7c2b681e100ce10f49d38ba912b60c2c1ba886702e2225a44dc0ab0509225e05581dc912b1f9c4ad489184e6078444889590ada019c29483c10fce41a44ad839b073a4db4404907d274e08d43e786bf20cd224613981e10ada2244033489383224d22448c3c10fce223636b895a9117078413989509113388c834488787360e746ab4885a3e23fa2139c56d03c2019c1e0919d03c215b421e820d14b229ac17b89250c6a20343f486570bd6) (ReplayFast.packedGroup 6 0x152414086190c7a09fc30c85490c3e0f2435b827704fa0b9415b917b222e09ea13bc27f0006097413b88e52266170423e89e90636072c426428187921b5446990c3009209dc11a8c9926160f9c37d81a321fe3c8c7c18f670f8e00ba0a2c573094615240a289230d6e0f2414680030daa121c861928b09820cbc9858da113624d5c33a8457016e14d425a84e3114105162b984a3051a0f2435b800310a632243a683eb020a08bc0ff8145064a0c1c47d80a3046e198c140825f0f59214e2518852941300bc35186a71f3d214e1e4892310a527a627884f5096243648574853851a234c86182350b82214a491c6c70fd913061e486d524764a2a024c28d11a6430c02482771245121e1e486d50982121c98c82c089831adc216923b09824b1490082bc865f0cbc9454923a34a0b8230fc3c90c3e16c436a48e5834e068c2b388b0914327e44fb8379192109ee14683c921860ae485a86c704f61bec72a8f8b1f02099c730485388ba1bec7b88f870c9e3e123dec28d07ce2282071c0e3099f190c2c68fb081c702741e485490da2038c25184cf058a054c22884531e161ef47d18e6b04d238447b744cf8a92038c1468d4b07921b4435b84cf279226c43dec5770ad2159c06d869b034e00bc26f8f2a899f15240718589051a352c1e491030da216dc3dc88e10aee0f9c2918569045e248c2678d430f79038e1468d4b0792440c30c86d10d6e1eb412a88e501c5200e506937f14210d3e3218635201502764ed89d3013a27744ef88030c560d3c3068852869f27241de91550fee41bc1a789cb137334e44ea434f87c6400c4e2834f1371214e0708e9f106f24fc06189c89007274c4ee89df106e27a440189cb0c6a24fc42989c501ce1e224f4c803106e27a22c6c6350b1927a64e58d9d127d200e4ef88031293271442cc78901ce21644ea48039006277a41bc9d313ba277c4a48837139627141ee86350f1227964ea80e7255120de4ef8949139620dc4ea4949a0062714401c28d07c64be43fb873ba6124ae44e6449588b61252323c5ed0875027639d89dd13be02744e883b71436191a04ec9d113a60edc1e985430c1a25ec30e8c610fee200c17a906f0f0e499404e89c513ca272c15989c6813b28448018103013a282239dc73b13d228ec51e8a3f145a0edc50786478c8e2522507c3b72006283c4198561147127a64f489dd13be274450dc3d30f3624fa4f4c9df13ba1cec2a1860d13b6274480183d318c20bd44e5473b8e7627144e789df13ba27442a183b71a1e243239dca3f145a288c4f485650e75286629e90c48eb741f43ad4a17852600a2201c39508051c6e9f2871a94170bd454c49fba7f62b7a4d7c29313611c861e2828d135e1c820cdc19b130527d6081918b1909261e34d80b08c8f4cac51c440f876e0f4c323817d0f0241bc83e840f27e90c8e19192b0930b14240cb89d290730ef441c48cba22a09141e490df0b05231e22d83d90eed124e1da83b31309065e0cb849285c7231c1718464832f232c2b585c5032d232e28489c5119606d40cb83e3130d27964e4893313a1232e28488cb0f7e41bc4ee908f13a926e64e7926b138d26d6592861316a905561e98ca8822741bc83a9245022605c40aa49b187ce463a4d5c95b01862a2a171c29505c50036062800c934f29ac3068a6c920f0edc53648d592662a2a465c5590e3916462c88f8e90f31f7453d47eb8c6e0bc40e24197920e065c459477da11e1df49e741fd85e20a2c1ed845b0c6e4e520cbc1fd0fd6232c43c85090aae07f438c80e710ce065c03889c918d627720cbc1fd0e32039c1f2856b03fe065c6fe83c3103a291c492880d0eae03c450292ef048a229421688d4919714244d348798a1221e438c80e710ce275243cc56d0aae27744ef89c50c1a424c8bb88cb10120eec41d93ff20fa273411a917110f241a24d3c9c510e227524cdc6111f9125be1ee90b68fd71fac483494d8a12272247fc0c314ad23f628489d4917f22fc23248f58c1a184450542918c1a1844593423f848a1eb415f82bd0522227c11f82208fd71fac28488f48fd707f438c93cb01ce14243f548bf8c060eba38ac54d0e291fae29d88bf0f7e1faa45fd06f0f5223f42aa88bf237223fa47ac53b129a25bc47a87bf1327155438e498987c2261e2b6813a92eb18cc594496fa0de253469c88f4929b279450887dd142d24ee1068c7890cf0f7460845bb87b2219a0dfc20f037d06c610381b082670bc4099421f8b76087a0d5cccd035524c61e2937081e30bc4078475f87c21d7a495c3b523cd009e26b802680bf09d402f4927841634b2431c07110c512a603584a892430a3422e491f87ce264a0bdc52d02f523de08a88f684030f54100491d87a2261a48dc20f282d24561058c8e86870f141a148f3841e23ca489c0e70135243e1e382550da1243630690c492170ecc11c457b8a762a8a210c53b14c1107e210841f0af52426147829108c90a761e7829c83fb07f4483c50913a50a76176916a83fb14ec0fe829d154a142447ac911148d0a7614e81fd0fde22ce28489ca904f499455647ef8a76209a240c6370c22120239ac37926da41841da87ee83fb0a7410a856d00c627544e989cb0ad64f2c4e78379079e1a346088d3901ce202c40881fd0ede1e1c0b8873491071e1c245482d848a42d214ec29d2796)) (q (ReplayFast.packedGroup 6 0x9841e982fb22d61dfc3e383d305f60a22130d3c504c2039c07847c797f6042461747119b1e2f6a13dc2fb142a28a4084827a8d1f35ac34790a70aa220cc130468f8f9a27c42ae8d78828b0fbc01b82fb1ad607bc1e881450fa6018c3e3868f10221e1c1fb88030e2233b2401c3d1096a2af23e3c3ef03de018c17d8d6b15fe200c1e3854f07de1bac88186d123c2185c12a8a8119da09a448f80a50f8d200e57f82fb18fa2af23e9cd6b23ce2bc233bc677219609a42084145828a2aaa3e6c83314291f1e2ec82848f6707cc83a877f19511d36555870715e11cee1bf8a1e8c5324ac5a542338b6e08cc31442e9a4ca2fca147c2e9051e0dba39bc0a703b91c4618881930c722a022e8c02904ae1c521a7c0fb014a0dbc0ea4145828a2bc20abc2f50dd20d3a030d0a7278e1544489403795ce2b6c03086e90092055c01b871118be2d442a185c7103e161462e8c3517a61f4c2e847118e2216145a98543121a090c3fb4585851a1612388c62b17a61c442a1890d0fee41bc932900505f62f2a388cbd505f64dfc62b4037960a018437487110a86183448687f720de49945f982f50b1a00dc80247118cc630020abc061160a2c1c2a1860d076e24dc3198af08127024c0ab893080c32b6c0308a808d9f0024073922915e11a3e9328af089c70f4c901441798a230b4348932e80c30124030841709c62c1230cc30b06e2449a271c61909c629a426080a507a633b4566868d0de2202c3b78af10c664aa40f883030f6a092c9af8abc882f105c5824619960a186434746bf81ce48a2347c3d30dd6198c596864317e618cc95480e7278e4f145f1869b242d198e321858c8c330f4c555861f15e10b5e849880d0eae18d416b824b050a17ac388406180921864331806109c629a2121d06f24ca2d2a030c56503de13040308acd06f2090c2f6863112162af2331cb050dd63dfc17d8a968c331bac7bf861917fe190c0fc8c548c330bd43218e0d17e509864958bf2847f0984131823e8227210408945ed9d0e024a20bc417152e4ea4578458d8c6a0bd4805423f879208d418887cf066e19d40ab823e8b0b321440f83eb0206060c0c489f5048a3ea2260c25b24be1304490455f975a2f6c0fe8c1489c732141f581030306062446544c1820203f464e802881270a34049444789ea22f4223910289731e1c25ac37f0a6d122e0b881dc88fb0dfc245436f82ae05740144093812620b20dcc2f516d901865348aff159a157c1bc817f0d1e1b3c1c3891c809301244ed80610c7a274c0dc836f08e211f40f7894913b911f63c480e72796292452988c714550dbe4e98663037211c44ef893f138a18341ef89d526fa049c3d0432586ea33520dcc9d313ba06e44ef839310b2271449f84c126d2272c404907d0e7506e64e98c950cc61b840dc933f0c864e7c1b741b9805a1d242db8c950dc20f0c0dc86290b1e1a5c828832488e3159c3fd436f8d36163423e9054864b190c4ee858d20aa1a2c1b7832513de07f4521423d847a00a213fc0e71cb108b683789b8828b0a2c17680f58aca1862030c9d313b601240a280f50c7a251c51a8061145e0b6c3198561141a322407392a926760f643808a21101a4f2c3db80da81eb01244ed814501ea08b44ee420184021dfa116c06104fe08b41f589ca845b0f4c116863313a909fe03082f5079e18d410d822d07d2251416d8a24845b279489c421b86f2387c4088787101a1d5c405876f0d1a122c1c483872176216c1ab40f593ba05144ed804900c2400c0f784b51396190c11681150c6a0bd413f89d50436273c238880d08b6435c39b856101ea1c042f6916f08761242116c4d70d36272c17a8635045912d680183e92272039c238c9cb13aa0f3c31a92a880c312e44ee89d100c2274c1db897b0fee41bc13fd26513a901864e889df13a609fc4e5828d138a20f44ea83d10ac6116c93286331cb22024405880d1022039c0f887a30ede1c043c380090922273c1bc868d06ae0c0c3da838d070e0c3c12585d5139a0fdc1708061138e1d1c11a90b5097e030430384710b0a1ecc2d087cc84ff0f3c31a89c5096a27520a2c9db09c627744e984a313a2051464480e707a648a44ea4145828a250c13f8a00828b051430886431006038441b86351d5d138e4e980490c7a138c331d14f129d138e2718a0313ce251c17e861107be4df451744e3828a138c0a2820b128618449bf894a8c7b128c4ed461f8c6a12d622d84b48c3318ec07b809a8a27424c243c3b306fe121a271c9f313ce278c9c089ea86970d2c34044cf846a41a425f86bf27e513062a1860d10aa046428944b581ee39620fec56303f9121e441881088fb273c34889d886371a6c18d802e86df1a2c50343258d16284a18dc68b13b10c1e89689f6848715941e8868d06f21de499780e710162044172876f0f0e092c12183548513426c8b54281851226c213fc2db140909ee3bf829c84ef0dbc89140e393fa4cba04ec92b148901264ed809d0092277407186e1099d038e37092fa809301244ee80e313a108be86f90d9005d038e07189d4828b0bec17f894281c724ac4e4404993a6012425189cb13aa0b6c49f404993ba027407184a30a9215cc0a284550896114430f8049259e45d487383eb1281012614683c90d6e17c4001827719120fac082822f009223ec33187ac84ef) (ReplayFast.packedGroup 6 0x6e65c381b91731079601b81af00c6120453440c5813a0794062828d03d2162c0818087190a437c00492a4818b2af415680c503ca027401b81e7159a2b9c18583d90d1a098436e8b4b21b648a440580e70ede4d4c35042ad83ca2b9c04e8b0514d20f7c36741e5957a0ab40628037056e079438c80e7159a2b9c5828aab15e20f5491442b7806e0ab4566869d15fd07960f28b04855b027406283c90fcd0a260078164818b031401b81af14660a243758acd055a018c47042ad813a0a342c590df21b23862144c09d006e06bc1e48009020603f408086eb00c606542c887bd048a23040144237921214d2062c037035e28cc37580c518922fa431a8c18818b1bac5828663155500de24f80370812027401b80c5257241a41e583e5110e0ab45a88c5517fe217462640c5813a0f2401b863d046e467406241fd8afa437464d40c5856e027406980cd018a07f2114c3df0c3d031604e83c90fce029497a90cf079612fc1148b05159a29a4144868d0db22034380880b0ede190c2b2831917de2f6c5f980c506164cec7c481f106ad0c66144868d0db220243b38319065a138c33392368633303c30f8c14856f02741e487e7056e467406980cd050e07f624a83192436039c0fe8b98850f029413e82870bba447c03c81dc89c70cb43388af8865b0c2c1ba9389065908de04e83c9006e467404e8037046e4a7a24ac2ad160908de04e80370c7a1b2c36392f5046e2d4462a8bff10e2313211bc60715560a24321809d07921f9c35b8495046e0ab658d82ad03f908de93980a5219e04e41ce82b9046e41740ee8017030e02ec0b684ab0a6a154427587e10ec24d5224ac3dd0512382434d86d920a620343f486510d5e40a201bc09d281600da1a5d3c51d0e207216ec3df051618ec07b86f706960b72240caab003e2bc223ec0a524310fc6300888e86f70c5c0ac934e85af1d1414342ad96da03dc5c7409d813a2c12130c69d18ba009436e8b50813b09846b3809d15010aae05381de813b027413083c3014a36cc20083cb05562e9459185652126203c3998bcb01ee122c0fb42ab87862aac6d9840107960294178828b05ae29a2062cbdb06ea2f8a04ec261013a369406241fd85122db45c58495171d027606282612572027441d81fd13b62b341bd868d15560bc431a824d910a3fb20fec261262e031624f80c483cf0dcc1f841e585120792062c2611ace03120f2ca6907be42445668e831015031613080c50512276c1e187e703ca2eb45e38ba517962eec34e83dd17a24aa4073871883cb09841e187e70512190c55582f11b362b3470f8809101a25bc3f48c0f09023052062c9db04c207f45918b33165a2d0c1ee86350c220a2c1dc83c30fce2cd41b9830b1c3e1a3428a880910162034332874f12de1dbc334866f055a145c0f281e706aa03142fc824c83fb276c13083c30fce0aac14481fc85d3199436d42ab975a2e945dd8e1f0d1a202c3b7861483fb276c13083c30fce07f4848868d10161dbc30a855f181d07f65f18c2d03fa30aa121c0a503b90276130809d1b4a090a04ec24305d2027439e83c308f9027612182e9035e027401b8c0b0556040c01285c5190a207c621855102e206240c18c21187e1a44067830b07b218cc36f8fa910162ddc87544b585e23de2174c24304c20f0c174802508fb1f9c21742e993b62af4321838105123e22155c09d17d21bac6af4243952e0aac121809d167a4ae4596863505e24ae46b042ab84860ba404e874d25722e1c05281af257200dc2a7809d0dd60a043ba86171842243c346825f0ef20a1407382aa885f1a6c704802e848702741218b3d078610bc8ce8b2c885f0f0c59982f11ee21f9c1ba8b348487090c6b382608487090c55e8acd0eaa2aaa121c85f04850ba653482e913b6105e44c8acc87e30e0460242e990be0982144c6352609098604e8ada848702745f48707187d05161e6820710950276582809d152d042633d8772813b027417d8d6b15e20f4c86d88110f0e0e0c9bb409d85f635ac1f780370212027408180250b8a32142a8814507a6090c0c48183019e3ea466e826085030f1c77f4261a4ca105a121c2fb07de28a45278cdf09c50516012810307de35ac9e38a4f148a0f4c86d88110f0e0fdc1308103278e1cea04ec14505f635ac1e9809d1696436c4088787199e0fda04ec14507a604241f780370a9e0f9c5a590db10221e1c25a8b33013a437c86e86eb078e0eb4881842f227d02760a2809d021227c41e983ef006e2d2c31990db101a1fa44088787096a2ccc4048751078e0fbc35b86eb08fa389c1404109848635ac67682fb26ee1dfc83782e920de0bec08492651859090e04e8d6b13b6090c9e383e9055e062c07d828906de21944214289a14e15449e380e727960a241f886290bd61f845fd4629901a20443ab8787096a03c45ed45eb86fe1c42144c2fb26ee1dfc3a9886101e22fea121c9db013a05141f78037165a18d414582891666090c3a787e508fb0f1c2a782fb07de1bac88186070c2e06043299259121e02942f5822919fd0a265968d6b04861dfc23e42618dd61ee427e8a4c813b05146b582610c520fac14493c301390a26081828907a60bec2e2855122d61dfc83791e70db631443488c2c85134f1c04e427b8d1222b2130c14505f635ac314868f07a609ec8b5877f0ea6))) (q (q (ReplayFast.packedGroup 6 0x7a414683c50c5a035c64b8582818f0a341e280c687f312ac91a429f8a7a277a104c4ff011d065e0df8af4827b15b4375819681eb21dc4b2408f811e04f42c881c501ea2c04492880920fa08241fc8b03099e29fa104d069073610240b38a7e81eb299c54a8b0105160bc407a8aee832f1ee4525408f827a16440e2808f0ada4e5c1048467032e224443882b08413162c2338197077e224410484090802221c2828b168413295c53583dd082d023e09e85910bc60824047829e882b0b7444a408f8ada023c9cb80c591221052047c58b0a2a2244062808f07b7141454940c5912210c440687570c520f6c17880c505611456106807112d22554178828b01ea258220ac50515c50a7e09e82090bc6164414f858a856b007c579429f9122175c15a82b08413178c09e8591038a185c4c282090a0a275c20a9093101a1d5c404907d07b6275407b8515053e15bc3ed89df099e4ffa30bc5e30b22007c47e45e38b22071431e85e3093e29822f1c0710bc629ac30b8a568ca711fc0ee463d838a177a30bca6d0fd6298a2f5c63b0c6a2d3216ec1e31a722024406880f0eae1ccc16e45dd81ee03a44de45d78a72007c57645518a7a29b21fcc53d160506d604c80288303007c56a413d8b2207142eb83f90aa2083c5338551041e29ac2a881b5041e29b453183b705ea083c2b687930c6e1fac63f813d14ae17ac0c041b58aa2083c2f181b48aa306d42828ad727224d2a1fcc3f9160216442ee83f915b206fc57743f98b2217742a883f90c2e097612e8b088c2f0bd40df88f315e90fe62c88adf07f22b522a8c5dd0aa2185c314c5090a0a27744488afa8c3f14e457d46178b2206fc158889111f9154628485050aa227422eec1c514ce07142c885dd14be29ac5318a6d0aaa14f430ac3b7105117e62ab89c28bd7181c06b8d588bbb07142ee85e391224aea2efc509138917764c2810913d9175e0e292dd01b601c438d856d1ab9164619d8a9c8abf14842b8454f814a4d7a19dc8b3038a153c2af83bf0a7a296419d87e7153e4d74404907d099e29c2155c16105550cee52c83bf0a7a16440b08a87262e41a454f839b26ba0cec3ad88088b234c5c5538a8710722a7a2c5c56d272d157e0e2855f0a9e14f42078aa08abf29641078aa08a9f153c20542ad8ada0ab22a7caaf116622442828aa684c32a1c17d8aac838b09840e28a9d1b4a2a8228ac2f1110112562c492a684c309842a785150e7a125228ac2610a2a261428484ff1439145624f85148a9f09840e28ab28a2b145413081c525ea2aca28ac51504c2256228ac26115121f6455b4429939a084c4ac426f8f7205841e2869284c3071428a854f1b4a15b4375826f0c86098434d855f20aa18ec214455f8d1621f220bc2f1082d153e0e28da50a9d10c669c84308aa3224456b454f8a9e01c49bc454f92ba2a3428bc7d915a914560e28da50a0314244e844e38a020e4a240c53d15e910c64928af2848b372c43141c5838a2a740e28481048a2adc218849589fe2aea122c49f048912060e28509139910c69e28ab501ce219a20bc5570c6a184487641c5848a07144598261081713fc55441c5838a0912195c50906550d3e28491c4838b0fbc2b686eb038a09bc130869b0c860d3c1a8c6430d364f0440d9054869f1a2c82a863b0c6a2bca196c4ff0a0a2bda137c3e906224f1c0c5826f055e0d3a0e2c3ef0ada071437587b9065a2614525432d838a0fbc2b686eb078e0f3c1a8840b0c0e0cbc284832c881b2614195c4ff13b107160e285090aae277c1db832a838b071406b850913be27742ab87e1101241f450c86071ab2271a0e2c32f038a4cd41978215079e0fec3bf906f1a7223f21a5c3ff15e907164ef89c913aa07144ee432f85da282a196c9d50e1e2772195c9dd22ee274a132c40d16fe2b92130c34b02ba0d2c0c6809903ad09161228261132a085c1e982650fea0c545ce4265848a09841f7877f20de1cbc9fa936d0a0a036c3448bd705962f62130c24512ae091410b8261062a22cc543821705f22a9429785d3153e14e41ad8aa684c3091410b825d155d09161228959048a085c2ed8ab6848b0984122826507de0c6603882f284cb0c644b0826512a90c661f7856d1e3e22da130c21704c20c5627f8862855b153c311828084c3091413082ad07de2244179c4ff01b50ab610b85db05610a7601f91cc84c309141f7856d1e3e0bcc10b82ad04c21f243c3829d07fa0e0c4e442ad8a7214244eb4261842e0ffc4524245848a0984156895505a301c415bc4ff07250ab64b083ef25da099614582ed0aaa18ec39a809b1ae6256a130c96b0a52103a12ec53d081d09161f7856d0dce085c98941c58c6e07120f3c54b086106561c0832a830b061497840c581ee220204ecf010376393a047c2c9073a0f242004037893e02741e486b7018a06540f48037051a162c08183eb010e325c2c182e119de034c12285e304ba01e43d68759065e146c9fc4037813a079c0ca80c5006e06bc04792ee83cf1bac555864315b616345824195832a10240ca80c5013a00dc0d7808f95020f2411a85d705a2034c0b38313011d059e6ab839d20d1023e0478166832b29a401b8195035e018c20b41e58bbe0882047d23b0cf6175c3e78245062a023c3d6826526bd0656062809d02024c5c0f241018d6e002485681010329) (ReplayFast.packedGroup 6 0xc6c030849f013203fc565881f152a09945544061893e026407f831b09fe01840c580fb18522ee45f083dd082e30c20c5c81f1866359c60f4061893e026407f84ff06360fbc56593c7103e039c54a8aef00c22aa207dd3c7055e062c07d837b036a190218dc49f013203fc27f83d900860cbc54a8ae51552105c58040ffa78a03fc07d825706350cbe0128c8515760ca60b882f0863706341a442f3a5c22baa178c375061616ea176c9bd1342219c4db42d98d0e18ec319899e831318cc32a40f1930e259204cc50501e202645498963065a1cf456b83d30fea1dfc3c2906f0f521e9c9fa8689031206341f580e515da039c1ff850f04d32274412426192aa25842ca895681e314141308aa715260264576859501e22b5a130c5050132171c40f8ac9004e2bda0c4caa70fb22bb204dc95d151a145c55040998a0a02645718189278a171c0738aa710ce2bb2030c28b0c76219c03082ed15a5026604c809b12c609a439e818989fe2bda04dc0f1013505f6446896a8137026427d80db0b8e026a07ecadf042e25aa04cc09901e31cf41964099813203f49e393cb0316039c0788ad709f62b62078c0cf101a1d5c1218a71150603c453740fd8132071404d8aed15f62a4c56b8ac9154e34e417d83b507a60dc484f409b8aae03f45468ad515ba2a84145863305e213ec04d846d15b103f60e283d3019e20443c380fd02070cbc13040fd87664332067c431104e2a9204cc099190a040c0c48183019e04e2021c0fd05b205f4976804285b3127c0be82a98a1210320f9d265158d05f60f9831f02fa071404c83eb278642a4196427b87a609ce86d8a6282fb05f40f980a721524aea134c21715ad08ee0ae80a103bd07ce07e8043063e4b740e283eb27860bca0bec0fd063e08242b681ef00860354107817d15be0ef403181f3101241f44fd8541055231fc56b8667195d07ce9ae93690de22b0c13d8ad882fb03f402181ef0ada018c0be889126f505f607e8043041e0b6207ec4ff063e4ae404740b389ae0cb2021c31f041202cc139804301fa295c1da817d0aa2103c536417d815e0d6c1918a5c81fb02cc02192b914bd02ce05782730166058407e817d07a229bc0ed877f20ea417c0b8834883b732a4541417d82fa4ae49bc417d81fa02bc1398161112205f41e88a6f03b614f430e8a8283b70f441a787850f4e0d2c8f5935082fb02bc13992b9112223b42558161151a2b7c0be88010f4e4ae418d417da7fa45541948667247a30e207ec0af04e602cc95c81610ada02940be826901fa07cc1e8933504760f5c0ed81710f8a417a1ebc3d1069e1dfc83a85e0869f32a4584423b87a20f5c82f817103b503f6188825b24be38b411d802901fa23a20f9c8ed0ab20d3c2b887bf0f8207cc83a907d07b60ca4611897f18890f6e623817f18490d3e27f8bc084d34ae478f417d815e02cc052827302c2224413481db02e20d3c1e8933520be41d43bf83d7195205f458443d7a0ea4cd40be8a9a869f02bc95c8273112207cc18dc55911da15c20f9c5590f7e41d482f81f307ae2b0a059c0b304e64e4405742b7862218e2139c3db00864aec13983d1015e141457d8ca90efe41bc397936d0de22bdc13d8ac8852b1f7456a42818fba2582139d2b905b109a61f3826884e31f7457a426984b64f8a059c0af04e202cc35b83c704e609a444885d70f7109ce188831a816702cc1a7827301660a5495c80af02c20adc67d8280852b0a54057827302c2010c66b86670aa229b49fe8801109e298a14ac0af04e605840598481257202bc47684ff072633ec14a44818086295a139d2b904e64d04059893b115109ce0598043257209ca1a7d2b912b90c6e0ea92188167254c99a80b307a20c6c1fd877f20ea249c2409335123502ce1f78043015e25b417992bb02c233ec58783fd0f0a1e9c059431b85f229ba173c8ff264a2c82140c8ed15860f5c1408ad4852b2ecc3958bbe816729b40598a62850303ac4664271815e42a4134c50514f908ce26a834f04e107561888e2d06de03e60f689ae808702bc02180f9013332140c48183103e040c1f58099014a0a5207cc0af008632140c481830b8a146c08180f907d615b40ea82691f52033c1e386eb050208cc3684269815e010c64281890306207c08183eb03be057414a41d5815e010c07c856d0dce3e3c40f83eb27861a6c355802e829329d41bc8a7680870fac05782e70622062c4378e2d1dce09a49e190a7278e148c082836f03aa052440b8043240e0cf2161c33305850b9e07c83eb015e4f0c09ec98701b5042617d897c81f30fac83440af815e0c7c10480f90ada0c6c08092b90dce4ae434f8ba081f30c7c10480af0ada03e408492b90d3e000c8564109815e0b9c43140af821204f4284862b0ada27744e988f50bce02ba09ec109130a04f42f3d3170637042428489850635178e25788128bc32c0c4bf8ad087eb13546d5834f8bce13d2084c49f01f30d3c25b831f02121ee427f8393095610ac7ca83f501f114561738392821315b41a78515262e175c1a7856d02121b8a2ebc2e71099165e30684728b0744a492641fb87d6462c0fd456f85f22d8a173c4d7130d0a5650b9180815b0a54173406f80de02b228acf1f0dcd0b96886851505c903e607c8f6284bf097c2f882848a2b0b8486f90dd0bc2165a267c10307d6)) (q (ReplayFast.packedGroup 6 0x1ef2043c1e9010d0cee18f8208811f0c7c04742ad863e0cea143c5650f290a060f588b082af18cc2ad409b8fee41bc067406180ae15b4030809b02ae106c5698ae90b0a08ae55181b5924a015c2c284871545055e02b80f515be083c536858501f72abc5848adf0ada055a07ad40d00ad03563df906f019e1f84550409b80b2026a030c057063e016463f82ad15be083c53640598b0a071202bc05700c203d402c8a570ab208ac06a8a9b036a15c43e0907d21de0d6a02cc0f501aa029c02b80fb151e2a4454c8a9b0c1a01620dac34f14ad035607d81b501aa0f0c02b80f504560a048a4868d0fce2eda140c0d500ae03d411587dd003e46745d3422b8a762a3a0dac05701f62a4406a805701ea2a3c22d804315120f0c3f38a9915160984099c1f105e103ee030805714ad03d602b8a9100ae127c4aa80f5153201840888a5681eb015c0308a57093e0d3a02bc0d50ada4e5c07a805700c203ec4b4830515e613fc075916716021de483a868d0f7e2b3c0c981b481f703d406a83c300ae01840218133045604446ce80fa845714a41404133841a0abc4b083b9082a46744ab40f581aa0f0c24f80d500ae03d45748af310e2467455640f580ae0f7c06a80a701ea184420b805901f74674552405987be48a43be80e700b103d6570908f101a1d5c099919d1545015e0308a6b00c20354115828712a20bf40218a5b01ea12dc0d7855706f602ac27f8a6701f62024406880f0ea21c7c38087e90f4e015c2b88a610a1e10ac53186330922195c21a84e081f7155c3f0936d14b229740c983a281eb018414380fb07ae02ac0ee817105e229740c984ff01e90f5e0308287274d0f2e4c880de850f0a1c2b686e308120352143c3cb0456153406a83c300860dec05287e7050e077c0af897918e21b521e5cd6701a90dee0308a5486b7010c544434f841a2552115c0610a0a2994115820d069e23ac30f434f92762bb2115c22b08250cbe2f58974864718cc4b0431b93562b12182ca6b041a25a2157c2af14b50906120929903bd0abe106895884e7194c0ef422b8a0a0cb4115873702e2064c1788ac88457010c2828ab8825704fc0d640578186184417e8273025e04ac1158057060909ce305871c84d30f34a0841b587be03ac63683ff0ef21cc428786890e0209a20c5d36b0efd03560c5806101aa4b740da40d581aa062c0308a5f093e2b7456980e707be48a456a426187be1dda0c5c18b01aa09cc107855901ce0f440fa90750f7e1dfc0218261132623c2130c04325b62ad20c5c0d501ce0184021849f25ba09842ac83d103ea41d43bf818b076a125ca01837f12b10986030849f25ba0aba0c5d2db151103560c5806101aa09844ae8a5f15aa2b4c29d893a84c303540c5806125ba010c18d826106462b844288a908647249c49d90750a761dfc8918ab484c30f44021852904c2124c4b0895f132614848a5895b0c624ef44a9431b92a2295c21085d28317018406a92dd031606d60da8a5f15ba076e0888ad48317018406a81db25ba06d4157831b036a155c17c83b5092e23cc48a877f20ea41bc82f892702e22bd455293f521221a2426f863101b619dc191818a855f29ac531892b14ad076e03092dd036a076c157831b9532044454842af85f20ed448d85390c3e4cac576418183022a8214bd351081e2baa132c559052e15c2072c32f0b21035606a826501ca2b7407e849f15a503f629d829481ab15b403080d501ca099456e849f18fe2b54308877d018203f2132c0e5055d01de0f6807681cb127c07282730636010c54c8abf15d209941a5c99315e50d1e1a38b0881cb09cc18d849f0ab2010c1a58a8f1512039438e434b8ab224cc3c287a70e3a24ac5704349a11e2bba139c06114d60c6c1e9806114ae0bec0218a5b07660fec3bf906f04e50cbe4228aa881cb0ecc1e887bf0f9241d43c3905f100a03941fd431b841e01845358043013615b406a8a6305db0f4c86d84b910210abe0308a5e852f0f44455426587a21efc3e490750f0e417c402916b01cb05c407241db80c24aea07dc06101f503f67d4934a81f7010c52d40e587a2040c07292df11aa2b3a072c1db14dd026e04d8ab2819705b40f591d28137083c52d409995aa2b748478a5e80ef152c29a846103cd018603084ff00ee026439e80e112ca0e4c426886d07864a3c3e54099813213fc03080db0ad606348f4807701ca032c04d93510d12155c021857111be1f0483e8a8d04ca4e8c07e409b819613fc03080db042e171c04d40cb80ee026427f806101b603949a88043019615ac0c691e90d1212ac27884350aae4f1407393c30b8e0f2c17686db1012203483e87010d8a0a5c24c863b08b22662072c09909fe018406d82af00ef01dc03083e509fe1cf442687e3072501de04c806109fe010c06d93c501ca0c6c255856b031a13c403b810d0ee6118405a841d09110396255856b031a13c41f580e500ee041407d431b895615ac0c684f123d217940f486b7226a117c20842af8ad606348f484ab09e207a435b854d09d20abc85c837b00ee02ec2e842af8ad606348f481e9095613c42a686b709d2179434c858f08ca02ec9e2426584ca301c6048b591819099610b82f90ba6126c29d8c1281fb2b7c07e85d2836b25a44aa8961125625720c5ca8b159e2b0c4958ac681f7095c8f2406189fe) (q (ReplayFast.packedGroup 6 0x2bb2064d1eb02961dca04dd07d1209022e284809b0116272c047c0570012218a045c09b1396023c02b83c10115023e26b808f0137142404d85db13aa026c064805707820454431808b81161cf43f389868137022c06480ff127e026c27f83dd0a1e27644ee81010e3218d413f409b81362772064c08b038a04cc09c85570766275431d80c88273022c0e2800900ae2114431413393a203fe02b80090629022e284808b01fe00244e2408b8a1204cc04580fe8267007c07f8509020300244ea40ff89fe218c07f80570bbd03fe0808aad01fe04440808aa4822719c40ca410181fe26a4399880f1b3a176c080824500ad04062848a4681ff03fc4cf8529120503fe27f801f1376218c00f86350c8612d44c640f9878a03e40ea8311251a38b411e40ed92ee03b459840d3915e034a07ec2f5043903de07b80e912c103b607680e9169d03ee14f89df10ea275207ac96101ee255a072d3cb0725035634593c081a717744d040cf85ee0bf45ab40cd80da0692062c28b0ded02ce0a78ad68153127c02c40a580b2133c021409b9222272a04cc0d70c460f24861408f81ca2a82045c0091395016600482a8804f17ac1978b2e803b1a2c4394009803a162c004401d80ae00245d4808b003a2b3c346802707b24db40178b011016203c39e876f0e6629ac5de80c501ce0c2c1ba835504961a8455691f101510076045805700122ea404c801d00b2033429d88190f5e452202cc0090132127c04586bd00b22064205873d14b1007602b80090132127c045801d0b22007c40c8ae08117015c0048ba901162b3c936808f01662afa047d069011e0e6c27d86ef15f5022e04d8057001202640458ba9019a033c1148ac714f60bc4052848a819f0f7c54f813303cd033602b8009093e2ea456280b385e205c439b409b8132164402b8009093e022c5d4809b0452082455b409b8b222ad45708ac5064e023a04cc00924da015a045c05700120fbc0d7811504321ce4386808b25ea29aa045c057001200749368ba9035e0454321809914ba0cbc1ba8a550116029473c409980ae4bd4004405985e6298200ec05914b641a41cd816714a90026004809914be2b7400e809b0302015c14682c901fa2b4a04dc8ed0529026600480570b0a2a8456e801d10322494569880f01ea1e9c56a88ed07fd002604d8009013229ac1a38009013229ac04d801d00ae0f24132853b15d2035c31190c3155a0f4457988f922b5026604c800900ae1614556801d0ada1ba4579864303f10266004801d01ea2ba402b8585155a1fbc57940098136007404c82650a7a00240598197155d02ce02b801d013602641328009019a14f42ac83b30c6608e41f6837105662b42004c01d0136026413283b300ae002429d85590ada502c059400980ae0a34164853b0ab22b8414682c9076641cc31980e7047200241b88ac4819b033c57a40b390662a8a04cc01d013202cc29e80fb016614ec00e809b013203d453081b50af502ce00e8099016620840668aa4816702cc00e80990aae035438e40b3803a208407a8ae08133015c14685850132108416485508133015c2c28098813702cc00e809b04ba031655f8057018a2ba40698591106a2bca069c05702022b3c6e98b010bda2b3c6e98b0102261efc1a540c5878a035c31190c3067502ce00e809b016603142ac871d0f8241f4482853b04e10316059801d0136015c0628ac101a616440df8ab681a715641e8853d0e0a07d4073828d156e0ffc3e4878714e61eec22e83791561033e1db853d0ab2126c3258d52818b02cc00e809b018a0cea066c4f715e9031600e8057051a0f1414b80d7216a49cc15c800113620dac2ac882115ea2b1c1db855e8167007404d80c5016620642c840b3803a026c2ac80c50e3a1efc837853b0c8a039c02b800901664db455840b3803a15b437587b90166156438e87bf20de14ec02b83490bda21e2062c057019a2ad40628591037e2b82062c05702022b146e980c515c903361e480d70c46430c2c881bf156e356453d409b80ae01645358a5b0136023c1568553019a154430a8a6c819b026c15682f5011e154c02b80cd14c21c743e4878707fa29541bc854f047e2972066c0d70c46356452a409b80ae026c53683b7019a17e453040cd851a035c85a8a548137015c14682c9084202664108a6280c30edc9ad401d803a018452f83df03c6127c63f8add0aae14ec02b809915aa2024406845b0c6648a438084910e26039c26c8ad901360334069887f0e6d026e053813880c3007410783d3093e31fc53580570ada298c93292291012039c3d1907d120a29b41e4934b014a04e406093cf0c0e1bac82b92ba803b07bc24f81af022a007456982190e721c3402b858515422b7456a86370aaa116c29d81af022a190c69c8867101a203c0738701278a124456c84d90e46029c0458c8c803b127c02b858500b2155c00e8af3155a2ba422d80cf0c76219c405880d01ce1dbc38093c7278a12445678b0109ba136c3da401d80ae161424f801d00c2026c482406180ae16141158058803b015c2c283d30c8615b403086eb09fe007407f835115de1afc9e3401d80ae16141e9832d05624f14073801d03cf48a455240d58aae035203bc07703cd0276664809c82cf059c2044305860a2c12134c3b304d10d6e1058496818f034c063434f83d6) (ReplayFast.packedGroup 6 0x1adc29a84830d2a10fc2de413b87ca04ea151c6e3080d0a7e31981f485331ba40dc900a84ff11f40ef4059879e0162081c4e7111614d207fc27f042a0a7c52b856902062a343fd8a9b07764fb40b880ff139219b42818a9527962a2c1ec868d1272199436d8a510ed9040e07f89c904fe0a7c52b821507a60ecc1be8a990532400c08183f70efe41bc86d8a9085332a6413f80ff13920ecc4aa821126562a4207fc29f14ae03fc39e8a8d0b8e2a1c10a92fd15160f6402c8a9881ff2a5413f829f14ae085497e8a8b06160c7c2b482a5176a05c49f681ff151a0fac07f8c7d27ca255213fc2ad055e1b9454882ad151a0f4c10a829f14ae2a64319827f1912039c95482a284ff2a1c1568a8d07a62a2410a829f14ae15a435b83c71532016454583e92796260c13f829921090abe54882b11536085414f8a57055e25542508a8f20062a1c1568a8d0f262a62158c29f14ae0854157895520060ab45468a890a920f1c8818a9902064eb454842af855a2a3410a829f14ae15a45488561055e08444e492fd280a2a2c549868d265e202483e8359153615242bb42af842a0ab45468a9115324cac17f83b1266a4dfc2a493b4855b0a7c52b8da515110aa62a28576854b0a7c52b821507020dd44e492fd151505660c3815927410a7e10a829f12aa2a64548879d05471274547429f8946085214bcf051cc24a4c95541c99d2a072475b41178bd2398c74f81171d990a56547860f15d50a461488b210c1e2d1a11fc9b5168908e654c899b15d1085e4c587490472085c308823e851f0e9c0008336850f498c87b822c84ff1adc1e3898307d215a40f485490622163c2c385ff0c061a5c9fc923b21560da2004c0091b7d06e600481b8806f002401b404980120122138c009085d0676004819c84df00248154265801227fa12ec0091ac509160048c72847f00244e0423d801226b211cc009136508b6004850a8457002457f421d801229a210dc0091891086600489da842f00244c7421580122a5a109c00915cd083e0048af8841b00244b3420980122a020fcc009130107d60048af083e700245a9407f80122b342b381f3158601fc3fd8ad080ff2b1c0048acd093a00240f98ac3159a07d452e878901ce07e44ad86fd151607a435e84ab0ace1514562924710aa01fc54f41f980122b3480184a1153e2b141ee922883eb002456684a312b607d4562879d158d07d6004849d159907ce0048acd03f207d44e782ff042214643bf906f03e507d60048acd03ea07e6251895a83eb2b1c00482ff159a07d456884190fee241424e8ac483eb224455883b306fe0f4c9c241e78012140c02441c58f4a39aa0e0c6b90d7608820dfca6f018629e20dac1150635069611a83c5216a0a3c946419f9ee2067c74e419787224a7207dc009159903460048b06804b433c204839b073a00946ab86e2804b00249368ba925ea009419080091c36002417b8f711b3a2cd41ba8b32804b02ac97a8ba9219e49b420486e301f6009408a8305032a0bdc1d0839f01a239b498581df03ba011c0b6887f0956153405b8535034a13ac3558196834b3b7408e8e6e81a3433c1ce83c11c0203444534197a5ea2ea493680fb004a0454182819505ee39dc08e8893237e3b8a012c115060a065417b80250d3602ac73b811d108d03ee204929f237a353a04cc09901f506560048aaa830300245558acd160e0c9455e417d83820a8c1528ea48297002456d40ff81fe05f40a58181160606040ca886b0fed06560048aff26121284572418186fe0ecc1e9868b18fa4d34404880b20fa1bfc0bf800909462c1a0bfc66d0d82193c35a414b80122af407f817d15760f4c9a6880920fa2b041db897b029505f6251816780122c120a7c0091579052e2508ab48273344c3bf40ff8012128c01b404380860d6a07dce751dc2047439440f981f21d8480f86ab209103e633386a30ec21ac481040e580122d82057c0091fca3f847879263097a4412054c009170d02960528b970cda2dd2052c66b0ce22de204cc12902423922047c6ad0d623f92046c009100d01c62b4883e80b30bd410d4057801220c2021c77f20ea249a012ce0900130164021820f042a002402b84ff138a276401289cb00e208b43bf407180b2010c10a8009041e271402b84ff13b200944e5808f139a4f2c4e7826905ea277202bc00900b21f5c021400980b2010c10b800900ae01c4a0940438132029405486bd00b2023421482d10085023602c808d063e02bc02c808d0d7a13fc36b80e4815f016410986bd015e4f2c27140e581ca273a057c17d12b1029600480990d7a0b4402b409980b202641098115014a02bc37a83e500b20cac03893cb0ad6010c4e781ff065210a2057c05725ea0164106811500ae01c49b340a58132045402c92ed0632015a04cc099015225aa04cc099015221a402b92f51312256c02b807112ca01644a884fb02fe258c4a982f104de0aba04cc0a912b9023e052833a810b0a341e28721010a0ae202cc05901fe02ba045c6b7069e03e202cc0590a1213fc04789cc80b3016407f850901f5016602c83c3233a022a02cc05901fe04e202cc14b00121404284808b00b20264004894d13aa24ac4ee414b89fe023c43180db279625341dc85010a120f4c49f89c5050e31b44ea41398df615b46a84133909a4a3a080d06f21b6))))) (q (q (q (ReplayFast.packedGroup 6 0x11dc0cb414d8782491c94f82bb016e32643a0409f80ae0f8c834939b08020e541cb8399013e15140a684890ace12ac29a82e3094a371c8e587ec85c712ac2b385bd00ee13cc26a82e32315053604f8057029a11e212bc15f0a8a0f8c2b38893095614d412b914d01760b8223cc7ed048200bc34d84510c99090635186ab1f15053602b926d07c64e6c8348115092a43fc017849d01560384355819e826300bc3558c90813f04c482e83e320d249b4009811524c2053404f8478829b0f8c834816d027e225a098c05707c64e6c834862f08020e549368115014a04c49308ea1093a06fa098cf8b04823d7c0ec81df231604c4783814d1d41122608a851480af015c012822702cd121e345884c88eb045423a448395ba082c535447d80964c0223ccd430b710ae608a825f85722b4a09eca6304162b52009c013027a097c1fbcadd05ee2a8212fc2ff07e1086e08a88e7082504f609e92fd0026045439e8da5192a4fb41c9817125ea086c17780fe8437086c113c2fd01fd086e55f822717c9033e0678b6f05de2d8a009c013027b059c17e82ff07ee086a009c3eb2786097c97a92fd027a004c1f593c304be0a341728071022a4bd406d809f0252049c64483eb27864bf434d847c84bf0fac9e192fd04be1a6c017868b08f1120624082fd05fe2d6a240c56f1711004e236801324da097a009c3eb273641a40388013191204149e18c1b25fa11a4243848322221254240448788020e540fec1fd24fa4902241d39b11ba18bc240c69b141104f608a813c84bf127412f447d84e638dc26d8e3e88f3045423c425f8b8e045412f847981b611d6426840884bf01c408a80e1002632240828569024e04a4234825f08da1fec31583151c71097e0948127022a0384644810500e2004c23484d725fa097c9268e3709b61a6c71f446d94ee118617f8a82882b105423082ff14d5118620a8b1088bf011c251930b02d9117624e804885732984105895e843f1a2c1c941c78a4a13740e340c786220f14939828d018e4afc1f3821f057106ee73081bb1e45116601781cd036e396a21ec62f1c7907ce01b81f302cd10c61de80fe83cb196c0f2442f8552114c291927488570e7495b8196885307b40f5846888432b84579879b15e910762b38577089a34ea030c54300c1105e20b8a548837113427a441995ae29941058962882f254c20ac20b14ed104e5c4897d05ee2d9a064c11501910fde01280fe836706cc1fb43c786f247f20a0c13f028108de1d58236842f181c10b40b38166274219bc3bf066d085610a8626853b15341e3413182620a72208c4e70cc10a3e1cc828e881f128c09d42e381760b8a183c1c117290a861be837716e10a2618389f881db006c14440d381a603b207ec195043a03f40fa414d85420532206c84d01b64e741c94077895601ec8f4818700ed102e10589a714c106760ce820c84ff41a41df8161073609fa203c4dd09b63cda1ffcf3509be3fd21fbcf4509be40f21f8c47515b90fb645f853487d3115c24e815287bb0f744718b0c87bb03a40758b6a852311e489a423f852208fa1edcb8917022c443e18b8284e3469c138895c87af1a6c07c43cf83be06ac024435183ae0d4215acaad056a29aa1e3c67316550ee617a8b6924522daa033c03700cd0ebe3458964855f0abc99043a3a0060dee09d816680cf019c12ec0570419019e6d2820d04ba019c10a83a306f50ea610a83a38fb207d21bdd2b903290ba61ec82e886e34c2c310436b8956491a1b4c61112590d664ac80c315690d560618ae286a30274024434f9d161374742434b8aba1a2c1c180e284e3081c4a840ad88ca18040564215822a085421e802584e20834012820884e300dc9cb40c981f6083402b834b01920832117c73d04e103261f2825d029e0cb41ec830b06ea08bc138873d03ea08642b086db101220443b3877102ce0d5c064817121f503260fa837506160f641a792290cca084c33880c9041d08be1c48167069e202c406876f0eae08bc0ca82f721c207d21a7d09903e908be12e814f077203fc18583d9065a0d54125822f11450d2e106825d043a03ec0a7832d07be09dc18583750de21de40a5880b01d21dbc0ca835507c6338412583b91b2603fa1a4c3bf25190c861908abe836315940d843478a86165c7a689048677456c0fa432f829603ec0fa83b710910cb634680fa865707d43ec80fe81cb02f41d740a981ca02a211ec25d041901f6204807d0fcd086e11e821a85c30a4c9e880bf05c2437486f83f085cb160c17242a7854e03fa14ac99b05290ca6336867115f90c9e2c09430864b125490343218cda19c462d431b8d7a4b4a18cc74b211d05f60be8fb6862b0c5418c8b6517190c66307860d16b90c565748b630c262e6a0f9c13b03e50c1611282f085e71a3456140b381662aca178c64d009e420a143c68d1591030e06180fe848b12f414341f9848a07e211ec13b00ae08f214cc643053104ee09d82f303ea4994404907d120a0bc209dc13b02950bce01b80d085e3127c10942d18c6618d45b542ad855a2ba2164cf8903a239920decf27037a3e22158c1cf036e3cf20a0c153028249c49ef42af8706230a0e3c5ab203506ce26d84dd1e910276664809d038e06cc72942ad8c6a18cc5f64237875208da071c3d301c50a96370802d0ce612ac2b38549273a) (ReplayFast.packedGroup 6 0x7d41bc832d208a2024405907d0dfe05fc0b3407583ea015401b80d1007e03fc012814b0182035c1a3821280cf0dec02ac02504b900fe0fa8025029600fc0a7806701a24eac0b3403f82ce009412e8025029600dc09d80d10ff20872012c07d01f600942048375029e019c371402580aa083403a821d07ca02340ca820920d2053c195807d041a023407d802525de086434e822b007e186c8de821280ab01d410e83e500fa00dc0f981f50ac20214012821920d20152042c07d01f602340ca80ff08620a2c834814f030214443bd407580fa03ec04c830b029e019c06883870aca07bc0468195010a4104404907d0a82083c04f820d015201d410c802504fd02a603e80fb011a06542b29041101e1ccc405876f065a0c0c34082c705a6093204fc80f0e6620343ab838d03de0f54074821505de0b540fb409983de02340ca80850132034401b83a9041902662b281e303de01f407d808d032a0f5419690411012202c3b7835700ea086401280ff08620312046c099011a1fdc837807d01f641140fa409987c6328c068408d811a0c6c07f408d8d7a0f8c0b3863f0546053a042c099032a021495c814e810b01f407d8085041a02640ca83a3043a0f8c01b80d1011a10c4670409980fa03ec04c814f0616023407f83d5013e09bc10e8fcb0e5a0cea04fc09900fa0214106803701a2015411782188133369410e808d01fe0214106803701a210c403e80fb05ba07d2046c3c11b6601f407d80250432226410e408580fa032203bc0990e5101d607d8175043901be0d38c7707ca103c2b48c8280d7117410c40578622247c12d819b24aa028c8fb908080ab0cb40fa80fb029e19b42b083bb05d100fe0fa82db0329006e0a38de8802f15144809082801f003c10d8481051a006c00b856900e9005e02b801b002e0abc765401b801e086c2408057093a012408a803f0036041c0828085095201548d2403f807e006e00d800e807f015c035800f09020a6c10d8107020a12740248115007e01dc040806e80ef067c02ac047035500fe08a910901ba067a007c0570da600fc02b8265022a08f40079109033e02d40fc80a9051a037416f808c801f045411e803f01520a6c02b8265001e015474e819f024a01be2298d27052e3e043f98f5a80ab12a406c8047079d00fe08a81f901520a3402b803f03f646b201fc11503f202a4146805704ca0b1408a81fb1d96047c08d8e611d3a113422a8dd7007e37c47c18f851e4601bc02a85c909ba3d9c21d84850f2d015e02b8013003501d61f5918b040501ae14482a105122dec1b98b728037127420a846107b5005e00b8b8301d62c4200bc2ff172203ac58e400b802e01dc09381210252002c71884551d1a3a22005c00b03be015c24e8429022a005c070845500e9005e02b800b1a5e005c03b81270026045408790f122f644ac8a383e320d24e6c04f8409080207641cc81ad0ace115422985750a6a4f54273862f01f1002e08a8013003601ac00b800b021e042c1f180b903f9002e08a801300ae006c03591470016005c03b8127013e10242988041021e45ec89583e3257205b420083990a8a11342b991730a6a1a6c42684c50ec206ca04fc0570026045424e810f1a860f8c9cd90690ffa18ac18a87d480d701dc09381210252015c08a806b013e3194718849d00ea038204fc06b00ae01dc00b812702420454214853108121b8424e844d0aea15cc03a80e10c56033c1a789e9081901d602b84090dc201dc09081151de63af40ac917c80d7115403b8017024204a46e38e4b0d56390a00dc077024e04840948057022a01ac00d801908d238c424e8c9880d701ac03981dc802f02ac03a822700ae2f242048077024e04a400981dd03be09f41398073009a04fc0008e35002e06b42b98575017614d427386ab1c7d01d611380b100ae10243708bc900ee049c0948013022a09e403a81dd03be09cc887813f18c649b495c81ad04ae027c21e42278162015c5e48077024e04840948013022a089c124827903ba077c6338079027e011c88781ad24da4ae412b816c8493004c02b80770252048409380b1044e2f2408a80ab20ba077413e804d027e127422580e1193208d40d6816d02b216f2120c2410d561a8c77542419dfa1ac47764227815638c2058c0b1113504d625280f88163015c65f827503ba01e400981df027e06b402680b124da08d48dd826d02d902c665f827503ba01e40ef804d12f203e425291bb2572092204fc227064101de02b809f00ee004c0588135043f090401741359792102408a869b0ace224c8dd821f026a02ac82e81dd178604fc273810f009a00a42dc8575249d087e34d88932376226a058c05700ee102437080b1005e12948be9391239502c602b807708121b8404f8689043e02c420486e104da18bc9519169046a25e482e426d8b7a442c44d421f822a087a058c4090dc2224c058844b0b7902c631792a3223e02ac82e833504f901de02b826d005e02c423880770262359412040b184da02c423a4077813e033c02b8545078209b408a84890ace1fc4255818708020e741cf83a10a6a01dc0a6426d813e09b402b8115019e1a6c25291f11b8e11c41488159220e1fb20acc69b08e2159c2a284ab02b2245c24e92468523208c4978b6e82b31a6c255854508e2159c29a90cf07360e740ac814d0522)) (q (ReplayFast.packedGroup 6 0x9c60758aa4843b4acc10e914284df0b644d2905284db0ca455c866b158105d64ec81751595050e255814282f3164c110416f827205ba0bac17902ea299a0bbc17902ee2972132c20b154108ce1c8842a843b42a495140cb84ae18cc0644095814e02ac4a940658156114c07e84290142025401e843502ce087400f821503b20504234852b0a5a0a4c03282330ebe032a032c1d908a603f40508065007a10d41f1873d014e41ec46c821484af04f44b0403d815600f2122c75d12d1075614d862b01c205f2049c0930906095c12f416b83b20fd40ea8dae80cb0f9c16793e302d900f6050845309ae06bc2268455007a074c032824520663e5c78d84bd007608b43d891010e4a109c2d6816b1f864b14128c31f084509160d784d708a6074c3598065a022404c1228f14807b115422681d9007a4c7c0328265202505ae0b590330b5240ea0b5c5a10b3e40d2032c6b304e500f622a844d1f7a114c0b582510afa087422684f501fa00f435986ad2032460c80a90ff1faa172c79d859b06820cfc86e90a5202e1f440324251889a007c23482150a5a087427a81d9028e115421480fd07ea36bc149835d0462170c366862b24da1b92118c333250d019632485ee807b166c226801f03b2114c22a80fd2066404c7a2826d1fae01941a2803d258e09442e782c5239240e201ec03d0e8e44bc118831f02d909b622684552026087400f8469042a14b427a81d908a610a407e83f51b5e0d84149835d0d6240ec161928682d7113400f8469042a12c429684f508a6115421480fd04da09bc81990131e8a16b401e82711fae0fd46d78361052605ac139c6b1207509c6032834504e24b1c12885cf058a190c81c42718e8e44bc11892eb063e1a1481d426f843a113427a845301fa09bc13886b30d5a40648c191c1202a405c3248a8284e3113410a84b108a603f41a086b30b46404479d8fd5007a0cfc3568747203244bc5fc426f889a007c2348215096214b427a8453085203f41fa8daf06c20a4c0b586b304c909b622684551f7903f60b384ab01fa083a132c6ad2031097618a81bf1d59016e7318f911ed2016c7d342578c1a102c56f405b80b6099a12ac0f512a107869ed81e0849f00dc1274135826a07b485f42498d8e18ac001823982ce08e2011c3d316aa008c5a742438956083a11ec449043108e60ac836a845f0c644b0422b917602ac93c422789da03e206bc03507ad007e06b801e843b107400f421b885e007a10cd173003d085639f801e8427117c00f420fa4ea007a00bc017003d08361f4801e84130c1400f420385e2007a0fec2a5003d07ee238801e83f30aa400f41f7a04e007a038c071003d016602c801e83eb143400f41f38ff6007a0f1c6f3003d07463f8801e837b16f400f41b986da007a0d9cc89003d0696326801e833f420c00f419da7da007a016c02d003d066e3c4801e832b1d2400f4185a716007a0c0d2fd003d05fe8ee801e82cf159c00f41598a8a007a0a7c569003d0536370801e8297128c00f4147893a007a0a2c577003d05062ba801e827715cc00f41398a92007a09ac547003d04a62ce801e824f002c4a94125a5361ffa090c01f0a4e147c21b8576823f0ebc02841158896488a085cf2309ba3e0a084c3db12f9041e1f0906d0fcd041645d927881fb074c94440fb84fa0a1402693ae81cb140c42640d9839a02040e881ba81af12cc39f400980121b940c981dd083602ac6d7921e8013035c25184090326090c0dc86430011035e0ce8193083a0772068c2f512ad033e0f681eb005103262418968818f120407f810912d10316702882b073a1b94302825481730f840c9818519f6077402084c6816b0f443d940b181862b82037c2710091014610b862b01bd0006000805100de054c02784330b664c5c09a406f867a23241e7405180024c5c1df80510282054c0b093f3080a0ce41d283a7041a0124261854512d2114c2b984450a6a02c403784ef0206006405d9139223901be03781a7183606a2058c20d22e61a6c1d7845880a3114c1e7400180a24c64106854500020efc058856709561fec11b8453079e05045e4814d099102c6028926d041a4c6498b89690c860b64058806f08a642a2058c0b5211a0122028c20d26324c5c02892b92722190c16c8969009202c403780b5856206f2058c20d042e159c3fd84510c56190c16c90430d66408a054c4c5261d027e03e83ec81230efc834823527e602448da4099880e0ffa049c96912be18344b540098012402a046c08d189618445e74031a0463f1473e903f0062412a046c60f0c1a2f12042cae918b2184c5e6407d81ca14d203ac3150795019e34d801d005d018e1bc903680ab1bec2d382c8807f08e414a80fe806f0ed407f40259d521acc755401f804a015401b803f01fe007c1e2807d00ce03440a5816700ea0a7c04281a5046a018c89980fc810b00dc0638298803f00940a5814f06fe059c0128055006e01f414f86e9003e00fc07f82090982306200fc067029e00940a5821900c60df403e8067043a07d402a803701a200fc07f80250296007c3dd8139032901f6012814b00aa00dc06880fb00ce08741bc83d1065e00940a5807d032a0bd40b3407d804a052c02a803701a20edc07d81f500ce08742b181450432082401f80ff0126053c012814b00aa00dc06883b701f6) (q (ReplayFast.packedGroup 6 0x115c004910d050a10240a6814b0d3601441f182e5051a051c070862b011a047a028c009004e115c886828502960074093869b0c8602e4804402b8b1e2462013c14703ba002403281df02f6052c29181f30726009c1e0926d0fce100434d83e5014a00ac12a8240804f0774004806503be05ec0a5852303e618ac013821700ee0f2a013c05100ca052c00480e103ba077c0bd852303e60e4c02d85b51972009c34d80a480b718ac0d7827d062a1144312805a80a3019429181f30296002407081dd03be05ec97b807700a2087c315803f0c49019603b806507c2060442f814b03ba063c3f384091792041c1cc83c125ee051c0708141027614d40288075225602b617080ac80eb043c32180750b71014607f80510d560752032c0770012102403285f30296077c0ee8bc9109a04fc0a385f10382029408f92f5035a050409d8019193214d49dd929e814b002c3458091805e39dc091811d1d663b8c02391a480cb051c2048141081202442fa8587014a41a42c4814d027608740a58121024a0192052c009073e0e841f281df03ba04fc0d681410276051ca0d409180ee10240a6821d0afe16cc2da85af029604840a0813b028e133405293f301210296266906900cb2f2429a88c500c90246016927d00120f8c25f80e104de0236005825c80ef002434d85d900121f9c0ef81dd07820d8c0138076810b02340424077864e17d203ac0b90e8500c605e8030804f4c5c07d4009801207ec0138159043612ac2258451024a04a432d81a4804f052c0134065814a01dc4a94027801211540a381fb03be019410e810501221764013804707964a7c01f4027801202442ec81fb028e01940828455043a01d4004845503be07740c380268123002422a81df03ba061c04880d3004f49b4013816c81a7002403285f50b0211540ee819303f6051c082821d0d3201d2048c00900ca11540fd8147020a08740ef823b008e024401f80a502ee3afa048c105253d0196004845503ba061c0c9819103be051c0fd80650c560244936816d221e3272032c00908aa07740c381df028e07ec03280090be6051c22a81dd03f6034c20884b10cfe00fc1e540d383f6002422581290be211540ef81dd030e064c0a3812102ce1a64069858f08ca004407c40d3807e001c29a8141081102f608b82d880cb0244991929e80830384315831512a606fc75d86b31d6d002605e81fb008200240c98064808302f4020828b0129010605e81fb01ee00f421a80d303b2007c02080f9817e05b2069c1fb017a03dc204917d08a605045e480a702421cf40b384d7035e06440c381d309ce14d404a84692256002c05b80af01a6042a07bc03d086a059c0ac821b0956499c10c81d309a1034e75e81191d6902f60a380f7017a086c0ef820d08ae4c649f980d3080903de0a580bd087e077427681930322077c39e80f9066a03dc4a98a5502a329ec53a8a79150603ac46340bd817a07740ef81fb0c5e04fc0b6804f044e115a05ec147017903de95c911f0505034e0ef81dd03220dbc1df8193024203dc0a380d281ef07b40b3845709ca13b40a080f9059a01f205ec1dd0326077c069845709da03e416684e50322052c09081fb02ce05640b081850492057c3b1849503da078429a88c5016e03dc03e83c1017a4ee41709168817b06140ee81910ec6064c069845709da03e4090816702b207b427280f7029609240f08535118a3bcc05e873d23160f744a940f783ba06443b181670242034c22b84e502b207b429a80bd016e06140a584ed01f209240ef816103260e449eb9145057e322c09340d383ba064c0ef814b024207ec0b38153009e03e43f6887f09ce034c0f6815902c208e426481e1118a02dc2528ebd1d6a04644a980f707c64d1a07bd0cf1279034e02784a5086502fe95c80278296190c98b80270172034c05f800b12c1009e05c814b1b4a043c98b8643004e002c7f48f791dbe04743598e7308aa3fe2013c14b01ee1a2401340f7829636940878409029a4c5c321821b01ee45f412a8ee90d623bda07bd0690736052c204814d262e190c1df821b20521acc358904720a64f849518147012a054488f85f526be0142069c14b1b4a043c98b84090c86086c426869b017202fc00583af1df213f44688a64817f1a6c7f486ab201102e684386330c6a2a92013c0bf05b203dc06981670e7a02e4087802702ba03a4075868d17bd05760fd821b048216c433f84b1089604a2069c273017f1024243827108aa10240a0816704e20efc834839b27c20e841ce8da5021e05345e493170436077c0ee815d10fe045405f85350962051c33f80e1067209040488ce7048a034c4c8868d0c1a309c4af866b00ed09c635386430d56407207bc2d904e61cf40878027227603dc13842738d16206a10dc1612722076414982ab215208ec10d845308aa04ec139824305220a549368ba90d361a2c321829705a248e214bd0470d6640a214ac3bf11de369437c429382c242a410d86e50cf60d920ddc8bb060e18aa085c6b31ee903660a580d90376113410c80e5021606dc7a0410b81b206ec226810b043221347c7429181b607cc1c941bb9cae06ea08fc14d023d0a2e005914484df0ebc1374289873a100a090c399024109fe0a5895084f3052c4a94177837e254a0bac17702e909d609f804d005109ce0ac815b06a5) (ReplayFast.packedGroup 6 0x1f407486351d9e052c03e807b0c6a053c03c825680fb003c132807b001e0444552407b8296003c0b380db029e03241228bbd0e66203c03d937517d501ee0a58167029e03240078245177a1ccc4078dcb01b5003e0a5816701b6003c03d895d12d2374c03e877f02aa03fc4ad82b312a501f60a5816726d6036a03dc14b00f601f417f800f0222059c06d8dd3158e062c2939363049e0ecc1a18ab680fb003c0ed807b95e6052c0078167170a036a007c14b029e095c065800f00f3082c07583df2552051c569400f829600740a780c9001e08bc0b8802980160772007c14b01ce059c00e814f04ae03244ae80db001e086c4ac861905da105c4ad892101fd00760a581470092059c28180da803307140db801c8003056410d81670956048403c807d0112000429a814700520064081807a805304fc88e80290176066a000c08900f201f410d81e9119e4cc40a581bd094a086c0a38049234600040d2845721fe17c49124001829600040418c6f039e31ea044c147079d01f60b1842d048501e609084ab02ce0efc0ac83e1062201e40cc83f902c60f3a03cc1ed00f901de25684c30d2e176422b40718242074410c85e50956059c93883bf02b211040a3844506a206940b190ff066200a41f081ed013d01a60a687b880cf052c4b14031806200cc00481748063052c00481a700660394018406582964a4c066405d87d6053c0f482eb0b320e541d5809e80b744ac29a4051829649a2022c14b02b212ac022404f8146025c014403d815643d201dc0e7036500e622d8490806b050c10a4033801201aa018c147003b007401a8f4a803b115472e84511e8600cc2258f4700ba00747a885cd006217c401c803b01123d54384916f242610ec7ab84d7240d00c672e803108963d1c0a58049001200ec7aa92271eae13d426d80da8077112c7a3805d08a2099c7a1401d9e72397401c84511e8600cc2258f4700ba099c0448f550e161c24880912f22de484c7ab801d1e9e16942fb878d084a109c7968f0308d612dc19a82131d2d00e60188e5c806b1acc7a04031839a3caa00ec5fb003900b6257820e804f036c0168392801f052c004800e804b0024281806a803f00fc06f401d8b6e0792002c01d08a61154002810b089a028405581af004a007c3598ff11e2212f411680270f6100963598ff2803f052c26b801d08a61154002810b0016051c05080ab0012136c00f8ff11e223ff425e803b22423f3c03485d5004a009c3a3808f0d363fec1a0818124ba096406486371ff1009e01d91010e4a109c2cd85ad1f720944123402589b63ff40a584d70012095c21c81810f324404213859b0b5216947fd8ff723ea490c7ff401f8d6600160058455003a114c0a3844d014202ac0a581af1fc23f9478780af1fc612f493185a109ae172435691450f161e3c3c88feb22423fbc8b787df0e4e49747e68fe900d210e42478edd21623aa4002831f04a64b147f3817d08d600e200ec1d30015003e27e84188017051c012814b001202ac00580c70061002e0078025029602ac050845503b21fb498f81310852002c00e8009241e0af200ec65b0152002406e80b70dca1adc09c813b0a69003e0128009029602ac050845503b21fb40a9931f026200740058081024200f407e8435046200d410a801f0a5605b4198816b0212009c34a8953001e00c415e80c1025e1c7c3c1814907f900c607081771d35009e87f8ee70c860312012c009003a052c0558416803b052c0a38027029e12ec0c080ab089a009426b801c804b053c8af8181097602ac004845502fe04dc07388b503fe002c06d841b0d122a0c01283b908250096012808f00a200c416c804e80a30ab4027c24d0d663fe2018c0c3032e02e43639006804f002c00486e48017009c005814f0975002e0a580090156002c2268417006101061e480fe8063002406d8f9b09ba3caa013c14b004e02ac0188455197500c60048416804f02ac0c080090016036c226801d8d3600240e581c701320fcc209400b807a07dc21a851c8013007404a8147004e002400e80a70812213498580e1026e0f040cd87e70d36002c37c8099089e4512013c01d0142009c00e80a7015600c410d8455008205dc1e0823308010106018821b003a02ac00e80a70812053475a92c51dea0af40204031803a02ac004803100a2016c34d800b009d016e204814d262e18bc75a9225259e041a028c009003a029c204884d029a01441e0929f0fce08ac06b405189fa0d52018c01d0156002405383270062002c027817707821a94376404f9d661aac7544031803a1024055814d0fce4c5c1e0862f253218ac22a85c2804f114c00ec14702960144013804f050a002401880670d36016c0f98953001600740a880911fa23c4c7fe8e77163a2c4c58f8e11023a2152028c027009e0a14004803100a2019c34d819b0296254c005801d1cee11f40918eb2809f00c405f8051004e019403b826b00e2013c0ef4077a5ea0b5a032c031001201dc82e806503b901de02d8009221a052c14880310d36077c03281270131019603c812a80b704ec2044031881204ec02881df262e013c0ee813f02da132c2618159031e00a43f383c10e8a0e645e4814b10be06041f081350992491c070912b088a0b843218075042e00c2028c02708ae00248868051243e110c0834051804e)))) (q (q (ReplayFast.packedGroup 6 0x98449b880d01e60ef438087e9000e1242006c14b12a2052c001814712d20024024850312ca141c4af819b2796039c4b1807f118e2582005c14b0006002c0a6896a8017051c00180090092141c007814b03f2258a001c14b00062572003c14b12d218cc00186510312191c18087650f3d000e0a5800d0296051c00580490006140c4b24003801e12ac001843f09de1a5400a4003830a0fbc37280152796003c00a86b70956056400583ef030a00a429a81ed000e483c0014007833e080c0d2819900f1000e0a5814712be25a40038611000603fa014c00f029605641f7800b028e01bc0c28015095601241c1896912be14cc014923b006a1b24112860327b6078406c81a103321c540238275058203fc30883231f4900a625585fd012a483c0bc40158296005403f8968802b0d0401e80150056018401486990f5a22e2014c00f02960d041f7803901b600a400a8147001612ac03080670272014435b81e90a6a161c232801100a6090c0d2867b0d05014e007814b06820fbc01c80db002a00a402881470016012425581390d6e07a429a8587118a018421f84ef21b2422c02e82d90bb2114c02a80530cf60162033c00f095647a485984f080c3003c0a583ef0072036c00a8029005601440a3800b009212ac1e481e9027208dc2c78589041219cc0cf86b70502059464b83eb05b2437c14e845108a6014c02cc6ad1f5a073474040539f3a073473d40518296051c005804901062542015c0ff029625a40a383cd001601241c1853701361dfa014c14b001900560a3800b009200542838066802b052c1e68969002a03fc17d802912d50056007814b028e0fbc01c80db002a07a411c84ab02b20f344b480a100520bd448b853512ae0a341f5908511122314675802b040500560a583ef028e002c024896912be029c03780151afd00360068962807b052c0a3895f12d218340068607007a014491d896280a3003c0a5800d07de26fc37281f8807b052c0a3895f12d218344b5814b028e257c4b4861101fe003430383c903c6258c0a5834100160fbc0a38049010600e406d803d12a219cc043831d254a0b34016823d013900f60a5896900a2034401e40518296256201ec14b028e002c024838307660c2c134820112ad00e60a3800b03cd00a60a58147001601241c1896900c2257a006c00b096e0032005c14b00160604057400b829625a40a3895f001602a407f400b8296254401e89690016254c490802901ce05c4117400b82960fbc005803d011200e44ad805100a62564879841680a7052c4b4814712be2544378880b0ede1ed40f8922912c1002e0a58951007a00e4513895300160acc4ac827712b5002e0a58951007a0d0c005403d829625a40a3895f12a2255c11489608073052c1f7803d00a620541e881ef028e0384060896912be170412b845b0ac6032c93282611012202c40680f503e203bc07987a30ede1c0401c805912b2086c04c841912b6014429f837906060d5c239846f0baa0c3c1868609083d01660a589531242256c02887b480a7052c4a8805900a6052c0c081470052029405980d50d3606cc32182d9205101660a5814712d2086c04c827f005202944b280b3036613f45648059133902ce23f813703bd026e837926512c102660a5803d04360fbc0c084190052064c05b403d807a052c4b489510302256c07880590b8e255a01ec14b028e0fbc070803d078a4c2c64c896907a2026c188927b234a227c4a984f90f9e24840b0895712c60bd41a68c9f014213f40b886790cea036c6ab80990b19026e0a5814701c200f4005c14b12b60de41e880510aca1bc4071880b070e1dbc1ab913102e2092c4a9800b26bd00f60a5803d04f2051c070896912b2026c4ad85130566255a04dc14b007a09dc4ac403d829609e44a88181007a03c2029c14b06f20dfc4b88181134500563c0809b12d500360a580b3028e01241c1896907de01bc40a8951113200544ad895712a6052c0a38049070625a400a856512be0acc3ba80ff01c205a402982fb270602d47498cab02e60032059c0b302964f2c05bc4fd12c902ce0a580af828e25a44af80af07a606cc35f8960815f052c4b4895b00b2255a054d38312c1029e0a588da814b063401440a1829625aa025c00f0296012c23d80dc80ab06bc02a40998132111a031c3d900c5027e0ac8716813304e41d6409582b24f72047c00b03ad02360048ad281130f7c0a583d312e5020e103889880771584319879d05b64cec52f803b154101f6319860d0f42046c9be838522a101ee56a87ab0e0241f4406863321b601ec1c2897b15bd01ee35b814b0f521f941b480ff0e0220343d5876708ce434486d908f05b61edc34482f3070a0e2c52f8aa101b6060416581e900922b5c8568ab30166044a01ac19f034a10b42228683006901e62228034804b003c0ac802b098a3cc200ec50715fa141c18f862f15c609b457d83810c1a00742838afb15c6183418f826d004a18bc7d388bb1d820a1c111402595c60c7c1368afb0c1a150c1c0862f003a2b240e18768803b2ea43159024801f052c0078167003a0e4c1e1813302ce003c0a78030803b0094007c14b003a053c007816701b6254452f8a6b05fe31f452a84fd14b64e44532400f8296003c321814f021e01e416c80f502763bea03cc14b001e190c0a7810f00f6) (ReplayFast.packedGroup 6 0xa400740118006003c0a6800d035e07a40cd819d00e600540b48683028e00440908025008e080c04f80a724da006c34580188037110c03b4015800606740d7813f033601cc00a8003033a066c03981b9001e00340d78001028e4584008804d008e49b4001814d0c560a9c315800d007e024a00cc62b003d005698b81a8801f003c0d780b902d1003e05c8003077e06bc4f0800f2502265c88e400f828e0064006c03b001a114c0d28503004d00360d7801d002a02240079137035e007400a800f001a006c001802d220e16fc1a4917c802b002400d801d001a196c00a8003035e00dc01d867d007a00840ad83130bc601fc061862b005500f62558159012e028c067804f007a08840e0807a807b10fc34a81a3043100ee0048015006100de00480030036005403480318a0e299200dc1af003a000c006801b001e12ac0518453041e1a0c068401d801a0074192802d8132000a00ec009003a000c006869b07c2196c00a81af00d20c4433e924910560334032838f004207ac257802d0bc6030c14781bb009600ae05a823f03910076001800d0d36196c00d801d249220aa00ec003001a006c1df869b07c2196c00a81af019a129c036835f071e00840f5828f126a338c0a6828880374f2400e400d802a000c0d7801b00620f84006802b019a01941c781eb062e0d9c131805f0692328c317402b801a000c00a801b006224a404c862e801b006c0ac800d0053140c053401b803611340de401b8052106c00a81af00361134094402980060f8401490690c5d00a60018195029a16dc22681290cba265c342401d8c5e4c341e1814d02dd0056001819d00520c7c0d7801d01461a0c00a401d8006067404a8029063e00569708147003a0054281809c8053051c00183e520d229cc0148003033604dc0ce92e1035e028c229868309a6090c0168ef51b6e2ea443d80bb039100a600183e520d2000c0cd813707ca433c00192e10c5e18ac43d80bb04da3afa00bcafb15c62b244638aec802b090c00b84490379000e022805d028e015c35b80150142000c0158037069621142bc855d07622afc05f80c5007600a45674037828e00540508059000500560a3804500ae06bc001802b07060054040800f014600dc01e8889017d00f604180e721720ff43bf876b20de0f4c01e8af3158e1a3470f86d9154a18c41848086807b49942978ace806f03fc01b805b07fa020c3c180e70e3e42e402980b7078e02c200ac14700060e0c015805727961adc0f4804502b212ac01e80d9002a114408a829d1bb5015e004805714bd0166015805880bb1b9405c402f805e1a2c0504059804615e2022c14700b2000e5698add15aa01140014059870600ac2838afb07a60374080877e80af00241c1802b14d60374021c77f20de00d6004827b14d500a602b82b6802b1fb409881ab08860832004c035001200a400a805907be48a40358147011900d60048015006a01f2004c029002a01640f789dd00122b7405e804301fe2a0c15a8de505662b3a014c05d002a07bc01482b500b2379456787790d1247443188659150500a602e807d002b019c014801515e500a600489d4802b01bc00a806f00c6017435e80ff0c1e3ddc0a3862a802b0174014801517462d7c44c926b176d01be03789d50012019e0338ad500c60f4435e808480df018c35e805d00de2b541e88085828e036a037c05d15e602141f1805d1132364c563825b14f5018e57a8063016600244ea8af301fe017403781f5154902ce059806715e603fc0428ad515e6019c01181b1158e0acc53d40b380ce2b5457989d507a215940598ac706f21a349d280dc816703fc059828d01160f9c55b86c311ad02ce579808580de2a92031c08500c6019e0f780c080c72b54059877f20de41d402d83b50aca018c9228bbd00ce4cbc8488ac702e2039c55286890c62329c53d408580120214576850713a902160a380090536012402e8085029a0154058848d1132332c57781fd158d021614d8c59010a18ac0148f76818708d419b40af815e00f205fc0bf0185037e32f8086817f008c05f407b88c600f201dc37725fe1a441c380e2800700ec001404580f6000a007c00f0089009e0a580268123000c0a5809080eb000c0a580748197052c06540dda09a000a058c0b10005036e210800281af0ae400140d382960dc2068c00f251103260a5847c818f052c20b40c588da000a009c0130005030e1fb8002818304f400140bf87e2000a05ec483000502ee0a583588087010c00140b9801e07e205bc1b5000502d6173800281670d6c00140af91ee000a054c14b2139029e0a5884c8143052c06d409d82960e4a04dc2db0005026600781f2812b052c29840938c4a000a044c14b2525020e096800280ff052c981407d8222000a03cd0e1000501be6ce800280cf1c0c00140618296469202ec2050005016e17c800280b303ac001405582960382029c12f000501460918002808f052c086403d801e14d201cc11d000500d6105800280570844001402985fa000a011c2ff0005005617b8002801b003c0a2400b8296003c878805a800f052c001825f0126032412b879d000e008c59c8b41167e2cdc003c0030c66158422d807d10ad001600180130009000e0a58961029600342b2814712be002c2a189690c1a000c00480490a06116c319908f0452)) (q (ReplayFast.packedGroup 3 0x372000c00100d5001e00080090006002c0068147009202f453083d3004600d40038a630196203404d93830ac248a49be870114b203fc02080c70072181c41781e3015639dc8e08e72801b000c0048a5e801700240018a5f0012002c006863314c500360048a6a8017002400583d30db220343ab8a6b000200244e2800907a6008c1fd838901ba0de4891824f120e296c52e808b14b201e4531400b87a6377c3bf400380660006000800d03550006004800b0022003c018800d00060004038400b835e05a40078147024212ac0ac80af001e06bc0b48121095605640768011000600340a380d3001601d41f180ac801f) (q (ReplayFast.packedGroup 2 0x1440c180171dc63acc10d80c900c2015426980df0151003e001800b0d3600ba006c00300161a6c050868b0012403a005c0010302001a004c0010026001e00180090002001c34481470d1a1a2c050800b0182035c04d8a5d14aa29640c993b28017000c0048a5f0012010c1e9800714d6298c01181570d52) (ReplayFast.packedGroup 1 0xc00380a50001000e001800b001e035400686e50d3602840048001028e002c0038005012239dc27e808f0072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32841 : (runProg 6 (evenMask 217) (s32841,get4 s32841 0) p32841).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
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
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 54] [12] 0 0 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h20 h44 h60 h63 h64 h78 h80 h88 h92 h100 h103 h104 h120 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s32841 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3878,(R Z7679 u88 88),(R u1 Z3 1)⟩,⟨(R Z774 u80 80),Z4952,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R (R Z1653 u80 80) u88 88) u92 92),Z5579,(R (R (R Z1653 u80 80) u88 88) u92 92),(R (R (R Z1653 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2719 113),Z6658,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z141,(R (R Z4167 u14 14) u78 78),Z141,Z141⟩,⟨(R Z1038 u88 88),(R (R (R Z5083 u14 14) u20 20) u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u104 Z1963 104),Z5992,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R Z2994 u124 124),Z6878,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z332,(R Z4482 u103 103),Z332,Z332⟩,⟨(R Z1222 u20 20),(R (R (R Z5179 u14 14) u78 78) u120 120),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u44 Z2249 44),Z6196,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3335,(R Z7173 u80 80),Z3335,Z3335⟩⟩,⟨⟨Z538,(R Z4794 u20 20),Z538,Z538⟩,⟨(R u60 Z1429 60),(R Z5364 u20 20),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u113 Z2508 113),Z6444,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3615,(R (R Z7434 u80 80) u92 92),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3994,(R Z7721 u92 92),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4991,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1730,Z5658,Z1730,Z1730⟩,⟨Z2779,Z6692,Z2779,Z2779⟩⟩,⟨⟨(R u100 Z182 100),Z4210,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1107,(R (R Z5104 u14 14) u78 78),Z1107,Z1107⟩,⟨(R u104 Z2071 104),Z6034,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R Z3051 u127 127),(R Z6943 u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z361,Z4547,Z361,Z361⟩,⟨Z1316,Z5213,Z1316,Z1316⟩,⟨(R u109 Z2317 109),Z6270,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3397,(R (R Z7295 u80 80) u88 88),Z3397,Z3397⟩⟩,⟨⟨Z558,Z4824,Z558,Z558⟩,⟨(R u93 Z1492 93),Z5422,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2525 49),(R Z6482 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3671,(R Z7477 u80 80),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4051 u14 14) u78 78),Z7789,(R u65 Z63 65)⟩,⟨Z930,(R Z5029 u103 103),Z930,Z930⟩,⟨(R u100 Z1800 100),(R (R Z5728 u103 103) u120 120),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6733 u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z247,(R (R Z4300 u20 20) u120 120),Z247,Z247⟩,⟨Z1146,(R (R Z5125 u14 14) u78 78),Z1146,Z1146⟩,⟨Z2170,Z6086,Z2170,Z2170⟩,⟨(R (R Z3180 u61 61) u64 64),Z7029,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4735 u20 20),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1360,Z5266,Z1360,Z1360⟩,⟨(R u45 Z2335 45),(R Z6328 u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3495,(R (R Z7352 u64 64) u92 92),Z3495,Z3495⟩⟩,⟨⟨Z577,(R Z4894 u120 120),Z577,Z577⟩,⟨(R u93 Z1528 93),Z5458,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2558 113),(R Z6524 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3759,(R Z7520 u92 92),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4136 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z970,(R (R Z5064 u14 14) u78 78),Z970,Z970⟩,⟨(R u109 Z1906 109),Z5954,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2933 113),(R (R Z6782 u80 80) u92 92),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z297 u78 78),Z4362,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1195 u88 88),(R (R (R Z5157 u14 14) u78 78) u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2209,Z6134,Z2209,Z2209⟩,⟨Z3306,(R Z7115 u88 88),Z3306,Z3306⟩⟩,⟨⟨Z501,(R (R (R Z4760 u14 14) u78 78) u103 103),Z501,Z501⟩,⟨Z1404,(R Z5322 u20 20),Z1404,Z1404⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6390,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3547,(R Z7409 u80 80),Z3547,Z3547⟩⟩,⟨⟨Z618,(R Z4921 u20 20),Z618,Z618⟩,⟨(R u93 Z1580 93),Z5526,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2613 113),Z6564,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3816,(R (R Z7633 u88 88) u92 92),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3882,(R Z7683 u88 88),(R u1 Z9 1)⟩,⟨Z784,Z4961,Z784,Z784⟩,⟨(R (R (R Z1657 u80 80) u88 88) u92 92),(R Z5600 u103 103),(R (R (R Z1657 u80 80) u88 88) u92 92),(R (R (R Z1657 u80 80) u88 88) u92 92)⟩,⟨Z2737,Z6666,Z2737,Z2737⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4172 u14 14) u78 78),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1042,(R (R Z5089 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1975,Z6008,Z1975,Z1975⟩,⟨Z2999,(R Z6890 u92 92),Z2999,Z2999⟩⟩,⟨⟨Z347,(R Z4498 u120 120),Z347,Z347⟩,⟨Z1254,(R (R (R Z5188 u14 14) u78 78) u120 120),Z1254,Z1254⟩,⟨(R u60 (R u44 Z2261 44) 60),Z6212,(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,⟨Z3351,(R Z7200 u80 80),Z3351,Z3351⟩⟩,⟨⟨Z543,Z4802,Z543,Z543⟩,⟨(R u29 Z1470 29),(R (R Z5369 u20 20) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2512 113),(R (R Z6452 u88 88) u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3620,(R (R Z7440 u80 80) u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4006,(R Z7728 u92 92),(R u65 Z34 65)⟩,⟨Z883,Z4997,Z883,Z883⟩,⟨Z1737,Z5674,Z1737,Z1737⟩,⟨(R Z2783 u120 120),Z6704,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u100 Z186 100),Z4232,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1117,(R (R Z5109 u14 14) u78 78),Z1117,Z1117⟩,⟨(R u45 Z2090 45),Z6046,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u60 Z3061 60),(R (R Z6971 u88 88) u92 92),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z370,(R Z4608 u120 120),Z370,Z370⟩,⟨Z1327,(R Z5227 u103 103),Z1327,Z1327⟩,⟨(R u109 Z2321 109),Z6280,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3422,(R Z7305 u80 80),Z3422,Z3422⟩⟩,⟨⟨Z562,(R Z4851 u103 103),Z562,Z562⟩,⟨(R u93 Z1496 93),Z5432,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2530 49),(R (R Z6492 u64 64) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3680,(R Z7481 u80 80),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4062,Z7840,(R u65 Z67 65)⟩,⟨Z934,(R Z5034 u103 103),Z934,Z934⟩,⟨(R u100 Z1848 100),(R Z5743 u120 120),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2841,Z6745,Z2841,Z2841⟩⟩,⟨⟨(R Z269 u14 14),Z4318,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1155,(R (R Z5131 u14 14) u78 78),Z1155,Z1155⟩,⟨Z2180,Z6096,Z2180,Z2180⟩,⟨Z3197,(R (R Z7070 u80 80) u88 88),Z3197,Z3197⟩⟩,⟨⟨Z455,Z4742,Z455,Z455⟩,⟨Z1370,(R Z5285 u103 103),Z1370,Z1370⟩,⟨(R u109 Z2358 109),(R Z6341 u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3501,Z7386,Z3501,Z3501⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4906 u14 14) u78 78),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1535 93),(R Z5477 u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2578 49),(R (R Z6532 u64 64) u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3764,Z7559,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4143 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z980,(R (R Z5068 u14 14) u78 78),Z980,Z980⟩,⟨Z1931,Z5962,Z1931,Z1931⟩,⟨(R u60 Z2950 60),(R Z6791 u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z308,(R Z4392 u103 103),Z308,Z308⟩,⟨(R Z1199 u88 88),(R (R (R Z5161 u14 14) u78 78) u120 120),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2232,Z6154,Z2232,Z2232⟩,⟨(R (R Z3314 u120 120) u127 127),(R Z7124 u92 92),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨(R Z508 u78 78),(R (R (R Z4764 u14 14) u78 78) u120 120),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1409 u92 92),(R Z5331 u20 20),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2412 109),(R Z6408 u92 92),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3566,(R Z7418 u80 80),Z3566,Z3566⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4928,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1591 93),Z5537,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2617 113),Z6582,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3829,(R (R Z7639 u88 88) u92 92),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3886,(R Z7688 u92 92),(R u65 Z20 65)⟩,⟨Z794,(R Z4971 u103 103),Z794,Z794⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5621 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2750,Z6674,Z2750,Z2750⟩⟩,⟨⟨(R u100 Z174 100),(R (R Z4182 u14 14) u78 78),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u93 Z1077 93),(R (R (R Z5094 u14 14) u78 78) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1998 u40 40),Z6016,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u63 Z3018 63),Z6897,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R Z351 u103 103),Z4520,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1281 93),(R Z5197 u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2301 45),Z6220,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3359,(R Z7232 u88 88),Z3359,Z3359⟩⟩,⟨⟨Z547,(R Z4809 u120 120),Z547,Z547⟩,⟨(R u93 Z1484 93),(R (R (R Z5393 u20 20) u103 103) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2516 113),(R Z6460 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3637,(R Z7448 u80 80),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4020 u103 103),(R (R Z7732 u64 64) u92 92),(R u1 Z38 1)⟩,⟨(R Z907 u20 20),Z5005,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1756,(R Z5694 u120 120),Z1756,Z1756⟩,⟨Z2787,Z6713,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z195 1),Z4246,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1128,(R (R Z5115 u14 14) u78 78),Z1128,Z1128⟩,⟨(R u109 Z2121 109),(R Z6058 u92 92),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 (R u44 Z3068 44) 60),(R Z6979 u88 88),(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩,⟨⟨Z380,(R (R Z4634 u103 103) u120 120),Z380,Z380⟩,⟨Z1343,Z5233,Z1343,Z1343⟩,⟨(R u109 Z2325 109),(R Z6300 u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3464,Z7323,Z3464,Z3464⟩⟩,⟨⟨Z567,(R Z4868 u103 103),Z567,Z567⟩,⟨Z1500,Z5441,Z1500,Z1500⟩,⟨(R u113 Z2550 113),(R Z6500 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3726,(R (R Z7485 u64 64) u80 80),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4123 u14 14) u78 78),Z7846,(R u65 Z71 65)⟩,⟨(R Z957 u20 20),(R Z5047 u120 120),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5823 u103 103),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z6753 u92 92),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z283,Z4334,Z283,Z283⟩,⟨Z1165,(R (R Z5136 u14 14) u78 78),Z1165,Z1165⟩,⟨(R Z2185 u108 108),Z6108,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3207,(R Z7079 u80 80),Z3207,Z3207⟩⟩,⟨⟨(R Z482 u14 14),(R (R Z4751 u14 14) u78 78),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨Z1377,(R Z5303 u120 120),Z1377,Z1377⟩,⟨Z2382,(R Z6354 u88 88),Z2382,Z2382⟩,⟨Z3528,(R Z7394 u64 64),Z3528,Z3528⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4910 u14 14) u78 78),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u29 Z1556 29),Z5494,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2589 49),Z6548,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3793,(R Z7576 u88 88),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4154 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z986,(R (R (R Z5074 u14 14) u20 20) u78 78),Z986,Z986⟩,⟨(R Z1947 u40 40),Z5974,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u60 Z2962 60),(R Z6824 u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z316,Z4414,Z316,Z316⟩,⟨Z1205,(R (R (R Z5167 u14 14) u78 78) u103 103),Z1205,Z1205⟩,⟨(R Z2237 u108 108),Z6164,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3318,Z7160,Z3318,Z3318⟩⟩,⟨⟨Z512,Z4771,Z512,Z512⟩,⟨Z1414,(R Z5340 u20 20),Z1414,Z1414⟩,⟨(R (R Z2459 u40 40) u64 64),Z6416,(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,⟨Z3579,(R (R (R Z7423 u80 80) u88 88) u92 92),Z3579,Z3579⟩⟩,⟨⟨Z729,Z4932,Z729,Z729⟩,⟨Z1612,(R Z5560 u103 103),Z1612,Z1612⟩,⟨(R u100 Z2664 100),Z6590,(R u100 Z2664 100),(R u100 Z2664 100)⟩,⟨Z3861,(R Z7646 u88 88),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3979 u14 14) u78 78),(R Z7702 u92 92),(R u65 Z24 65)⟩,⟨(R Z798 u14 14),Z4979,(R Z798 u14 14),(R Z798 u14 14)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5643 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2769,Z6681,Z2769,Z2769⟩⟩,⟨⟨Z178,Z4196,Z178,Z178⟩,⟨Z1091,(R (R (R Z5098 u14 14) u78 78) u120 120),Z1091,Z1091⟩,⟨(R Z2002 u40 40),Z6024,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6932 u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z355,Z4534,Z355,Z355⟩,⟨(R u93 Z1293 93),(R Z5202 u20 20),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6252 u92 92),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3375,(R Z7246 u92 92),Z3375,Z3375⟩⟩,⟨⟨Z554,Z4817,Z554,Z554⟩,⟨(R u93 Z1488 93),(R (R Z5408 u20 20) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2521 113),(R Z6476 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3644,(R Z7459 u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4042,Z7783,(R u1 Z43 1)⟩,⟨Z922,(R Z5021 u103 103),Z922,Z922⟩,⟨(R Z1788 u36 36),(R Z5721 u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2805 63),Z6726,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4256 u20 20),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1142 u88 88),(R (R Z5120 u14 14) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u44 Z2147 44),Z6066,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6989 u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4694 u120 120),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R Z1355 u92 92),(R Z5260 u103 103),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2330 45),(R Z6310 u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3471,(R (R Z7342 u64 64) u88 88),Z3471,Z3471⟩⟩,⟨⟨Z573,(R Z4876 u103 103),Z573,Z573⟩,⟨(R u29 Z1505 29),Z5448,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2554 113),(R Z6516 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3739,(R Z7506 u88 88),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4130 u14 14) u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z962,(R (R Z5059 u14 14) u78 78),Z962,Z962⟩,⟨Z1871,(R (R Z5833 u103 103) u120 120),Z1871,Z1871⟩,⟨Z2893,Z6770,Z2893,Z2893⟩⟩,⟨⟨Z292,Z4346,Z292,Z292⟩,⟨Z1172,(R (R Z5142 u14 14) u78 78),Z1172,Z1172⟩,⟨(R u44 Z2191 44),Z6120,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7103,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z489,(R (R Z4755 u14 14) u78 78),Z489,Z489⟩,⟨Z1384,(R Z5314 u20 20),Z1384,Z1384⟩,⟨(R u45 Z2386 45),Z6368,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3542,(R (R Z7399 u80 80) u88 88),Z3542,Z3542⟩⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R (R Z4915 u14 14) u78 78),(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5514,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2603 113),Z6556,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3803,Z7625,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4159 u14 14) u78 78) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1025,(R (R (R Z5079 u14 14) u20 20) u78 78),Z1025,Z1025⟩,⟨(R u104 Z1954 104),(R Z5984 u88 88),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2990,(R Z6835 u92 92),Z2990,Z2990⟩⟩,⟨⟨Z323,Z4446,Z323,Z323⟩,⟨Z1215,(R (R Z5173 u14 14) u78 78),Z1215,Z1215⟩,⟨Z2241,(R Z6186 u88 88),Z2241,Z2241⟩,⟨Z3325,Z7168,Z3325,Z3325⟩⟩,⟨⟨Z522,(R Z4784 u20 20),Z522,Z522⟩,⟨(R u60 Z1420 60),(R Z5350 u20 20),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u49 Z2490 49),Z6434,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3595,(R (R Z7430 u80 80) u88 88),Z3595,Z3595⟩⟩,⟨⟨Z767,(R Z4941 u20 20),Z767,Z767⟩,⟨(R Z1629 u64 64),Z5566,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R Z2705 u61 61),(R Z6598 u64 64),(R Z2705 u61 61),(R Z2705 u61 61)⟩,⟨Z3874,(R Z7674 u88 88),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3879,(R Z7680 u88 88),(R u1 Z4 1)⟩,⟨Z776,Z4955,Z776,Z776⟩,⟨(R (R Z1654 u88 88) u92 92),Z5587,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2726 113),Z6660,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z162 u20 20),(R (R Z4168 u14 14) u78 78),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1039 u92 92),(R (R (R (R Z5084 u14 14) u20 20) u78 78) u120 120),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u104 Z1966 104),Z5994,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R Z2995 u124 124),(R Z6883 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z334,Z4490,Z334,Z334⟩,⟨(R Z1224 u20 20),(R (R Z5181 u14 14) u78 78),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u60 (R u44 Z2252 44) 60),Z6198,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,⟨Z3337,(R Z7187 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z539,Z4799,Z539,Z539⟩,⟨(R u60 Z1432 60),(R (R Z5365 u20 20) u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u113 Z2509 113),(R Z6446 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3617,(R (R Z7435 u80 80) u92 92),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3996,(R Z7723 u92 92),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4993,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1734 u36 36),(R Z5659 u120 120),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2780,Z6694,Z2780,Z2780⟩⟩,⟨⟨(R u100 Z183 100),Z4212,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1108,(R (R Z5106 u14 14) u78 78),Z1108,Z1108⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6038,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u60 (R u44 Z3055 44) 60),(R Z6944 u80 80),(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨Z364,Z4548,Z364,Z364⟩,⟨Z1321,Z5217,Z1321,Z1321⟩,⟨(R u109 Z2318 109),Z6272,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3410,(R (R Z7296 u80 80) u92 92),Z3410,Z3410⟩⟩,⟨⟨Z559,Z4826,Z559,Z559⟩,⟨(R u93 Z1493 93),(R Z5423 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2526 49),(R Z6484 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3672,(R (R Z7478 u64 64) u80 80),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4052 u14 14) u78 78),Z7833,(R u65 Z64 65)⟩,⟨Z931,(R Z5030 u103 103),Z931,Z931⟩,⟨(R Z1817 u103 103),Z5738,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z6737 u92 92),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z263,(R Z4306 u20 20),Z263,Z263⟩,⟨(R Z1147 u88 88),(R (R Z5127 u14 14) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2171,Z6090,Z2171,Z2171⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7036 u64 64),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z441 65),Z4736,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1362,Z5280,Z1362,Z1362⟩,⟨(R u45 Z2337 45),(R Z6330 u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3496,(R Z7361 u64 64),Z3496,Z3496⟩⟩,⟨⟨(R u44 Z578 44),(R Z4899 u120 120),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u93 Z1530 93),Z5459,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2574,(R Z6525 u92 92),Z2574,Z2574⟩,⟨Z3761,Z7533,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4138 u14 14) u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z971,(R (R (R Z5065 u14 14) u78 78) u103 103),Z971,Z971⟩,⟨(R u109 Z1917 109),Z5956,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2939 113),(R Z6788 u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z298 u78 78),Z4370,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1196 u88 88),(R (R Z5158 u14 14) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2229,Z6146,Z2229,Z2229⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R Z7116 u88 88),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z505,(R (R Z4761 u14 14) u78 78),Z505,Z505⟩,⟨Z1406,(R (R Z5323 u20 20) u120 120),Z1406,Z1406⟩,⟨(R u45 Z2397 45),Z6394,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3550,(R (R Z7410 u64 64) u80 80),Z3550,Z3550⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4922,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1581 93),Z5527,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2614 113),(R Z6566 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3823,(R (R Z7634 u88 88) u92 92),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3883,(R (R Z7684 u64 64) u88 88),(R u1 Z11 1)⟩,⟨Z785,Z4964,Z785,Z785⟩,⟨(R (R (R Z1658 u80 80) u88 88) u92 92),Z5603,(R (R (R Z1658 u80 80) u88 88) u92 92),(R (R (R Z1658 u80 80) u88 88) u92 92)⟩,⟨Z2747,Z6668,Z2747,Z2747⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),(R (R (R Z4174 u14 14) u78 78) u120 120),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u29 Z1044 29),(R (R Z5090 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1989,Z6010,Z1989,Z1989⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6892,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4500 u120 120),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u29 Z1255 29),(R Z5193 u20 20),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6214,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3352,(R (R Z7201 u64 64) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z544,Z4804,Z544,Z544⟩,⟨(R u29 Z1473 29),(R Z5385 u20 20),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2513 113),(R Z6454 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3632,(R (R Z7441 u80 80) u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z35,Z4008,(R (R Z7729 u64 64) u92 92),Z35⟩,⟨Z901,Z5000,Z901,Z901⟩,⟨(R u100 Z1749 100),Z5675,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2784 u120 120),(R Z6708 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u100 Z187 100),Z4234,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1118,(R (R Z5110 u14 14) u78 78),Z1118,Z1118⟩,⟨(R u109 Z2110 109),Z6050,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 (R u44 Z3062 44) 60),(R Z6976 u88 88),(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨(R Z377 u40 40),Z4614,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1330,Z5229,Z1330,Z1330⟩,⟨(R u109 Z2322 109),Z6288,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3460,(R (R Z7306 u64 64) u80 80),Z3460,Z3460⟩⟩,⟨⟨Z563,Z4853,Z563,Z563⟩,⟨(R u93 Z1497 93),Z5434,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2531 49),(R Z6494 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3682,(R (R Z7482 u64 64) u80 80),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4070,Z7843,(R u65 Z68 65)⟩,⟨Z936,Z5036,Z936,Z936⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5794 u103 103),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2844,Z6746,Z2844,Z2844⟩⟩,⟨⟨Z270,Z4319,Z270,Z270⟩,⟨Z1158,(R (R Z5132 u14 14) u78 78),Z1158,Z1158⟩,⟨Z2182,(R Z6098 u64 64),Z2182,Z2182⟩,⟨Z3198,(R (R Z7071 u80 80) u92 92),Z3198,Z3198⟩⟩,⟨⟨Z459,(R Z4743 u103 103),Z459,Z459⟩,⟨Z1374,(R Z5287 u103 103),Z1374,Z1374⟩,⟨(R u109 Z2360 109),(R (R Z6346 u64 64) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3505,(R Z7387 u64 64),Z3505,Z3505⟩⟩,⟨⟨Z582,(R (R Z4907 u14 14) u78 78),Z582,Z582⟩,⟨Z1553,(R Z5483 u103 103),Z1553,Z1553⟩,⟨(R u49 Z2579 49),Z6534,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3765,(R Z7566 u64 64),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4146 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z983,(R (R (R Z5069 u14 14) u78 78) u120 120),Z983,Z983⟩,⟨Z1943,Z5964,Z1943,Z1943⟩,⟨(R u60 Z2958 60),(R (R Z6792 u64 64) u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z309,Z4402,Z309,Z309⟩,⟨Z1200,(R (R Z5163 u14 14) u78 78),Z1200,Z1200⟩,⟨Z2234,Z6156,Z2234,Z2234⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R Z7125 u92 92),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z509,(R (R Z4766 u14 14) u78 78),Z509,Z509⟩,⟨(R Z1410 u92 92),(R (R Z5332 u20 20) u103 103),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2421 109),Z6410,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3572,(R Z7419 u80 80),Z3572,Z3572⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4929 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1593 93),(R Z5538 u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2628,Z6584,Z2628,Z2628⟩,⟨Z3830,(R (R Z7640 u88 88) u92 92),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3974,(R Z7699 u92 92),(R u65 Z21 65)⟩,⟨Z795,Z4973,Z795,Z795⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5623,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2754,Z6676,Z2754,Z2754⟩⟩,⟨⟨Z175,(R (R Z4183 u14 14) u78 78),Z175,Z175⟩,⟨(R u93 Z1082 93),(R (R Z5095 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1999 u40 40),Z6018,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z3041,(R Z6902 u80 80),Z3041,Z3041⟩⟩,⟨⟨(R Z352 u103 103),(R Z4522 u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1286 93),(R Z5199 u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2303 45),Z6242,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3366,(R Z7236 u88 88),Z3366,Z3366⟩⟩,⟨⟨Z548,Z4811,Z548,Z548⟩,⟨(R u93 Z1485 93),(R Z5397 u20 20),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2517 113),(R Z6470 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3639,(R Z7451 u80 80),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4034 u120 120),Z7735,(R u1 Z39 1)⟩,⟨Z908,Z5007,Z908,Z908⟩,⟨Z1763,Z5696,Z1763,Z1763⟩,⟨(R u63 Z2795 63),(R Z6716 u80 80),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z218,Z4247,Z218,Z218⟩,⟨Z1138,(R (R Z5116 u14 14) u78 78),Z1138,Z1138⟩,⟨(R u109 Z2122 109),(R Z6060 u92 92),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 (R u44 Z3072 44) 60),(R Z6980 u88 88),(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4636 u103 103) u120 120),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1352,Z5242,Z1352,Z1352⟩,⟨(R u109 Z2326 109),(R (R Z6302 u80 80) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3465,(R (R Z7332 u88 88) u92 92),Z3465,Z3465⟩⟩,⟨⟨(R u44 Z569 44),Z4871,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u29 Z1501 29),Z5443,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2551 113),(R Z6510 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3733,(R Z7486 u80 80),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4124 u14 14) u78 78),Z7849,Z87⟩,⟨(R Z958 u20 20),(R Z5052 u120 120),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R (R Z5824 u103 103) u120 120),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R Z2862 u64 64),(R Z6764 u80 80),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z285,Z4336,Z285,Z285⟩,⟨Z1167,(R (R Z5139 u14 14) u78 78),Z1167,Z1167⟩,⟨(R Z2186 u108 108),(R Z6110 u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3208,(R Z7080 u80 80),Z3208,Z3208⟩⟩,⟨⟨Z483,(R (R (R Z4752 u14 14) u20 20) u78 78),Z483,Z483⟩,⟨Z1380,Z5305,Z1380,Z1380⟩,⟨(R u45 Z2383 45),(R Z6358 u92 92),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3536,Z7395,Z3536,Z3536⟩⟩,⟨⟨Z593,(R (R Z4912 u14 14) u78 78),Z593,Z593⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5499 u120 120),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2590 49),Z6550,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3794,(R (R Z7577 u64 64) u88 88),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4155 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z988,(R (R (R Z5075 u14 14) u20 20) u78 78),Z988,Z988⟩,⟨(R Z1948 u40 40),Z5978,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2978,(R Z6825 u88 88),Z2978,Z2978⟩⟩,⟨⟨Z318,Z4416,Z318,Z318⟩,⟨Z1209,(R (R (R (R Z5168 u14 14) u78 78) u103 103) u120 120),Z1209,Z1209⟩,⟨(R Z2238 u108 108),(R Z6174 u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3319,Z7161,Z3319,Z3319⟩⟩,⟨⟨Z513,Z4773,Z513,Z513⟩,⟨Z1416,(R Z5341 u20 20),Z1416,Z1416⟩,⟨(R u104 Z2469 104),Z6426,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3589,(R (R Z7425 u80 80) u88 88),Z3589,Z3589⟩⟩,⟨⟨Z747,(R Z4933 u120 120),Z747,Z747⟩,⟨Z1623,(R Z5561 u103 103),Z1623,Z1623⟩,⟨(R u100 Z2670 100),Z6592,(R u100 Z2670 100),(R u100 Z2670 100)⟩,⟨Z3866,(R Z7654 u88 88),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3980 u14 14) u78 78),(R Z7703 u92 92),(R u65 Z25 65)⟩,⟨(R Z799 u14 14),Z4980,(R Z799 u14 14),(R Z799 u14 14)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5648 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2770,Z6682,Z2770,Z2770⟩⟩,⟨⟨Z179,Z4198,Z179,Z179⟩,⟨Z1095,(R (R Z5100 u14 14) u78 78),Z1095,Z1095⟩,⟨Z2003,(R Z6026 u64 64),Z2003,Z2003⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z6934 u80 80) u88 88),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z356,(R Z4538 u120 120),Z356,Z356⟩,⟨(R u93 Z1299 93),(R Z5203 u20 20),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2313 109),Z6256,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3378,Z7259,Z3378,Z3378⟩⟩,⟨⟨Z555,(R Z4818 u103 103),Z555,Z555⟩,⟨(R u93 Z1489 93),(R (R Z5413 u20 20) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2522,(R Z6477 u88 88),Z2522,Z2522⟩,⟨Z3645,(R (R Z7460 u64 64) u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4044,Z7784,(R u1 Z44 1)⟩,⟨Z923,Z5024,Z923,Z923⟩,⟨(R Z1789 u36 36),(R Z5725 u103 103),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2807 63),Z6727,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4258 u20 20),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1143 u88 88),(R (R Z5121 u14 14) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u44 Z2150 44),Z6078,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7022,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z406,(R Z4714 u120 120),Z406,Z406⟩,⟨(R Z1356 u92 92),Z5261,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2331 45),(R Z6314 u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3488,(R Z7344 u92 92),Z3488,Z3488⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4879 u103 103) u120 120),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u29 Z1507 29),Z5449,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2555 113),(R Z6518 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3741,(R Z7509 u88 88),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4132 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z967,(R (R Z5060 u14 14) u78 78),Z967,Z967⟩,⟨(R u45 Z1873 45),(R Z5848 u120 120),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2921 113),Z6777,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4350,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1173,(R (R Z5143 u14 14) u78 78),Z1173,Z1173⟩,⟨(R u44 Z2197 44),(R Z6122 u88 88),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7106 u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z495,(R (R Z4756 u14 14) u78 78),Z495,Z495⟩,⟨Z1385,(R Z5316 u20 20),Z1385,Z1385⟩,⟨(R u45 Z2393 45),Z6378,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3543,(R (R Z7400 u80 80) u92 92),Z3543,Z3543⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R (R Z4916 u14 14) u78 78),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u29 Z1567 29),Z5516,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2604 113),Z6558,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3806,Z7628,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4160 u14 14) u78 78) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1031,(R (R (R (R Z5080 u14 14) u20 20) u78 78) u103 103),Z1031,Z1031⟩,⟨Z1957,(R Z5986 u92 92),Z1957,Z1957⟩,⟨Z2991,Z6870,Z2991,Z2991⟩⟩,⟨⟨Z328,Z4450,Z328,Z328⟩,⟨Z1216,(R (R (R Z5174 u14 14) u78 78) u120 120),Z1216,Z1216⟩,⟨(R u44 Z2243 44),(R Z6190 u92 92),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3328,(R Z7169 u64 64),Z3328,Z3328⟩⟩,⟨⟨Z528,(R Z4785 u20 20),Z528,Z528⟩,⟨(R u60 Z1423 60),(R Z5352 u20 20),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u49 Z2505 49),Z6436,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3596,(R (R Z7431 u80 80) u88 88),Z3596,Z3596⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4944 u20 20) u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1630 u64 64),Z5572,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u113 Z2708 113),(R Z6600 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3875,(R Z7675 u88 88),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,(R (R Z7681 u64 64) u88 88),(R u1 Z5 1)⟩,⟨Z782,(R Z4958 u103 103),Z782,Z782⟩,⟨(R (R Z1655 u80 80) u92 92),Z5593,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨Z2731,Z6662,Z2731,Z2731⟩⟩,⟨⟨(R Z163 u36 36),(R (R Z4170 u14 14) u78 78),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R (R Z5086 u14 14) u20 20) u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1968,Z5996,Z1968,Z1968⟩,⟨(R Z2996 u124 124),Z6885,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z340,Z4492,Z340,Z340⟩,⟨(R Z1226 u20 20),(R (R (R Z5183 u14 14) u78 78) u120 120),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u60 (R u44 Z2254 44) 60),Z6200,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨Z3339,(R (R Z7191 u80 80) u92 92),Z3339,Z3339⟩⟩,⟨⟨Z541,Z4800,Z541,Z541⟩,⟨(R u29 Z1468 29),(R Z5366 u20 20),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2510 113),(R Z6448 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3618,(R (R Z7438 u80 80) u92 92),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3998,(R Z7724 u92 92),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4994 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1735 u36 36),Z5661,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2781 u120 120),Z6696,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z184,(R Z4222 u103 103),Z184,Z184⟩,⟨Z1111,(R (R (R Z5107 u14 14) u78 78) u103 103),Z1111,Z1111⟩,⟨(R (R u104 (R Z2080 u103 103) 104) u120 120),Z6040,(R (R u104 (R Z2080 u103 103) 104) u120 120),(R (R u104 (R Z2080 u103 103) 104) u120 120)⟩,⟨(R u60 Z3056 60),(R Z6948 u92 92),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z365,(R Z4592 u103 103),Z365,Z365⟩,⟨Z1322,(R Z5218 u120 120),Z1322,Z1322⟩,⟨(R u109 Z2319 109),Z6274,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3413,(R Z7298 u80 80),Z3413,Z3413⟩⟩,⟨⟨Z560,Z4831,Z560,Z560⟩,⟨(R u93 Z1494 93),Z5426,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2528 49),(R Z6486 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3675,(R Z7479 u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4056,Z7835,(R u65 Z65 65)⟩,⟨Z932,(R Z5031 u103 103),Z932,Z932⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5739 u120 120),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6743,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z266,Z4314,Z266,Z266⟩,⟨Z1148,(R (R Z5129 u14 14) u78 78),Z1148,Z1148⟩,⟨Z2172,Z6092,Z2172,Z2172⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7056 u88 88),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),Z4739,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1368,(R Z5281 u120 120),Z1368,Z1368⟩,⟨(R u109 Z2356 109),(R Z6334 u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3498,Z7364,Z3498,Z3498⟩⟩,⟨⟨Z579,(R (R Z4904 u14 14) u78 78),Z579,Z579⟩,⟨(R u93 Z1531 93),(R Z5473 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2575,(R Z6528 u92 92),Z2575,Z2575⟩,⟨Z3762,Z7557,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4140 u14 14) u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z972,(R (R Z5066 u14 14) u78 78),Z972,Z972⟩,⟨(R Z1920 u103 103),Z5958,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2942,(R Z6789 u80 80),Z2942,Z2942⟩⟩,⟨⟨(R Z299 u78 78),Z4374,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1197 u88 88),(R (R Z5159 u14 14) u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2230,Z6148,Z2230,Z2230⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R Z7117 u64 64) u88 88),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4762 u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1407 u92 92),(R Z5325 u20 20),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6398 u64 64),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3551,(R (R Z7411 u80 80) u88 88),Z3551,Z3551⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4923,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1582 93),(R Z5528 u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2615 113),Z6578,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3826,(R (R Z7637 u88 88) u92 92),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3884,(R Z7685 u88 88),(R u1 Z18 1)⟩,⟨Z786,Z4968,Z786,Z786⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5606,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2748,(R Z6670 u64 64),Z2748,Z2748⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),(R (R (R Z4175 u14 14) u78 78) u120 120),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R u93 Z1070 93),(R (R Z5091 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1994,Z6013,Z1994,Z1994⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6895,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R Z349 u103 103),Z4506,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u29 Z1266 29),(R Z5194 u20 20),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u45 Z2297 45),Z6216,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3353,Z7210,Z3353,Z3353⟩⟩,⟨⟨Z545,(R Z4805 u103 103),Z545,Z545⟩,⟨(R u29 Z1477 29),(R Z5388 u20 20),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2514 113),(R Z6456 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3633,(R (R Z7442 u80 80) u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4016,(R Z7730 u92 92),(R u1 Z36 1)⟩,⟨(R Z904 u20 20),Z5003,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u100 Z1753 100),(R Z5682 u103 103),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2785,(R Z6710 u64 64),Z2785,Z2785⟩⟩,⟨⟨Z188,(R Z4239 u120 120),Z188,Z188⟩,⟨Z1119,(R (R (R Z5111 u14 14) u78 78) u120 120),Z1119,Z1119⟩,⟨(R u109 Z2115 109),Z6052,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 (R u44 Z3066 44) 60),(R Z6977 u88 88),(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨(R Z378 u40 40),Z4616,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1331,Z5230,Z1331,Z1331⟩,⟨(R u109 Z2323 109),(R Z6294 u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3462,(R Z7319 u64 64),Z3462,Z3462⟩⟩,⟨⟨Z564,Z4854,Z564,Z564⟩,⟨(R u93 Z1498 93),Z5438,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2532 49),(R Z6496 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3684,(R Z7483 u80 80),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4074,Z7844,(R u65 Z69 65)⟩,⟨Z953,Z5037,Z953,Z953⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5807 u120 120),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2847,Z6748,Z2847,Z2847⟩⟩,⟨⟨Z276,Z4322,Z276,Z276⟩,⟨Z1160,(R (R Z5133 u14 14) u78 78),Z1160,Z1160⟩,⟨(R Z2183 u108 108),Z6102,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3199,(R Z7077 u80 80),Z3199,Z3199⟩⟩,⟨⟨Z462,Z4744,Z462,Z462⟩,⟨Z1375,(R (R Z5288 u103 103) u120 120),Z1375,Z1375⟩,⟨(R u109 Z2361 109),(R (R Z6348 u64 64) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3506,Z7390,Z3506,Z3506⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4908 u14 14) u78 78),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u29 Z1554 29),(R (R Z5484 u103 103) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2587 49),Z6536,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3767,(R (R Z7567 u88 88) u92 92),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4147 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z984,(R (R Z5071 u14 14) u78 78),Z984,Z984⟩,⟨(R Z1945 u40 40),Z5966,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u60 Z2959 60),Z6809,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z310,(R Z4406 u120 120),Z310,Z310⟩,⟨Z1203,(R (R (R Z5165 u14 14) u78 78) u103 103),Z1203,Z1203⟩,⟨Z2235,Z6158,Z2235,Z2235⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z7126 u92 92),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4768 u20 20),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1411 u92 92),(R Z5335 u20 20),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2435,Z6412,Z2435,Z2435⟩,⟨Z3574,(R Z7421 u80 80),Z3574,Z3574⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4930,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1604 u127 127),(R Z5551 u103 103),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u60 Z2633 60),Z6586,(R u60 Z2633 60),(R u60 Z2633 60)⟩,⟨Z3854,(R (R Z7641 u88 88) u92 92),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3977 u14 14) u78 78),(R Z7700 u92 92),(R u65 Z22 65)⟩,⟨Z796,Z4974,Z796,Z796⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5627 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2757,Z6678,Z2757,Z2757⟩⟩,⟨⟨(R u100 Z176 100),(R (R Z4184 u14 14) u78 78),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u93 Z1083 93),(R (R Z5096 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z2000 u40 40),Z6020,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨Z3045,Z6912,Z3045,Z3045⟩⟩,⟨⟨Z353,(R Z4523 u103 103),Z353,Z353⟩,⟨(R u93 Z1287 93),(R (R Z5200 u20 20) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2305 45),Z6244,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3372,(R Z7239 u92 92),Z3372,Z3372⟩⟩,⟨⟨Z550,Z4813,Z550,Z550⟩,⟨(R u93 Z1486 93),(R (R Z5399 u20 20) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2518 113),(R Z6472 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3641,(R (R Z7452 u64 64) u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4035 u120 120),Z7738,(R u1 Z41 1)⟩,⟨Z920,(R Z5008 u120 120),Z920,Z920⟩,⟨Z1765,(R Z5698 u120 120),Z1765,Z1765⟩,⟨(R u63 Z2796 63),(R Z6720 u92 92),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u65 Z221 65),Z4248,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1139,(R (R Z5118 u14 14) u78 78),Z1139,Z1139⟩,⟨Z2133,Z6062,Z2133,Z2133⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z6986 u92 92),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4644 u103 103),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1353,Z5253,Z1353,Z1353⟩,⟨(R u109 Z2328 109),(R (R Z6306 u80 80) u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3467,(R Z7334 u88 88),Z3467,Z3467⟩⟩,⟨⟨Z570,(R Z4872 u120 120),Z570,Z570⟩,⟨(R u29 Z1502 29),Z5445,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2552 113),(R Z6512 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3735,(R (R Z7488 u64 64) u80 80),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4126 u14 14) u20 20) u78 78),(R Z7851 u64 64),Z88⟩,⟨(R Z959 u20 20),(R (R (R Z5057 u14 14) u20 20) u78 78),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R Z5828 u103 103) u120 120),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R (R Z2864 u40 40) u64 64),Z6766,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z286,(R Z4338 u103 103),Z286,Z286⟩,⟨Z1169,(R (R (R Z5140 u14 14) u78 78) u103 103),Z1169,Z1169⟩,⟨(R Z2188 u108 108),Z6114,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3209,(R (R Z7081 u64 64) u80 80),Z3209,Z3209⟩⟩,⟨⟨(R Z485 u14 14),(R (R Z4753 u14 14) u78 78),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1382,(R Z5308 u120 120),Z1382,Z1382⟩,⟨(R u45 Z2384 45),Z6362,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3538,(R Z7396 u64 64),Z3538,Z3538⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R (R Z4913 u14 14) u78 78) u103 103),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u29 Z1564 29),Z5501,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2591 49),Z6552,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3799,(R Z7579 u92 92),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4156 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1018,(R (R (R Z5076 u14 14) u20 20) u78 78),Z1018,Z1018⟩,⟨(R Z1950 u40 40),Z5980,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2979,(R Z6826 u88 88),Z2979,Z2979⟩⟩,⟨⟨Z319,Z4422,Z319,Z319⟩,⟨Z1210,(R (R (R Z5170 u14 14) u78 78) u103 103),Z1210,Z1210⟩,⟨(R Z2239 u108 108),Z6178,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3320,Z7165,Z3320,Z3320⟩⟩,⟨⟨Z518,Z4777,Z518,Z518⟩,⟨(R u60 Z1417 60),(R Z5345 u20 20),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u104 Z2475 104),Z6428,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3591,(R (R Z7428 u80 80) u88 88),Z3591,Z3591⟩⟩,⟨⟨Z748,(R Z4939 u20 20),Z748,Z748⟩,⟨Z1627,(R (R Z5562 u103 103) u120 120),Z1627,Z1627⟩,⟨(R (R Z2676 u120 120) u124 124),Z6594,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,⟨Z3868,(R Z7658 u88 88),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3990,(R Z7719 u92 92),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4985,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1712,(R Z5655 u103 103),Z1712,Z1712⟩,⟨Z2777,Z6684,Z2777,Z2777⟩⟩,⟨⟨(R u100 Z180 100),Z4206,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1096,(R (R Z5102 u14 14) u78 78),Z1096,Z1096⟩,⟨(R u104 (R u100 Z2067 100) 104),(R Z6028 u64 64),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R Z3049 u124 124),(R (R Z6935 u80 80) u92 92),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z358,(R Z4539 u120 120),Z358,Z358⟩,⟨Z1304,(R (R Z5204 u20 20) u120 120),Z1304,Z1304⟩,⟨(R u109 Z2314 109),Z6258,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3385,Z7284,Z3385,Z3385⟩⟩,⟨⟨Z556,Z4819,Z556,Z556⟩,⟨(R u93 Z1490 93),Z5418,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2523 49),(R Z6478 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3649,(R Z7475 u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4049 u14 14) u78 78),Z7785,(R u1 Z45 1)⟩,⟨Z926,(R Z5025 u120 120),Z926,Z926⟩,⟨Z1791,(R Z5726 u103 103),Z1791,Z1791⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6728,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4262 u20 20),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1144 u88 88),(R (R Z5122 u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u44 Z2151 44),Z6080,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3158,Z7024,Z3158,Z3158⟩⟩,⟨⟨Z429,(R Z4716 u120 120),Z429,Z429⟩,⟨(R Z1357 u92 92),Z5263,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2332 45),(R Z6316 u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3489,(R Z7349 u92 92),Z3489,Z3489⟩⟩,⟨⟨(R u44 Z575 44),(R Z4881 u103 103),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u29 Z1509 29),(R Z5450 u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2556 113),(R Z6520 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3756,(R Z7513 u92 92),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4134 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z968,(R (R Z5061 u14 14) u78 78),Z968,Z968⟩,⟨(R u45 Z1886 45),(R Z5853 u120 120),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2927 113),(R Z6778 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4354 u120 120),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1174,(R (R (R Z5144 u14 14) u78 78) u120 120),Z1174,Z1174⟩,⟨(R u44 Z2198 44),(R Z6126 u92 92),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7107 u88 88) u92 92),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z499,(R (R Z4757 u14 14) u78 78),Z499,Z499⟩,⟨Z1401,(R Z5318 u20 20),Z1401,Z1401⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6382,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3545,(R Z7406 u80 80),Z3545,Z3545⟩⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z4917 u14 14) u78 78) u120 120),(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5521,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2605 113),Z6560,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3811,(R Z7629 u64 64),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4162 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R (R Z5081 u14 14) u20 20) u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1960,(R Z5988 u92 92),Z1960,Z1960⟩,⟨Z2992,Z6874,Z2992,Z2992⟩⟩,⟨⟨Z329,(R Z4454 u120 120),Z329,Z329⟩,⟨Z1217,(R (R Z5176 u14 14) u78 78),Z1217,Z1217⟩,⟨(R u60 (R u44 Z2245 44) 60),(R Z6192 u92 92),(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨Z3331,Z7170,Z3331,Z3331⟩⟩,⟨⟨Z529,(R Z4788 u20 20),Z529,Z529⟩,⟨Z1425,(R Z5357 u20 20),Z1425,Z1425⟩,⟨(R u113 Z2506 113),Z6440,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3613,(R (R Z7432 u80 80) u88 88),Z3613,Z3613⟩⟩,⟨⟨(R Z772 u80 80),(R Z4945 u20 20),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1631 u64 64),(R Z5573 u120 120),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u113 Z2713 113),Z6654,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3876,(R Z7676 u88 88),Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3881,(R Z7682 u88 88),(R u1 Z8 1)⟩,⟨Z783,Z4960,Z783,Z783⟩,⟨(R (R Z1656 u80 80) u88 88),Z5599,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2734,Z6664,Z2734,Z2734⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4171 u14 14) u78 78),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z5088 u14 14) u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1969,Z6006,Z1969,Z1969⟩,⟨(R Z2998 u124 124),(R Z6886 u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z343,Z4494,Z343,Z343⟩,⟨(R Z1227 u20 20),(R (R Z5185 u14 14) u78 78),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u60 (R u44 Z2258 44) 60),Z6210,(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,⟨Z3341,(R Z7199 u80 80),Z3341,Z3341⟩⟩,⟨⟨Z542,Z4801,Z542,Z542⟩,⟨(R u29 Z1469 29),(R Z5368 u20 20),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2511 113),(R (R Z6450 u88 88) u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3619,(R (R Z7439 u80 80) u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4002,(R Z7725 u92 92),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4996,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1736 u36 36),Z5673,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2782 u120 120),(R Z6698 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u100 Z185 100),(R Z4224 u103 103),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1114,(R (R Z5108 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u45 Z2084 45),(R Z6042 u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 (R u44 Z3060 44) 60),Z6956,(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨Z367,(R Z4606 u120 120),Z367,Z367⟩,⟨Z1323,Z5220,Z1323,Z1323⟩,⟨(R u109 Z2320 109),Z6278,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3417,(R Z7303 u80 80),Z3417,Z3417⟩⟩,⟨⟨Z561,Z4836,Z561,Z561⟩,⟨(R u93 Z1495 93),(R Z5427 u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2529 49),(R Z6488 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3677,(R Z7480 u80 80),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4058 u20 20),Z7838,(R u65 Z66 65)⟩,⟨Z933,(R (R Z5032 u103 103) u120 120),Z933,Z933⟩,⟨(R u100 Z1847 100),Z5741,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6744,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z268 u14 14),Z4316,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1154,(R (R (R Z5130 u14 14) u78 78) u103 103),Z1154,Z1154⟩,⟨Z2179,Z6094,Z2179,Z2179⟩,⟨Z3195,(R Z7069 u80 80),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z447 65),Z4740,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1369,Z5283,Z1369,Z1369⟩,⟨(R u109 Z2357 109),(R Z6340 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3500,(R Z7369 u64 64),Z3500,Z3500⟩⟩,⟨⟨(R u44 Z580 44),(R (R (R Z4905 u14 14) u20 20) u78 78),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 Z1533 93),Z5476,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2576 49),(R (R Z6530 u64 64) u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3763,Z7558,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4142 u14 14) u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z979,(R (R Z5067 u14 14) u78 78),Z979,Z979⟩,⟨Z1924,Z5960,Z1924,Z1924⟩,⟨Z2946,(R Z6790 u80 80),Z2946,Z2946⟩⟩,⟨⟨Z300,Z4376,Z300,Z300⟩,⟨(R Z1198 u88 88),(R (R Z5160 u14 14) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2231,Z6150,Z2231,Z2231⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7122 u92 92),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4763 u14 14) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1408 u92 92),(R Z5329 u20 20),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2409 109),(R Z6402 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3564,(R (R Z7412 u80 80) u92 92),Z3564,Z3564⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4926,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1590 93),Z5536,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2616 113),Z6580,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3827,(R (R Z7638 u88 88) u92 92),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R (R Z7687 u64 64) u88 88),(R u65 Z19 65)⟩,⟨Z787,Z4970,Z787,Z787⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5620,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2749,(R Z6672 u64 64),Z2749,Z2749⟩⟩,⟨⟨Z173,(R (R (R Z4176 u14 14) u78 78) u120 120),Z173,Z173⟩,⟨(R u93 Z1076 93),(R (R Z5093 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1996,Z6014,Z1996,Z1996⟩,⟨(R u60 Z3009 60),Z6896,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z350 u103 103),Z4519,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u29 Z1267 29),(R Z5196 u20 20),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 Z2299 45),Z6218,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3357,(R (R Z7227 u88 88) u92 92),Z3357,Z3357⟩⟩,⟨⟨Z546,Z4808,Z546,Z546⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5392 u20 20) u103 103),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2515 113),(R Z6458 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3635,(R (R (R Z7443 u64 64) u80 80) u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4019 u103 103),(R (R Z7731 u64 64) u92 92),(R u1 Z37 1)⟩,⟨(R Z906 u20 20),(R Z5004 u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u100 Z1754 100),Z5693,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2786 u120 120),(R Z6712 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z194,(R Z4240 u120 120),Z194,Z194⟩,⟨Z1121,(R (R Z5113 u14 14) u78 78),Z1121,Z1121⟩,⟨(R u109 Z2116 109),(R Z6054 u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z3067 60),(R Z6978 u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z379 u40 40),(R Z4628 u103 103),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1342,(R Z5231 u120 120),Z1342,Z1342⟩,⟨(R u109 Z2324 109),(R Z6298 u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3463,(R Z7320 u88 88),Z3463,Z3463⟩⟩,⟨⟨Z565,(R Z4855 u120 120),Z565,Z565⟩,⟨(R u93 Z1499 93),(R Z5439 u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2549 113),(R Z6498 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3688,(R Z7484 u80 80),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4122 u14 14) u78 78),(R Z7845 u64 64),(R u65 Z70 65)⟩,⟨Z954,Z5042,Z954,Z954⟩,⟨(R u100 Z1854 100),Z5809,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2853,(R Z6749 u80 80),Z2853,Z2853⟩⟩,⟨⟨Z277,Z4326,Z277,Z277⟩,⟨Z1161,(R (R (R Z5134 u14 14) u78 78) u120 120),Z1161,Z1161⟩,⟨(R Z2184 u108 108),Z6106,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3205,(R Z7078 u80 80),Z3205,Z3205⟩⟩,⟨⟨Z475,(R Z4747 u120 120),Z475,Z475⟩,⟨Z1376,(R Z5290 u103 103),Z1376,Z1376⟩,⟨(R u109 Z2363 109),Z6350,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3527,(R Z7391 u64 64),Z3527,Z3527⟩⟩,⟨⟨(R u44 Z584 44),(R (R Z4909 u14 14) u78 78),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u29 Z1555 29),(R Z5486 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2588 49),Z6546,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3773,(R Z7572 u88 88),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4148 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z985,(R (R (R Z5073 u14 14) u20 20) u78 78),Z985,Z985⟩,⟨(R Z1946 u40 40),(R Z5970 u80 80),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u60 Z2961 60),(R (R Z6818 u88 88) u92 92),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z315,(R Z4408 u120 120),Z315,Z315⟩,⟨Z1204,(R (R (R Z5166 u14 14) u78 78) u103 103),Z1204,Z1204⟩,⟨(R Z2236 u108 108),Z6162,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3317,Z7141,Z3317,Z3317⟩⟩,⟨⟨(R Z511 u78 78),Z4770,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1412,(R (R Z5336 u20 20) u120 120),Z1412,Z1412⟩,⟨(R u44 Z2448 44),Z6414,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3575,(R (R Z7422 u64 64) u80 80),Z3575,Z3575⟩⟩,⟨⟨Z724,Z4931,Z724,Z724⟩,⟨Z1606,Z5554,Z1606,Z1606⟩,⟨(R (R Z2651 u20 20) u36 36),Z6588,(R (R Z2651 u20 20) u36 36),(R (R Z2651 u20 20) u36 36)⟩,⟨Z3860,(R (R (R Z7642 u64 64) u88 88) u92 92),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3978 u14 14) u78 78),(R Z7701 u92 92),(R u65 Z23 65)⟩,⟨Z797,(R Z4975 u120 120),Z797,Z797⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5638,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2768,Z6680,Z2768,Z2768⟩⟩,⟨⟨(R u100 Z177 100),Z4194,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u93 Z1088 93),(R (R Z5097 u14 14) u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z2001 u40 40),Z6022,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6931 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z354,(R Z4524 u103 103),Z354,Z354⟩,⟨(R u93 Z1292 93),(R Z5201 u20 20),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2310 45),(R Z6246 u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3373,(R Z7243 u92 92),Z3373,Z3373⟩⟩,⟨⟨Z551,Z4815,Z551,Z551⟩,⟨(R u93 Z1487 93),(R Z5401 u20 20),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2519 113),(R Z6474 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3642,(R Z7455 u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4036 u120 120),Z7761,(R u1 Z42 1)⟩,⟨Z921,Z5010,Z921,Z921⟩,⟨Z1783,Z5719,Z1783,Z1783⟩,⟨Z2797,Z6722,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z227 65),(R Z4254 u20 20),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1140,(R (R (R Z5119 u14 14) u78 78) u103 103),Z1140,Z1140⟩,⟨Z2136,Z6064,Z2136,Z2136⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6987 u92 92),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4680 u120 120),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1354 u92 92),Z5259,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2329,(R (R Z6308 u80 80) u92 92),Z2329,Z2329⟩,⟨Z3469,(R Z7341 u88 88),Z3469,Z3469⟩⟩,⟨⟨(R u44 Z572 44),Z4874,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u29 Z1504 29),(R Z5446 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2553 113),(R Z6514 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3738,(R (R Z7501 u88 88) u92 92),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4128 u14 14) u20 20) u78 78),(R Z7852 u64 64),(R u1 Z89 1)⟩,⟨(R Z960 u20 20),(R (R Z5058 u14 14) u78 78),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z5830 u103 103),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z6768 u92 92),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z289,(R Z4340 u103 103),Z289,Z289⟩,⟨Z1170,(R (R Z5141 u14 14) u78 78),Z1170,Z1170⟩,⟨Z2189,Z6118,Z2189,Z2189⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7095 u88 88),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z488,(R (R Z4754 u14 14) u78 78),Z488,Z488⟩,⟨Z1383,(R Z5313 u20 20),Z1383,Z1383⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6366,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3540,(R Z7397 u64 64),Z3540,Z3540⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4914 u14 14) u78 78),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1565 29),Z5509,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2602 113),Z6554,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3800,Z7599,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4158 u14 14) u78 78) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1019,(R (R (R Z5077 u14 14) u20 20) u78 78),Z1019,Z1019⟩,⟨(R u104 Z1953 104),(R Z5982 u88 88),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2989,(R Z6827 u88 88),Z2989,Z2989⟩⟩,⟨⟨Z320,(R Z4438 u103 103),Z320,Z320⟩,⟨Z1211,(R (R Z5172 u14 14) u78 78),Z1211,Z1211⟩,⟨(R Z2240 u108 108),Z6184,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3321,Z7167,Z3321,Z3321⟩⟩,⟨⟨Z519,Z4782,Z519,Z519⟩,⟨Z1419,(R Z5347 u20 20),Z1419,Z1419⟩,⟨(R (R Z2484 u80 80) u108 108),Z6430,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3594,(R (R Z7429 u80 80) u88 88),Z3594,Z3594⟩⟩,⟨⟨Z750,(R Z4940 u20 20),Z750,Z750⟩,⟨(R Z1628 u64 64),(R Z5564 u103 103),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2682 49),Z6596,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3873,(R Z7673 u88 88),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3992,(R Z7720 u92 92),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4986,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1729,Z5657,Z1729,Z1729⟩,⟨Z2778,Z6690,Z2778,Z2778⟩⟩,⟨⟨Z181,Z4208,Z181,Z181⟩,⟨Z1106,(R (R Z5103 u14 14) u78 78),Z1106,Z1106⟩,⟨(R u104 (R u100 Z2069 100) 104),Z6030,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6941 u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z359,(R Z4540 u120 120),Z359,Z359⟩,⟨Z1307,(R Z5206 u20 20),Z1307,Z1307⟩,⟨(R u109 Z2316 109),Z6260,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3395,Z7285,Z3395,Z3395⟩⟩,⟨⟨Z557,(R Z4822 u120 120),Z557,Z557⟩,⟨(R u93 Z1491 93),Z5419,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2524 49),(R Z6480 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3651,(R Z7476 u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4050 u14 14) u78 78),Z7787,(R u65 Z62 65)⟩,⟨Z928,Z5027,Z928,Z928⟩,⟨(R u100 Z1799 100),(R Z5727 u103 103),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2835 u120 120) u127 127),Z6729,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z244,(R Z4266 u20 20),Z244,Z244⟩,⟨(R Z1145 u88 88),(R (R (R Z5123 u14 14) u78 78) u120 120),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2156,Z6082,Z2156,Z2156⟩,⟨(R (R Z3179 u61 61) u64 64),Z7028,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4733 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1359 u92 92),(R Z5264 u120 120),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2334 45),(R Z6326 u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3491,(R Z7351 u92 92),Z3491,Z3491⟩⟩,⟨⟨Z576,Z4887,Z576,Z576⟩,⟨(R u93 Z1527 93),(R Z5456 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2557 113),(R Z6522 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3758,(R Z7517 u92 92),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4135 u14 14) u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z969,(R (R Z5062 u14 14) u78 78),Z969,Z969⟩,⟨(R u109 Z1905 109),(R Z5864 u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2928 113),(R (R Z6781 u80 80) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z296,(R Z4356 u120 120),Z296,Z296⟩,⟨Z1193,(R (R Z5146 u14 14) u78 78),Z1193,Z1193⟩,⟨(R u44 Z2199 44),Z6130,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7114 u88 88),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z500,(R (R Z4759 u14 14) u78 78),Z500,Z500⟩,⟨Z1402,(R (R Z5319 u20 20) u103 103),Z1402,Z1402⟩,⟨(R u45 Z2395 45),Z6386,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3546,(R Z7408 u80 80),Z3546,Z3546⟩⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R (R Z4919 u14 14) u78 78),(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5524 u103 103),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2612 113),Z6562,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3813,Z7630,Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4166 u14 14) u78 78),Z139,Z139⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R (R Z5082 u14 14) u20 20) u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u104 Z1962 104),Z5990,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R Z2993 u124 124),Z6876,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z331,Z4462,Z331,Z331⟩,⟨Z1221,(R (R Z5178 u14 14) u78 78),Z1221,Z1221⟩,⟨(R u60 (R u44 Z2248 44) 60),Z6194,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨Z3333,(R Z7172 u64 64),Z3333,Z3333⟩⟩,⟨⟨Z531,(R Z4793 u20 20),Z531,Z531⟩,⟨(R u60 Z1426 60),(R Z5358 u20 20),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u113 Z2507 113),Z6442,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3614,(R (R (R Z7433 u64 64) u80 80) u88 88),Z3614,Z3614⟩⟩,⟨⟨(R Z773 u80 80),(R Z4947 u20 20),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1632 u64 64),(R Z5577 u120 120),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u113 Z2714 113),Z6656,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3877,(R (R Z7677 u64 64) u88 88),Z3877,Z3877⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32841 ok32841)
