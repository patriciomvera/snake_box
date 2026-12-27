import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s30252 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3211591) (lf 9002947938064399990804) (lf 286725)) (node (lf 61027123585063) (lf 16913031292) (lf 61027123585063) (lf 61027123585063)) (node (lf 8117504253868195217548) (lf 98967723868206) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449960523) (lf 1130531059885998102) (lf 7449960523) (lf 7449960523))) (node (node (lf 112161729912970) (lf 3449251) (lf 9076897081329353392216) (lf 112161729912970)) (node (lf 134702322458773) (lf 1135012667535654928) (lf 134702322458773) (lf 134702322458773)) (node (lf 9002984002601856041108) (lf 864791188845625398) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577880275) (lf 108861046964236) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782210711) (lf 878296495940796446) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548443) (lf 1135012667535654940) (lf 1548443) (lf 1548443)) (node (lf 104576584825608356753915930) (lf 1135043453861691464) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8121147449) (lf 134151559610406) (lf 8121147449) (lf 8121147449))) (node (node (lf 100617059360903) (lf 918839888039215168) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681115943859833552900) (lf 1008893184392675358) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990885) (lf 16845946950) (lf 1990885) (lf 1990885)) (node (lf 3244301) (lf 6493992581253686394892) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7158066364012550996100) (lf 3244369) (lf 8560036937906308562980) (lf 7158066364012550996100)) (node (lf 8781505959783715618958) (lf 819741997224149008) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53331750412365) (lf 8265060175009817395246) (lf 53331750412365) (lf 53331750412365)) (node (lf 13429788191944442740780) (lf 1130531060959739942) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 95667109314694) (lf 98966985670672) (lf 95667109314694) (lf 95667109314694)) (node (lf 135802102669491) (lf 14227767312) (lf 135802102669491) (lf 135802102669491)) (node (lf 122610110881991) (lf 1116992771199713334) (lf 122610110881991) (lf 122610110881991)) (node (lf 112434528969722038816768052) (lf 127552879132686) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 237595) (lf 878297596391964716) (lf 237595) (lf 237595)) (node (lf 8389140541) (lf 1008922871206674460) (lf 8389140541) (lf 8389140541)) (node (lf 1810525) (lf 14227767374) (lf 1810525) (lf 1810525)) (node (lf 136905775456441) (lf 129754720993336) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 7046897701) (lf 116561319460936) (lf 7046897701) (lf 7046897701)) (node (lf 126458200121538) (lf 9297942734051098345516) (lf 126458200121538) (lf 126458200121538)) (node (lf 7047258181) (lf 16846340214) (lf 7047258181) (lf 7047258181)) (node (lf 3391773) (lf 6789068429939049660430) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764852231) (lf 3514795) (lf 7969876242132420296752) (lf 4764852231)) (node (lf 12953460911) (lf 1135001672419213328) (lf 12953460911) (lf 12953460911)) (node (lf 5704933395) (lf 138550143057966) (lf 5704933395) (lf 5704933395)) (node (lf 139104127393965) (lf 1130522266074546232) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14161191059) (lf 1335312) (lf 14161191059) (lf 14161191059)) (node (lf 3825655861) (lf 94562832187420) (lf 3825655861) (lf 3825655861)) (node (lf 9076798001593970114710) (lf 9150503900445091135552) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664461493) (lf 135249863294996) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10671546511) (lf 1116999921515298860) (lf 10671546511) (lf 10671546511)) (node (lf 4362592287) (lf 94568603549726) (lf 4362592287) (lf 4362592287)) (node (lf 16980353229) (lf 9150593984532266614870) (lf 16980353229) (lf 16980353229)) (node (lf 2072701) (lf 134153707094086) (lf 2072701) (lf 2072701))) (node (node (lf 26941055082509) (lf 117653516173379) (lf 26941055082509) (lf 26941055082509)) (node (lf 12101460473106039095364) (lf 7896071249239915102252) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15369543845) (lf 972854493581082636) (lf 15369543845) (lf 15369543845)) (node (lf 3227943) (lf 7969786151448175050766) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13624500363) (lf 3342701) (lf 7674737355146901635140) (lf 13624500363)) (node (lf 64325255864341) (lf 1008905279020367888) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974708232082422267924) (lf 112162266251316) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16040730801) (lf 1130533263338471512) (lf 16040730801) (lf 16040730801))) (node (node (lf 954862087049461892) (lf 112161125400604) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 136902151184567) (lf 954862082686615580) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120901705) (lf 138551351017536) (lf 8120901705) (lf 8120901705)) (node (lf 136905775440055) (lf 107763145932836) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1351717) (lf 954862087988478004) (lf 1351717) (lf 1351717)) (node (lf 12953559217) (lf 819741998834958366) (lf 12953559217) (lf 12953559217)) (node (lf 15101321425) (lf 10403102742) (lf 15101321425) (lf 15101321425)) (node (lf 211114555015264) (lf 135255500439656) (lf 211114555015264) (lf 211114555015264))) (node (node (lf 103915728511117) (lf 1135024766928781398) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344237589254090412032012) (lf 1008900880974069804) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577847527) (lf 1062934733740933134) (lf 16577847527) (lf 16577847527)) (node (lf 3408183) (lf 6789194534027151147028) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204357) (lf 3457353) (lf 6789140491931134230550) (lf 1204357)) (node (lf 97318524477583) (lf 100059182235664) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898083468) (lf 100067235512366) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943787) (lf 1130500274499485732) (lf 16040943787) (lf 16040943787))) (node (node (lf 43431850270731) (lf 3473789) (lf 43431850270731) (lf 43431850270731)) (node (lf 9002839869819446395028) (lf 589840) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426915254343) (lf 7896071254737473241142) (lf 65426915254343) (lf 65426915254343)) (node (lf 2007157) (lf 129751768203276) (lf 2007157) (lf 2007157))) (node (node (lf 963870385950048390) (lf 107212987498526) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564827) (lf 116553870278684) (lf 1564827) (lf 1564827)) (node (lf 2056413) (lf 1135019264605536332) (lf 2056413) (lf 2056413)) (node (lf 8121131097) (lf 108863462883376) (lf 8121131097) (lf 8121131097))) (node (node (lf 1035927981531652258) (lf 954868679756505152) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 954875284410613892) (lf 9150539910550412492830) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1990887) (lf 16846028880) (lf 1990887) (lf 1990887)) (node (lf 3326223) (lf 7305703363693911605260) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483200005) (lf 3473749) (lf 8560118002699601379364) (lf 2483200005)) (node (lf 35737416622125) (lf 1116979577059786768) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750412305) (lf 963865983540903982) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104127639757) (lf 1130537658029604902) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 26939175854093) (lf 10939334672) (lf 26939175854093) (lf 26939175854093)) (node (lf 135802102669463) (lf 16643981328) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415255) (lf 116560447045686) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905641320661) (lf 82473304375316) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1269899) (lf 94568939323436) (lf 1269899) (lf 1269899)) (node (lf 4094009373) (lf 1117010363385823260) (lf 4094009373) (lf 4094009373)) (node (lf 6510321693) (lf 15033172046) (lf 6510321693) (lf 6510321693)) (node (lf 136905641107641) (lf 108864805060676) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1400875) (lf 1597512) (lf 1400875) (lf 1400875)) (node (lf 1035945575395639430) (lf 7822230229749414133804) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564549) (lf 738675560435449868) (lf 7852564549) (lf 7852564549)) (node (lf 3522845) (lf 9076473702282449567758) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10134610055) (lf 3228003) (lf 8707755012281399296048) (lf 10134610055)) (node (lf 3691421747) (lf 95662343831568) (lf 3691421747) (lf 3691421747)) (node (lf 16309215443) (lf 9297978767246163886132) (lf 16309215443) (lf 16309215443)) (node (lf 1648378493627318318) (lf 1130537659237564472) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 7748434236364146507923) (lf 107212987154460) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 466999) (lf 1116987273641295900) (lf 466999) (lf 466999)) (node (lf 53332287348809) (lf 963875879145553984) (lf 53332287348809) (lf 53332287348809)) (node (lf 9298276040563618513076) (lf 101165136543766) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 15101075615) (lf 13087637548) (lf 15101075615) (lf 15101075615)) (node (lf 12953575607) (lf 7895990176750040891422) (lf 12953575607) (lf 12953575607)) (node (lf 6376054863) (lf 138552827412566) (lf 6376054863) (lf 6376054863)) (node (lf 8389500989) (lf 129756331606096) (lf 8389500989) (lf 8389500989))) (node (node (lf 90671650296583557193433100) (lf 639043) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 99740291179273090748661770) (lf 105564659515436) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7986815079) (lf 1062934733606715404) (lf 7986815079) (lf 7986815079)) (node (lf 3375405) (lf 9076626824669780443150) (lf 3375405) (lf 3375405)))) (node (node (node (lf 24740957921293) (lf 3309935) (lf 8707836088069808390212) (lf 24740957921293)) (node (lf 93091568025198314593222676) (lf 864791188308672528) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704470319301) (lf 7896161325630509187124) (lf 134704470319301) (lf 134704470319301)) (node (lf 15638077617) (lf 1130534363923857512) (lf 15638077617) (lf 15638077617))) (node (node (lf 3691175955) (lf 116559171977244) (lf 3691175955) (lf 3691175955)) (node (lf 136352328261814) (lf 1135006070465789980) (lf 136352328261814) (lf 136352328261814)) (node (lf 136904298930389) (lf 136347495546952) (lf 136904298930389) (lf 136904298930389)) (node (lf 1117028513516142806) (lf 127554355527716) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 88255274414894044026257412) (lf 12080144436) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 581699) (lf 100066161770526) (lf 581699) (lf 581699)) (node (lf 15101272273) (lf 11140382747) (lf 15101272273) (lf 15101272273)) (node (lf 3187075) (lf 6493893502061884063756) (lf 3187075) (lf 3187075))) (node (node (lf 8707709976289488486564) (lf 14362894422) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323595) (lf 9298113870836938735660) (lf 130306155323595) (lf 130306155323595)) (node (lf 16577781927) (lf 698140415546802196) (lf 16577781927) (lf 16577781927)) (node (lf 3350935) (lf 9076590799171296296980) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3440973) (lf 9076626829067826954262) (lf 1204359)) (node (lf 131403384971431) (lf 116553869918224) (lf 131403384971431) (lf 131403384971431)) (node (lf 52232238784527) (lf 8265006131814288850990) (lf 52232238784527) (lf 52232238784527)) (node (lf 68726792478797) (lf 1062939682415673380) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 43433863553039) (lf 3211649) (lf 43433863553039) (lf 43433863553039)) (node (lf 31339772698647) (lf 13690830864) (lf 31339772698647) (lf 31339772698647)) (node (lf 65427317907479) (lf 105565330604086) (lf 65427317907479) (lf 65427317907479)) (node (lf 68727597867093) (lf 90169483231246) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5973155863) (lf 107212987547678) (lf 5973155863) (lf 5973155863)) (node (lf 2056371) (lf 963882476215304220) (lf 2056371) (lf 2056371)) (node (lf 2056415) (lf 9150548943038434689100) (lf 2056415) (lf 2056415)) (node (lf 8121032793) (lf 129754184122416) (lf 8121032793) (lf 8121032793))) (node (node (lf 3288653861) (lf 12886237248) (lf 3288653861) (lf 3288653861)) (node (lf 1630279) (lf 117658348077086) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 16846225512) (lf 1925315) (lf 1925315)) (node (lf 3490065) (lf 7969876222341210996748) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11074117765) (lf 3473751) (lf 7969786164642314584102) (lf 11074117765)) (node (lf 35737416622097) (lf 819749693805658128) (lf 35737416622097) (lf 35737416622097)) (node (lf 53331750363153) (lf 11677581358) (lf 53331750363153) (lf 53331750363153)) (node (lf 15906676941) (lf 972874284790382640) (lf 15906676941) (lf 15906676941))) (node (node (lf 1225005488064806924) (lf 112163272884240) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 7010591510958326464662) (lf 819741997224149020) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653068487) (lf 123157516910646) (lf 135804653068487) (lf 135804653068487)) (node (lf 134706483601589) (lf 101165002326036) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10478164998020038606860) (lf 918828892922937388) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953559213) (lf 15033171996) (lf 12953559213) (lf 12953559213)) (node (lf 8389369933) (lf 9150548947436481200212) (lf 8389369933) (lf 8389369933)) (node (lf 1121531563521802424) (lf 129755526299716) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 11745468587) (lf 954875284275494988) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852103) (lf 7084369473998944649260) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443580645) (lf 792718755963994124) (lf 16443580645) (lf 16443580645)) (node (lf 3473695) (lf 8781388847497343172622) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355901063) (lf 3211625) (lf 8781623053369664536624) (lf 13355901063)) (node (lf 12282388627) (lf 963865983540641808) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 7822284277342989189172) (lf 1744981) (lf 1744981)) (node (lf 16040943791) (lf 1130522266879852612) (lf 16040943791) (lf 16040943791))) (node (node (lf 5704491029) (lf 107214463729692) (lf 5704491029) (lf 5704491029)) (node (lf 66524816023605) (lf 963865983540641820) (lf 66524816023605) (lf 66524816023605)) (node (lf 53332287332425) (lf 9150539929242110165056) (lf 53332287332425) (lf 53332287332425)) (node (lf 9298276040562678857908) (lf 118757322850326) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 15033958558) (lf 13087653934) (lf 15033958558) (lf 15033958558)) (node (lf 12819292319) (lf 95668115193886) (lf 12819292319) (lf 12819292319)) (node (lf 15101321375) (lf 138555109113976) (lf 15101321375) (lf 15101321375)) (node (lf 1139548161054703804) (lf 127557845188696) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 90673421238059478307602444) (lf 1117009268907638868) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1053954476615417994) (lf 918828887218683948) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449927751) (lf 747682759824424974) (lf 7449927751) (lf 7449927751)) (node (lf 3457327) (lf 8781623034677966864398) (lf 3457327) (lf 3457327)))) (node (node (node (lf 80999653353768227677749252) (lf 3195253) (lf 9076734941847163109446) (lf 80999653353768227677749252)) (node (lf 99517816152213) (lf 1008906378532012048) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307415701) (lf 116560312827956) (lf 119311307415701) (lf 119311307415701)) (node (lf 130857723101360) (lf 78074720927756) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 3691175943) (lf 136352529055772) (lf 3691175943) (lf 3691175943)) (node (lf 499755) (lf 1008906378532012060) (lf 499755) (lf 499755)) (node (lf 136354476007638) (lf 1117009263874179144) (lf 136354476007638) (lf 136354476007638)) (node (lf 1117028512710705334) (lf 96768163708966) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1026919682631049378) (lf 954863187500105782) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1630403) (lf 1134993975838048286) (lf 1630403) (lf 1630403)) (node (lf 827459) (lf 16845766704) (lf 827459) (lf 827459)) (node (lf 3326211) (lf 6051198665889813790732) (lf 3326211) (lf 3326211))) (node (node (lf 8707709976289488437388) (lf 15033172035) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886871693) (lf 9150593961442522431532) (lf 130305886871693) (lf 130305886871693)) (node (lf 7047258185) (lf 828743703551475732) (lf 7047258185) (lf 7047258185)) (node (lf 3473729) (lf 8560117993903508357140) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335435) (lf 3359055) (lf 9076734915458884042774) (lf 1335435)) (node (lf 7010555477762724118670) (lf 229392) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100949364644900102929465414) (lf 918829986596061230) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13429788191944845590604) (lf 1130500274633703462) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 96217938911371) (lf 86865915133968) (lf 96217938911371) (lf 96217938911371)) (node (lf 93694038668630720082395158) (lf 138546787237904) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215151126) (lf 7896125297933001785398) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727329169461) (lf 107761669537806) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1261056277933637652) (lf 10940039198) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 9224227824150015983770) (lf 13690830876) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1728667) (lf 123158993305676) (lf 1728667) (lf 1728667)) (node (lf 136905775554793) (lf 108863999754296) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7046832167) (lf 112163272884296) (lf 7046832167) (lf 7046832167)) (node (lf 98531217785703672605851654) (lf 7084333445201925619756) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8929278100447367282850) (lf 16846274670) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424537) (lf 8560226075896518934540) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221798021) (lf 3375457) (lf 8781587019075087368230) (lf 13221798021)) (node (lf 4362477585) (lf 94563234840592) (lf 4362477585) (lf 4362477585)) (node (lf 15101206733) (lf 117659421818926) (lf 15101206733) (lf 15101206733)) (node (lf 15906480301) (lf 1062946279485440048) (lf 15906480301) (lf 15906480301))) (node (node (lf 1225023082331250700) (lf 116553870237712) (lf 1225023082331250700) (lf 1225023082331250700)) (node (lf 9076653869361651826838) (lf 10603446300) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191327264458147414166) (lf 12885491776) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905641205973) (lf 118757188632596) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10551960965571011592206) (lf 94563235029036) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 16980091053) (lf 7527046288075924013086) (lf 16980091053) (lf 16980091053)) (node (lf 15101305037) (lf 123159530176596) (lf 15101305037) (lf 15101305037)) (node (lf 1024123) (lf 114362497499206) (lf 1024123) (lf 1024123))) (node (node (lf 15772016811) (lf 13691543628) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874309) (lf 100067101294636) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 936833944040112140) (lf 15906676933) (lf 15906676933)) (node (lf 3227941) (lf 7674593210272011567118) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9597722763) (lf 3195245) (lf 8781541992974418231352) (lf 9597722763)) (node (lf 1482805) (lf 11677319184) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 954862082686779444) (lf 64327135043605) (lf 64327135043605)) (node (lf 16040960209) (lf 1130517868967493702) (lf 16040960209) (lf 16040960209))) (node (node (lf 117110136283269) (lf 105557613084700) (lf 117110136283269) (lf 117110136283269)) (node (lf 8120705081) (lf 11677319196) (lf 8120705081) (lf 8120705081)) (node (lf 8120901717) (lf 117660629778496) (lf 8120901717) (lf 8120901717)) (node (lf 113038991888536552793096246) (lf 135249997512726) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1351843) (lf 98966985834548) (lf 1351843) (lf 1351843)) (node (lf 11806208975238779568176) (lf 98966650126366) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6510288977) (lf 10403037198) (lf 6510288977) (lf 6510288977)) (node (lf 8389599329) (lf 135254426697816) (lf 8389599329) (lf 8389599329))) (node (node (lf 130303739125925) (lf 14227767363) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388872717) (lf 9150503889449974857772) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040927463) (lf 1130512367651176462) (lf 16040927463) (lf 16040927463)) (node (lf 3309873) (lf 6789140490831622602772) (lf 3309873) (lf 3309873)))) (node (node (node (lf 112711552835717) (lf 3211639) (lf 9076770976141740277840) (lf 112711552835717)) (node (lf 101716973625493) (lf 105557948629008) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470204565) (lf 123157382692916) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986913395) (lf 91268860657676) (lf 7986913395) (lf 7986913395))) (node (node (lf 100615985488019) (lf 1335324) (lf 100615985488019) (lf 100615985488019)) (node (lf 94905178124558540946620442) (lf 105558351282204) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 761931) (lf 1135024762163740744) (lf 761931) (lf 761931)) (node (lf 66528440393833) (lf 114360350015526) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1368103) (lf 12215148598) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 9150503881753393463326) (lf 46734412161093) (lf 46734412161093)) (node (lf 942147) (lf 13154607172) (lf 942147) (lf 942147)) (node (lf 3514795) (lf 7969660049559096819724) (lf 3514795) (lf 3514795))) (node (node (lf 26941189316623) (lf 16643981379) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306960629957) (lf 138550008840236) (lf 130306960629957) (lf 130306960629957)) (node (lf 16712016101) (lf 1130531059751780372) (lf 16712016101) (lf 16712016101)) (node (lf 3195205) (lf 8560172037099036901396) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3227975) (lf 8560262109091584475156) (lf 77978150488493595035746308)) (node (lf 61026049777679) (lf 86863432089616) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707800064226900869260) (lf 7084369475098456277038) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040960235) (lf 747687708499165220) (lf 16040960235) (lf 16040960235))) (node (node (lf 918828891447050372) (lf 3187075) (lf 9076897090125446414440) (lf 918828891447050372)) (node (lf 6936804533563976614036) (lf 12885426192) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002017000365523092) (lf 7527136373262611120182) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880243) (lf 114358605185036) (lf 16577880243) (lf 16577880243))) (node (node (lf 819742003734659206) (lf 810737553727979550) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 2056381) (lf 12885426204) (lf 2056381) (lf 2056381)) (node (lf 1827037) (lf 16643981384) (lf 1827037) (lf 1827037)) (node (lf 66528440295513) (lf 135251071254566) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 127005875364007) (lf 105564055650368) (lf 127005875364007) (lf 127005875364007)) (node (lf 125908377247941) (lf 1116979577060179998) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876163) (lf 13959299099) (lf 1876163) (lf 1876163)) (node (lf 3293453) (lf 6789140486433576091660) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1089541) (lf 3342673) (lf 6789194542823244169252) (lf 1089541)) (node (lf 8781505959233624260750) (lf 86866250678288) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535523155985) (lf 9150503890549486485550) (lf 44535523155985) (lf 44535523155985)) (node (lf 16980484331) (lf 1062940781927301158) (lf 16980484331) (lf 16980484331))) (node (node (lf 95668115988618) (lf 100066497314832) (lf 95668115988618) (lf 95668115988618)) (node (lf 105015777091751) (lf 14362001424) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610110881943) (lf 1135007169977630774) (lf 122610110881943) (lf 122610110881943)) (node (lf 112434676543674628493180980) (lf 129751902421006) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 253979) (lf 810742501865848876) (lf 253979) (lf 253979)) (node (lf 4094074925) (lf 1117009263874179100) (lf 4094074925) (lf 4094074925)) (node (lf 6510321749) (lf 14362001486) (lf 6510321749) (lf 6510321749)) (node (lf 136905775325369) (lf 130854232637496) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 7046897713) (lf 138546787188803) (lf 7046897713) (lf 7046897713)) (node (lf 117661100425350) (lf 95669054717996) (lf 117661100425350) (lf 117661100425350)) (node (lf 7852630117) (lf 698136016963354636) (lf 7852630117) (lf 7852630117)) (node (lf 3440925) (lf 6124994650483552600078) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617434119) (lf 3539297) (lf 8560172052492199690288) (lf 2617434119)) (node (lf 12953460909) (lf 11543085072) (lf 12953460909) (lf 12953460909)) (node (lf 14430150867) (lf 7084369478396991160372) (lf 14430150867) (lf 14430150867)) (node (lf 9298226494919463764140) (lf 1130531062167699512) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12013723795) (lf 548880) (lf 12013723795) (lf 12013723795)) (node (lf 3825655861) (lf 918828887084204060) (lf 3825655861) (lf 3825655861)) (node (lf 1777753) (lf 9298077853035035983936) (lf 1777753) (lf 1777753)) (node (lf 139104664330421) (lf 90170020102166) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12819095695) (lf 1135014320024813612) (lf 12819095695) (lf 12819095695)) (node (lf 4228309039) (lf 6715398556030482104350) (lf 4228309039) (lf 4228309039)) (node (lf 6510338135) (lf 9298167937122211463254) (lf 6510338135) (lf 6510338135)) (node (lf 8389566573) (lf 135253218738246) (lf 8389566573) (lf 8389566573))) (node (node (lf 59926672416805) (lf 136352529055822) (lf 59926672416805) (lf 59926672416805)) (node (lf 12101532535098593321030) (lf 8265006130714777223212) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 9003074085041038983332) (lf 1130522263121756172) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3326247) (lf 7305739393590442262542) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7453250302387237781643) (lf 3162479) (lf 7969885260326791331908) (lf 7453250302387237781643)) (node (lf 64324987297813) (lf 1116991671687872528) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400518164) (lf 963869282075787316) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 15906709713) (lf 1130537661385048152) (lf 15906709713) (lf 15906709713))) (node (node (lf 954862087049461892) (lf 112155286855708) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 136902151184565) (lf 963869282075574300) (lf 136902151184565) (lf 136902151184565)) (node (lf 123709622509781) (lf 112155421147208) (lf 123709622509781) (lf 123709622509781)) (node (lf 136905775308983) (lf 108862657576996) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 3557138469) (lf 963869287243235380) (lf 3557138469) (lf 3557138469)) (node (lf 12953526449) (lf 8264961087021922041886) (lf 12953526449) (lf 12953526449)) (node (lf 123709890961617) (lf 16845553686) (lf 123709890961617) (lf 123709890961617)) (node (lf 211114555015232) (lf 130857722298476) (lf 211114555015232) (lf 211114555015232))) (node (node (lf 130304007577741) (lf 14362001443) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114947084) (lf 11543363628) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911047) (lf 1130533258372415502) (lf 16040911047) (lf 16040911047)) (node (lf 3424567) (lf 7305703368091958116372) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335429) (lf 3539273) (lf 7231952421693516349462) (lf 1335429)) (node (lf 131403519221927) (lf 4832067600) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535523139599) (lf 7527136368864564609070) (lf 44535523139599) (lf 44535523139599)) (node (lf 15772246187) (lf 828752501791981604) (lf 15772246187) (lf 15772246187))) (node (node (lf 43431850270727) (lf 3506557) (lf 43431850270727) (lf 43431850270727)) (node (lf 9002857884217955877012) (lf 1008918473160097808) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 8265006136212335362102) (lf 48934106488855) (lf 48934106488855)) (node (lf 68727597867123) (lf 135249326424076) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 963870386419851398) (lf 918823944785068062) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 2056383) (lf 589852) (lf 2056383) (lf 2056383)) (node (lf 1810587) (lf 13690847308) (lf 1810587) (lf 1810587)) (node (lf 8121131065) (lf 114361021104176) (lf 8121131065) (lf 8121131065))) (node (node (lf 1035923583015338118) (lf 963875884313002048) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1026932878448541828) (lf 9298113863140357341214) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892547) (lf 14496784472) (lf 1892547) (lf 1892547)) (node (lf 3375377) (lf 7674638245168773726220) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630683653) (lf 3539285) (lf 8707755005684329529380) (lf 4630683653)) (node (lf 26941189365777) (lf 1134993975837704208) (lf 26941189365777) (lf 26941189365777)) (node (lf 53331750395977) (lf 1008901980485697582) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127639725) (lf 882802294390292528) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 44531361898509) (lf 4832387088) (lf 44531361898509) (lf 44531361898509)) (node (lf 100617327796375) (lf 16912449552) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116164807) (lf 9150548930943806783542) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641320629) (lf 90169885884436) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10478020865789331144716) (lf 94562832375852) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8389107757) (lf 14362001436) (lf 8389107757) (lf 8389107757)) (node (lf 6241820749) (lf 16643981390) (lf 6241820749) (lf 6241820749)) (node (lf 136904835801273) (lf 114362363281476) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3154485291) (lf 112155421147203) (lf 3154485291) (lf 3154485291)) (node (lf 44535120453701) (lf 8264952087519248678956) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852564517) (lf 1130493675819008012) (lf 7852564517) (lf 7852564517)) (node (lf 3359007) (lf 6493992582353198022670) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208351879) (lf 3309923) (lf 7969930285327948841008) (lf 11208351879)) (node (lf 12282405043) (lf 918829986595848208) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 864790089333997620) (lf 14430134419) (lf 14430134419)) (node (lf 13503516619794991923246) (lf 1107986673805738040) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1220629) (lf 94568939094044) (lf 1220629) (lf 1220629)) (node (lf 8120639543) (lf 1135001672419213340) (lf 8120639543) (lf 8120639543)) (node (lf 6510288983) (lf 1135012667535769664) (lf 6510288983) (lf 6510288983)) (node (lf 9298276040563618382004) (lf 107762206408726) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1573022) (lf 918841538044854318) (lf 1573022) (lf 1573022)) (node (lf 12953575599) (lf 8264925058224903012382) (lf 12953575599) (lf 12953575599)) (node (lf 6376054815) (lf 9298276029010826690656) (lf 6376054815) (lf 6376054815)) (node (lf 114852565098911132447113276) (lf 130855843250256) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 90673421184014633310388236) (lf 1597518) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15772262603) (lf 918828887084433452) (lf 15772262603) (lf 15772262603)) (node (lf 7047274567) (lf 1130533258238197772) (lf 7047274567) (lf 7047274567)) (node (lf 3457325) (lf 7969885230639977381902) (lf 3457325) (lf 3457325)))) (node (node (node (lf 42333143965709) (lf 3342703) (lf 7969930297422576746566) (lf 42333143965709)) (node (lf 101716973740197) (lf 918834384642424848) (lf 101716973740197) (lf 101716973740197)) (node (lf 117112149942421) (lf 8265096207105371308084) (lf 117112149942421) (lf 117112149942421)) (node (lf 130857723298000) (lf 1130537662458789992) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 5838659603) (lf 116553870237724) (lf 5838659603) (lf 5838659603)) (node (lf 136352328261812) (lf 12080021532) (lf 136352328261812) (lf 136352328261812)) (node (lf 123159866687700) (lf 138546787237960) (lf 123159866687700) (lf 123159866687700)) (node (lf 1117028513516142774) (lf 129753378816036) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 99517413499013) (lf 13087703092) (lf 99517413499013) (lf 99517413499013)) (node (lf 614467) (lf 918821190503039006) (lf 614467) (lf 614467)) (node (lf 1013431976714764496) (lf 11141341222) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3195139) (lf 6789041407241773760524) (lf 3195139) (lf 3195139))) (node (node (lf 8707655931444491223180) (lf 1135030262339436640) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724082829) (lf 116559775957036) (lf 114912724082829) (lf 114912724082829)) (node (lf 15503777959) (lf 1130493676355878932) (lf 15503777959) (lf 15503777959)) (node (lf 3375425) (lf 7231952420594004721684) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335431) (lf 3457357) (lf 7674737329858134196246) (lf 1335431)) (node (lf 131404458746023) (lf 123151744991248) (lf 131404458746023) (lf 131404458746023)) (node (lf 61028331806735) (lf 9150449847353957941294) (lf 61028331806735) (lf 61028331806735)) (node (lf 68726792478765) (lf 1130534359360454692) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 43433863667727) (lf 3244417) (lf 43433863667727) (lf 43433863667727)) (node (lf 65424767508519) (lf 116553870327824) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426780905495) (lf 918834384642572342) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727597867061) (lf 91268994875406) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5973155861) (lf 963859941058854942) (lf 5973155861) (lf 5973155861)) (node (lf 1400987) (lf 1008918473160097820) (lf 1400987) (lf 1400987)) (node (lf 1826971) (lf 117661435084876) (lf 1826971) (lf 1826971)) (node (lf 8121032761) (lf 130853695766576) (lf 8121032761) (lf 8121032761))) (node (node (lf 3825524773) (lf 12885450816) (lf 3825524773) (lf 3825524773)) (node (lf 47834058006599) (lf 123155906297886) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925283) (lf 15838961772) (lf 1925283) (lf 1925283)) (node (lf 3522833) (lf 7674737324360576057356) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221601413) (lf 3359067) (lf 8560081975002093977638) (lf 13221601413)) (node (lf 4362477613) (lf 864785690750451728) (lf 4362477613) (lf 4362477613)) (node (lf 12396644407632502292552) (lf 8265096203806836424750) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 15906676909) (lf 1130522265537675312) (lf 15906676909) (lf 15906676909))) (node (node (lf 1225023080250851340) (lf 5234778128) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 9076653869361651925158) (lf 918821190502694940) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976533143) (lf 136351656640566) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104933028069) (lf 107762072190996) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 85837127663780156267462668) (lf 918828887084392492) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16980123837) (lf 1135043453861691420) (lf 16980123837) (lf 16980123837)) (node (lf 6241755165) (lf 117661971955796) (lf 6241755165) (lf 6241755165)) (node (lf 9187586568371679461560) (lf 130855037943876) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 11611234443) (lf 1117004870861127756) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874311) (lf 7527091331768779194412) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241477) (lf 1130500272888872972) (lf 15638241477) (lf 15638241477)) (node (lf 3490079) (lf 6494001589552452780046) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13356032135) (lf 3228009) (lf 9002983982254581809200) (lf 13356032135)) (node (lf 16308953267) (lf 1008901980485435408) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610181) (lf 9150449850652492824628) (lf 64327403610181) (lf 64327403610181)) (node (lf 16040911023) (lf 1130531062973005892) (lf 16040911023) (lf 16040911023))) (node (node (lf 5704687637) (lf 100066497314844) (lf 5704687637) (lf 5704687637)) (node (lf 466997) (lf 1008901980485435420) (lf 466997) (lf 466997)) (node (lf 66526963769429) (lf 9298113881832055013440) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023543) (lf 127553416003606) (lf 2023543) (lf 2023543))) (node (node (lf 1835200) (lf 819754099167117364) (lf 1835200) (lf 1835200)) (node (lf 12819226783) (lf 7822230222052832739358) (lf 12819226783) (lf 12819226783)) (node (lf 14967038111) (lf 1269883) (lf 14967038111) (lf 14967038111)) (node (lf 1139548161054572732) (lf 129756868477016) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 97318390292645) (lf 1135023662652096579) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 7822338316140471222316) (lf 1679437) (lf 1679437)) (node (lf 7986798663) (lf 792718756098211854) (lf 7986798663) (lf 7986798663)) (node (lf 3506479) (lf 6124994653782087483412) (lf 3506479) (lf 3506479)))) (node (node (node (lf 81000834017446539126980612) (lf 3228021) (lf 8781623065464292442182) (lf 81000834017446539126980612)) (node (lf 103916265447589) (lf 1116992771199516688) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704738771093) (lf 117659824472116) (lf 134704738771093) (lf 134704738771093)) (node (lf 130857454665904) (lf 81373255860236) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 5838659591) (lf 138549404860444) (lf 5838659591) (lf 5838659591)) (node (lf 516147) (lf 1135007169977434140) (lf 516147) (lf 516147)) (node (lf 136354476007636) (lf 1135023662652096584) (lf 136354476007636) (lf 136354476007636)) (node (lf 1112522164304265398) (lf 101166210285606) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1026915284114751620) (lf 963870386754863158) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663171) (lf 10603790366) (lf 1663171) (lf 1663171)) (node (lf 876647) (lf 12349300792) (lf 876647) (lf 876647)) (node (lf 3350935) (lf 6493920523659648335884) (lf 3350935) (lf 3350935))) (node (node (lf 1433647) (lf 15033983072) (lf 1433647) (lf 1433647)) (node (lf 130306155323589) (lf 9298167914032467279916) (lf 130306155323589) (lf 130306155323589)) (node (lf 8121032777) (lf 1130504671472320532) (lf 8121032777) (lf 8121032777)) (node (lf 3522881) (lf 9002839851673342902292) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597579) (lf 3457359) (lf 9076770944255903072278) (lf 1597579)) (node (lf 8781505959783715651750) (lf 774706000279355408) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100948774286038799349235726) (lf 95662746697774) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13429788191944845590572) (lf 828753601303609382) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 96217938911367) (lf 94568939094032) (lf 96217938911367) (lf 96217938911367)) (node (lf 93696104730989123407855654) (lf 638992) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441748167) (lf 8265060179407863906358) (lf 119311441748167) (lf 119311441748167)) (node (lf 112434676557187077582389332) (lf 108861181181966) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 153937533927446) (lf 10603749406) (lf 153937533927446) (lf 153937533927446)) (node (lf 4362575925) (lf 138546787237916) (lf 4362575925) (lf 4362575925)) (node (lf 2056395) (lf 9298276018015710412876) (lf 2056395) (lf 2056395)) (node (lf 136905775554777) (lf 114361557975096) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 7046897703) (lf 10939383880) (lf 7046897703) (lf 7046897703)) (node (lf 98531217821732469624815622) (lf 783720898397323308) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 16375832692) (lf 1876069) (lf 1876069)) (node (lf 3473689) (lf 8707800028486463782924) (lf 3473689) (lf 3473689)))) (node (node (node (lf 882795696851353733) (lf 3408225) (lf 8781623047872106397734) (lf 882795696851353733)) (node (lf 11215908654132681342992) (lf 963864884028997648) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15034097868) (lf 9150593962542034059310) (lf 15034097868) (lf 15034097868)) (node (lf 139104127590605) (lf 1071953478740197424) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1543675923) (lf 117653516083216) (lf 1543675923) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 783720896249823260) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571222) (lf 918839882334961728) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905641205941) (lf 127553281785876) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10551960982613777399830) (lf 107213927071788) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564735) (lf 7895981169550786134046) (lf 1564735) (lf 1564735)) (node (lf 16980386013) (lf 9298276022413756923988) (lf 16980386013) (lf 16980386013)) (node (lf 2072827) (lf 118760544075846) (lf 2072827) (lf 2072827))) (node (node (lf 15771984011) (lf 13690830915) (lf 15771984011) (lf 15771984011)) (node (lf 57730333745221) (lf 864785691287486508) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676901) (lf 1130517865075179532) (lf 15906676901) (lf 15906676901)) (node (lf 3309861) (lf 7969741115451901263886) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13624254603) (lf 3244397) (lf 9076689898154307928120) (lf 13624254603)) (node (lf 64324987412517) (lf 819754091852234768) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632900) (lf 12080185396) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16040960177) (lf 1130534361642156102) (lf 16040960177) (lf 16040960177))) (node (node (lf 98966046916740) (lf 10939334684) (lf 98966046916740) (lf 98966046916740)) (node (lf 991289) (lf 864790088797028380) (lf 991289) (lf 991289)) (node (lf 66526963769417) (lf 123158187999296) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905775538391) (lf 91270471270436) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1368227) (lf 918841538447507508) (lf 1368227) (lf 1368227)) (node (lf 12953575609) (lf 7084369466302363254814) (lf 12953575609) (lf 12953575609)) (node (lf 12986944728738600517712) (lf 16845488142) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 8389599297) (lf 129757942218856) (lf 8389599297) (lf 8389599297))) (node (node (lf 103915728511141) (lf 14228676692) (lf 103915728511141) (lf 103915728511141)) (node (lf 59928820162573) (lf 9298077842039919706156) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577798375) (lf 936833944174329870) (lf 16577798375) (lf 16577798375)) (node (lf 3391797) (lf 7969732111551181389844) (lf 3391797) (lf 3391797)))) (node (node (node (lf 94567463469188) (lf 3228023) (lf 8707908152260916215888) (lf 94567463469188)) (node (lf 134702591025317) (lf 954868679756480528) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834406084) (lf 9298276004821570879540) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577896691) (lf 96766418878476) (lf 16577896691) (lf 16577896691))) (node (node (lf 118208171532435) (lf 548892) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564861) (lf 954868679756480540) (lf 1564861) (lf 1564861)) (node (lf 778323) (lf 14362001480) (lf 778323) (lf 778323)) (node (lf 66528440393785) (lf 118758396592166) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 3691372583) (lf 12214362166) (lf 3691372583) (lf 3691372583)) (node (lf 97926681115943860034904130) (lf 9298077834343338311710) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 106994141370981130044981282) (lf 13154345028) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3547567) (lf 8559955859918876213260) (lf 3547567) (lf 3547567))) (node (node (lf 61026184060967) (lf 16644595832) (lf 61026184060967) (lf 61026184060967)) (node (lf 121509793800333) (lf 7084360467899201519662) (lf 121509793800333) (lf 121509793800333)) (node (lf 136355080093924) (lf 1130537656821645332) (lf 136355080093924) (lf 136355080093924)) (node (lf 3227973) (lf 7969885233938512265236) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 1106053) (lf 3293511) (lf 9002983966861419020308) (lf 1106053)) (node (lf 91276186993368266130636814) (lf 95660598853648) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707854109071898132620) (lf 7896026214343152943150) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726091) (lf 1130494776941264932) (lf 15906726091) (lf 15906726091))) (node (node (lf 112161729912964) (lf 3219847) (lf 112161729912964) (lf 112161729912964)) (node (lf 9002857885867424759972) (lf 112155286896656) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834291348) (lf 864791189248278582) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16309182643) (lf 118756651761676) (lf 16309182643) (lf 16309182643))) (node (node (lf 963857191810515078) (lf 878300893987373086) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564851) (lf 112155286896668) (lf 1564851) (lf 1564851)) (node (lf 1810643) (lf 16912449608) (lf 1810643) (lf 1810643)) (node (lf 66528440295481) (lf 101166881374256) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 127005338427527) (lf 105558351306816) (lf 127005338427527) (lf 127005338427527)) (node (lf 117111747289221) (lf 1134993975838097438) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876131) (lf 13959913552) (lf 1876131) (lf 1876131)) (node (lf 3244303) (lf 7305649320498383061004) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1409392645) (lf 3391829) (lf 7305703376888051138596) (lf 1409392645)) (node (lf 1450033) (lf 918821190502694928) (lf 1450033) (lf 1450033)) (node (lf 53331750412361) (lf 9298077843139431333934) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906726093) (lf 1071947981182058534) (lf 15906726093) (lf 15906726093))) (node (node (lf 95668115988614) (lf 105564055535632) (lf 95668115988614) (lf 95668115988614)) (node (lf 101717107859607) (lf 15033171984) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415303) (lf 12214452278) (lf 135804250415303) (lf 135804250415303)) (node (lf 112434676557187076642734132) (lf 134149948997646) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1302683) (lf 878300894926897196) (lf 1302683) (lf 1302683)) (node (lf 4094074909) (lf 1135023662652096540) (lf 4094074909) (lf 4094074909)) (node (lf 6510321741) (lf 1117015860944044110) (lf 6510321741) (lf 6510321741)) (node (lf 136905641238745) (lf 134152767569976) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1333096279248781348) (lf 1335368) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 126457193447558) (lf 7084360466799689891884) (lf 126457193447558) (lf 126457193447558)) (node (lf 7315693637) (lf 1130481581190922252) (lf 7315693637) (lf 7315693637)) (node (lf 3473693) (lf 6493929531958414721038) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764917767) (lf 3162467) (lf 7969885249331675054128) (lf 4764917767)) (node (lf 105564995961004) (lf 819750793317302288) (lf 105564995961004) (lf 105564995961004)) (node (lf 16309199059) (lf 8264961099116549947444) (lf 16309199059) (lf 16309199059)) (node (lf 1957999) (lf 1130534360702631992) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 1597456) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136309) (lf 963864884028997660) (lf 66524279136309) (lf 66524279136309)) (node (lf 48934106603593) (lf 112163071557696) (lf 48934106603593) (lf 48934106603593)) (node (lf 134705544077493) (lf 91269531746326) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14966579343) (lf 11544059948) (lf 14966579343) (lf 14966579343)) (node (lf 4228309023) (lf 7527055295275178770462) (lf 4228309023) (lf 4228309023)) (node (lf 6510338127) (lf 123159664394326) (lf 6510338127) (lf 6510338127)) (node (lf 8389566557) (lf 118761215164496) (lf 8389566557) (lf 8389566557))) (node (node (lf 59926672416781) (lf 138546787237955) (lf 59926672416781) (lf 59926672416781)) (node (lf 12101532535098593321028) (lf 9150449846254446313516) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1892455) (lf 1044920335097200652) (lf 1892455) (lf 1892455)) (node (lf 3408169) (lf 7674674275065304383502) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1155085) (lf 3244399) (lf 7969930296323065118788) (lf 1155085)) (node (lf 93089501971846011145191444) (lf 1135006070465789968) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311307530437) (lf 1008905279020580916) (lf 119311307530437) (lf 119311307530437)) (node (lf 15906709681) (lf 1130538760896692312) (lf 15906709681) (lf 15906709681))) (node (node (lf 116560313360516) (lf 112163272884252) (lf 116560313360516) (lf 116560313360516)) (node (lf 105565532897460) (lf 1008905279020367900) (lf 105565532897460) (lf 105565532897460)) (node (lf 136903762043093) (lf 954875276826345544) (lf 136903762043093) (lf 136903762043093)) (node (lf 135805995245751) (lf 114360215797796) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 3020201989) (lf 1135006073083625524) (lf 3020201989) (lf 3020201989)) (node (lf 869299194305118384) (lf 9150404802561591132190) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101305049) (lf 11007123492) (lf 15101305049) (lf 15101305049)) (node (lf 211114286383168) (lf 134156257230956) (lf 211114286383168) (lf 211114286383168))) (node (node (lf 130303739076749) (lf 14362632278) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939107644646129676) (lf 8265096202707324796972) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911015) (lf 1071941932995690510) (lf 16040911015) (lf 16040911015)) (node (lf 3359035) (lf 7969786154746709934100) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3162443) (lf 7305739397988488773654) (lf 1597573)) (node (lf 131403519221903) (lf 112155286536208) (lf 131403519221903) (lf 131403519221903)) (node (lf 61028331806791) (lf 864786791201767470) (lf 61028331806791) (lf 61028331806791)) (node (lf 9224444023324234301610) (lf 1130504672546062372) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 25840603766799) (lf 3539325) (lf 25840603766799) (lf 25840603766799)) (node (lf 9002857885867424645268) (lf 1117004865827602448) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254295) (lf 9150449851752004452406) (lf 65426915254295) (lf 65426915254295)) (node (lf 68727329415253) (lf 81373390077966) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 3825393685) (lf 918821190502998046) (lf 3825393685) (lf 3825393685)) (node (lf 1466539) (lf 112155421147164) (lf 1466539) (lf 1466539)) (node (lf 1827027) (lf 8265096220299510841420) (lf 1827027) (lf 1827027)) (node (lf 66528306077785) (lf 118759067680816) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1035927981061849222) (lf 1135012670153392192) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1026937276495052932) (lf 116558836432926) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892515) (lf 16846094424) (lf 1892515) (lf 1892515)) (node (lf 3408145) (lf 8707691942095406694412) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630814725) (lf 3359063) (lf 8781541981979301953572) (lf 4630814725)) (node (lf 4362477615) (lf 10603446288) (lf 4362477615) (lf 4362477615)) (node (lf 44535388905489) (lf 1116988373153202222) (lf 44535388905489) (lf 44535388905489)) (node (lf 130307900154029) (lf 1130511270421233712) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 44533509398543) (lf 13086818320) (lf 44533509398543) (lf 44533509398543)) (node (lf 105015642742935) (lf 774706000279355420) (lf 105015642742935) (lf 105015642742935)) (node (lf 118211661586583) (lf 117659958689846) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664576213) (lf 91269397528596) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10478164980977407000588) (lf 107213927022636) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8389107741) (lf 1117015860944044060) (lf 8389107741) (lf 8389107741)) (node (lf 8389369941) (lf 16912449614) (lf 8389369941) (lf 8389369941)) (node (lf 1121531563521933528) (lf 118760409858116) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 3154468875) (lf 954875282128011340) (lf 3154468875) (lf 3154468875)) (node (lf 48933166964805) (lf 9297969755648862617644) (lf 48933166964805) (lf 48933166964805)) (node (lf 6778560549) (lf 747682759690207244) (lf 6778560549) (lf 6778560549)) (node (lf 3408159) (lf 6789140487533087719438) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355835527) (lf 3342691) (lf 8560262124484747264048) (lf 13355835527)) (node (lf 12148170899) (lf 95662746484752) (lf 12148170899) (lf 12148170899)) (node (lf 16309182611) (lf 7527136372163099492404) (lf 16309182611) (lf 16309182611)) (node (lf 1648378493627121710) (lf 1130538758749208632) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 1946329107) (lf 107213926793244) (lf 1946329107) (lf 1946329107)) (node (lf 4362543157) (lf 11543085084) (lf 4362543157) (lf 4362543157)) (node (lf 5973401673) (lf 12885540928) (lf 5973401673) (lf 5973401673)) (node (lf 9150688575524852891828) (lf 108861718052886) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1835166) (lf 1135014320159031342) (lf 1835166) (lf 1835166)) (node (lf 12953575583) (lf 9150368773764572102686) (lf 12953575583) (lf 12953575583)) (node (lf 6375989279) (lf 136354475212896) (lf 6375989279) (lf 6375989279)) (node (lf 139104664527037) (lf 134154378182736) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 90673421238059478307651596) (lf 963886881576763476) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758980235) (lf 954857684640268332) (lf 13758980235) (lf 13758980235)) (node (lf 7047274535) (lf 698139315632504846) (lf 7047274535) (lf 7047274535)) (node (lf 3506477) (lf 7969930266636251168782) (lf 3506477) (lf 3506477)))) (node (node (node (lf 42334217707533) (lf 3482023) (lf 8560226107782356140102) (lf 42334217707533)) (node (lf 101716973740181) (lf 100060793061392) (lf 101716973740181) (lf 101716973740181)) (node (lf 134705007239381) (lf 9150539922645040398388) (lf 134705007239381) (lf 134705007239381)) (node (lf 130857723297968) (lf 1071986464089030764) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 3691241495) (lf 116561319460892) (lf 3691241495) (lf 3691241495)) (node (lf 516157) (lf 918834384642424860) (lf 516157) (lf 516157)) (node (lf 1117015867454570708) (lf 639048) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 1117028513516011702) (lf 134151425392676) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 125906229502117) (lf 864791194952532022) (lf 125906229502117) (lf 125906229502117)) (node (lf 680003) (lf 86866653675550) (lf 680003) (lf 680003)) (node (lf 876645) (lf 16845684774) (lf 876645) (lf 876645)) (node (lf 3219847) (lf 7969633027961332547596) (lf 3219847) (lf 3219847))) (node (node (lf 8707709976289488486540) (lf 15033172003) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886871749) (lf 8265105209906579554348) (lf 130305886871749) (lf 130305886871749)) (node (lf 9076870068535266164902) (lf 747682760227078164) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408193) (lf 7305739396888977145876) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597575) (lf 3490125) (lf 7969885235038023893014) (lf 1597575)) (node (lf 131403384938639) (lf 136347495137296) (lf 131403384938639) (lf 131403384938639)) (node (lf 43435743043599) (lf 9298023799943902789678) (lf 43435743043599) (lf 43435743043599)) (node (lf 68726792429613) (lf 1130537657895387172) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 81605370723237347941498886) (lf 4496523280) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 65424767508503) (lf 117653516173328) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215151174) (lf 963870381587365942) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66528305913909) (lf 96766553096206) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 153935386165268) (lf 963857187447791646) (lf 153935386165268) (lf 153935386165268)) (node (lf 2056363) (lf 1117004865827602460) (lf 2056363) (lf 2056363)) (node (lf 1728715) (lf 9150593979034708475980) (lf 1728715) (lf 1728715)) (node (lf 8120901689) (lf 134152230699056) (lf 8120901689) (lf 8120901689))) (node (node (lf 7046750245) (lf 13087801408) (lf 7046750245) (lf 7046750245)) (node (lf 56630687899719) (lf 9298275992726942973982) (lf 56630687899719) (lf 56630687899719)) (node (lf 1990851) (lf 16846258284) (lf 1990851) (lf 1990851)) (node (lf 3375385) (lf 8707754992490189996044) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11074183301) (lf 3539291) (lf 8560118003799113007142) (lf 11074183301)) (node (lf 3288702993) (lf 94562832187408) (lf 3288702993) (lf 3288702993)) (node (lf 12396576851988690042896) (lf 116559910174766) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16980484301) (lf 1044931880975925296) (lf 16980484301) (lf 16980484301))) (node (node (lf 10035389090457605750796) (lf 5235040272) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 9076653869361651925142) (lf 1116979577059786780) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116066455) (lf 138550679928886) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104933028053) (lf 108861583835156) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1302559) (lf 918841537910636588) (lf 1302559) (lf 1302559)) (node (lf 12685058221) (lf 16643981340) (lf 12685058221) (lf 12685058221)) (node (lf 8389369885) (lf 9150593983432754987092) (lf 8389369885) (lf 8389369885)) (node (lf 1121531562716496056) (lf 134153572876356) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 15772000427) (lf 1135019264605519939) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745223) (lf 8264961094718503436332) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638241445) (lf 1130504670935449612) (lf 15638241445) (lf 15638241445)) (node (lf 3522847) (lf 6789149494732342476814) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1138699) (lf 3309929) (lf 7674737348549831868472) (lf 1138699)) (node (lf 16308920467) (lf 1116988373152940048) (lf 16308920467) (lf 16308920467)) (node (lf 48933972254741) (lf 9298023803242437673012) (lf 48933972254741) (lf 48933972254741)) (node (lf 131407344877742) (lf 1130533261996294212) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 46732801187861) (lf 107214597963804) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639541) (lf 1116988373152940060) (lf 8120639541) (lf 8120639541)) (node (lf 6510288981) (lf 116561118134336) (lf 6510288981) (lf 6510288981)) (node (lf 66528440148023) (lf 129752439291926) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 303139) (lf 878301994975412276) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 9150395795362336374814) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 10403020812) (lf 1843297) (lf 1843297)) (node (lf 1139548160517701820) (lf 130856380121176) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 97318390292621) (lf 1135023667417153620) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921925) (lf 7896125292435443646508) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986798631) (lf 882790748645785614) (lf 7986798631) (lf 7986798631)) (node (lf 3211569) (lf 6493929535256949604372) (lf 3211569) (lf 3211569)))) (node (node (node (lf 81000834017453136196747268) (lf 3277173) (lf 9076770970644182138950) (lf 81000834017453136196747268)) (node (lf 103916265447573) (lf 1135007169977434128) (lf 103916265447573) (lf 103916265447573)) (node (lf 134705007206597) (lf 9150593965840568942644) (lf 134705007206597) (lf 134705007206597)) (node (lf 129757943038128) (lf 82472767504396) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 5838921751) (lf 138546787147804) (lf 5838921751) (lf 5838921751)) (node (lf 516139) (lf 12214255644) (lf 516139) (lf 516139)) (node (lf 778333) (lf 14227767368) (lf 778333) (lf 778333)) (node (lf 2039929) (lf 107763280150566) (lf 2039929) (lf 2039929))) (node (node (lf 1026919682161262724) (lf 1116992774085738550) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1728707) (lf 918821190637289502) (lf 1728707) (lf 1728707)) (node (lf 942187) (lf 16845832248) (lf 942187) (lf 942187)) (node (lf 3449251) (lf 6789068428839538032652) (lf 3449251) (lf 3449251))) (node (node (lf 26941189349415) (lf 1135043453861691459) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912724033677) (lf 123156845821996) (lf 114912724033677) (lf 114912724033677)) (node (lf 13282196222757368004680) (lf 972862741596012564) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3547567) (lf 7305793440084505690132) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335443) (lf 3178833) (lf 6494001601647080685604) (lf 1335443)) (node (lf 8781442908838841073806) (lf 783713199668314128) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1712209) (lf 11677532206) (lf 1712209) (lf 1712209)) (node (lf 13429720636300764741676) (lf 1130504672680280102) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 783713206178758790) (lf 107213926793232) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93696104730989123407855638) (lf 1117009263874179088) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415315) (lf 112162400469046) (lf 135804250415315) (lf 135804250415315)) (node (lf 112434676557187077582389300) (lf 114358739402766) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 153937533927444) (lf 783720896249823267) (lf 153937533927444) (lf 153937533927444)) (node (lf 4362575917) (lf 639004) (lf 4362575917) (lf 4362575917)) (node (lf 1663131) (lf 136353133035596) (lf 1663131) (lf 1663131)) (node (lf 136905775554745) (lf 118759604551736) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3825606693) (lf 13086867528) (lf 3825606693) (lf 3825606693)) (node (lf 98531217821735768159698950) (lf 7895990184446622285868) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315726437) (lf 16846323828) (lf 7315726437) (lf 7315726437)) (node (lf 3522841) (lf 8707836057283482812428) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1105927) (lf 3440993) (lf 8560118009296671146032) (lf 1105927)) (node (lf 106114751783085) (lf 1008900880973791248) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728595) (lf 123156980039726) (lf 1728595) (lf 1728595)) (node (lf 139104127590573) (lf 1130511270958104632) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10134659219) (lf 138549404860432) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 819749693805658140) (lf 1515577) (lf 1515577)) (node (lf 9076770979996205891734) (lf 7822338327135587500096) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905641074869) (lf 129752305074196) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10551960982613777399822) (lf 954857689941966892) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592311) (lf 9150359766565317345310) (lf 4362592311) (lf 4362592311)) (node (lf 14832804045) (lf 136353669906516) (lf 14832804045) (lf 14832804045)) (node (lf 2056435) (lf 127556637229126) (lf 2056435) (lf 2056435))) (node (node (lf 8633859947400709554314) (lf 13691805772) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333810761) (lf 7527136367765052981292) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443547845) (lf 972854491231772684) (lf 16443547845) (lf 16443547845)) (node (lf 3326245) (lf 8781397854696597929998) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11476787339) (lf 3260781) (lf 8781587028970692018232) (lf 11476787339)) (node (lf 31339638464533) (lf 864790088797028368) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762089264516544363790356) (lf 7822338320538517733428) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16040927441) (lf 1130534362313244752) (lf 16040927441) (lf 16040927441))) (node (node (lf 116558232961156) (lf 4832387100) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115288719541) (lf 98960878764060) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510288969) (lf 9298276011418640646208) (lf 6510288969) (lf 6510288969)) (node (lf 136905775538359) (lf 96768029491236) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1400995) (lf 98966985883700) (lf 1400995) (lf 1400995)) (node (lf 12953575601) (lf 819741998432305182) (lf 12953575601) (lf 12953575601)) (node (lf 123710025179345) (lf 10403086356) (lf 123710025179345) (lf 123710025179345)) (node (lf 8389402689) (lf 130857453863016) (lf 8389402689) (lf 8389402689))) (node (node (lf 97318390243469) (lf 1008923977362178134) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551661581) (lf 112161729380396) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257863) (lf 1130517865209397262) (lf 15638257863) (lf 15638257863)) (node (lf 3424565) (lf 9002749779680795328532) (lf 3424565) (lf 3424565)))) (node (node (node (lf 112159649513604) (lf 3252619) (lf 9003056061838852423768) (lf 112159649513604)) (node (lf 134702591025301) (lf 1008911876090232848) (lf 134702591025301) (lf 134702591025301)) (node (lf 8117540287063797563540) (lf 136351522422836) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443662547) (lf 101164465455116) (lf 16443662547) (lf 16443662547))) (node (node (lf 100615985488007) (lf 1597468) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548467) (lf 963875879145439260) (lf 1548467) (lf 1548467)) (node (lf 778315) (lf 1117015860944044104) (lf 778315) (lf 778315)) (node (lf 8121147497) (lf 127554489745446) (lf 8121147497) (lf 8121147497))) (node (node (lf 6912663591) (lf 105564055601216) (lf 6912663591) (lf 6912663591)) (node (lf 97926681079912863791333380) (lf 112160789856286) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 16845930564) (lf 1892581) (lf 1892581)) (node (lf 3178765) (lf 9002677717688710758412) (lf 3178765) (lf 3178765))) (node (node (lf 61026184060943) (lf 16912769148) (lf 61026184060943) (lf 61026184060943)) (node (lf 130305886822541) (lf 8264952088618760306734) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976939) (lf 738675561106538518) (lf 7449976939) (lf 7449976939)) (node (lf 3293509) (lf 8560181044298291658772) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 1138821) (lf 3408201) (lf 9076770943156391444500) (lf 1138821)) (node (lf 91277957943850287122169870) (lf 98959536390160) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854107422429315212) (lf 8264961095818015064110) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943819) (lf 792723704772952100) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171471) (lf 3416479) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759956) (lf 138546787188752) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 7822284278442500816950) (lf 1761367) (lf 1761367)) (node (lf 9224480056519836713138) (lf 127552744914956) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 963870386419851410) (lf 819744752982736926) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564843) (lf 5235081244) (lf 1564843) (lf 1564843)) (node (lf 1810635) (lf 1008918473160114252) (lf 1810635) (lf 1810635)) (node (lf 8121131113) (lf 107763951239216) (lf 8121131113) (lf 8121131113))) (node (node (lf 819750800901554310) (lf 954868685058244672) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1026937276964839618) (lf 10603839518) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1925351) (lf 13959651408) (lf 1925351) (lf 1925351)) (node (lf 3293455) (lf 7674593209172499939340) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630618117) (lf 3424597) (lf 8560081973902582349860) (lf 4630618117)) (node (lf 3288719405) (lf 86866653331472) (lf 3288719405) (lf 3288719405)) (node (lf 44535523123217) (lf 112161863598126) (lf 44535523123217) (lf 44535523123217)) (node (lf 15906726061) (lf 1130534359494672422) (lf 15906726061) (lf 15906726061))) (node (node (lf 783713206178758790) (lf 105557613084688) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802102669479) (lf 1135043453861691408) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441649815) (lf 8265096208204882935862) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104933028083) (lf 135249460641806) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1269907) (lf 864785697394393132) (lf 1269907) (lf 1269907)) (node (lf 8389107765) (lf 14227767324) (lf 8389107765) (lf 8389107765)) (node (lf 8389402717) (lf 1135030259721961550) (lf 8389402717) (lf 8389402717)) (node (lf 136905641238713) (lf 135252279214136) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1333122668064800806) (lf 589891) (lf 1333122668064800806) (lf 1333122668064800806)) (node (lf 1035945575395639430) (lf 810742495758942252) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315693605) (lf 698139315498287116) (lf 7315693605) (lf 7315693605)) (node (lf 3490077) (lf 6789077437138304417806) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4765048839) (lf 3195235) (lf 8560181059691454447664) (lf 4765048839)) (node (lf 1466419) (lf 864786790262095888) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 9150404814656219037748) (lf 14295916691) (lf 14295916691)) (node (lf 61030076637231) (lf 1098979474550980664) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 14161436819) (lf 89620801110044) (lf 14161436819) (lf 14161436819)) (node (lf 4362543159) (lf 1008900880973791260) (lf 4362543159) (lf 4362543159)) (node (lf 5973401685) (lf 954868679756595264) (lf 5973401685) (lf 5973401685)) (node (lf 9298276040563618513108) (lf 96767089967126) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 8191210140077751713934) (lf 11543273516) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228243487) (lf 783713201815928862) (lf 4228243487) (lf 4228243487)) (node (lf 6510338079) (lf 136353804124246) (lf 6510338079) (lf 6510338079)) (node (lf 8389566525) (lf 127557308317776) (lf 8389566525) (lf 8389566525))) (node (node (lf 59926403915789) (lf 1335374) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302231115) (lf 9298023798844391161900) (lf 5302231115) (lf 5302231115)) (node (lf 7449944167) (lf 1130531059214909452) (lf 7449944167) (lf 7449944167)) (node (lf 3457321) (lf 8781478919489890746382) (lf 3457321) (lf 3457321)))) (node (node (node (lf 42333143932939) (lf 3285391) (lf 8707800059272789360708) (lf 42333143932939)) (node (lf 93091568025198314593337364) (lf 12080021520) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704738771155) (lf 12080234548) (lf 134704738771155) (lf 134704738771155)) (node (lf 15906513073) (lf 1130533264412213352) (lf 15906513073) (lf 15906513073))) (node (node (lf 1237015) (lf 5235040284) (lf 1237015) (lf 1237015)) (node (lf 136351858475188) (lf 1116991671687872540) (lf 136351858475188) (lf 136351858475188)) (node (lf 136904298930391) (lf 13690830920) (lf 136904298930391) (lf 136904298930391)) (node (lf 135805189939383) (lf 118758262374436) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 3557072901) (lf 12080930868) (lf 3557072901) (lf 3557072901)) (node (lf 565315) (lf 9297978755151535980574) (lf 565315) (lf 565315)) (node (lf 15101305041) (lf 16845668388) (lf 15101305041) (lf 15101305041)) (node (lf 3162371) (lf 135255768875116) (lf 3162371) (lf 3162371))) (node (node (lf 6936768500368374268044) (lf 14362001475) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724082885) (lf 9150539918246993887276) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577781959) (lf 1130534357884059662) (lf 16577781959) (lf 16577781959)) (node (lf 3391803) (lf 9002803822876323872788) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 7969822184643240591382) (lf 1138823)) (node (lf 96218744414351) (lf 5234720784) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535523106831) (lf 7822284274044454305838) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941613) (lf 1130531060825522212) (lf 1941613) (lf 1941613))) (node (node (lf 43432789811215) (lf 3383707) (lf 43432789811215) (lf 43432789811215)) (node (lf 1499191) (lf 1135019264605519888) (lf 1499191) (lf 1499191)) (node (lf 65426781003799) (lf 9298023804341949300790) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727329415221) (lf 82472901722126) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 5972877333) (lf 86866653634590) (lf 5972877333) (lf 5972877333)) (node (lf 1466523) (lf 954875276826345500) (lf 1466523) (lf 1466523)) (node (lf 1827019) (lf 116561923440716) (lf 1827019) (lf 1827019)) (node (lf 66528306077753) (lf 127555160834096) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 8486322024707295297670) (lf 1135014321366990912) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670172895966150788) (lf 9150548917749667250206) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990891) (lf 15570526312) (lf 1990891) (lf 1990891)) (node (lf 3457297) (lf 7674728317161321299980) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10000375941) (lf 3424599) (lf 6789194543922755797030) (lf 10000375941)) (node (lf 3288719377) (lf 783720896249823248) (lf 3288719377) (lf 3288719377)) (node (lf 53331750395921) (lf 1135002771931119662) (lf 53331750395921) (lf 53331750395921)) (node (lf 16980484325) (lf 972874282441244699) (lf 16980484325) (lf 16980484325))) (node (node (lf 44533509398541) (lf 112155286855696) (lf 44533509398541) (lf 44533509398541)) (node (lf 135801968320663) (lf 783713199668314140) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164759) (lf 9150593966940080570422) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104664576181) (lf 96766955749396) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10478164998020038606868) (lf 918828887084204067) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953559221) (lf 1135030259721961500) (lf 12953559221) (lf 12953559221)) (node (lf 6241820701) (lf 8265105231896812109908) (lf 6241820701) (lf 6241820701)) (node (lf 1121531563521933496) (lf 127556503011396) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 7181033515) (lf 954875276826345539) (lf 7181033515) (lf 7181033515)) (node (lf 57729259987013) (lf 98967589650476) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906709733) (lf 1130494775330652172) (lf 15906709733) (lf 15906709733)) (node (lf 3440927) (lf 7305649321597894688782) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208417415) (lf 3178857) (lf 8707836077074692112432) (lf 11208417415)) (node (lf 16308936883) (lf 954858784151683088) (lf 16308936883) (lf 16308936883)) (node (lf 8929188018558074372242) (lf 864790089736650804) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1648378493358686254) (lf 936856485035114564) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 3557007381) (lf 98966985670684) (lf 3557007381) (lf 3557007381)) (node (lf 4362543157) (lf 864786790262095900) (lf 4362543157) (lf 4362543157)) (node (lf 8120901719) (lf 7896161332227578953792) (lf 8120901719) (lf 8120901719)) (node (lf 9298262528114529304756) (lf 114359276273686) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 15033958558) (lf 11678277678) (lf 15033958558) (lf 15033958558)) (node (lf 12819292335) (lf 9297942726354516951070) (lf 12819292335) (lf 12819292335)) (node (lf 15101321431) (lf 138553498501216) (lf 15101321431) (lf 15101321431)) (node (lf 1139548161054703836) (lf 135253889826896) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 90673421238057828838834188) (lf 1008922877850550356) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15772246155) (lf 11543314476) (lf 15772246155) (lf 15772246155)) (node (lf 7986864231) (lf 738675560569667598) (lf 7986864231) (lf 7986864231)) (node (lf 3359023) (lf 8560226076996030562318) (lf 3359023) (lf 3359023)))) (node (node (node (lf 42334217805837) (lf 3178869) (lf 8707800060372300988486) (lf 42334217805837)) (node (lf 134702591025331) (lf 954863182198259728) (lf 134702591025331) (lf 134702591025331)) (node (lf 134704738771141) (lf 9298113875234985246772) (lf 134704738771141) (lf 134704738771141)) (node (lf 1071986469257216176) (lf 1130537662727225452) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 5838725143) (lf 136347495456796) (lf 5838725143) (lf 5838725143)) (node (lf 499763) (lf 963870381587218460) (lf 499763) (lf 499763)) (node (lf 136354006221012) (lf 1008922871206674504) (lf 136354006221012) (lf 136354006221012)) (node (lf 9150697582724241866934) (lf 135250937036836) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 810742502000967812) (lf 100066497462326) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1614019) (lf 963857187447832606) (lf 1614019) (lf 1614019)) (node (lf 942181) (lf 11812429872) (lf 942181) (lf 942181)) (node (lf 3293443) (lf 5534689831825006821388) (lf 3293443) (lf 3293443))) (node (node (lf 8707709974640019669132) (lf 15033720928) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 112713566560397) (lf 117659287601196) (lf 112713566560397) (lf 112713566560397)) (node (lf 1908841) (lf 828747553519894548) (lf 1908841) (lf 1908841)) (node (lf 3440961) (lf 7674674278363839266836) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204363) (lf 3539277) (lf 7969930271034297679894) (lf 1204363)) (node (lf 131404458745999) (lf 138546786828304) (lf 131404458745999) (lf 131404458745999)) (node (lf 61028197523471) (lf 105564793733166) (lf 61028197523471) (lf 61028197523471)) (node (lf 68726792233005) (lf 792724804284579878) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 81605370723245044522893318) (lf 89620801110032) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 65424633159703) (lf 136347495546896) (lf 65424633159703) (lf 65424633159703)) (node (lf 103366625961301253300994070) (lf 12214403126) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727329300533) (lf 101164599672846) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 153937533648916) (lf 1134996726899245086) (lf 153937533648916) (lf 153937533648916)) (node (lf 2056347) (lf 1135019264605519900) (lf 2056347) (lf 2056347)) (node (lf 2056403) (lf 9298167931624653324364) (lf 2056403) (lf 2056403)) (node (lf 66527500640313) (lf 107764488110136) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3825606695) (lf 112155286896707) (lf 3825606695) (lf 3825606695)) (node (lf 47833655336967) (lf 138549069316126) (lf 47833655336967) (lf 47833655336967)) (node (lf 1990819) (lf 15973179502) (lf 1990819) (lf 1990819)) (node (lf 3408153) (lf 7969930265536739541004) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 8781541983078813581350) (lf 13221666949)) (node (lf 35737416605713) (lf 918828887084204048) (lf 35737416605713) (lf 35737416605713)) (node (lf 12396644407632502292496) (lf 8265105211006091182126) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16980484269) (lf 1130531061630828592) (lf 16980484269) (lf 16980484269))) (node (node (lf 1225023082331250702) (lf 116559171977232) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 9076626847213796245654) (lf 1134993975837704220) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571270) (lf 954868679756546112) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104933028021) (lf 114359142055956) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10551816850382935736334) (lf 94568939372588) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 16980091061) (lf 16912449564) (lf 16980091061) (lf 16980091061)) (node (lf 15101305045) (lf 9298167936022699835476) (lf 15101305045) (lf 15101305045)) (node (lf 1121530463204868280) (lf 135253084520516) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 11745452171) (lf 1135019269370642508) (lf 11745452171) (lf 11745452171)) (node (lf 48933703852101) (lf 9150404810258172526636) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443613413) (lf 882790748511567884) (lf 16443613413) (lf 16443613413)) (node (lf 3178789) (lf 7305658328797149446158) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1006739467) (lf 3178861) (lf 7969885253729721565240) (lf 1006739467)) (node (lf 8929043885775664726162) (lf 1135002771930857488) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327403610133) (lf 105565196386356) (lf 64327403610133) (lf 64327403610133)) (node (lf 16040960233) (lf 1130537660042870852) (lf 16040960233) (lf 16040960233))) (node (node (lf 117110136283283) (lf 105564055535644) (lf 117110136283283) (lf 117110136283283)) (node (lf 532537) (lf 1135002771930857500) (lf 532537) (lf 532537)) (node (lf 5973385289) (lf 9298122889031309770816) (lf 5973385289) (lf 5973385289)) (node (lf 13798705064518622167094) (lf 134150485868566) (lf 13798705064518622167094) (lf 13798705064518622167094))) (node (node (lf 319523) (lf 864790095440904244) (lf 319523) (lf 319523)) (node (lf 4362543153) (lf 9297969747952281223198) (lf 4362543153) (lf 4362543153)) (node (lf 6510338137) (lf 16845471756) (lf 6510338137) (lf 6510338137)) (node (lf 9335178535360133824700) (lf 134154915053656) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 95119232770189) (lf 14228414548) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928820162629) (lf 8265060173910305767468) (lf 59928820162629) (lf 59928820162629)) (node (lf 6912794663) (lf 891797947900542990) (lf 6912794663) (lf 6912794663)) (node (lf 3244337) (lf 6789077440436839301140) (lf 3244337) (lf 3244337)))) (node (node (node (lf 112711552835723) (lf 3162487) (lf 8707836094666878156880) (lf 112711552835723)) (node (lf 134702859493557) (lf 12214255632) (lf 134702859493557) (lf 134702859493557)) (node (lf 121510330671253) (lf 9298167918430513791028) (lf 121510330671253) (lf 121510330671253)) (node (lf 1990771) (lf 90169349013516) (lf 1990771) (lf 1990771))) (node (node (lf 47832447049751) (lf 138551552344092) (lf 47832447049751) (lf 47832447049751)) (node (lf 417835) (lf 918839882200645660) (lf 417835) (lf 417835)) (node (lf 761939) (lf 1008923970718318664) (lf 761939) (lf 761939)) (node (lf 8121147509) (lf 108862791794726) (lf 8121147509) (lf 8121147509))) (node (node (lf 8412526040113556504708) (lf 1135007172595253302) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 7896125284738862252062) (lf 1613893) (lf 1613893)) (node (lf 876611) (lf 13153894427) (lf 876611) (lf 876611)) (node (lf 3482023) (lf 7674512144379207122956) (lf 3482023) (lf 3482023))) (node (node (lf 26941189349391) (lf 16644333688) (lf 26941189349391) (lf 26941189349391)) (node (lf 130306155323533) (lf 136350985551916) (lf 130306155323533) (lf 130306155323533)) (node (lf 16712016103) (lf 1130522263658627092) (lf 16712016103) (lf 16712016103)) (node (lf 3178821) (lf 7969876226739257507860) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597587) (lf 3211601) (lf 6789149506826970382372) (lf 1597587)) (node (lf 8781505959783715651726) (lf 810734797835190288) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 44535523156041) (lf 918829986730311726) (lf 44535523156041) (lf 44535523156041)) (node (lf 13429788191944845393964) (lf 1044926383417786406) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 86871016292486) (lf 95668450738192) (lf 86871016292486) (lf 86871016292486)) (node (lf 101717107957927) (lf 1135023662652096528) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748119) (lf 1008906378532208694) (lf 119311441748119) (lf 119311441748119)) (node (lf 112434676557187077582258228) (lf 118756785979406) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1269787) (lf 783720904101576748) (lf 1269787) (lf 1269787)) (node (lf 4362575901) (lf 963886874261880860) (lf 4362575901) (lf 4362575901)) (node (lf 9224371956932425629850) (lf 138552156323916) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905775456473) (lf 127555697705016) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 7046832165) (lf 116553870278723) (lf 7046832165) (lf 7046832165)) (node (lf 127008023044231) (lf 8264925065921484406828) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852597349) (lf 16510050422) (lf 7852597349) (lf 7852597349)) (node (lf 3375389) (lf 6493920524759159963662) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617368583) (lf 3473761) (lf 7305793455477668479024) (lf 2617368583)) (node (lf 11879702701) (lf 1116987273641295888) (lf 11879702701) (lf 11879702701)) (node (lf 5839167571) (lf 136351119769646) (lf 5839167571) (lf 5839167571)) (node (lf 130307497500845) (lf 972878684984377400) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12013707411) (lf 138551552344080) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558581) (lf 864785690750451740) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002144061472918) (lf 7896125303430559924288) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664461525) (lf 134150351650836) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 86441664369572064459407374) (lf 954870334929666092) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592303) (lf 9297933719155262193694) (lf 4362592303) (lf 4362592303)) (node (lf 16980353237) (lf 138552693194836) (lf 16980353237) (lf 16980353237)) (node (lf 2056427) (lf 129755660517446) (lf 2056427) (lf 2056427))) (node (node (lf 1417261) (lf 116553870327875) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485877828) (lf 7822284272944942678060) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547813) (lf 972862741059141644) (lf 16443547813) (lf 16443547813)) (node (lf 3162407) (lf 9076545759876487626766) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13624270987) (lf 3309933) (lf 9076770962947600744504) (lf 13624270987)) (node (lf 64325255864357) (lf 954862082686615568) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632852) (lf 8265060178308352278580) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16040927409) (lf 1130531064315183192) (lf 16040927409) (lf 16040927409))) (node (node (lf 116560313360530) (lf 13086818332) (lf 116560313360530) (lf 116560313360530)) (node (lf 136901614297269) (lf 918833285130780700) (lf 136901614297269) (lf 136901614297269)) (node (lf 8120967257) (lf 136352327729216) (lf 8120967257) (lf 8120967257)) (node (lf 136905775440087) (lf 101166076067876) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1466531) (lf 98961281540148) (lf 1466531) (lf 1466531)) (node (lf 12953559225) (lf 7527091324072197799966) (lf 12953559225) (lf 12953559225)) (node (lf 15101321433) (lf 16845537300) (lf 15101321433) (lf 15101321433)) (node (lf 8120967233) (lf 134155988795496) (lf 8120967233) (lf 8120967233))) (node (node (lf 130304007577765) (lf 1135024764781297750) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947140) (lf 963864884029276204) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257831) (lf 1130531059349127182) (lf 15638257831) (lf 15638257831)) (node (lf 3359031) (lf 6789149498030877360148) (lf 3359031) (lf 3359031)))) (node (node (node (lf 918828891447050372) (lf 3342711) (lf 9076843038133824847960) (lf 918828891447050372)) (node (lf 103915996881045) (lf 1116998268757737488) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002018649834406036) (lf 138550545711156) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443662515) (lf 107761535320076) (lf 16443662515) (lf 16443662515))) (node (node (lf 118208171532423) (lf 774708756708950046) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548459) (lf 1116998268757737500) (lf 1548459) (lf 1548459)) (node (lf 680011) (lf 15033172040) (lf 680011) (lf 680011)) (node (lf 8121147481) (lf 129753513033766) (lf 8121147481) (lf 8121147481))) (node (node (lf 88859811120685952352403462) (lf 105557948653632) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115941660810297348) (lf 963857187447881758) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 13288824902) (lf 1925349) (lf 1925349)) (node (lf 3195149) (lf 6125057699778824273932) (lf 3195149) (lf 3195149))) (node (node (lf 25841409253391) (lf 16912449603) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854109071898132676) (lf 9297969756748374245422) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315742795) (lf 828747553654112278) (lf 7315742795) (lf 7315742795)) (node (lf 3162439) (lf 7969930269934786052116) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p30252 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18323a9c73b0ea51d4639d87508e9f1cec3a7425782be095a227c375089d05be0ac816e828f04940a347578e761d5a1c5c36f07150e1e1b78386a177013c85d5151809e45428b3c04b22cd063e029818ea1ab0dbc86a50958a8242528d1c3f507154686010858b0315467e22184b683e315b432541eb83d60bfc0f8519d8bce432a89bc02b226d466e06d9199802e01ea8cbc5e3219545962dc9164a1170d3c8455195818604223e1c7e90f8505461a98150a3270f342025191853e0c6285dc15b055e42ea400c76b10011bbe38d86eea31f056c15385e9031106360ad818c8217179c0854825910e209289bc3670b4244da8c6c7a106b1462e1b4918aa24343d428f80c5089d11de23b912086ff0d9c1bf518b89160e6a417c15b054e20ba8a7d14f104906362f4818ca313014c85944ab896212aa8c3c53d08fd46161aa814a90b3221442c486590fa21928c1c1c50b4a0f748b651818b66454a8bfc1410209454e23891528fcb223c3f282f8a2fb0cd4145517b8b0217ea8bcc67b0dd145de2e88417073145d60ad882e8f831f0404a44858dc60ada240c4810a0a12121c6c36f071945ce04a8785100545c628a850f096d45be2d885faa2cb0dbc0199164a2db17f430e516b8dfe351a8b4c141013d459e104820ea2cb0ff41c543fb87f60fbc28f44ab8956147a8b1c02f00f9458633f8318908f2214423857a90ef220c43b515f8bba45762d985fa90d32014325883710d1456e02c80a0831b0a9c0c651598cf61baa8a9c36f22a5455e3c887aca2ab06e418c5153806e0e328a8c5df08e9453e443883b0ab545360ad818ca2970dbc2d9838ca29300bc042514786d2174c244839aa28b001400a85bd08de0e328a1c005002211c406e51418a1e0ffa89fc5e10de644f62c786548947128c24f851e897f0d9c2d4845306fd12f625e850d097d42f602990bca277110c25d51398cf616f42cc513788aa0dfa3dfc36f0f7d44d61b1814a8573174c249839a856f0adc18282b8a26716c439285faa26316c439385fa8f831f043c2c87d0f0944be0048005020544b60028104874b165c2c482090096062a1d0c37107410a3602683a485130a3417e8288905f014c417410b894a0e82083c10b0022041a895c2cd224d44a60ac803102dd449e16d82d718a52c8e05e80da8da31a643498b228d971b442c086ca911322243e5c86d0f954496349869519a5081e0d58206a24717040bb512188d6147a88fc05900f544760368f9aa2370d3c158511980da2c4a88bc05901391bc602c807e8ddb1bb42c486f0a1d70d2c8755115814206cc02c81ee8fc722043f1511383d207c40d9807ca223016403e510f825201f2886c4450d0d21c64428870a217016404f426d84da036a884c15d03660082883c0130b3144162eb839986d20e6243ac369008e0e6a433c86710e9440e1258318a20300dc06e50ff82b617942cc50fd818a127c2274a65a1fa29943488a5ea1fb1a4c34a8a9e8faf21f43eb50e38022438a87dc3b31b0139260d882189bf7392412e8dfa904f220441350f98b321cf4340851e86fb0d9c1be47ff91061ffa87ac73d21e943de1b385a107720df287ac67d0a3d43ce3618752810b02f406e40818102001c04250f182460d14076813aa1df048c1a38093027943b635f86ad0b3143ae0d8823d043d126624c87758eea1eba3aac5410ea943a639d87530eaa19ec2db859881cb090433640df81be0024072476d806e0e223b5c0030eda1daa873c60707a10ea602883a88f3320f425ac8810f310ea61b884b50bce0ea2872c5b3070d11d60ad8474874f0dc41d34475854a0632234c46908ea147a107c15b0bbe062a02ec05d041e0272871c017013d43861298318a1bf14f420250dd84960aca58ac141013a005c0824ac9947e2c540368ac887470dc41d150db86de056401c8020a1b3110c28f50d78b720fe41c348639106218a6f2cde71bca147a86ac5c100720e2a3fec8370ff9434e0a08103002e0272868c14101451bbe33d86ee8747129c1d150bf8bba432a1d3c4a7074d1ef60a090be8ee71dcc3de40638252018a867c05f013d43361b883a2a1970dc41d250c98bc6431e2f5821aa17b0dc485e50c597ee1d645fc50c386960d92860c41b0eee1ec285fc09f002e040a85ec5eb074942ee2f4818ca17302f408150b78a7a11f285ac371075142ce1b885eb0751063e0ad85eb031d42c62218482a15f1fec3c0c87d0f012066447881890b721f442d50ad8a721002449c87d112542ae29d833721531cec3aa47f9910a1fe2417c5eb031920b6447882c90371e4441d47778eee206a3bac775105d429e1989096a14b1f7444087a2a1471fe44428850a1430494094809ea13f06c410d488b8afa1baa3d3c7a7111542762f086eaa1370aec1868222a13305740af8318a12f06c40f650958e760ce43208756a127012404f47a18fda1e4644387a08ef31de43c847db910e1f6a848c37306ea147a847c43f093142361359088a117092c844c1b1066a0c62422c1210a6a04ba3f9c24905391efe2de838c814b220c3df40a38146003c052477b8ef61fca3b4c769108a15ea3e8c86d0fa11f3e44787cea10f110c23f47ab911e1eaa3d9c8410f651e9e3bc87a697b304840348131016a2a363d088870f1928fe5468bd900d628fa546c06900de2a32842c3cb07fd) (ReplayFast.packedGroup 6 0x4a6a44ec50b0a3a0dbc2039299038624d444e88cd033e3712466c50b0a3a0dbc20381c3126a22746db83d70cba36e244ec1c3119a01ac0e1889ca533160c94c81c5253724d4466806b11394a660b98da8a52f049c0948921123e008294ac1c31b514a4e0778138902b14fc19b8814a52309ec0b8528f80de04c2946c6532195189631286310b3149ee210852500de04c4909927aa517154c371810109754a2639f86070a3d4a1e0ae815b04314a162949220a50703ec07f8020a50312f4260844309e549fe0db821ea4fb0dbc1b983fea4f7149492552798c5e188c2cc52778a86336293ac5890afa1b32939c635080d210e294927085e31e4c42141d1846a02e20e5c1d105e2072a938c32900d204c2937c3ab1e31181630283d0a4db10fc263845e87ab163c367422189fe0f5422e421d84420c1c10e526b844e06ac0e652698c1e42a2933c63507fd1dee3bd8500a4cb14ec85452638696086a930c7591a09497e2f48188a4bb1a64133525b8896032292cc3332151495e0258186a4ab01bc0e650b3875242cc15952538b7605ca928c04f030d1f862dd81708fa70be43f082988f671ecc3e9524f89a6117a926c2f304cd492e1e383e2a4931adc3a952478c66189c2cc523b867248ea922c24b050d490e2878404a48316e41c6523f8a2a101291ec7e30f5d48ee29d9228a47316f41c552378bca062291ac04b043d48ce3d4882aa463079c917c5bb02e948b622184b8a457012c01052298c6e42a2913c5e10dd148962f383a0a447183c1f1413f8a9a03dc1c990c1027d4886067812ea43f0c340f4521d860e07a290dc34b043d119e233851e853b03d414e425b84921f920e7c25b039d486690983e0a42f483408a521587c6484e40987a4a42316fc0b8520f87a2147a906c7910f2d482e23f847b241300dc4475207806a05ba902c5b502e1480e0b8816f0afa00140c5520180a243328ffc78f0f613b168ff8047008a3b128ffcef700863b328fec0bf04ad456e026915aa3f701348cb4b6f88b22dba8fcc5c1106d22060258880a3cf17048f351e1806a47828fbc31923eb19fc12b51f38316422c8a651f180660e228f7c2570b0205d28f6c0bd04f20382868c1f321a147ae01a8281239147a613d8174a3cf00e41c644a18942126c28f51e5809245a28f1c5b3106d11e601b8478906f00cc41b51e18b6a193e13c81748c9b19342b9864ea3bf014485f45ad8b5a0df28eec3cb0c19476e12582b4a3b3013485f51d78bba475639585faa3a709e406d51d18bd6062a8e7c25902d147362aa815294db03b453651cb8bf6176433851c98b7e05d28e3c57d2195471619a9096a38716d40b951c18bbe16d48dfd14d031605d48458172a37b17040ba51bb860e07b28dcc5c102e510260ee81728807100c28384089103085444051b786a20ad28c5c04523151bbe2f482af0ddd46d61a48364a2e701048bb81fd22e546ce1258282a36317a40c551af837216628d6c7f52357428c2fa51a98d7a11ea54ac40f152942be2d28057004e071403990af06f943de1eb90f6a34f43dc8108434a34704d48cdc555029945e629d874ea27316742fa51378ece1e7a895c53708f9448629c83fe81af035c0644bd9804e2f625b7c5a906fd2d765ae8b6f01da32525aec0f501de2d72879c351028d434e17d82ba9047208c04a509b8b660e2a816c5db0e4217ea411c4370f12208a1cec0ef073940a602d807ca04714342b5501f8bb61c648bc4885910a40a480f81992045409e28a8400a04320843fd48018f6a14021ccc801073111e623c87be80c70f34031501d869e426a7d8c72509053ebe2e5839897b30f6487b4b158e6e19ec39a488f8b720e2a443c8871f5e104c8164887881e10347d84885910a409c0cb9020910b066c0d1901c9107082c440c5e503151f0602b82030f8205fa43ec5dd216921b68489120909b0ca45ec484b805e466a424c04921a521060248b148f7b01243de483786de468a41ac36f22710ae61b482b890670d54895426d817e09b240ac73b21e504be090812e826f048c09b413d824604f23a5c7390e9505a60aa8168826304840984133824204ca095c121025504b6090812c86f70d9c1bd438186ce0e0209fc123027d04ee091813a8273048c09c417f82ae05fa1cdc36907350e761b4839c8feb0eec89b47b58fea1ed23d4c7f50f511e763fa879c8f271fd43c947e9908220523b8c7e90ee11e263f487888edf20dc3b74805906e20123c3c8370f0d1e0e41b8782902721b4409480990da20223e3c86d0f8d1e3e436878e8fbb22043ee42f9910e0be2407c887101d1d9e44787668fbf223c3ef482190fa20823bfc8850efd0f2644183c88007220c001457b909a15ea406c84b0af51f9e424857a8a0320d42804767906614021e4c80d07910be63f382f880071d9c001476f8ede000a3b8c771000546962f183a0a2ef01048bb428d86e20a32891c1592245443639e910ca1fb0dd487e5105808e4412873c37321cd1d5639d8754a1df1534877476d86de1db21d1c0510745435e1b790d6a1cb0dbc8724475809e11d21d3c051074d0176025805c8193049c06446878e7a1a1a0dec15d0379062e0ad818a8313056c0c443d186e60f420bbc15902ed05d60ac817482e305640b8417382b205ca0c3c15b030d0e261b78388871f0dbc1c7460d8e7e)) (q (ReplayFast.packedGroup 6 0x71432c8d92952b04940a68569147736142078a4c88af130c1c8881f0006144c28c84571ad6013c6b084b9091628ec54a8d849477000c22b8d6b009e358424584c30a2614641c884b91aaa35bc1898301024a28ec0fe8d970cb207b46c981c51676024c5ef4a3b8006115c6b5804f1ac2130c2898519072212e45618b49091635546b7881f06260c040f68d93038a28ea5a4c313010e0c2432c821e9587000c0278d610916130c2898519072212e440f8a5088af130c0438d6f103e000c00283130612142c28c817903f208646e78199032e363c6b985b523c205d46ae827b1b3611fc22b8a4e903f35bc40f80a91aa9207e6aa8d6f000602bc6c28d59009635ac6b78003000a0c4c1808dcf0332363c8e1866303d920765a4809116fd12fe0cf8ee483e32a14505806f1469000e6d68d8503e235bc25f8dc51b1e000c1898127060204a46aa8d7f015e0f646bc90db03ce359432b81c11ba507c60018d6f097e37146c78127025235546e88d6521b635e432b8d7f0756009c0578129024a365c20685d1158637246ac881f103a029c3fc886303e607c41be4dd186020c4c0b081e71aaa35bc0e080af1b8a35fc6e88dd39b2e103451c4dd1800612fc32b8d8e9b93103421a4dc5897e42fc6c74db78d4e1a1a6d8c127006a474a6d6c4bf1b1e198c001494d832e35ca25fc003129a196425f494b9afe0ebc6bc44bf897e35bc0938129129636a66c283b91af125364a6892f1add253625f8d6f0626049c184812921b635e41d78d7f129a087c0cc91d11ad5354e0378a2e929b0c4c1848129024a029c863828c897f12fc6c5893b129a17bc3394ac380ae02a420b9172929b000c6aa894d1af212fc6c58d6f158619646c24ac38b422f643fc8851158617d40cc81a30dfa35ac6b9818d1b3d2b0e2e285c90b96367c6bf84a5216925366b781270252252a25fcd6f024e04a425f8d791297436c497c19f1ac91fd601b8b22897f35bc38881a30b4235546b98027033e06646b28d6b125e1fd425f8d5d23d6366a497c18d1b3e17248d548cd8c0643fa44ec12701b91ede2dc83f307151e0635a87528efb0b840a544158b0e190a1e4c1250209000e6b780031b2501ce51a8ac100d62f2a001c003113a23346aa83c900e60f746d188fe80e7233444e8301062607b46aa8003232e35fc6c581c50046105447f8d79006e35744a687b90f0201cc8508d5880e7015c0548072882b14742858377075a101c5e543c99b160714180831303da1474289850b080a36141ed856b0ab22f5a001c301062607b46aa81c50a3a142c00184051b0a0f6c4a5411f875635fa001c301062607b444e88cd1aa6130c6aa81c50046147408f850b024a10743db837706ce16941ee8407125e2b0c59c856921422f5c6ac85470a52156c02b80a9107201cc3be8781232e1fec6bf83811b52000c22087670bfe10541e447b7913a23346aa81c5004623fc6bc8155006e35744a691971afe0da46d490a11ab2015c05487b69b5304a402080451ab245a46b04da3833e28de32e8d8e929b169c0b081c502d206746e7819f04c635cc2f28d8f2262366a3dbc7b71ab924ee092893a929702bc51b493b8ad205323dbc7b70f72000c3c080cd00e124d61ee90ae9203217c3fe837c91ff35e401c8d64919b0c4c18488cd2142087a466c8cd1aca23346e7819f0316177c6c748cd8a161474094812721b6101c180831303da35540e28d7907ba2f7244ec301062607b4466889d06020c4c0f68127061204a449a88ff1276240410d815b12920082480c93b0252049494b89011cda07f404e8de092034a5c0948125014e049c094894b02b600841b789009277253494a8dc891ff24d444e8301062607b428e81270612142c094840706de00840ad821b1276252c94b894d11fe37224a6c1c1038a38424a5c94b03fa07e4712494b8a3a144c28585191ba207ec6f2493b825204940534935913a0c0418981ed0a3a049c184850b0252049471c8db11c76381c49d81c7080e0dbc010815b0436385c94b8203014e374a44ec301062607b428e81270a1604a444e8e391b6224d4703893b080a101c1b7802102b6385c0ca865d1c6924ee70381c7024e04a449d83dd1c560dbc0108585071524d66d88e3906020c4c0f6851d024e142c094815921b600842038e2b07ba24d44728069116123fe6d68da31b5207e40e19296919b049c0948db6913b2334180831303da2274093812911fe070c0e28da902b200840e28129024e070c6d490db0a1614742038dad06260c2485082191b4625340fc8617129525366d6831306020c2428582191b4607e4854894c9b6f05cc0ac8583004123fe180831303da22744668dc50a16147420390a111fd24ee0938129126224d40104937926e0f6c1eb8db6926f36e41ee8e4e91ff0c4c09383090252049410c92971202008449b88ff1baa24c2480c125127624d44808dd5812637541ee8da29b9f35940c88d6a9b8b0c0418981ed0252049c1b780210b0a227428e850b071610146e2819f0322197470f4dc58252049c86d8e03214204a4093836f0042436c18492871b9e07e494b48cd86020c4c0f6889d024e04a471188cd004205646e248cd86020c4c0f6889d1c4623346e2c1911c2123362c18172913b1474093850b0252056c010836f0b06101c44e8dc9119a05cc70848cd8382) (ReplayFast.packedGroup 6 0x1de43e652af868e04f2956c127049a422294ac09b25294aae11592a980d2431c953c7a50f1e02c28bfc08d068e45fa952c7cb0f494a8e31c866aa54305ac888529f809e062a8dcc5310c2e46e294ec1b124f54a6607a8118a52f01946cb51af861a0bfc18991aea52b02640105293849e1a1a948c285050e00d40b9528f8a6214d45895287866a422484c824f0b3149ee10d922b043d49ce1e583cd037946be84c91af0631499601891c2a49f327c0488c06a4971e3c05b523580960632915c04b2299488612783189a1b2c8467b8d0ca3ab0cd48ea4b81970230ac0478b4a970302340488b80871f00cc1c7521f802e0422846c1b1066a1e1484681e6a3ff023c2a6813ca3d305ac0f551d583d2474e1358318a3a3024421180b6a37301b48dbc4232495428630b90a0a34f06d48ee517f8a9604f28b9c79119ed45ae0768136a2d30d4418c5143a18e2cc2736c1cd05ea39b289ac1b50c19448e3ad8d4c881300c4204510f81ee152c09d51078a2a0ffa863c53524e142be2cc86e103060aca346c68d108d1b8636e86e10b31428e16384f8a14301b40e64e6d85ae37123f4c7e90f99393e12591b69c770cd471d4e3f884638d271dc23f02da38e60d881e89c6b01b40e84e2b8ca2194c2cc44f984720d6209fc345027d088627c82209c4b0ca493d4e238a46493a70fc54b2525385e2a092729c230c949104e07809245fa6ebc3291bad36a619b8da89b2f0cb46cb45ad805a16b25b7c5bf25211bbe0158b6e895312a437742b98b6a05d2085c3710215011602282b88ba3105c2e881fd0bfa192a6f2c0392371378619992649bb700e48914dd78a664a3a6eac533231a4a3a6e9d0d522ca079a6e8c52d01a20cb40974dcf8dba1b843124dc98a7210e42b54dc5863a08dc1ac4dc38a5e49c267bc53319ed36fe6e18dbf0a3d126624c813a9b6304f48ff80b69b5b152c077813a9b531adc3a84da38436087c02c922a9b370cd490f82849b2f14d40984d65883a02d26aec03708ee49026aac6410ea933de035813087f30fb41fc851e980b17f43244b7f8bb61c7c2fd4b659d263a540cc8ea096933a4c0c88e90968f03bc07a8b649677138426f84cf19ed28ee093812914752b0e00290ca814f01240534a958c7201f2536c04b221528fe00a9106940f034c0688a0694770564018802094730fcc86a47859b261e14497ca39004a35bc6c781e5125d28e651c802503cb00c40f24a398b5e144c28c894b1ade35940ce8d7322a2358453686570cc6365c51d8d851b3e28e48eb8d7f098228fa51ccd9f1ac2144c28c84bb1472362a536c19d1ae63584289850b0a321cac39084bb1b16367c24686631b0a15ac2ac8d44947f124c2068d2294770c4c184918f246a063251cc48d22d5252e6e78d6e8f0b364c3328784927700e448e47859b2622743c288ff9ae6252c6c747858f0a247401a8d731aba044c6c54785913a199449d878511fd24ee6c78d6b033635ca47fc93b1472247401c8031000a058444186650476008c6c288ff1ab235546cb83d90826363c6d491a6947322746b9894b0cca363a51bcd651ad6064c6b9494d9b1e35ac0ca8d64929706846b241e58b7607940b9414f811e053a49ac10f1c7d24760ef9252916716fc8f4489d824a44d2401c03307ea443a3ecc313060204a403e8081006207a23ebc5b323a91f560f4851d0a1604a4040807b00660ffa3c2c2090f091e1e02782a5030d1e1609481250096029a3bfc5f521462f6222bcaa515061d7c554439d80a647421ccc7ed06b10c3e51f8a14847735646aa80ab1b09053e28e85130a1614646ed8de5081a375a05dc12502950256394875280e304940a64025800600146b780251ab2012c0388301062602540388003004a3564026804b009216bc6b58d6f06260c240cb8d730cae365c10d81fb205a02ea038c003004a35646b780711b1d02ee6b08d6b1afe144c184830f0a32367c15d84c109260a5c6024071809606646b540259ade000c0128d7f00a635ac03881991b1d01c66b78003004a35fc0298051062608ec6b08005060202ec2d78071029e079a11dc94d1ad5053e8eb91e11b16043c6ae40bb9ade000c0128d7f00a60c4c0028301012b07b4038d1c31b9d00966b7807103fa365c0128d651b4635546b78d6503820c0418981e7103e36142078a38804b1dfc6b7807103fa365c001804f1ac20da46aa8057103e00f411d8d8f0b960e746ae80bb004a02546c2840f076622cc1cc40959ade01c40fe8d970722355440f814f01290e766d881a31ae508ee001800506260c048e1865703d9053e6b78003000a0c4c18087b703da46e46d18d6480e3115c6c5893b00e102566bc86590cba364c6c7894b126901c6001877f00e206040278d61103e04946c2840f14da289a038c81f1476115c6c5856900061dfc0278d611aaa015c40f803d024a053c1aa8071012a1e14401823b1b2e17441ce8b468477000c01e881f1aaa015c04a87870fb208ec6b7407188ae362c2b48125029e0d54001839106d2355402b8d6f103e00f41898301082e365c3eb8d5d0cb208ec0f68d930faa071448e80708faf001444e914308e611446bc8d9b004e16a451b87fb0fae08ee32c823b038a364a51bcd7906fe252c51b477f88ae362c0438d6f103e0c4c1848d6b043207e454a40718efe00943b580cd00e2))) (q (q (ReplayFast.packedGroup 6 0x27cc0a8931506561ce40de868913da27c46588b312286048429a92e50f3e1e94444878f0f8e1f2c694860f0c26185405c81c90116022420e840b0822059433886750ece17bc2d881a71c5605f433b86b1101a34e4220876ea63708d498d533b809e087299cc15d02b6086a91ed23d053129b610f8a6d043545a6141916902e54cce9998152a2ab1cfc8aa533781fa03e40105335a232013c10c5333837a4c3619790c2a6170d148ff52218e7a4882973c02f00620a2288cd119043d49fe88f807b001e06dc93f9119843240862f2914c9a5f0cdc9244cdb8a7a43625c0d119158e01ac5eb4433a04210ca3aaccdb1a9d18a626c8d2e837b054c0a88b81057a0b8c973881526162fd4986807106c60d6c16e83370e764ccc2a087550ea618a41378319037a003c0c38ef102f632c2999d30d010239ec88cc06922314c2e5698b9f186603446e1920d26154cc63458768a65f19ec44586c6853b1b5414e532d88864594241417982f20ac2995c7af023312d408c52cd86a24b328b4c2830b7e0a1a891c3510565336e8918cda91130cac0e688890e95343612591688933152c2638498987b0a142dd929098431ebc25a811497032cc461e8337170220543a892bd0c1e308498d832900d208ac0d58d0d18574a940e64c21970230f419b87530a421d4430792bd102a05445cf8c2100d234343d28813236e30aa97fc179056530f659881531a9e30f41978b81065a4c6c034822b0356431c3d287cb03920584142824b25fd4ca616d811ca64f06ac0e4532589ca421a97fc1210e720cb498d80690356431c3cf87a50f9607240b08285048e1f941a192fea63b00cc88f52dd8aa6051a5c0cb8102a54a9e002911e97032cc497386c302a22e0496e8bf5263a01a411592a6986f14bc61b45ad87ae16b261bc0d109b2118a5c0d2e717020d3436186b7065e1a240a88b9f187630cc034852f01a2370c26c87a50f461e3c25a8827186e154c9928147010e0d9411280b0a64b039c08081190596301a08bc7a3096a045a991c2db02354b9e5988c3d26364b9c9558d4ea643154c0808146a63f179c3754b81a63630f4361832f17014c766e18d3897032cc495e822b00d234343d2878f170202c2686c3291b86343298dc15117e940ce0d09032a5f71ea497d531984964bdc97482b4a62f16dc2d8866aa62b2cc40348bf4a6273bcc76d81a11df94c4628b850908f94c3e0d587cb03914c361178235173d4c2e6198c3b09b20472982c423012202d20a8c15102a54c0e54680b8a6032d2c96bd20d023930462978c10a22f445c0029110a49f493c787485390b6214a90ec52f063e3046068812e8d8308e41178c1084d748741b2415182a24b5c360826aa58f1cec19a91d503d2142c13d87568d8308f40d88637258d09ae96b83630d81076619a826b03b1493e76e81951de11b0696b82dd02a20cd431b92bd0d821d4496386af04f605740d981b5222600340028599030e4c0c2ec80a116ca4c0492753038c6e10ec3384c3798662b4c61b92f581a249b2963c335258e1d42978c34b047a0d9296bc24325ad4b8e74b8e7d01563c6a96bc33525ab05341a68364a5a7154c07f81468d830cd4360863d0ea14a3e00781869a3318dc3364b4b80d604b20a8cd1916960d2c0a84fb5865a33da7d1c1971de92e4e98287ae908b0cb44224b4b9696054a14acfb5052a3e8a5b1c5f70e692d2e68c835b1a320d245c9928f24ae061c0278349069a2d2c6038b63011a4b4a5a5cb4b17024b4a5a5d2f116954b4e1178e949f67112436d86ab25252e4e68c8349069a32c494792d3172630f40bd808d045e3eca969cd19069a028a947c35d1a31126621f84989a3334649698cda9a330534971823d25ae4bd416e8d4f25aa17942ef866d0ce6183c31c841d251e34a45988d19078e0cb4035921519ed4b5609281b108ea48ac8a6927b028e005498192d50a22180c8ea52d5a5aa43fa96bd2d702994c261d78f38a6070014007833502da07a40f3863f00f94b5e971823d024a4b5c84f52f784960ac297ad2e3047a4bd296bc9f313de4b5a971d2d325c64bdc9818cdb05ba061c0279309187a32c45c9822f01da3b1a984c187009e495c0a38553187a32c46a2822f01ea3b1a983c4e102354c1625a811aa6074b4c66d92e325ee0b746589301a5fa30f297fd24f25c94bf6117817b1de14bee446874a83b3076418c52f99e2a1d0c7884a95952a079a97bc15325c64bd619a8364a5e735c46ba81a31b214bc616480ed1d914bbe74a8e7b01563c2a976c24705f14bae7488e9703423a82974c5e90096062a973d2dd18794b969538d96a5c7090c0a952e1a46649b290bc32d242e2112138c27106314b7e75287431d454b760488d28a5b705ec1648ef2a5b3177c10d4d9b82da366a96bce3b0ca2194c71592d58e7a4a1a969c35502a54b463ef8794a59f135c08e508986a6422271dc6331c75423e263908ea59b1b8c08082b4a597138426b8d34a4bf00140c3418fa4be063c0c3804f09794b261268284a58f09ec0f452c5866e4af2310c6371b51187e8c6812a8adb18842b6861ea587178437952c18c7207aa95fd15719ed07be18381eea57b18d43aa52bb8c7207a295cc31f19ed35960438d64a56f0d048ff52b58a06490a959c73f036a0c62958c33502da1aec1425143a2862fd23e6c0b50ef3) (ReplayFast.packedGroup 6 0x1b8c25b542f867e0cf460450519e5a0ee47a8503b850a11e41414fbba0763eec7e881fb1f8140ee81d9051206150b600b80dca8570ca4098542986760c624e6c2fb0569134626484d1139946860ad91a0a80716cca014fa39f463c5aa13c46f050d50962a38a2c948b0d046d64a1d948a2872957c08d255d508e5fc8fb51599508697780a9015a3a0aa0fc0af1ce1507602890b4a837003c002807aa83317ac2cc5417815e02b4738541589ba2f3aa09c0330715502678683fda8123a7a1c7c3fd071d504685d84b6837706ec3064a47948e3a7aa07cf17075e3c629ffcf2d27fe3d42a06cf5103323beaa05cf0f1e0e0ebc78453e3a7c6120aa04c0a91d09501e18282fb0509030606080dca80b064477c540182b25002950c33503d24a840f652e7a5ce44429f3c5dd2501035e22380d6a7bb093c9ee4d0d824a3432426c529109922c68f381dd080510ae458842b11594f3e9f393cea80700cc1c6540182ba07a29ffc3af1e754ff68f38402a7f72a442158a88957f4fec55f823115754fee11b822b159d4fe60ce8f1aa7ef43541c3876d0b7a0a229fad2910b121b1a9f9c5b10b6a0a129f8cb03198a01ac54153ef8a5214942918b0ea7db39f478280af1e354fae19482331ba94fa67418f4907ba3caa9f3d3e70332068c77953e79dfa065c78f516981ba45a29f2cefb03223b9a9f1d0d505114f860358aac923f0e2c0058598849b08dc118891e81af093406b4a518b0a164c32144158afa1052522ca45221e2942140d0d505012e6613c8b98a7bf149c2948525162d4f76358910c850311f4140847a88db001c002809c88cf11b423353db8a4e14a42918b24a7b316e41c3438f8b720e3a9eac30505f60a2a8e9c06d00d22aca139c27323a54c4e9ea93d71dbe065498953d7a7aa066c98953d59dd23c7c0c99312a7a73d4477381951df54f4618682ff05154f3e7788f0f03363c129e6c4df09aa137467853cb8b6a40b2519c04900964bda116c22d14652e6686a827b0901291e0568f44946728cc5cc8235148d40ee0fe81f9207508b611c822ca0a3080c82853c98b1215f43634d31886210bc60c4a2f8996137c26a8d30845b08b41198a2e892b150c24a521f801e487a519c22f044e28ca85bc6a9216d4f1e2ca85830d994d3e29f934ea78b0d1c6d653c39bca1f848948402a6af142c9ab8784a783133c077932b1b594d7e34a935e853f0c6414f8218a77f03bc5c953bd8596046a9d4c5bf0d914dee9d4937b18ed4ea634993a8a69b001c9a653bb8cfe1b329dcc007000a027a9dbc1750022160412b53b5802e004404e53b38c7a1acc3a853b1a4221f843a7441188221e929d7c53f21514eb629f847aa75706547a34b21819e2c826edc5532275222690887e12252376c9038888a7531a4463553a7a4221f843a84c21984204ea9d2c2d31dbd4e8e3718104a7430ccc9b0c34926c14e7e124935ea73b0ccc3c0539b8636099a9ccc14104454e5e8ac867b25f14e56224851ea7271b6c22484b6a7231b6c36f924683eb07d414c50f98bce43e29c7c42d01714e36069926ca717138408e538983560c8c17c474b864e1d2a9c3c58922794bfe1618266848f1eb43d882f90fa2091c97f8204a70b43d436752bfa57e47fa9c1c33906314e062de86cca6bf0c949af92faa6ff017c1e8417985ee091c0bc8204a6fb005c00880a0a6f71a5469b425b8686096a94cc4cf253142968528e10a6f30c640b0824726ef0c9406792a7a54e38429bac02f01b5497619292fb214a49729b9c6850896095a320c3390c8233bc84a53718c6e33bc3a8536f84a60aca9b6c44d0d0d4dae00b800900f94da600b807ca6cf0b0c1324803900611f2590c0d31641355619c8d54a6cb07b40da8654a6c70d341738364a6c30b841b247818a7e1e029afc0d522854d7631a874e9c2f0dbc1b981bd1c2d4d6e3c8812a888b1114379463b8a8218ea9acc533236d4d5e3079258a6ab4294095535386661d4a31dc63b0d661d3a9a8c5dd0b314d3e35a874ea69b0014050534b810e4c861a89320a69319ec93a86eaa68f023c70f411982321e8a9a2c3931d014d0e0f4934180620ae299fc23525514cf60679216a66716d40f5525d81aa497298dc5b10d9d4c5629a8e10a603177c91552fb864a14bc06a812ea21f0d1488752f98afa1b22965c03923794a9e3d187dd04c9430e12090c2a4ff16c436451c9849214d40678e112287429413350b78d72166269cc535065a4bec6cb4cef83da07a4645c03123911a9600c800b00f91a7e6588d4d0daa35122b7c6a50ade1a7a044c08902a52e0600280dc958f0a1c01a8284837b006c006807a82a34a9c885408b8f0a0c62044c1bd0696022419b824106ca0b8c15e92bd102a05440408b811cf60544045823517ca2f5c56380d10a5e136498049ed870a036485b48898a7a101c28a8482901b4b2c67784d919f91e863d08dc48c2b0b5c1648c8a8c270aa40a344419b3a1d0c6ca408982a606f4120808888231e3c0e8440b810e4b720bec5b50b620a22044d33301120b7416f8754811302240a94165896a1eba045c23517e102266a7933306b60224186931b037a054498a8b3122864b943d280870f1e446405c8005083a49fc97740899a9e4ccc1af835b00e24c6c15e815117ea0cac98a8d7121320c640d491430f4a1f2c0e6860f25f2)) (q (ReplayFast.packedGroup 6 0x4c44363487387ba36fa350c6631b2a35f42d283170cd219746b88d991202355c350934090df1c642fd46a19afa0c5c284873b0a2e1a848f0827b0906357c6ce844108b234fa350cd7106060c2c6ba836506ae32e218bc30b06220c5c35085b510de43547268b7f1b4221cc716898f0bbe35b43318d951caa367439293a90566395c6ba4e558e761bdc3a185f71aa138b66c483ab1af9263e43790d5062e393435085b50bf61cac89981590e7a1cfc2cc830306161cec334866306ca35c46ba844106ae263a439c3171b0121be350851b0a1221bc8f38c0910e6199c8c1840690e71a8418b886f23ce3934604856906060c2c439872b09e5302628d85091c5921be28d8509181221bc716c40103ca0ffa437c3171812393443786a1006a47842da8173060615a471681dd25aa054a716c317181239342b4886f0d4200d48f0851b06060c2c2848407123a21ca604c86f0d420c5c8c08c0907ea1f9a604ce2d1b0121be35085b510de17ec2ec87e703ca49940ee8c0923c619c2716cd8907623632604c6a10fce49940ee83032682079418b851b0616142428b8e4d09060ffc13d856910e70d940a947e78a3614243f38de50802198c203486f8d420c5c284851710de4b2c7d88e4c90df0c0c28483110a2e1af423f872b050d1f9e18a851b0606142431c84050cd207b2350cd91062e1f9c3508d81076a15a46c646a1862e1f9c18183111b020ed41d78d8d1afa4b2c8f386a108de11c40a98363050d1f9e87d8d888be317c486a46a1a3f237922f8c51b0a1224eca2e84048aef39543338e2c862f4d446c885f1181235f4288837102b2142439f851b062e170487c8da110b235b48f3845121aa0f4c96582591bca06fc9a88d910fce15dc2bc886f1b120ef46c6846f1b3a1be4350887310b61874a37486f8fce15e46048d7d02b2170442c8d6d23ce1144965825926a236448e3885d10ce17cc0cd86a11aea09ec6ce47e782b230246be85c110b235b40ab8a790bc6366428883710a121cfc28d831721f236842e291e700724d446c8886f1b1228e48e38d9510b617f43f386791b3a47ac4598d7508de357c0898d8c90df055c8f3845114f217149658259077a36342378d9d0df219e4350886f0ed217f4a37cd95033224ec6b851c794f2178c6cc90d507a637940df8a3922da3652604c3710e7e0c5428d873d062e14441858509062205648e3885921f216642f1946f00a201346b182bb0446356c6b68da11b320a5c1018c08a8df51bc0ac91c710b20eec1dc8d6d02ae1cf439f83710b32178c6cc85110a12146c18b90f91b4236246c685c50b420d9c1d190cd1ac6121c14b94790be6066c6ba93a91b3a19e436c8879108e17f43338d94a8f335b40cc8d70a38f51bc1dc83bb1b12451e2df85bb0afa16841b3830b06220a348e3803d00a2014c6b18d6d1b1a36546ce8d5b0b9a50646cc85fd040651dc6d094730562451aa3bc1570cf20a5c2bd87c302fd51be6c8935182b216d49a854198cc251ba8a3c73d0bce451a42cc73f0e7a0dc4a0c468d90b21a3430c46118c2200044235427a3ce11c4a1351ed806a47b2a39c73d0e4651ca98fc73d263d51d61d786eea8e31cf439d9470a8e7179c25286e8a3f300e418a830323f14ea639e873b04f61ca49d4547184f64ea2a37c73f062a0c2c2f191fb043219528fcd1f90f6e07b2a36d0e31c0d4d4639f873d06e24d42378c03103ba1bc2a34c3dd06f9462e23786c6a28f12943794e5785261c046594e4d9b1a35f41d68d8097771c4c37e8e4c94f31cfc39e815906de17042cc4a498b46114c1eb837a8b5b16842cf8e56886716b41eb8432845310e432e80811d0e10e4040946d0452292474083b50ad23a12114c439010251b41148e81149342f451ac1991cf108a621c80810cb23a242ce946d0b9608a47388199008239e451a85691d0a1c442fa884f0ffe0e6c8c59147090e39d474582af020d28d621c808128da05245dd8a79046628d2114c439010251b411481991cf208545248bbb014508a621c80810cb23a24a3681f301462eec51a8a85045251a2a36c6611cf5158e2b184a0a8d716f48434817902e1ea46eb546994f2185c6f08a86977710e4040865d0cc239ec74381490ad23a140cc8e79217a3a0411c8235076a2eeaa33c2e32185409e29e90270905519613c9128a8c7034408c8c10a8c318e43385249866e14ec924532b81da43c4161932a991709ec64544b189624892a25d44b10bd517e3718102a8bb07746f2518383ba499243ac5d710e924061ee80271202460aa2dc02d02d1516664b86e319f50ea617d82fd0752462415854579e2e0eb478c54559dee0eb477a54539dc20eb477154519df2064c78d544f8a6e408c23d5407865e501c1b2544d9dd63c840c98efea8971ff41c054498a7a11ea5c0c011170109ae198826aa88f3d4c3a18f56a88b04b440d855aa28314e48a0856a8c930ccc3a845cf8b9e1922a21c2c90235453e2918543229e49b2843c53709c6421a09dc84522ae04eaa20ce1122ae36b2a1fc635269d50f619992bca87717741d04641836208fc320543989ce0532a1bc325025d4ece025820e9a33090c68c4b4b8a662d2a9b6c33927654a16192928484ab09549b6543586261e14307830103d9368e99c8da29bab0ca46ea50b380a242caa19d3e51e19366e2d88d9aa863) (ReplayFast.packedGroup 6 0xae000802b008e17040ac8d951b0224ec9a8818c805700ac20e873f00020dbc39e85c103f643fc53c85df0ce507ee0008a79062e51e418a830b1ae235b46c885d90436366420681fb183506366b88d9110b2068a023c02b008e36446b881a3008e0004307802b083a17041b7873f0e7a43fc3374047800200ac53c85c5062e4d442ec85df008d0296207840d1bcd011e6c08d711b3235b42fe840d03f621a4882402b883a17c4000c02b014a00ac0008d80808b104c6ec4001808a107460481590002011c6ca85bb06fa2164a3c404780020dc4022841d18121cfc18a873d061605647338e5303ca16ec1be8dc710b2166471b83d91c42178c0578e69043607ec5254001808e0dc402283170e7e1cf40ac8d911b3235f42ce85e306ce0f5c2cc85bf1b3a0dfc1cd8d57031a44e4428884f0ff221dc87b8a490dde0dec0008d8d1abe1a342ba84071ada06646b881dd225209e40cd8d74880f178c8ba8053051e42d424384a50db236820c6cd910b9a17246b68da100a6220c0c692f287370f5c2ce8bd90ff61fe442d88510bea15cc2e6861d1ada071402988831ae10dfe37c870d0e1e36846c694731ae9011e02283170bfa36446be859d0b8e0f5c1cd8d71080e355c5ec87f70ff61fe442d882110a2186489c837f1ab6011c6b682090739011e6be836702ae066c3b48d750d16011c6ce4407808a35f41eb841d18120c5c3788d5b0826338a1cdc0450c8a183c20e82250cdd0dfe209839a808b00ac0228d91014b4d446c04045808a362422a8d990cc235c485e81a2808b36242f7837f09524bcc6c4837f08aa12a42e384070b3a0c5c6ba804510a217d438787050e2e36740528d8c808b35f4203859d0c1e0c5c3fc8871008a355c0ee8409225216fc8a382591b3a1c5c22984410add12a62e384070b3a0c5c25488510ff235c40238d7d1b3a01143778d571abe0774a3240478e7a1cec2df91eb008d12a6203859d062e17d437a94710e0e36721bfcd7d1b1211542e384070b3a183c18b89010952355c6458d9d06fe1fe442885f503461bd437c88551b410dfe1b385c7062e1bbc6af864f228e114c1bf8da1033220bc6b644a9844a17bc979445580563602203c02b1b024d442038d90886b42f4a0c4407a17a395c0d1c1991ad9011e9d481a28057011c0158d88808f35f40158c09062e1cfc39e8159080e011c2da85d90b32195c6ca83d71331011e6be843507ae0f640238e6703ca371a023c047080e35f421a83d90e7e1cf42cd845503ca16ec2bb8da521fe103c4e544559afa10d41eb8d94808f35f421a83d707b200ac604831706fa399c6e584090de216fc6f18e6f100a011a21ac4070056302421a84a903ca0df46e384551b4a166e44094788aef36cc0cc8dae895310d40158c090cea11546ad86f11aad11562078d0a886b00ac21a86751b221cfc20385771afa0c5c5ec84a90fee1fe43ff885108a915de10585e50ca9115637a83170e7a115443a84870aee489c5dd45778dea35f42d085cb062e51c42e98d9c886b35f418b84351b2212a62e585a10efd10d60158c0906fa16ec203843508aa35c40cc8d9088ab1bd471087070e2638a4a388e1c886b1cf44de88cc880f3664206831719d90e6e1ed80ab08690df639f873b0b76077c32140478082103c7d74045804e51a2015c6a11b2200ac26180450dea1c346ce85bf131d01166be80450056130c39e873b1aea011c2df91eb034709ec98886ce808f172c0228d750b420c5c02385bb0c9e367434d8d5e808f00ac26185170a1211ec18b873b1b3a114c2208cf2808b1a8401584c3062e146c28482bd0336068c38b92f31afa35b472b8667008a16fc8f584092622357c2038d5708aa0f7467240459afa0af426185090a2e11ec6ce8453022233c46b190bb0e6500ae735802b008e35d418b873b0346395c3a18d0480571a846c88047005616842bb81a31c7900ae023839b10a21fe402283171ca2390473185bf23d637dc015837d0952068c71944a98a36144428485170cce21ca1cdc5cb062e011473185bf131e1bd42fa40459b3a011c0228d75014b066c6b691eb1b42357c254810d1ac5011e6c693a91b3a01146d08d8d27521a8418b87230b5a011c1cd8df8808f394c2d488551c42011c2eb815706d2142439d85170196116437784830fee02943ff859b10ea44142f084871cd21bb4147817f0c8e34f49988d3e90ab1cf4308c5e9054e1baa2d6d3a90b5a172c18b839b1abe35f43089474900b16b42e588048b371cf437486eb090e0a9c43a8e2087371c8c35083170c9e09e42cd857d05ce0aa41538d910b961cf4374848707223b141cd8805900a21542e946118ff221442e9c7070be901166028d8d1afa4ea435080450ba611448f68d9d08b2357a2e9ce6b0b424ea42e98369062e18443278d9d1abe1be434dd1ab0ddd184618b85bb1b3a0dfe2d086790df217d442887f910e20dfc1bd869b0c223652022c6d307220c5c288851709820114700849319f5011618b85d30b4236fc2fa884f0ffe01146b148739cc210244394c059cd635f42d08d750ba61a8418b8705034617d442787ff10c601149798d631cae19846cc9177180a43446ad4e6b8d42364272bcd950cce35c22bbc5a10b3a15da6dfc6d31b7e4ea45dd464f806a193a72ad24b107d36fe37e86f71cd5263e39e873b23d6)))) (q (q (q (ReplayFast.packedGroup 6 0x5242ca80150036157c04f811f2122272c02280a51cba105c6ee4045837a0dc472d80451cb1047e00d8015013e06f41b8811f121226740a788ac823f0dc41b78d85023e35e22b9ce2d1b010dce77294051e1506f62e389f306e60dbc47284390a7215cc2008639037924060c8819f1df923c68178195207923b67c381951f3123962e389f3001a006c03e88ed11ca26f447e806b118923b646289bd085a108c4ce4221887e0344110876691cb16542b485951b7236ec2b2855f212123564d988f1128238944e148c986620b8c96a48bf8986038c26a89a08d37156c41c883b0f561e4445f92850d3623b245fc90521e2255234dd28501a6232499588d4885710ac21784311331171e2e389bd001a006c46288fd00d601f42e388bf0d36195c4de88c5085e0dc41b78f931f1e3e641d789a88d37171c4de88c5085e22fc006801b12b624044728da9269e23f403e896b0d36276c03580d51eed256e2e389bd118a10bc45f800d003623f403e806b12b6252412190a70e1a3e2a4adc36f117e171c4de842f1f1e3e6c30b8a0124b214fc4ed837913511a2e197868a92a308d47b9492589aa1732472c9950ebe27ea468c23502c63e0245fc5c70aaa10ea386c8c5045e25422e3c5910b16160c1b8800d06de171c32e86590cc21954492870d120223444d488bf13f6502c11a88e5128524963a08759120226a44fd88c50b060dc4006836f281608d44a488e5866206c4a33817503d1171e2e38a011352038c472858b10aa195c8998f490e863d32490c7431d7d2446046822b1f492406500875d1329239646284291395237e4fd88d18eb2280243bc5450ab521d600081e890e7000418a8303047a07a226dc23d09b521a629487f690b70cbc3f34859819e09249bb8fd503223f4a42ac36f10aa3d1c1d78f2a90ab0dc41b79061261241b2429cc1101a24b5a428c3390e2618dc9d793c6909f0d548e6481b89aa156c40d8c10905f256c4928dd711a120163bb883f0ab51ffe11a822f12411fee2a2854712211fe6069932a8fef156c40d92848fcf0b8c1b2477f81ea518a399c2c902c609249bb47178a52149447247158f564aba389c3390c6e1d42387c33924511c366aa8e168b8f15042e34705a5f648cc22f470386c63b72378c53f0ddf18dc92c46d98f4a1f2c0b181c88d4318dc71c469b803e003406d468d8e4a1ca478f468b85ba46d2337c32f0cdd0dd61b783750d8614fc241466f84960b74143464184960b7430ec3490561186e46f899900de24b22fac0d1136117c604780b28ba7185c71245cd81a251122e5c0e7028e021c05945c786e60dbc93345ad8b5a105c2068fb88b5b40e42078fbc8b4337840a5459b847a429a2cac0e3135115de2a784b88aeb412481281c71f11136e1a58e4889a3411c1dd903e895314ec2a7856a83f70ebc82040e381c607ec27089fa83f7038c2c585830bf61682071c1fb0e8212a42c1801f001a0dbc26d84d11e5a168433186690cba36a47a98f0d1eaa05d407185a50bfa3b9c75c81c30c3621843b9945b033a098c78e87271ead13460fd837106de12a42c1800d0aea198c33484d11b5205d4393945328ae15dc1d6819d1e0d15de0ce8f088aeb0dc41b785ad0adf0eb41da8f2e89a315bc0fd84db09a212a42c5858306e20054006836f06ea198c6d4874f02ea140ca2984b70aea1c848a694570326515226dc6b50b3507ee2b789f30b16160c0fd85fb0b42136c4fd41fb86e207ec2bb89e909923cec1c989ca8aef0dc4254801b09ba3cec2d086630cba511c7aa8719097a47944e584171d3d07ee25485910b16160c2ca84dd0b4219a4786857703f622fc11a89428aef12a42d086631ea60dbc79689b707ba3a14006801b00f912a625485768b430dc41b793fe8b370dbc1ba93ac89a313444ee84c5139d15be1b783711c9a166c25485a1075a35e42b745ad9e5216a61dd8f3c8b43166c254836f06e239346bf856e8b370dbc1b88e4d1b1615dc2b7c37306ea15ba2bbc37106de3cb479d83ab1e8915d61b88375286115ce29c927c8adf159c2b0851e89530dc41b784a91e520ec479544a9876e0eb479c4455880e3ed2229c23f238911061979466880f01ac90c439b8a8a272a1bfc7a3104e11721becfa31e0d07ee2fd800d147e18e46c58d8d1e1a0df477381fb05723bec310837f032e3c721bfc36f1e5a09ec8f08f5709023ae4a23845913a90df61b88f3b1b1a362c31c8161033a4f9478e818b23e645341538475226219047ac8ed1097a511c24989e0862f17241dd85a10e0646b2151c2a3232107ee0ad8599147e00348df418d9ea23b9c0cf8f0c808f11f491c847e805714ec9a94001800200ac6c4400180024b2c2e0818d04f6011c18b90d5106e1f9c0fd437b8dbe12da18bc00123ce0004965818d0d7a0c5c68141fb8e2a1c447214047831a000496580470d7a07ec13d8e4114f20c5c68187010e2639942ed8e5e831b00040fd818d0b82193c284851708fe479a0c6c37b1b2200046f28a39062a0c0c2e0883703da08940c6437b800207ec53c831726a235d4188830b0bb6177c15985110a2e12dc6b68da11b0236341498489192907ee00092cb06060c44a13802b1b120c5c00092cb04f600e43db873b088234120c6d0d507a6000453c85c51bca06fc18b8e571b3a1d0c2ce85d310a615b2023d1e70001) (ReplayFast.packedGroup 6 0x22dc47486a5019e228c73943c992ce002c00e80db112e04d446d88a90792033c39d815d02be1a9445b88a31b4e052c199831906920d6c0a18970914701a4035893d1aaa26b21e4c325026a1cec0ae815f01aa0f246fa814b06660c641a4835b028625e21e4c1350e76304426b879f0f56052c19981350026006404f899b0a9a43bc87888e1113e228c17083c891c305740af808f23fe3734a1448db8a761ad423f8981204522a644b8135003a002c06d896711c223a406988a911b523869ce814a91b71cec0ae815f1bea052c199831906920d6c0a188d2912f225c47c48cb919601b447048a989ae236a44bc01d0016036c4b3853b064a242c4e788970aa215ac4c088b710a6135c454498193a226024e7c89702920b3c452490b803a002c06d896705a6273c48589818b0a002c35a838b0901242e4e786a5064a1cec0ae815f02b22754034806b121624c44d6812506724bec18c81e70f22052419d82250fda0d644c049d58d4a27524e7c6a5139d27560678e7293a34d3c35a83f309011a96005801900f6355435249cf8a76372421c86352485270e46b92fb130d254e06888ce83ff00ac0a541439396259c47c815d0612057c00e800b1396036c16480cf1be60c6419281210492004c4e189530676056c7ef8df106a6050c4a78fa103fe07e417c83989387270c1a689909387004c00e895382063f5c0768918926b0b0c16389568613002c009801d024a272c06d83090206254c49a890301da358249ac01d00260494184810302b605644e18e1b1c1637fc6f7829704c6392c723871b1269270e0ad8159138609746fe82911c05270e6f682911bd1254e00e8013024a0c24081800b1396036c48388d312a6033c6f78de9022203bc6fa943912e50c26184812502b6004c00e815f1385272e005801d02be056414282830d7a03721e4c15b002600740af834f22360acc84c86e307911a8611f86a09247248c06788ca93870ac49d182b2937b2594167898c857f0afc9cf49b7a5de5084a0f8e9c936701b40358acc93633b3c75b810d1e35233610f88cd043126a68ba8014934315bc794499d843e4ce44784999801e001403e4119823221123f9c0f7058a1b541a287f2932b151c29484dd0fed263e29980d1025a0de43d287a31026209c4b5c3e109fe11724adc44b01f612ea4aac0691856210a4a1d26d128636b23fac47f0fea11ea4a4c3370ea51c1629780d50e09126607784989287209c3d749418bc242a43018810927f06c484f82fb03d124b602690cc923f180c2f18598826302c45468130923b0c4439d830300020a0c36749098a9e467a006c00d123d241600690b691fb003499b48f7801a4e42478c00d252923b6006928691cb00348d748df801a368a46ac00d1b9d233600688cc918b003492348bf801a42ba456c00d1c551b8600686e0910b00349414875801a49e2312c00d0c492156006910890a3003487f482f801a43b2408c00d21d1166600685988043003401047ffa196161c1e847fb8ff63f4420790728ff710342098fca8e2f00bc88f470da3620ad40c346e980021c343748e0c8e1b00040d0819b1c091ba60d081951c39098600086e91c1a38541308dea8dd337ec12f82631be51a6e39e873b0b7a462a30dc19f032238822fac001062a0c0c0f39165029d17360c88d6c8b8f15f437445958886138c23d412d81a204b22c8d3570631162e01c8de5238a46f22b9c16303950e6e78c8f1f07663c6a1bac00d1476000a1b8c00922590dbe662875f1a3906f60de836f1f2e0f5c7c8436f87b60f7483241bda0ee3e741ec9068823f13545f540e3904e2042006c0e3001a054a071c595023e26a42b480e2823f16542b285690abe4244092811e81c70dc41b7857280ff0d2403f404585ba437200ac34b047a427a006c00d008a005412181bd06e20dbc4d480e30e561c34a054045802a090c198804525a906f600a833126c206f42c5834b2539003602289f311be00541218045001a18dca1e864910a20cc4889827b25a9005647e804513e61644a1e8015083a171c9ce88bf07361c5c2ad883b0f220dd494d85cd127d171e0228591287a0ccc2e3804513e6005420e8591287a1c5c2fa88c50ab620ec3c8927125361fdc2e6882f102a24fa2fac39b13e5171e4f984df09aa274446a853f24d1164600a841d008a27cc462859111ee250c2c1c5290b05164602289f3118a005420e852711fa25242c1d271085701a420843758652375c09780cb0bea033c1ba882e82ef0ca4608407f85ba476a00dc885003606740cf81912069006e47881932065005600a836f001a006c03d84031352231402289f308620054a1e88df01c6160c006807f10aa0cbc332872b02ee3c2c9fc8ee480ff01144f98431002a50f446f80e310aa19943958f0b21861ffa00ac04513e610ac43a8f49008a27cc00a85910b06199432189a901c6130c38b800d0666162c0b985fb22664e849ce872b280e0d941a687fb0d35007e0ce8ee4802b007c00a800d003622b42e38241123a01fc8d08ee510aa186c47648ad90ea0dc41b7906f20ce41ec1d78999125a003400d807f223a22b243ac1bd0c1e19ac30781bd0ce200342c181731dca005400f801b048246842c585fb1352038c39594508b8f06f4339414f862a21d2022c5950aca0112052c3b31e5101162ca8569037a)) (q (ReplayFast.packedGroup 6 0x494844490787724c22481c001238122de29b88b691f3138c48448f38aa6256a474c33125e101161a480448b2b14dc2ca468f860e1a3a0a7c303029d239631691a691c3000470948d38002359a465c0011b5522fe13a80de853f0d3c14f417985e605e2458c34f117d21360ef88b0853b0b2c14e483385964a620ecc00103b11a9619590a08d4316bc6cd4273800209ca34bc2bd27ad1a3e18a88e48b23094c343457b8e764e0a1e4cedf03223bca0aec3390d41007600e815c849b08ac048884c803b00741e4814c82bf0c9467b415d82a6007600e89910d4a1cec0ae815f066615ec1ae859081c3240c465401d81c2007419b8833003a0cdc91d83550d4a03840ac88f9128a259c034816305d63e0a00ed23b06aa038439d80bb21321a3c1aa814b06a60d44126801d05d23c12347c73b06aa48ec05d9099230a0d4c1224597889e483a2c2c34f0575038692480e08af705740ac833303ce006a1e4c1250e760f2213bcef7032a3cf2097c31f0a6604ba130c00d13d50466067811881071a5c347857a801b098400684e711c1007616c82c712e9003647089fd01c200344e58335128a038400689cb066a09842a788f9001600646e489b90106294430b806f05ae3e32006c8e101c20b7c15e826111f2003435e827713ae234c47487a3096a4b3c4d2400d857a153c005801d12f2372419e800d137203749f588f3128900362c9858d0b0a165c29b800d0b29240e034806b126123ce0af815922f91e86145872905050afe21f870484c30b5c47080e111f216340ad8013003a165c0af82610da61bcc16f89cb05f60cd415880e7020a27f44f289450f420afc2a489c68f4301a446042bf93ca15446cb879f105a423c15f426191c2038413088f90f420cd44fe80e113ca25e407a921711d3057c0ac80cb01a20a2c35e89d68f432384070826111f227f44bc894511820cf43d090c684c3056c16f8261056d23864fe875b13ed236e0ca8d6c91a748744eb48c78a824d7245bc54f09c615aa450d35b0f2d227e26c946290b31d744fe47e780d204aa30ec42910ed006e3f3801b06960d241a68013003a251430e89188fcf006c1a489788c3b040c076894f0026006404e89111181186e32a8670834711941fd401b928a006c0d1815912ce058c70482351181068e00d83030fce068c2c685850bf5068e00d815b02b2068c71b8e09032a38620d1c15b02b2068c30d8e0e86bf0b547f9401b803618741af89450016006444f807b10b1227e0ac81c7038a3b7242cc15b02b239ec0e18edf032e3dfa30ec15d02be187418c401b8f0a426442c801a91370664774489782c63f7200dc32f06be22840ac815b00360574a2686570436226c44f8163044e3b7242cc78521320cbc42c801d0016036c0ad8159046a248c75581911d5921661af815b02b2200e7828edd03263bc230ec00b0026006403d800287930d34199909886130cc4005815d02b200641218a95280109860ad8013003a057c08291230211050e31c840481c30f242c2800b02ba00742cb815f01c2036c0a186cf0c3a0d8c1b0835d06120c6413089668c3b050c00e800b01c2036c0ad81590c3a258444b88031d623aac0c98eac90070d6c1af88588c3b050c00e800b01c2036c1e4861d06b60d7c40180cf10b3056c0ae815f02b2252c18c8d710b9a37aa401c00b0b0a165c367801d01b623a4479889711c1187600e800b01b6200c47488970c39200e067861d82b605641698edf1fc206447ef4143803a002c07080db02920f240ad801302be24d408288b71006231c48b89130a6a050c42c890705c2187242cc15b058603d442c414386c60d8446d8143120d200e00e8013029224d408284e91182200c1b1836106ba236c0a1830911a624a484c80cf1bed200e00980190292027c00e8935020a13a429b893d26c2254c4818513100615aa4a9c33b06b6050c469897712e614d4a2049038026007449a8105120524f6005801906be0cc446d807b281224a407682c31d9124a64b984cd12dd240e9b0909912f203b46b148038a32200c40f48db82b6057c30e48b7803a004c49a810500322284481896301de027c4ae808f1d1d03864b388db01c20f24005801d12520c6c167814b116e036c4eb8537264a1a2447c89fd239225e2494c8db01c2261c4948935926a139c2a78013003a48b4a2f8908926b163400990ca9253236c0708987088614dc1e4898d064e139c005801d116e036c46b896d08fe033c49a82490d12450c422490b8d12099a46dc8f9029603842a882bf93ae13a446089e50b1a002c00980191b9201f44dc90b5138e2694035934481c30f242c2800b003a165c22886cf01c2225c0a582bf116e236c4b388e18d323afa46dc965137a23cc4ef8325117b131c42942bf8792225c0a588db057e22f434c8966917b0f2444b814b11b625944de88f3117a25dc192921d067a1e443f684f8857f259c4bc82bf11f1236e228895711ae26344e1852f0d321e8c413926d131622dc4b68935119f092492e48b782b6057c1a881010dc60aea454c53709d215aa44bc0d101a6233a1e4c3c90ad2002c00988970b1a139c85a84e90b0a0e3400e80e1115225644a988a2915315a400580130b1a139c85a84e90b0a0e340ac80d311463aac91d81631251228e75a8eb307563ada44bc3c909d2007400580e112c2) (ReplayFast.packedGroup 6 0xdac48d897b0246200487843e586ce0db4291845c827b1514210813c878315144e4413d86d20dac402841881c704f44c980e306da0da44f389a70292246c461854b01de133424b883110120f0421389c887bf08f434540e391860f7c27184c308aa038c20383e5135e0f044038825102e238a1f2c40701c60f7c27184c307ca0f04403880f11d60d9c1b5806b0a660f821f2c0e307be139c26183e5113220a440b88f50f2623ba44cc40701c60f7c26189ce880f038c22a83df09c6130c4cb899f07ca229c4d143e58a56101c1ef84c306ce0db41b58de10056183c344896c81c70f7c271845511322284071842d136a48ec4718933102e48cc0bb40e388aa101c1ef84c306ce0db41b58997134624ac2958de1005601b4307868901c60f92450c3df09c6115444c84c31142229e4be88dc91430f7c27184551132130c216897d11c522664de89ae88ab0f7c27189d907be130c22a897d080e0f7c2738899287a27d244cc455102e20ac3ce83df098622560689328902f14bc1ef84c312e511561ef84e7098604f447788dd08aa0f0440388250f2625c447a479386ce0db44b7445591ba109c4734407827a25fc20388a7084e2612203c3df027a138c4c484c3027a25fc1b3836d11b214bc06883c1137211721efc3df027a264a1efc79307be230c21689a687bf230c3c983d3080e3784307836706d623ec299923b07be205c4a34407880e27fc47d836706d611523c9c7931375202e1e5801c8f27153c6e445cb908a14d489b440792ea23d429989b4827b269c09e84e10b9622d42a887931016101c4dd84391e89202e29b841d0ad51e4e4508793084e230a3c9c5cb080e26ec2b4813d0f261d6c4ff479389c614dc1b38369247618d43a7846f08064184a0d90cc8b9722d42a888a1027a1bd42038895084e226429c84390ad622ec95e863505f60cdc3a7927506d20b641e0880b0f261e7498385cb00ca100c8a290cb1e7122ee3ad899a916b26b448d48a191ce04f4270837f137e22d416c831f080e26ac450875b1389228640a8d5512be24e4067806911424e2a457c54f12c11b0e361909491571a9c3744899935e0dfc471413d827a130c4fc84e913b20dfc47d477580661efa09ec13d080e15446e489ba827b101c09e88ab115e22646e4854f0eea22ea09ec9a7080e243c213813d121a10e46e48f450a9e133448a490f880e26ac4878dc90a9e1dd44e049cf90120f024e5c3a1219a15f4002838a938f0e2c2ca447f8a6e15ac28686b5269e513c904847e8eeb13343ba413d868204f24e1c5e7051904f6047813c880f269c47d88c3085a101a1e0c36706d20f024dec42d133d26e6412880691730e1c9ec85bd0e9d225645c88949257268c91d892a92db0f7c071c0e308b51dd62a5896d0eea29124d6c1352309269618f82cf231a38424cdc8f506fe274a4c8c53b1251263629d856a925324a42b5437f86ce0db41bf48b986ce0db445c837f8a5e03441bf921c931749341ac49878f224a5a4c1c24b2599260640983e492fb14d41b3836d01a20dfc6e84979a46630424b9c36706da25ca203c36706d64ae42998406827b0da41b5854d218204f24bbd43d029525d629a853111c525ce068845c92e30d9c4fc899300561a2461b88fa92df1a44296845a92db0db41b480ef092d25962a9922c89ef0b4c08e4463865e440a230c46109ee118a3aac75512ca1d743af8d5092cb1d544b28ce083af075c139496790b2051a4b2c75919bd258e0d882fd04a207a449180310035253e0d8823f19dd08161a1817b045e08124a0c2c3058e314a49ec04d10f9249e29d8756923f4dec63a8d350d32352a482c02f26d2037247ec3f327b123de31c859a8f9b01b40d5822b0f9a1a92478c22b035646e43f486a491c316bc2fd48d785c64e7406f48d5891a122480648cb9e32065c77b48c5a01a4044244900e9183230406780d31611230656e80d118b1002e005893c9163002c48f48ad80162502452c00b1209221600588fc90eb002c47b4859801623c241ac00b11a920be00588c49023002c45846e9801622b2370c00b0dc1189600588848b33002c43a4593801618922c6c00b10690c26005882e8043002c408401d8016166200dc00b004100668b087528017007400580190612006a130c197033a3b6a0adc10f1d8d05662a790b481c33bac7ad81951dfd004e19b86cc801b153c2738dc8801703840058241003a003400940e181c2002c11f8241114a249c4c188d700d2431c3d2878f03a2109c4be40e180160074120898d10b20982005c00b0486007400cc013001a2642009c85913dd002e122836106ba0d8c0ad8159001628dc84c400b848a002c00c807b06ba0d844b18363129e23042c9858d02b6004c28d80a10caa1ba43328669080a03846d788cb032636d2374c6e911c238841018dde92c71424285909891c3238472281931c4d258622184e30975007600e88c090b321644c844819bca00d601a848092bb347c67b8b3692b745d4a0849598ce6180c33a42ad855a0aac18c49578b82193a4a9c57d0715251636e8253056924f629f86b5269e18bc31187530e5a0bf42fb910d0b3124d629883c70a0124c66e489298aa2052a491c23f212d247629f89198b6216bc3a7491780120014084491383d64b2c201424d88520932488c73d123904b6297812c9213))) (q (q (ReplayFast.packedGroup 6 0x258622484ba92bf095c959494f8886229440283832891018e42a8062928f10c4214842f19c524e6225855312671304498d0bd23f6427a495c4490d0d246e00b844b241d245668083791a75243e1e8858f0b0e1baa486c1b1047e079a47dc82f10e523d634c869116a923ae5548759155518a6541875d155516fe8cd88dd116a187c377853f0a161c4c121863706661cec1a683650c5206c40ae92c7063216fc9dd4629954618a41178c388c5322d430f86ef0a7e090c46e855509da18a478648dd916a187c2aa8aa3029a1c4c353836926da188434086ef0a7e090c31b8d5506660d341b28cef0e4e1ca40da8d1910a223ac56888dd163e1354117903091d723ac6998cad01a2135409682c925ad23ae595806b1a250a8e15188bb0dd2086a3ccc79909ed18ee7cb904b01523f32314ca2f0c52350230fc14b116a054c30f863b0a7610e42a8856b0c6a1d3c95e8337154613bc2398b2b1a4631cc67d80cf084e3ada31dc4390a7615442b5923b0c6a1d3c31d86a70e4a19d433586e90489211e3d184b509ed187e45a81531546187c91d88ea8c3f054c55188b52476211c55188b52476344c46c8b2b25721e943c7861e908f32fc5e08afd1992375c21188ef0f4916160c185848c3f211c6894399859e033c30f42d185a2370c9af879105e60e623c0c3390f0123be3c78e348d030ce431b894f0e2518f6481821c818b1a04062844e8c5718f4315801c91d708e411a8bc091cf17a437948e39332442a34ec69d17bd20762be8174835b06b440e48dd95a205ec57741db83a6076c18c48d991b201b40358ac491b32f540348b109187033c19287e6916b35242f8832106aa020c45a875b1656351c49884c309d234cc16b885291771cf487048b58be22a8c6898b2b257201ac3d2878f0472211e9c78cfa86ff0dfc1c640e381c651da414c0e3108d1da607187688edf038c3b7476b81c61daa304c1b3110917c666c80830c1220a421c814915462cac4188b9117de431c03487a50f1e33ec69184270be122668cc8104912324f4339483184820cc431c81b10b9619c433a81e90ca616d42fd460981062cac4148149154618245c88bef1872023495546098872052419882430c7219c433a85d917221954304883103da261c3d6487180d2134a418cc3921de348a414cd1301062cac5518fb500d61e943c781491722348c04787f7884602ca3f1c60f0f0a16bc19888e9036243ac00a86270bbe48ac00e873d05450da619883688ee3033c0688c688ec714b434c874a8b97110412083310c7206c447b93430ce915e60d5822b0399134e54680b2885708ac0d586a486d701ac21684d7131d0a6e1a981250c720cd40d8823f1c76114c910814f00f21ba4956899c835f034409d41ad811a023c6144083810635120b3c25110b1020e6a4854701063512078c23d06d5020e0418d4909a62a8c2bc8b2b088231cc2938d230a8a1fdc26e8cfa810735240a6808301d3134c6a440838b960cc4551842b069a090c1b29361057a038c293873913c630e45958c73195a04841969285019e08bc1a1817b04921e7c3d287a3242e4ddc3f287df0f8e1f7407880e902ce06b40d7829b034e099c3b885c901051a760b18c628b972a8c61c8b2b17de0934691442b885615e62148d2288570d34595857117de10ac86345718486216a2a3c75d19b1134e3ac8d46890302341a3822f1b610a660bd829888b703b46554407845e08d45ce43c18cd23a1a17cc82f12c507d63d687af05f21f8c0fa43bf8b2619d21bfc009089d0aae2748dc882130aac061810886db0bac15b4109809e04221b5c2e3261905be0b7921109010da6121936086cf0ce46aa838727b216f43a8413d8b7a0e1a071c37f13f2038c1b38645080e0f0447d8529287a26ec1b592590a7e134c09e89c886cf0dfc4fc88fb01c60f04203943d0a520d9c1b6836909be26ec1b5864924b21a2429f89d90a8e116c1218d19105219c42f78809083a0efc4d3436b91f6038c294836706d6183c31b883089a7038c26989d88a8f23ec071852906ce0db44dd89d9128e116c9198dd6880f27fc1bf80e30eb227e21f2c62f0c910f061bf80e313261d7c4fc437f91f6038c29488b506fe27fc39c83c105c625a470880cf0f46172c25a855709ed0f0645a837f07ca27644ff8407069a0f044a3833104860d92203c73911f6038c294891b0a8e172c20380cb019e25a422ac6bd0cdd0f06461837f13fe038c39c88fb0a5204841b6836b218e1e7c1e0876687cb0dfc47d89ff07ca20ac3d48dd087cb0dfc4ff873911f60f9406885ca87cb038c47d855707c90dfe45a939d117627643d188270e820dfc37a88fb01c614a42bc836706da15c43b1889110e2226434e845508b522664ec80e308aa226245dc8b5273a276447d92fb12d236a469785411376375c31b894687cb03441f248b586fe264a453c72f0bf2164400e48a184a636da1bfc0e30eba0dfa44cc0e311f64bec06a87a3104e0f92418c94700de20c46eb437f86fe23ec071852906ce0dac4ff853f269e2054a1f870f0c1e25a44dd8947250a01bc418c9810f490dfe1bf89d8902f4d3c272800b0c5e188c402c6df0db600721bfc0e311f613541bf45cb91f604841b6836b0b95038e07189f090030924162935e8f27154c312814688bb06d40d9920e88ab13544ec440786da) (ReplayFast.packedGroup 6 0x27c61ce918f054a12f23a8c1d904f61d424b1ca9b21de28b2499d321251e28020ebc4f301be075a150d0d51ba607a20ebc9831ffd05d68e6855502ea075c49982a1029a18e443988f700ee0d2c11e81b10662049414d809b0632258c9b14933a33647340eb88e90aa624cc40f86330c6e050404d8331047a0d2c0ba8555128e24c49409235205a27c400a4933869624ca4f8c65903624a346e9896d15dd0a86474834b21d6136c2f2847525ba05320ebca3b13fa075c6aa8175239a0cc42aa80a3024a154c1a6836513e2292431c814f15fa2bfc54a91d925020a8481693cb14960fac66d8b0989e650ca54ad1cd02ea075c4fe8a3b014615542a9833113e218e433691fb2502178454a868b146d2bfe33a867106e647ec9e5928095fb10a42188ceb0eb233a2577d2611a052b7629e838308f928ee8e6817503ae27f431c919b0662154c1a69321028e28ec9b180ff00c601e48f44ad1831248dc2ef866c93eb34746a88fb51669075e2aa81d702990a86261922d2799075e0eb8141239a0cc44fe834d06ca154c3ec89f502ea155452482a1128e10ec33881d906e50a862aa817503ae05042a991cd066227f41a683650fb227d49b1843b0ce619c42d782a127ce17ea0ebd1cd069a154c0a380ff2642061c19889fd02ea4d8c1b287d90aaa10ec4a389b703ae0dca150c6e50dce0a824eac9d5185a023c5a649c993923d1a4fad1cd066227d49a689fd22222b442ec865726c92b460ba89f513fa15544f880a30aa610ec8fd92810bc227aa562cd1f0eb234724fac9f50bb2195c4fe87d9239a0cc432a81b503d207b49a08aa7239a0d348cd4aa7829e0cc48ea836493eb15544fa8555029a05d42aa89fd239a0cc496a82e70fb248dc1a68aa703b2226a553d1cd069a154c0a380ff147605d42aa89fd06624b5417387d9246e053c8ea885502d6226a54ad09d0bc244f2472c06b1f1d094e1a488ba8303060412983750631207e11e81b1066223923ecc785103e0be630787d884a7094c0c182f894f3060426d4a659a1e31c40af8b2693af1a545c542a18542275a531c54514a314a44924a4b8b5e4cca524c39d25d24a02445c58111152806990925f0f250f0e26e83c293cb347c0af8c7e8eaf223c23c875693c71124372859093532bac630806b025a2baa4c3d12f133228020bad1cd066215540ba81b101e208f41a588e926c2053409285530a2e18ac39186db126743ac26d81470ca611d236dc7bd126518ae19881b1047a4d84078834b024a145c2a9862b0db523962cd898703d11b6e2a9834b09b6256c0a3462b8f7a26a425c41758c564734198855502ea1cac12192d482eb18ac27291cd06621554121836925aa0b8c51b85890afa05d491b86730d9f239421d41758afa16242aa89e3087623942f1889b259605d436d940b269a01e43678b6493c719cc33a85e30c724f644f1896d0db7037c4608c1d045e3aba367c0a913c918ae8e683310aaa27f496a86cf26da27f48e6833105c618ac37786370e2614142818cef0d4e1c9c25b81b5003a178c336462b8db618aa367c9fd239a0cc42aa86cf25a927be04689ee947f28fc4edc08d13b528fe5c3809116a128ee00b800926fa1e4a508c4430ce628442f1837a8d9f4734171833113fa4d842aa86cf0bf217dc390814d13b30cc40928553069a276451cc9fb09751b3e1718331146e16242be86cf088628ec21d8a3911c928ee3398a398bc60dec2a9814c946f27ac21d86390cda19542bf81b503da07a403c8174946b4d0c0f64a118cea256443a88a50e59281e78d89e193c23c2a500d369020518ae36f871d0c5527fea288ee48c5718ac3a849fd848647324fdd1df096d27e611e81b1066248c42cd49f79e1a3c140898eae93eb4c840a649a9a3f626a24f9cf051e1a044476349f1828205324f7c08f185d27ae33989590ca927a6390867493cf135426e8cf49137493c480889b1db5279651a8e8693c710bc2188d3125fa324a4f0c1971df1277e7858ef903323d1a2ddc1ed0b76079a4eed0f52635145e28b93730631276e0478c3093b311249b989d7a56600724eac091011a2e0a4e9c327064a2c024e8c249019e4bfa4e7c96f016d27261dd8f2a903714a440d479981a613543cc855a938b110c27291a893832c0c67093f11b2d114e37484528c7b321c64183791901114e11f81b1066a114c0f492a10cda26640b5863c91cb18e4472866d0bee00724dfc505220d1aee35d85f90e6d26f689780849377110c25b8051227526e626f8d1c936b18944cb49af846230c24d5c0d11a1d269e9a693209347496c4b3499fa1aa3b924cdc44309ca4a2a4cbc4e51bb6253e27286df129d264e1c280790805263e8f381ea8d9f16242be86df0d9e1cb24c4ccc100d62bfa4c3c031222125d65328974930b0c8418f8b36922701e4489497592ea2a72031c06300ee006a4c1ca071422033c52f495fa70e257c32a4941930a25044c18c8c91eb23d45c4498592820b641678c4693070b5462149819302314c66e869919a126068928c550d2231424bfc2df130525f626a8aa092f7151454d4975954e1a64531497389aa137c54e49418596250231fc24b057518b631f862d0039018e031801a92cb13944b2497188023574202496f847208bc60b4271800209c24b6cf47120e3caa4b4c431085233b24b3c35312cd)) (q (ReplayFast.packedGroup 6 0x1e943c888131076297c4dc855a94bf149427e854507c6185c69643cf8a4a375c1e787a50f1e38d4537873314bd23be2ad88ef107d2d268cd811f048205742928a4317c62b344b9854514a22fac5258bf9218a508c51b84410f4a1e8c5dc8baf10261f748db874304fd2af6037921494971cec2a981250a7e292c92c8623123528de170936113e30bf496649d98b7216f43244573846a15ca4e8cb030eba2cda4dcc4df1aa246e44ec44fb8c2e13ea4a3c18305cd2436501806f143523c6504806d157910862108ccc830300040c048c985a6449a3e6c16316791de631b92c68b7738446eb8bae89ab06c448694350b760004151411f823e309c8e687790f9a4e74292811f186a135452c82f115b11f3608f8c4115b2047c0ae8ba30c2e38946184779823e309c292811f239a117c0ae8a5913e22e8c56c806d085e0ccc6eb82f10f4a1e4461a8813107614fc2ad90a909fa488a0ddc1bb1c691b3e21784fb80da08d471a87790ae5117e61f87591881047e08f8525082314a458c42f1885e01ac0e7c0d114a204b427e84fb0f4a1e8c409882707c628dc22f411f82ba047c5ee8a91039e4734208939d0a2e343c26a82f08823057408f8bdd1522073c8e689b9128e0bc60d5822b163249c436787a30f22183c413883b24b219242ad853f0d1213ec68789ab08bd047e0e7815d239a047c3e6806d08220bc4281c9d1273a0ccc0408aeb01be140c46442f1a39a073c3e68411023e2cd426f8b1d085e151417844118822047a3e6c517239a073c08f8a19066605740378dd701021e943d187911026209c41d87cd273a2744533898301be23269d38aba8f9b2aa4464855b09fa13ec1f1860f24b2192429f868915420344711411f82ba290c21788f117ee4e7408f87cc91e30574521842f09be1f3656689730f9a08bc9828be28f9b1e340dd87910c1e04b492c853f17d5073e0e78b19039e2a440ae842b97ba093468541cf839e10ac50c8b3711e22c72215c15d1599073e8e691a31692145c3e6815d12e62c443d287cb1712073c126842b1a59073e19481ab02422aac5168a770c2e0d341a187e5039e089442d8a669713057428b897316221e4441d8b51170750543154b518a8a2f8a3e6c15d16a22cdc5668a1915724d2c3e64b5182ba25cc58887a50f1e1f2c5a883291c6a05744b98aab16ab185c9354b5185c2290c5a09321259a021c17e80b5044a4d825a4c15d11d64314577841180da10bc2088dd69623365c6eb8bf8946f183c51b47e59bae01bc61541cf8656185c39c8dd700de1e7c3d28d390fca1f2c0e74b09996a1d646594aff98fa1d6463f4aef966a1d6459b4a958652214a4e8c6b71f6636a41718a9513a12aee0b18f70952b166433286df0e5d292e199873b0aa60d340928443102a14fc85487530a3e188c1e8805f00c24c848fb4a49826a053240bd3df102e4fba51bc6890c91284603693e093e3137c61f49d989be34aa4e9c7591a59182e30583d093a30ccc35b8da90c42216c17183051879267658e90ef157125f64be806b00da2aea4becd53140925ce4d98a1900de290a305c60b06310dee51f837a8eaf00dc3ab43c388620f0a49ac7391269038e02180e292ab2d2474a493993e2063a13fc32513a109c613f827091bb057446e45f18e8217c2231c34908c5228618d89d28d03188434045bf82ba16fa36ec6dd1141175611e930c81c7175407149258996453a3fcc14f23a91b6e1a9899c8d9f0ca44aa462b8a52156a28bc94727f514463ae8d2c8277033c09d4035a1aa00d2281cb2701a62baa1e7c525079d0bc62ad82f100da08ac98243cf80de24920ebc0d118a106ee292878d0f1e203c41f83e309fa156a0bac3cf037505760ae8d55239a075c2aa834b02ea23dc0a6807900ee154c312879312ce23ac11e833106960d943158723127105768e681d7047a0cc40d8817502ba0da4345937111d505760eb91cd0aaa01c411e833106960d940d881750a061444139815c8a2347340eb823d06620d2c1b2850305cd05760ae88ea8a07075c8e6855500e20cc41a581b102ea110428b85030f7a144487193b913f2442c02686cf10ea12f427287f88d9f0d2c11e81b1066221cc0f491ef063114461a5823d0aa61b6c43a881e8a07075c8e6844102ea0cc42aa8071047a0d2c1b281b121d6136c88c8653001e0044002897313f21e4c281851122c60c6436791f503d24cb43fc497386960b8c28b847522ea130439184b8830306c40c046cfa76e446217cc78505f250d20ebc1d723350dee52c8a2d01262a6a0ebd1cd069a090c1bd833106ca0b8c0ba81d70de223aa1bdc175239a075c378855511d6090c198834d06ca154c22184e506f628dc4b9872113750dee27284430b1215f42fb837b1422178c3674973946e432c39084b6919f137454448c989be2aa20ebc555029a05d40eb88c912e64734121868b0aaa01c4198834d12660d944758751161123268e682430aaa23220ebc55503ae05323fcd42512fa28b45508a670ff229da0ebc1750aaa233c4b988eb1aaa4fec21d81d6919f47341218331069a0d949b088cf0bf21c8439585f713b1233e8e6833104864d841b282bd0aaa233c6aa8637087619d2467c175119d24ce92b8932919f2aac53b8aa114ce233c50c496392c6296251dca5501262a5a500ca5521de2a5a4fed2e90979) (q (ReplayFast.packedGroup 6 0x1094544462b95560cb439c88eb0c520b8c19781210f2221146e880cb1542115435e8a77050e0d0c9764205a58a0244214824d0a8a14a410287cf0c56132c26e85bf179d1f3e41f878f139e0d3442d8225016d081604881250aaa1d54862834d0b7e090c31c84cb0d162a9c30e8b09035220e43e782049393213c07492c51536333469687591a5615c45f1884300d21e943c7899792d207422b8c34d0ae1253e2a28b1c8fa7154c35e84e5132e110c4a7872d01fe42fc25b475f8ebe31f22a0c75d18fd07de697854101d107d609180ed03ea04dc0fc81f70fa527063f092050cd903de124817b221e03dc91e480b8806437c1c1880a935326a477649a59e363c7c1dc8f16924b269449249ab85fa434a4d4cf5f032a3c024d2c9c9076e0ef479749a19e8e3d141da8f38924b41447a248fb806e0e2a477c05102090f562db83d50c851de63bc8b3b1a8102f605e910082b73c340ad8eae8d7f001406d453f8a7e1d3c33886bf0d5a1ba244fc42121951f9619487e48f6747ec85f86728f0303b4165889e8eff004400291688ef313342678cfc8ee3100c2028385079a006a103c7b3040d1d4626394628e1f15fc2fd470589c648b2367c5f90dd1135612182f903620d2c19884d504a6238c536829f0ca623ea35bc5f90c6619d2357c6990e09188635785988a2f145c1d04609a7b2439433a45d38b3242a22abd0eb14da155a2ddc1b10696090c19886ef0c6e1c4c2858aa719dd15ee125828a803300ac6f085b7066614ec39d834b047a06c447482f90af600640a4826f119a238c2abd3b913f1145e496842089db26849ff44218bc6104685e821c86df03d40778b5e865708cc56f80d3161d08ce06780d118b9073603481cc84434b44a2140e981d21044210835501d2047c3ae836f1a262c6468f84cb063e08cc6308621102a0884687832b193908ce16792850f46209c2768bdd02c608cc9bb82f3134913b638987810d124e34687442b8c420882210c421233603a428b842b19890bc6178879e885703a42768b19069a15c42208a910856309a276c4cb01d2047c2aa8ac5163220542768d1d135616ec3768c9d01ea1b542ab45bb958a20546878d1d0d16090c5ee82db1529155e80d9007122e021228bc42101d2145a2a3c2d310a5149606784f68a2f2c64265854318c2145c43444fd8f4612d499444df94d601a45d9442f836e006a210c0e9023e344a074c84f01d10cae163877e85e320b484742ef899621a215fcc850726320214ec0f501de2d6a0ddc227261d0466113932681d30464074919b239a06ec1998555023e0afc9d38081273a149414e84cb0a8625cc177842f0ab620ec3c885bb14ca1e6457542ef81be260c5218abb14cd0afe1a6939d0d6e0b8c6d4885b0cca13ac39b429d81020d349ce811f154610bc46c829d1b52216c3338e82853b037c3b88e728377047c45a8543099625cc14e8441057e2c4459b8a19159a185c21781ba857f14943d287910f9620ec2ad842f1556290c52c832b16a90a761788b3714322b3457586170d9d088619b86b71b520b7c1258c3c81d3047c08c80e9057e132c2a1811f01d214942aa89730102108440a84ed1b8236f414e84cb0a861494177879f0f461e44413883b0ab610bc1108aa08843150c265852508420a76566829d14311086265854305e314942dd87911076145c2ad42bf8a4a33645f78b2b1a8e01bc6eb84df15461e943c8842f05e2204c41d8d330ab614fc27e922324b103a686280e90996150c29288eb053b10bc4774119853a046438986890c421e0446e84cb057d0bde34c938c8233047c8cd829d023210842659277160627043148791085e20ec3154271866a04941a882df04964914563828525664ac413886e105ed10862a38cd6823314941b4834d116a15c42a184cb0232286452f8af48233132c210842f155629dc53380f50231108626585430a4a156c210886910760cb48b98a668843132c2a1855b10d220f45258c48853b466c2df829d0e1e14fc38986890aae2c0c66a80d1084224922abc11f0aaa0a74387853f09da28bc38986890c6e0ce40928243069a4b542e982bf8a4a155c2178a6715420afc50c45578a86156c41d87910c1229942ab89a88ba71a2c3bc875103622b44a19429d8a4a047c2aa8755048622d44758543099610bc2ad883910761f7c3c88aef13ea174c345829c94bf10bc2ad883d149712d440b41198586046251bc88512cd279619a8d0c93730b748d9499585da33da43bc0f501de28823b8c77115c6034c58f429986860a62304ca67250a286217bc6091c9d099617b826485330b2414c481781ea510a177cdd7162204b440a8bea853b33dc7da82ed05de0a7465a45d39f6a27922abc0d31249140e07a84fb81de2da2005d34f001618bc31186e0839f1cd415a82b30bee4a7a08fd1cd0a2e047c0e784fb0882318412088171632140c5be8a3702ba32743998bdc8a07265467344fb839e05745ee8d1d0eb2347c8cd8a4b1632343c194881b0a8a342a0e7c517039e47321e7cbc90eba2fe20e7c15d2336047c1208b4912e613ec52585d3146e110428181cf0aae0f3a2e9c525279a073c58e8a190a8a23ba0e7c5251bae073c3c88d21107621da27dc15d12e626e422085d314322cdc27d8aea8ba7375c3d2878f1c6a2a6c2e98aaa937314944758aef1bae) (ReplayFast.packedGroup 6 0x74414c842905de1e6459343cf83a228645508325119e151a1e1c06911a10a669ed8ced086220ec3c8845f163908860e887590a4623ac9e680d309ee12d441e83c283a307442df8299044218a214cc5bf034a09642aa88e900e20a6407480c786d20cc41a5823f036223dc31c853d0b9601e41fa887319de0c64063826d09050a6620588ea83a30a6431489d1079e210c03487a50f1e07442884299834a09641208299116a10645778a1909ca25ac0b78ee71dba137411a8ac08833106494287a50f221e3c41d842516a225a45c14425883201a44cb441992f6233c35441d1885207421e1c61d10350a660d282990816109458584cb0a862cdc29389ed0ab620fc4048839105a206458e848704820e4c1e185170bde121432286510ca6106445284ff092a125c36980f50e5e0b8457a4485848209643368acd12d6274c3f09024884b25a4177440b95de2bf4177429994321094177424d99ce33b48dc8d048443274417784290a2106960d291cc837706ec3d241a581d20a6456c919b287a088445a82990b7e0934364943d069a09644b582d3045e102c4998af504920d0c0bd81a51ad213243e2440b82020b8424292031dbd0a668cd943d044222d42df86c908164a143d187dd0f4a1f2c14c440ba50a0d3406787a3096a1e943c782d3045e13dc08a855901ce102c05b422194ae2b641268a57099627241b4822115e9272652b86c9159a08aca1e8b370a4e272214ccc411746033c03482991399132659b8a951599117e93892fb17d510c62a184310992156a126d43d0d922bbc22f8a570b7e4314126881a94af4a143d184b5019e132c27b47d38fa62aa2434d43d02a51b26467897b14321aa64348425884a2a2233bc67714ad170e047808d185915ce0f481eb0b8606cc01983f500f9088612480f504410bbe2a182ee85331d0c2b9422184420a6226fc4df0d9113e611f909e859b0c6c16684f88adf2b748c386a90add2736191816305a609a207bcab701ee2bca160c2fd139903de16080f6952b1ce49c440f7868e03da535c1631559075e35781d68dab337c36a8c908a83150462b46af819e034c57d443f887e1aba525c2ff24f52766565816315d125ae5258acc9237305c1a18c90827f331c65e8c87199e0f1c09f47718a7a1dc223fd43f08fd14b629792f483b700040ed42f78a5a0bda3f1c6570fc520369e6880c8a530ccc86142578a522ff2063c0c704ad0a8e1a782a28f33148c3cc42d1863e0b42478c127123511fe274847e904b50f44ec83868d9323c457645b78b6e1b22132c19f1e8d072613281c8901f203c412896a94cb342c0478a9094bf058c5ab4a3180de28c2525c16315d50c3e564830e884b109454d4a2f92e62a42508d01920f2122c83849ed943210a458e49d3846a28624e7c377235125fe347860c90cf00cc95a484f9422474c59c481d88ca0fe23c9c04926751d769f985fa89bf01ac26f45a999aa1d7469f40d781ae466a2b7c6e90e19035e2aa815301ae096422085288a23144466644eda7fe13b42b785a88d8b3d6476884931e751ac65238f0c88cf141491f442f8e4a0a221fbc21d04321764347426fa7e64a4206bc2590a52155406b826f102a1d5412084cb01d223ac3458aef05362c248628867102d09be07482590a52155414d92c512fe1d520aec42f223103960dc821e81b3405c249906a81af473440e91cd04b214a4120832f06a604942aa8553023e057429e90c30d161e4c04d814101ae216406c884f070a42c436286b104de09ec3749155007600740728673217e40b494040e584820d4c09283eb07ee119c072831525b11e4e29e855306a6049496e80ff22320c540db8cdb0f2603641c290b10d8a1ac413d86e9007608741f591510ce505768e6811f287a0964294815d12ff0cbc86182bd218a2bbc3ac93cd1529257e6cb942b1481237678480a91d01219e906884290bb16942fe944b0c31213e22189ec8de716042be86f2903b1a8c45a481b93a634aa3accd3f0eb234f23ced1571ba11da68ee801c8e1b19c433986858bee164a33bc093011a2a62320c6550bb219d2315cb3f00d228aa294c0832335081638686408107081433b8c0101d250f422f943d0aaa15c431580830d0a295c56b8ba10a52132c42187911076187461746858aaa50f404185710a4e2b6452c8ba30996210c3c8883b0c3a30c2315d43d0c5630d46208ad914b230c419685450852206a33bc205109e305a280c58925f1095e3428256840b1404102884f15fe1a8c62b45ff8d222b82280c84f040a315c351884f040a315c2ff824306d20d34074863915a22374198836502ba04946338a67012208bc280924f0cda2d949be934d103a257a280c63907a606fc2fc87270e4217dc3958a3507420c340da801d0cee44349ed85008d4750f407445ff840a319c5338baf049a2baa178c2f11821175e06c91b28a03132c2a18e31209e40c4717904520a6055c2eb87430b4615b442b885d0ed2219c2ff86a3087e14043b3879d1072187440b8ca28fa71b5453b4205840a1f4c19780e9257a0d3450c8b3715de149c171885b044a25fc45a89c989962c7421480911caa18724bfc97f12664b6c57a47d3909e081458147cf8daa3292315c553024a1f4c39f83cb19b508164e480e9040a4b1447586290ae215142948a43035618ac41d88cf0ab6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a2438987330f312686392866a87c30f1c21183e092db26844b68a0f1e752a2e86490ca8d3b1a744f8c0ef01ea2d821b7c9f106de326234acb330d2a2c922e3c5810b8d0c8e169832292571404898432385b620220e4c92b04aa0412069c0d3098e13da099c323039204ca036c06d128601bc314406d80da01a43414199837e066451741f1837e2a2c0f8806916092a965f3816318d92a66739810f1ce9271e54689c6952b19a439646af9a06136467a41d783ae1abc56d4a8d8b2a00dc8434a7d94fa3fd47fe83bb1ff52a2e4d981f094fb29f480183ad1ff129f61da8a7c950f144465c41fba09a07ec8224a7d875e3fda53cc6cb01be260c4ba8ff294e33b9c76f81111d8529a679d8f1902223b32531c6151e323c741d68f1694c31f8401d4a5781a22062529ccbd00d62bea528c54f09ce263251ec0df05d63fc251bc10716ba0dd251ac50f0ad5284e7508e93032a3a42507c96d07663d42506cee527563be24b6c9a1077a0ec479e436d8c7e0db22bdc3350af5241e145824b05d102f623880bc91ab3b8c0d08f3c88bb235482d41ef85f607ba052c45d12da241c05245d7866a05ac2eb4a0b9d663adc1dc8eba940b0b5c16d82c9191927c61b780ed16ed279e16b82c919050a0e14187a105d1249e2de892688bb25b479783ab1e790c4e189845c855b0ab492849d18afa4fd24e4c443020644bc85c88f108fa15fc1c5498f899a40521ccc31f0731252e19e90a2929314ec4a4490f8d7a421a36ac6d519b1237e257890f0a3d211e9ec898e8faf033c42388448d23133c99145bf8d261a445d4450b8482142a289c08905dd142e12189c9044a274404482570646058c2df8069019e0b4c09581c98f4a1e8c3e587dd03911326067935513cd115e05c8a8d0255081e1a3808d040e45fa1ffced51e42043475e43759d923b440898ea885f3132422b419992e601a458c416d887219d2078c24106020d2c1b282410f0a183c189812706020d2c4f882f9286a07a403c837511be0124025804d12960f7c078816d19161e14307819907ea19d428985190bb21f5c37484b90dda4a4a0ccc7850c1e147428583ff0cba06624f8c129024a027c120941b0049252e4a589f1000a0dd2001c00306ea1f5618983010f0a183c3ea49f192960ae40cccd8f1ad606646b749ef9f5a0d8c7d549ed8662090c95d49e78492033c9b349d78b6616e433a496190ea258441741af8a9603bc0d7408381062c823bcc0830ef1247e041891e8867020c219461581061852360c0830d81208e041882293a7020c53849d18106294a4e4c083173d265e0418d1692f7020c59749698106341a4a7c0831a29250e0418a8a8ec3020c3b0476581061d9247bc083180d23d60418af091d7020c62248d18106326a467c083195d22ee0418cb090b3020c6534843810630ca41fc0831a6d20f60418bec9077020c6a1483981062eaa416c08318bd206e0418a609033020c6354809810631d23f3c08318ed1f160418c788f33020c51e475f81062ed23acc08317e51b4e0418be08d93020c5eb46a981062f92351c08317e11a7e0418b308d07020c589468181062b9233bc083165918a60418a12886f020c21b461d8106349a2e5c083193d16fe0418ad28b53020c61d4583810631922adc0831a4915660418d4e8aaf020c6a6455581062fd22a3c3290fcd1516580806b1985150e2a0852728d9150604c88848a4f04040a545258eb62cd2291c5251416148c50645258a4a2c142138b0c8a4b10b42118b068a2314446814523885a107c50745118eb634120c0c60f0c661e140c044ff8972467425d44998932250c37d93c089f347c474144eb8e7a1cfc00e44e585ae0b2453444dd863e463490e44cb85f646ea264c4c916a61a445ab44c98d26275a262c3f523e110461468410892f020c5e1823514f912560418cfe890b3c6c0568e968907195c51a445fa26a007222bc8f51729106620c8c7e827f32dc663808f027d10c65438a99153e2a3c1bc84c50726418a214c70720fd10961c9905a88331d6c63e408981060222205c75b1a790f3e041869e85df020c5524167810634a203bc873024a0d3c0d883310b360c6403c807704a2216453c801a823f0d4c4428183203a059c15d40c9823e22140648966830306c41a788bb0dd208fc0d8834f117613e40c18181105e07a214cc2d5271507de8778d2c81af28ac06b8b4e83a327bc33b411f84a228da074c1b1047a155a06bc091011a2e12063d1572629024e50780931409020e06b841901d2074408f80c708160f3c0fb80830d021094034943f05de31c42148a6283ef468c14c41d1879e031c2aa845703ee0742212c11f175d106608f8aea88171d7c62b43cf818e047c06b854082cb059499140c78d46035c08f8aff03a203a48d18299024a020c57582ef085215141e78baf11d223dc063806514a231c21e7c11f05de0744214858315d50bbe08f8c668533047c5ac41d1823e299a0d2c0cf01a62c9a08fd1cd0d46047c28881d1023e16a431484290a8a1e6208fc1d1079e069445a85bf023e096406f829912d6253c59380d30f323aac20e93c285334f6c22f87a3096a279c292422185c24d844f8814c834b155411081a506960a640a68125048206c41b48331090e074412c84eb01d218e44398a350cda33bc18c872d0d064b0a14cc543079e) (ReplayFast.packedGroup 6 0x47e334822d13ed032610f8741001602d492480c909d2073c0a481ff023e088c0fd84e48447037c75889a51181047e3a0800b016a073c91d821f010203240ff924909d2037c1118a610a7605240f885f70e4a1c7c33285990ea6095417f86db045a047c0fd8f0484471d0400580b503e226848bc421f83e218d410f866a83ff1d0400580b509d207c40ff41cf8e82002c05a80c909d2073c412814a83ff0e1c9ec931722f1073e0a58741001602d406484e914a248ec9248de1005650f43f08725030602948c493128307037c040810716ba23040398f6e81931d0400580b514a248ec924853b0ad61544083897708fe060c6f087e101be03220c1c00b0e82264405a40c994e226c41ba836f0d3a108c43b8aa281870b24621409583060912005c1cf001610ac06f80c90c5e188c0e782a30c6a18dc04a800b0dc210ac111877d01021cd427393d903fe4e841ae856901860294082c073118239ca061c39d056e0acc02880c30209088e04a82230482052a111c09504450a8e04a80c90cca088e9d0814a812b073c005853b019218bc31186e10c6e18d421581f10aa20d4406f8081012a198c2fb866521ca15ac2cc8a610e4a1cac12a936f128a1d4c94f82ff0db5025606481cf0856002c06f81490c6e07c43f08095045a091433988fd1d5e2304a05839d249d047e06f898306d5025615881cf019218d431b80810856002c06f862f0c461b840f880950ce623f4530811f0ad21cb208fc095024a032431786230dc207c439d86a70e9a166415181b7023d0256064842b0c6e1f840e786350102002c06f83510aa214ec31786230dc207c4333856b012a4f6401d8223054a08240a3422385fe0d444d5854104450dae040822d048a28bc7b942b1839e032431a86370856002c0a4862f0c461b8439a84e703ff4f64397873501be1f840ff89831d623aac0d08eba83ff07ec04093130d1a39f48c4940f00e507ee16b82d318962b6c626836b18a1073e06486370c6a10ac0a9939d27420b8433287e105de01b404081fe8193032491d85a0819307c4064943d043e19ac21c81528193073c06490a90a761342064c0c90d022064359801d0dc207c404081fb269e10ac17e82fb05fe0ccc06f82b116de09140c1822313560e1c01d85428563204412240c9819214ec177806d0afe073c040934f0856054c0b882e103ff037c04181ff1ef5032692c815303e242a492c81cf0cd607ec9a7842b0afe0e1c17f860d0a1e14540ba81710ad20322119c2d314b903261228081046622fc0a5803b019108ce12282ff05f60bf439a8233041247941584233844642ec11941cf8d0207ec0f885f90cd217dc00e81cf048a054c347853b22f218343928a34839f17e42fb8681003a07ec0f892590c9209041ae82e10a0e1c9438c81cf061a1832340c6a70dba14143a741fba74207ec0a9421f8bee17e40f888c7257a1a9c17f876883f707c433685f70bf214ec8bc90a90d4e1c9c392871905fa0bec17f801d056a073c10f817523c907c63a081f1016a07ec32f882c83f71d040f880b503f616861b4815283f707c40fd886909a31d0405a842b269e020c06f82ef010201b47bd81530c920b8490881ff9eea06847b841fb8e8207c405a865b1059020e0418a570d0107c62d0863509a207c40fd853b14a248ec924847f234a25b40ff874d115a1cd44c888d70e3507fe29d856b0aa207fa2d0c53b1bc207c40fd892889a307c429d81fb0ad6154432b85a083f707ec32b872522f107ee27481f114a248ec92481fb118e037c8d284d10e372304378c073010239ca268c4e903f6231c8bc93d903e202920fdc7a703f6196c6f0923b048907ee0f886a70d661ca44ac8851279d07c63a081f1016a15a432c874103e202d421c923b045201cc29d90a905f64d3c40d86b3070e37843d38da90cba19840fd91a523f6465c2a780510467051c0a541fb83f6037c53e8983136608cc55f41f190361a9c35987a70cb24d3c32e86610e764e84455853b087248ec8548229070e0bf417d830100e607c4268822d03f51346273871a83e346948fd9321029501ce0f8807283f71bc426881fa8e37157438d872905660ad4428860710d922ae330882da742054a40dc659103319248bc81528f4f1acc455400b89d2002a3ccc23515991d8e8f3903a8eab23e44dd919681cb0f4430380e48e670e2ca3583888e271534676433d867a325a2c6c7bf0b7a163423483cb07151bc61c881fb075a0ed4821420584960d24102462985de02243e2869f117602d429a86930da5172e0b181328b770cbc4dc4583a5f61e9c3b144c998fa34f434c8d508817102c69d4497816a1d043aa4319852e3e9a05ac0b502a50186030831884af08e424b406d936601b436440b58ab2144c05a412d89b2214a05ac4c90b9618a434f86ef0a421c4c34485bb0de250f4369882d1032095c035812d0b061e9421180910f1e08bc05a46d3a14a09fa2e5c4c9287a16ec31488d111d623d447b815f00d61e943c785cb045e4c12264c69f287a18a426488d111d61d7c0af87a50f1e38fc2e544c98c5250f426488390d92057c4d985330f4a1e8c40987dd04fe1a24324860f236e1b4a264d43d0c5213244168dd70f4a1e3c71f858289930ca4a1e806d02c61322314d43d13a6250c40d862904920b0c06783250a6650dc3d187dd04ce)) (q (ReplayFast.packedGroup 6 0x2c2c67a86af112901fe03f81cf023e1e94409879f0f5612540978b7318b622dc21c8a89030633b41268c9721de2f3c1ef8c1c80ff33d403f8d031616136406884fc839f052424a407f80fe121c097407f80fe073c24a407f8f3e1eac45a807f0446325a03fc49509ce0b843718735039a1a2c022807f0bbe090494f41cd823e316a0c1d30b19d9047e58583250f461f7424a8183039a07c4097854f0292138c2218dc9019e07fc681869305aa2a24673826705e6047c5b941ff85c21b8c51c873483e304bc12c80df092a23040c181f106d2003437841f1892a052412c80df11822c2c0e685350e820c943d4888d0f46209c3ee879f0f56340c365869319ea2dcc357874b186e0b54802856924ba09a4544900105e647fc21941cd892a2c2c19287a30fba3414015923b00161a2468182d5019e09a40b18bce830707340c181cd192e0924585832504b21e8c3ee84951a060b1440081ff118207c467941ff9a06073464b849504b21e8c3ee84b50f3e1f7c58585370462033c13f88330d1200ac67c854f09c616542219087151a271c2d987f50972036c2bf81ff263e23c2118d43d0872052445b8b710fe633e20e6cc970f461f7458581cd1a061a4c13f41cd839a325c24a879f0f5605241188ce316d64c2c5424231801a04ba0e6cb0b192e1e8c3ee827f0e8612543d288130f3e1eac0a481cd04471c4c87841cd9616288c5b6818580d64d620a1d36b26e904160a18185020a125460e8a89067e08c4585851124762f3c96280690732316a0c2c495025e153c2738dc90287339c5448105183a08c458592b900d61e943c7930519d904164d68b0b039a341424a812f030a2a243ad8d0309ce0b5c86387910fda1e943e58237092a04bc2a781bf020a0bd43528142839b12545b98185151208dc29d8b0b0016340c16c81cd18b60cdc854860f04464b1467342239baa0bd43f241cd80d208dc097831d092a033c1cc82d102560cf467a87a5264222dc3c78d64830b06145b98ced092a04bc2a78355179e48ec54384e71b92339c6828321090e048c544808f256e15341e384230f621eac3da81cd0eee1fac20d8391096e252ca2c418595122f3c58584950aa204941aa812f04462a1c68284e70a6a37246768ce7257201ac3d287a310261f748db860f0e86095462d827f030a325c4cd8cf484ab38ec7d98452830b034467392b90f221fb43d187dd063e0b3c0c24223a476125210fc63902d907fe0ff87090dee10a20ffc1ff21061bfc83e41ff8dfa1c4484041fb8e62277439a412f825e2c2a0e6c495087a143449a81439b92339a097c12f0286060e0058d04828704bc67d8495065a050c65c818318b60cbc171814916e603bc0e6824b022e33d427486bd0e6e0da41374117898e034408b8c10839b325c08382c91d91060e24a93150f3e1eac0a48b7303062a220a1c32d025e33ec24a8a890286316c06782cf262a1e7c3d287a30f221eac40987dd104e1fb452282f716e633d42a882ab19da339c03593590e86061613382f30599050e196814319ea30443cf87a50f461e443d587cb104e1fb4522852d16e61a243a18185192e09c45e7823700d239b20c2c0f5058e1d420a1c5350e72048424a853709d2050c67685510a920aac6738fb500d60f1c3cf87a50ece204c21e89cf07c104be0c28cb90a2233ec6818b0b030a32e40fd831f039a04bc0958ce71aaa2a240348bce839b07fc62d81fb092a14ec18f82d90f4a1e8c3c887cb0fba1fb4544821f05ea0bcc9cd86890e9e1d4c3078339179e08dc0e6421f892a371491d8bce83ff07ec24a853b063e0cdc40a875319ea1a2429792e1182107ee06780d119ea205462d41f1921600aa0c2c495030a073e0a48b72830b2a2467d8d03099e03bc99187950f56060e9a38cec82872dcc0c1831f068212540058d05023e339c29c8dc90a1e33b495b87ad0f22365c863806502862f3a0c1c31f0682125421c8ce7023f4afc67641059b8a2f3a081c387071a219c6e440f78a0a408a064cad701ee2ba2045c3a10b12161c082405d909e2434512400b8e82002c05a853b0192073c01587291bc21a9c2cc923b287a020438e87270c46183c46b939d0666052492481f10e76209453081830a9e23c41ad91f502060d8c02e808a820717b408f839f0205017649c805d030a05720c1c1070306047c8ba84ec839f03243a0800b016a4924172417593662c3c0348bd2823f037c08f81751d723aec1dd8eb282eb02044c181751df63d647428ed1052e137a0bac10f1da63b2c18b8ed8823f020406f88c100e62a647bc4105a19a003c00885968193032408f8741001602d40e7810503f615a40ba41fb8e82002c05a853b03e2198c2fb866921520bec52541758192047c0e781050e82002c05a924901be10e491d80810a7607c458a87370e6a1acc1c381fb21520bf4908803b0ac2052c0ff880502ea18944d141ff91ce4c4a0fdc0c90e6a2c5433385990bd24f3a0e7c0c9023e1d0400580b5087248ec9248de1029200ac412862f0c46198c353801d0ad21cd436f922509da060a08fc741001602d435a84e9269e198c39b41058e82002c05a80c92476492406f8569023e04140648741001602d42b4923b03e21cd458a86df0b320914336410581921d0400580b52492037c2b484392476020408f87350de648941c384ed0209) (ReplayFast.packedGroup 6 0xac478d4293a276110c4fd4291852a0a4c7d482911f910a4e1498318852b0a547df439989ae0062009d0a900261d3a1c9c61f24b222d21bcc60b0a3d064e74b8e9103263a4a1bac019085a135c7a2436f8a56203a1b5c32f04de16c42fd86651bc2274217ac03f0295056625684b307f1044608882f480a717ac0298158868302b4747411182220dd219fc19917b90cf605291fb0ce50ce62498ec8864308d411c8bbc862f275451d8a28859b0b3458142f586ea3c740878eb085e73d1475b810f1d9d0b462f585df014907360e68018859f249400c42cd81a23352163c3731166281a088c10d02223ae2162c019141621f445142b19e8a044476742a3911e249c1c5429f800243548f383e719b50a661c9801884e3095c19280cf00da04ac3d187dd01020b4c4e68e7d05c209c4351427f84ae0c94067812b0f4612d411a84f70e121a8a0f4c257019e01b40f4427184ae033c0f4c32503d204aa129c2350eb1057e0af80770299057e1b4855704ae033c0af931503d31e8c25a81e882bf50f42ac407784ae033c0af94370f4612d403b81e9853200620afc5210a6a14cc377899680ef0da403b8257129e16a40af87a50f1e08bc8e8855a8303053c9bc81e880ef04941b4824306620d2412b80cf011206c4129832300ee09c404cc1b10c66060404c88cc84e306c4198859b10e607a440f936b00620a7c06d8eb080ef18e403b4267884e006212bc0890f89093600c80b9084e033c2a387a3096a0a642ad800b0c3a14d416985ca84472b3441c87d70eb107c61a990c91516145c14692d283bf033c0688ba883b71f4c55141cf834a10620aec63102ba164a01fc03f003107163768f2704721b520aec4eb272900fe01f815d02920ba20e1c575038a3e140e18f94838b07040e2902a82cf3b8c0e08e8082bb0bbc01f808905cd051670880cf25ad00fe01f8145029228120a2c2ef011218a446782c3101103ee40684f30d96037c48f8083200900fe0b380fb007e026c0a08145039e052429c81f104463c140ef856b04621cec31a92c50e9e14fc0ed934902ba13ba118caab15521d6c541422381361eca0f8c7b30399077e04d8d751e3602bc73e81db039a42fc4d241db8132026c1a9812500660fec98e801b1262112c223844d073616cc1bf41cf839e1bb41e78f26839f00fc04d80fb02ce05140ed81cf073605042d985fb0bb64a020e7c09b039d076e0e681cfa17e42f49e741678872107401f8087016a0bbc24b808911d21f142aa86290cee21c498a40fb807e03ec04d90bf04820ba45028209047e125c21c89a51bca4c4a07dc0fb0aa609041748a05007e125c21c8dc9039a0e6c45b81410cca16cc1c68b7f0066057623384c081f7090407d8439092d03ee11f8241007e026c8668a0505d21bb430f820d07a607cc0e6839b1bca19942d98f231e4217ec76f85fd0b8a169c24b85511b9213bc2378f250e86186442b88630c96173c212403f807e03ec0a4943d048222d428b83cf0dda059c27883930ef241d207dca05007e057430f82e901f5057601f815d0a2e0ba40bb843909e23c14531825707ea0fcc0d3c58b03d5057601f861f06a608fc50282e901f6133474b8f1d09e2154421c81471e36487c48b807b039d03ee01f86ed0fa63c9a01fc0fb04820ba4502815d05de10e41a9855325ba03fc09281f31d2e3c6c01f8a97081e104c78c928d1e4500fe78d822501ce0f4c98385f303be1e6c78f8e7d0f8e197c8ef8057034e3c8c78c803f081a208a0aec35301f60904174855325ba039c092815d0872076c78d82e9084e10e469581df9aea17cc2708f1f1e3a477c24f83fb0399076e21c92e2839f02ac73e41cd9e3649bc78b415d816a144c3148677119e2024161933c81f703ec17482e70292144a07dc35325ba4cd40d882ff01f610e4177808906463c14861825681f70d4c96e933503620bfc18680fb01fe057444f81cd02924af40ed894102ee073a0edd2bd03b602943ae88b713a1076e6f2903a839f29e447c9397151907361778089064605de2428f04825f25b400c412993ae0e3202fc1250a3e017c0a340a5814a0062093c4ed0031047e1bc8018820b00646018c89057e041c28b829d131d00660828019197101fe23289be80e718e421c9140803312540a48a89092a047c91d8b0b00fe2dcc24a811f1bc2183c00c8bcf065201a4938857909ea1c543e44019823e01cc03f8b0b024e23042a380191aaa2f3497d8ba6824f047c0398b0b024e00640678c5a803301fc24a8b0b1696151c60c80191795049e08f812f092a378439d854f116e0fa49ab8cda823f047c0398c5a823f2c2c03f93151a0901ce039807f1616047c5448cf501a205dc5a58bcf1aaa339a08fc073161601fc6828dd119e901ce0e68495023e1a2c16e824b069214dc03f8b0b108a365c06580650b76073c03990d50bae076c0ef81290a32049c6c9801b08fa28cc2b4893704762a120e7c495025e153c2718dc8823f2c2c03f811f019621140e6c8151a09047e5b98c97092a073440a88b5221e1ebc25a811f192e340c2678816839b125484386bd09c614dc221847d210e153c0e791590bce073491641cf89c614dc221847d0a9e22bc0e6d12f1b921cca0c1c4e30a9e42743aa411f8a6e1af4171845509d24c9451b407f892a01fc29d87a3096a073469788151a06))) (q (q (ReplayFast.packedGroup 6 0x90c12088b70d96028c09886931d4a02340478163173504c602f80b108720524120943d0192028c12c88b70d960354264842b1d49046608c80b100be10e41218259278603540648241026210ac748413180be052409841198162017c121813881ab048c19380c90162090c02f8149287a09041b180d502f22d3459e8119156905e612180b1287a017c0a480c902460d8c06a8139887209649e182d51dbd035621c87cd0d2629ac12c8139116a22dc3658b8d01be03541af4139899e1f5a091c0b10486017c21c825927860524a1e8241044a048c59f82d314be028c06b89ee8247096406480b10486017c21c93c3029250f412080a301ae048c45a88b70d96037c7488ea504c63a32091c0ef1c3e1ebc25a81790d222cca064c241048602c4a1e805f029210e409180c904b24f0c0dd8139188106ee12c8ab7167e18ac5b380cf02c60b4c1708fd910963e0a09cc241048602c4a1e805f0872048c00688b504b24f0c11280ef278a02343d784b502f22b344ec813905a621044f74179819e0b4c08a4133966e230c5fc40c98162017c0a4800d0872048ca1e824304b24f0c120828f020e22d40998259019104ce16180f5019e04cc2a58345184104ce09c8b3e824705e40dd81330162017c0a4800d0246041ca1e88b5040e03d4058824300be10e412c93c30271081e193816302322ac20bcc1bb0162017c0a4800d0872048c083943d116a090c0bc41338162017c0a4800d0246041c0dd8133016250f445a824300be10e40bcc259278603bc09cc16305a60d8c80441338162017c0a4800d0872048c08381bb287a22d41218259278609045a1816301ea3b0a091c1bb00be05241208225024604e4557816305a6033c29a8069026504e60dd805f024605e429a92710f3e1eac058943d001a22d42a58149048203bc1bd813882f3090456c412380be0b841a481bb064e1ce4058943d001a22d421c8241044a06ac14a8123068e02346d682070f5a1ec4123864527121f4441a866b02f21c6442092de852b017c17081bb0162090c21c825927860524112829514d64e9214ac1ab064e14d403486d9285506ee058943d00be003445a8243159a111c3eb413b8a960d1c077813b159904c612080a280bf06ec12b8259026202c4a1e82430482058c566822305a64cf40738295076e037c29e83631aea05341ae8447107a110c96e855300be028214ac243159a095c09882d3267a039c12c80b1287a088c2618363022106ee12b82590162090c0dd93c3052904660348119254a431a14ac257044a1c0c9d241bb84ae096409880b10486199c1b193a511124844903808312423af2098c243016250f43ac850b12f601a40dd40b1848602c4040813106c626cc12b82d31cf904c612180b1136602040988de51cfe09041b18e7d052a19a42b48e8707763a1214ace7f1d060f5c74486651d0e02940cd839d1cf104c60988243016226cc0408e76850f10b47414131848602c44d9808106c610b473e8e8303420f02058c243050e04c414a80b1109e1534133848081630a5409882410146090c040828701220894058878b06c61eac7b590ef05b62acc5bc92e500162dea14ac243050e052414a4131850e090c112896917a22c341948069026205245ba42958d9201b434181bb8652095c06781630376151a143c241184d09ae1948131811a02c4098878b09ea1c520f6c2b11e3905ae1588f5280e70b8c121885b060a4ac422083310a2601cc27485650ad21d8c0b581ed04d619cc14386ab11620292143c2e30662144c274876309ce15a4143872f1702178485a80a484d71c9438f85f7050e2b1c41780c1252507b618284cb0cea2414392828682d7087c31c90850bee186a039c51308820da4171824310b60c1495883070ae20cc40b5826b099601cc29b86bd0e6e1cc42fb81ed138e111414041ed8872003489f867080e71d8c039849482d718e4243816b0d7a47ac24a81e682d7121c31c92090e6e1cc43318875289e041c0b58523052905ae289800b0ec601cc24a81ed03ce121c0b591eb01ba1cdc39893b510ea198c4db88b52876111c21892b103da079c313816b090e032c5c091eb01ba21140c387370e624ed43cf86630cae20144db87ab1f762872243c28702221aac2438106892b261c4828110890f21d45b1882e8837194420d44858732214a23fc32924a911f62f1941c88ab19948c1840288a709cc96543e380de185c1f1436f88960e646684019823e00641b78806880f101c46c8f68889b01ac047842301661e2c3c687ab0f2226548ff40478a6e011a0e8c54f03a248b21e2cc0f045e29ea00cc3c500310eee1dd8018885b10b400c441f883e0062225c4e100310ee61dc8018888f133400c43b5876a00621d9c3b300310ec61d88018875f0ebc00c43ad875a00621d5c3ab00310e5e1cb8018872b0e5400c43bd877a006221ec5f300310cfe19292a6862725cc19f420585ba0812115c3150625081e115820688671514540442b8b8628ea214d1f1108d109ea17891a818b12bc06244259292144a1a1d2490a2507d61a181f4883713ac47644199a3a1d6c68f43f5987e1d6c62043e19a561d6c69643dfa8760b3a1e7c5b311f50ede00886be87370dc459143198c3e4e7445a41d18a6e153c4578443210e179c23e90cb000a163206bc1d101ad0ac61db8018852b) (ReplayFast.packedGroup 6 0x7162b48f1d0ac2159c0e286b903a23c5c1dd8f1f0e320a4a0e8c5610ace15a46ba82250fb20e2c41b8037000a39f40e889c90152050474b41c58e6e4c941e78594832f10ec01fc03f02a505761a99335028d00fe1128439003e05748fd803f001a224201fc439003e05740268225032e08b408282e927da016401f809e82bb065c21c801f0a72041411282170c1e18c431a878504220ba40e293ed0a9e45941f881e502ba162445b86c70e2e0d7c1448294842308940cb822d0872007c0bb8217020a08ec9f6916504220cf211dc01f0b1248ac11282e5049e1aac11d80a51bca226a11dc72b07b603dc3434217832e08b421c801f044a085c17282e913d219d40bb85f90e564f740819140842f065c11682f5044a10e433a82118872007c0cb8225020a4fb4108800d020e187c11c829d1d910846932800d045a10e42a8809b1b920aac38b931d058a1c94144823903ad065e11281050872065c17293ed0c72244c0a7801f0476052c2a88f1b1e3235cc1d883b307563c7478f8f170346452a0cbc439044a087ca3085d9032e17ec17486a0832f089421c9461043e176400f86b70472084405d81968423003430f84470872007c0828849042203d41178c0284233b243958ed0832f085c20d410586820d5c5028615044a0414273861f0872007c4968211043e065c1649301057e3bda108c615068210e400f8a05020a084415e8225045a0dac0bb8581049e4a44180855f053505de38686cf02ed0a6e21c829b0a2a0f2c21885f70bf21c7c222c687003910c628d851508720cf41fc816c853714e406a829a86d71c94355817685370a241428717060625c2082c34106ae28141088615044a08bc11a82c91762300c006829b02090d06502821108621af41b583570c2a0894117823505922ec4601833503620d04150944e88630dac4f38211057a4fdc218436b940a1854273861f04220af427493f706ae065c164863d1dea45d415f8f288683279c30a8a0504220d0c1ab836b057a1aec1a0838708630edc1648242876f0e641db43418d761af44e387370c3e198c2239446842308e4061c2d3018505de19e867313ae1ba200fc211044a007c33a8225015a3d1c4db81e5097d007e11284310016084405689b706821cac39281771e9a0d5c1b587431e92079400f436b8592323a1a0c225086217e42228211015a26dc523845d06d600cc1c5800d1b92187ca1d85511e72041c245834086d7291c22282250862002c10880ad136e3cac8a083ad1e72111c8ba88b508aa22dc0fc836b1332227a22ec5f7044a195c8b28f2b075a3ce48ba83df23be08742a7896104591116112844488a722948434211844a10c411c8e9d044a08440bb826704270b2464242119d3a08944db82110ce61cac52386710562459474c421184723564112845d16ca3a848ba9237033e0294108821308a63a4222ec00b1d3a195c393826725be332a22ace93015a3be2222c51308890d061a08ece888b1854172817688630ba45028176885708e41178c1287d73a141de8e8687b740b4390888a87b33d841e2c3bb1e6d0f0679983bb1eb90ebe1d78f3a876f047c79643a79cfe3a041d68e8486d70a4408f823918150d8679b83ab1e85090602d824086bf3cd47a083ab1e990d763108424868f08bc5674307a4762f1214ac2391301096612c8cc6852308e41e2426b9e863d641d68f3684b3047c65d424784723142121c239190d09061f583d0847747ec33842079e160ac47834205916e03dc2a783f927b106ee6888b2900d62a8a0d5cf0b07623c220c9c54f19b50626002838c82f723140bd90570926417a0bdc48b08b905e622386c4827713a49204139827204ec79583db1e6104ee1ec83dd1e9104e67448e8307ae39fa091cf4707b63a1a08cc0c90482048c08c8a5882470324177824115362aac6f0800b029250f433286671552028c1bd8a91087a107c7e741198192090c11281390276290c08c8a9101920bbc120814906f6028c12186690246290c332874112c628643d685350f223a4475181c712bd04ee09c80c905de090c12082251486046454881490872028c1bd813b014a37941b192ea82770e741778a13000237949e180d5059e1474939810b07460d8c231829114ed04660d5841f078e046450c413981922a6a098c14905dd046630b853108fe1fa41f140c982320324047808d048230c2064c0c900be04c4058843906c622dc0068149287a09040518e9d1d2e099c09d81391d4904ee99793c91d4e06243808e93194205ec616413981463a74133870b1a55032609880b102320324a1e82430482089409c8aeb02762eb45ff806904d504ee9548bae8273017c05884390a72153c2b5836306c222dc006943d04860904125877f13a21d8c1b58205074e0292098c0b100be052408c943d116a03bc0988107027104c609880b1287a22d408c80ef00be04e60a4824101463a3a098c0b100be10e40a48243048204c41b08363108208ec09c851b24e6118c15693c3032504e6058805f08720d8c29c824301aa101433292ea82630dc4a0d88988247379422a41198232017c0a4824106f5046612180b1287a017c0a48b9716824cfc55c40d59bca44840f290ac81930d8c0918241048602c406a8119287a032445a816302762e8a064c11901aa048c06482590162017c21c8149287a)) (q (ReplayFast.packedGroup 6 0x12d4069883a86370c6c3cb84b50fb61fbc4c54367898e133c54e43578a6e11c4232846f27c501860308378868f364446d88d281870b5c061431d863a3d221a1c3e7006e11dc8a541638aaa058c3e2424384861a7a1a0c53923250cf6225831686573cac79c83ad1e890c862559224863b3cfc1d58f30860f439418382f31e56477c1d68f38860f0ec41588f291d66477c0878eca83bf23ec23b857d03be003c8654301920e0baa17ad3d50c7d0afe75d83b31d690aae78d8f1707723c7a14ec7fb1e760e5474f8efb1eaa1f04742429b8e5610ba14ad225234a480480e429187723d3213fc5c716fd09d61dc8f4884e71a5457442719eb63cfc1da8f5284cb153c8ba895b0aed09567a98f3107763d6a030c0610a3d094e79f8f53075a3cc20bec17d05124f242fd424fa4ea44ca016cee5005a3caa123c2d70909077e2bf838307a1075e18f831d1599073e63780d115d105760ef8acc819303241c385bd27b217041958983085a3d347a484f91dca1d0c03589b304c60d9c57440c9870e16f49ec85c121ca020c0648f5b1dd23d7c13187430ace15a43a78f51073231ba064c0830ad20e1c2de808327b2159c3a785610afa0e2400291f10b82439419590cb13060574064814b03ae073c39b872d048e26cc74283b51d01091e11f81ef05ca4d34309415da7b24394214815c8247048c7ad4207840e3c32121c0cf04ad046e223811a847714cc6eb921307c508e62c791fd2565085e46985cd1ae1084633d938083a308f41a581b1066243ac53680f12772425c0f38273245d069e1bf9288832f0cc49b04185875a3c1a0bcc40d081e3f1a0a7c0b512f6057c129413f905e117a096c79900da09fc13841058a9e139ca1840f98296026611c8235179208e4581823902a603e402c8125003e08940828099029e422c91d8c5505a603f61928484813304140a980590472049400f822524760264665908b01fa228462a410580b2049400f8225027e03e411c8c57065a0b4c24240f982a608e402c801f06a20494112855101f21d04096810515f60264663908b048e075c16987d7242e130c0738147010e372465e8423032d041602c812d036203e42a8801f044a07c408281010e090416112801f00b205e411c861f088e041457c87d7189d05e6092813fa11602661a883030e7a0262096c23504722f22082c29904ce145c79c85691e7503e611a8239044a03e45df8bc7102a002c5d2830711920bac56680cf08963ac478e884b0ad24fb207cc23900b2007c1a88125044a06c491d80f919962c0462a82d31142033c07e810519ee04ac66180650872069c20141059602332c62a80cf0aa20d443d287a30f1e12d408e81150986039c0a380871b92330c21987f681fb183c31c8cc319ee484c0c240f9a1160cd491080998132053a02cc2390d82007c1168347247615441a8822f182a0164605806b1f6a1e943d1878f096a03e430f8105052210b40598087028e039c07e8691085613a460690cd022f111c14c8f3a820b0cb41a8811701ce04140a340f9a642021c059842318190166360822d068e48ec1178c15065a10e402c861f001a10ac16d88b7025a0a4202cc22d0c721b0421c801f068e48ec1178c15065a15441a88059028e0414148899301f1041619684c7117a10fc15e931917f503e63608551003e0d441168347247608bc60a832d00b2051c1128639029e10e4155842b26fa303426787d717f6279442a804d00c70a641338f3880b308b431c86c10872007c07380fd01f2045c14889930ee2221402c806281b315a4088403f9422036424684892025007e1128105007e04fc00f817903a24fb478d91f11e2e0ee41d58f1f23b23c620e8c211085a0742108c2e905ca0d0c0bc803f020a08e465e8cc315ee0cb424241d185d20b941a18179027e007c043803f0472065c1ba811f0e563cac132899e832f334c57d8a53065a134c67b417982f2065c28982e4832f04fc01f81051e36060e216826712d105e609f801f007e0414112817905d24fb478d805922c6060c27181971e2e0cf449e83ab1e31065e4eb941283070ba43de811082f304fc00f810509d205e41728f1b1e3a0ef41d88f1f1e3217dc1464179827e007c01f8105044a1af40bc92e727d905e6274813f007e2e640bc88b70c3d04fe01f818305d2065c09f84e905ca2e640e8861f02f3111c11293e5031a45d48a8872102f107462748b990d7a14dc112890f088627144e383cf04ea482c2b9832102bb19b44d98228827f08e44b7813f007e08940ae861f0a2e074486a90e527b20e2433680052042226a0e8c1d1053233320e8cf29023e33120aec19703060ba409f8211007e0894273815d044a0c841db84c521aa43949ec943307fa2204336415d88520edc662413f8422060c17482e5032e107401f82250522090c11c8235177e10a409f84e703a250347968f5122ea0eba09fc1b1198e187c09f851701ea0a645c68ecd1b0215440ae890900924652108c239073233520e8c7d90cc609520c1c197007e041411285691e3a0e640c18291047208d45df84291e2e0eb41dd8f191e3e45d40e2d1d90cba08720c1c197007e15a42b381051e3a112c223861f044a110c0e2842b03a2271c2ca920b0b0216cc0c1866c83a307142b48225042216f40e842119e3a3c5c1d683bb1e323c7c8ec842122dd) (ReplayFast.packedGroup 6 0x33c29a824905860cfc0b1807984ae4c543d184b50586033c092828f001601e421d815301620d3419886b7030604cc75b8115023a22d406f823901ce130c4028dda80f3054c31c8257262a1e8c25a853505860924067833f02c249743cf832d02421ce41aa805f13da07ac09981a9036606c40da80790be2096c4da88428267111c08e413189860472095c04d219d03ee9818d9681cb0c4c73d40d3877a3c2a063c4191989021e1588ee103223bd2024c3b105623ca201ed27f0b6e19d201ac33701a500661778149003200d41968a2d14ee1e04550403585de04c45168083116e2a8c26780ef14ee059488740199552021c1778a910016046401a801902920b8c039885b0d162884040815f27ee0cec5378a75035e0e6408f8aa309ce3e4200cc0350016021c5488983003229bc52d8a750732047c34c846110561ea498a4019806a0bbc08c898306d2052401e80190cea19b4012805d045100660408a910bde4394024841d004a2e3402e83990031012609c8a90807b00d4177811913064d8417e836901020b841a480df0016021c9ec83d5007a139c2b480470e5e0ea405240478e3e0ad4159804f058900f608c936105c21cdc39886570cc61b8c1d4811115460b1419590bb088e00f4024829c806b0bbc0a4800b010e2a4401a8a2b144e28841e3841f06d208ec50d403585de00d42748149010622dc07b8aa3088e03bc768839b06e2011a01ac4e9023200d2043c131010e28b201ac2e30d7a01cca038737006a470a043c2ef010e13a45488533068a020c45b80f71546510453384e90a6e046417186bd0502501a043caa105de052404380d100e60b8c14780810592031c076805d1cf9031e171845115224fdc08f8feb137a402a043c00b010d02ce2b480a4810f299c54885330da61a645554083949210e40638081004a020c4ed834b010e04643ec85610ace15a4a048447073202cc007800501ca03ec1148d57043a1e4c28f90bd1532030423583a681f71f6405488d902ea35c486c40b3949210e406380810106021c08c80250ad250241cc84470ace158405989db026a227c46e83b501d202a446c81751ae2272491640e98872020408c8229074e3a1c90d821d0b660e1c47d85df037217ec2298318818f292421c80250106276c04380e90ad226640e540b38232292434580250106023c21c8135083a29941bd8c67163a053c067832500d62f8c11a84568107292421c8025026a107406380fb01661e2c3d5812b0106053c04081330666378433185691ce23a1c74293b907760a8c73f414f89aa23a2099c119149210e4012841d01f602cc3c587ab0256020c345878d0f22020411489c11cee25ac6cb813318fd04ae1a2916a81f7031c524843900ca03a418940c7949210e409a80a3018e48ec04085691d3e39c42258142818f009409a841d018e02cc3c5878d0f561e4407d8d9703ee310207dc99d15b1031e08c8a4901f6031c09a80a30872009418981970ad23a7c74a844b025604de0358b34825708bc61140fb949210e4012841d068a03b409b87ad0f621ebc3c8878f096a02dc05980fb02860c4c4fa8073029e2cdc56c8aeb0e7204aa0a7c06b1a3e4c546304143a476002c187412b864e04aa063ca4908720094041caf5193a11346524025818e29242b48083087202040b782290232050c4e08e7b004a3a1473b844708960e640ce8191154639f40a78e79154a0a9c15288ae8287031c5248569010610e4040816f045204644e08e7b1d0a39dc223819d0322067c5518e7d1cf23a1c85e915107b612f2063ca490ad2020c21c808102de08a408c868b018e11047428143088e112c1cc808715462a7410e844304c9050e7388e850f7a112c73a80ed14e5031e0408135014639c409a837a810729240638439026a238c4cc80830ad2072a041c0c7149210e409a88e30106050c5338a1906f6033c74641cb866204640d8921b113e0a8432e812682df0194063816e81d30cc409a90c3124619640e840c7949248ec09a808301d2299c50c8aab018e258a074c331026a0d2c07486591245020e08c868b00e62a6c53b8aa90592112c041416f949210e4189415f946228220a7c00b05c215842b385691e3a111c55181ff0dc6145422181fa825b2a3c50b806f148104ae12482c303e903ee076844b2779034e29d85d2810715340768b9321e101de0d88931043101b60a9869f05de057c289807702a6046404183230d3e0bbc12b8243064a01b4a1e81631dba053c98a87a30fba09a434982350d4501b60a982ef0232020c0368081025a39ea03bc15302320bbc03b912902e2481c908816f11120f94261806d0446090c4a8408380ee054c9ce808305c2144c06987e705de0b4c0a78f0481a704640a9408382a60da40a980830a2601dc4cd8319273a111c111408385de1a7c86387a50f1e095c11a82ef00d2093203bc0770e821a7c289808301be054c42287a50f461f2c3ee882701f60bbc08c835505c20da411085f104ae0bdc35489cd00d2095c08c874301a6072c12f8fe081a7095c0af8699046a1aa203bc2ef02a61a7c069807702be1d6203bc1530d3e002ca1e807703d21a8a069c15300be022434f81bf01a60ccca1e8081274e0f0c12b40d382a6017c04480df0106034c11086cb123e053c7f340d38d3e20fc03480890fce0ca4041812b0f46)))) (q (q (q (ReplayFast.packedGroup 6 0x2a40098f3f1e920ecc7ad40a9835e02a400980b504e2094c2d98f531e7e439481681b51ece090c244839281533c8405a8f53002609c41298d951b26044c75e819706860f3a038c11f1525004e07083770026095405a801301c209d47ad40138bba0a3407081bd00263a8c038810f0cd23a240548f10821f42fc009800f23be3b547a9813322c6043c75e4133802603840d7807182d63d22009c0e1037a42fc007943b03ee177414683771b2602d40d281b9093607a46ca851f00e2100c4db83d10232163c2bf81330026031a038cd93034a50ec0fb80e1016a365424d851f0bba06e485f8005051a42f41bb82b1210a0a7c08c807109b60bda14fd0bf037a177405a943b0372364c0d281f71b2a126c28f82b1053e06ec1338f488563003c38783d084c3060c4cc41bda17e03841bb8261030606a40d28a91133206f41588f4884c30ebc0708261016a2a4408f83c32876110c55043c381c23654548811f0bba42fc007943b03ee477c1bb8d930976147c1e8870f0e3211ec5504261a17e003ca1d81f71b2636540d5816f094206e41e8858f0afe181c00982610ce10ebe85f943b0bba0a3485e80e106ee06bc0068403210a0a7c002800f064308c408c807109b601ea14fc005001e355403d4261823208c212dc0c7085a08c20efc9cb03ee077c1308007000a432c3ff857d070e11a412d40e181c23cc47ad85b30bba0a7c561838a853f060c2d98d951b2650ec85f81f7000a0e340f4819307ce06aa070cf31075e3d4c1de8f491b2a364c0708f6709620a7c2f3922503be432c0028260853f060c1f3832081c30ebc7a983bd1e9217bc6c983c3030642f41e481f7053e03821e4c3932402123476a43c38bde43541e143af875e07a48f385ef078742f407043afa3123bfc05a81891e92072c2378f65125a3a8c1d1810b234a3b547b38f63052e1be4101841319420a5461641df83be1db20c4d0cd074215f40c442bf85d6232451e8fef07663fb2144c2bf1d6d09ae0ba80b52302095c39291e70512260a0ddc3e11999057e7b081bb1eb202d40af8f42837706ec1358f43076a3d82135c1bb088e09ac1ec83af116a187c015814903fe11e43db8ec106e2043c76c43af83ee06ec13590bd1ec20f646cf8f03053e0654777426b9e9e09261de8f60837706eca1d84c303ee0a4c0dd90bf23be3b640878b811d8106ee26181bb1e860ec40d78f4e837706eca1d81bb1eb217748ef82491db2043c7608b81219506ee7ac844708963d0c1d8826b1e9e43948f18243063206ec745436186c23d3a1d4d1e70b6a02921cac2eb0c7e0ba217ac2eb05ea0ba21bcc1b5030647c21bacb8105e50dbe225839908160dba1abc3571e19056e05091df02b50dae85e807686af3c241da8f0e83fb3a7c0fe8f5486ab0dc4088434d8e4a17e4222434593ae0e2a1a0c8c905d60aaa19fcecf1d960ee476942919ebe0a4479a418183023c3a19dc33702de272a19bd0e5070e0e242be8ac3025d0cae133841f15210c9e192829d009204bc0b790e4853b22d40c283330292012414e875706e20bca192c447053241aa024c32b00920cac79683ab1e750c8e2fb86650cd204642be8323030a06d40c182310206031c216832a864719a40d581b30232052a187c01d0dd225fa17bc07b0102016c13442ef83ee06aa046c08f011a307a049c0931405021e1038373010e50ca171c21b04590a8e22182a285c307dc332816f044218220f6cf1b03da3c5a02fd3c922dd00d601a805e81d303a402f41438286017a164c34100bd0b0e855805e856b0d5c02f413b8276017a102c20500bd035606a805e854744ac02f41938326017a082c10500bd036606c805e80a7014c02f429d8546017a147c90f00bd0036006805e850342b402f4269a242017a10fc21f00bd03de07b805e8207040c02f4265951a017a130c73300bd097e254805e84b7271c02f42579152017a0b6c16d00bd09364c6805e849322bc02f424391f2017a11dc59500bd08e6843805e8453450402f402b8056017a111c56300bd08866e4805e83ff378402f41fba476017a0fbc54f00bd07d62ae805e83d3138c02f41cb89d2017a0dcc4e700bd06d629b805e8367154402f41498292017a0d7c43900bd06ae2b5805e8353159c02f41a58aca017a0cbc56100bd061629d805e830714e402f41819e1a0eec78341758abe017a0b7c8b700bd05962ee841082c7207492041619e6e3d3c1dc8f6082bf0ecc7a7415385ba260a0a6c73b0d9636446ce8d5f0e0e069463e4133885a4fa2098cfe51fd212247f141159e3e0ed478c40b38166017a05ac56900bd02c640182610791028678681851e110226410843680e31904338406d83563c3202fc2ef029a017c044806d00e21a7c05080b501621d7a05ac69f04ae01c429a8e110f4a1e3c11a869f00d2093412b40a180da0452038c071016901e691782b90ce9017e02f807180da053202fc115016a054c03883310112017c1aa869f029a095c1218535262a0d3416987a3096a04c40c08133036606c499e811d0be2039c1cc8553028e01e40508859009a2592098c0b502a6095c34f93150f4612d4169824306aa04c409985f08263022412b80b50d3e14d498a87a9111a183c3a58689029a160c3d184b505a6090c2a9813110ea01e4396829310b104861d58ecc822b18a42ab40b184ae) (ReplayFast.packedGroup 6 0x1e405480150372129c24f810f023a02f40908149005644bc3df41218e76052c1748a05024a050497183f90586260c15f411d802a02a40d281b9021e01e4090912f24821ef408e8145823205b2090c1490282047611882e9140a4b8a087d1e707120e1c45c8005225e15f48a6814905d2094a03cc0150152479c1bc877523e20fbc8a480790372039425187d5113a23fa072c31106060a2c0a64079802a45240ba8033071a160487e91f10eea479c08384ef024a05241fd86f306220c0c03c872e81530e8c052407985060b92022cd91077235f201ec8ef020e0944859401582fa04640f480b5021e00540a980a4802b05f405a810f036a046400a803d00562054377913327620b44058403d802a05f40e5811903d202d4087803d0bf60b442ee81cd13c20df405483ab119500f608c85af0b6216d40099407287607341af870b0e860b4c63d401583d202d40878015123a16bc2d8801328760d7c3a180b50396058c37b8d50802b01e40be81cb0232052405a810f03d217ec8eb8b7f05a2005440a8045116a041c2818373007704847654015816a05f40e581190bf617648eb810f16fe0d84168858900f205240da803b019600f41af86f701ca518400a911702890396168941b221608740a240cba87a1bbc040403b83d2072c0be835b0bf602d48eb810f16fe04642ec867105a201e40a481b50986032c239892b007650f437780e5023a09c411a8bdc823b290c50c8a91058e01bc0b383ab1cfd032e17383610bb20b4415e811906be1bdc0de80cb0736047415d8795061a09b43d5926308da26dc5008a28837b00ac1689027082a00540518145862e255203cc17d06b6072c08c814903d202d408784c30b6a193c9e585fb0b120b442ec86710c1e07943c281bd02e201e40fd801506e222d401e846d136e051412a41bd902a09ec0ec9027082905f60de81e9287602d40e581d305d620540f4817d0c3d074e0de80b5021e072c0f481d323120b440e691330bf60d7c48e85af0e16004c3a182d719b9074e0e581bd016a043c0f481d3039a2324502814b06a209fc86e41d3837a07a4a1d41bd816a043c0e581e9014a0d040de82ab140a074c1a8814a83a7092c8c490b325ed06f605a81cb021e0d0405282e902960d4413a4163821e072c0f480a504fe0d82087c10f016a05d40a481bd03a6058a0d1c465036a147c0d1902882c7046433a89d70ce6183c8b28785136e4ee41c581630e7a1ba405141d3837a043c0a48175016a11bc01581cb0b66457408c85870bb2177c3389165136e074c1c2846d0fc6190a0e9c60f0f0a426c0b1831524c6028a0dec10f029205d405a81e908de00ac45a84710396130c0a281bd0b66457408c8b7f0bb219c430791650f0a09541b8909b02c651840e942559dae3b6437b8aa8837b043c05a81bd043f046433941bd8986072c2378471021e07a401588b50292051405a81bd06e211f410f8d7f1b1e0ecc6c2421f82ea02d408781190cea0d148b2863902c6074e52188d31ae207046ab41bd9d9e3b4c1d991a51d990516015887701de19bc5148a1f140628ac16d85350289043e05a846f04aa231c08781e9039606f496582eb1192074a0dec1cb037a0ba450282310376099c78d41bd84aa043c238846f04960a7c1458de5000206f410f429f83d2187c0e582fb02fa09d60f491890216480431f425588e211bc0e590d504aa0bac17488150af6020411880c704e326cc143425583960ad408781e9119243540e9d3132312070e78d8f1907663c7a087c1e90c3e11c423781cb036a16cc2fd8b7f0b0e17642ef81c321aa426c01981d3056a2324087825310321d4c33282fd05f64fb415987d284a7031c118842d13fd074e17582e9060220549ea93d10af626ac32183710ce24e6412241c38396457c0f4861f08de231c0be41bd9bca074c4f2814a82fb06ec031823082d706ec118826713fd054e8d28672826702a4785411385d6232478d410f8b662dfc79340e1830a2462066c19d1dc102a678383ab1e1101fe4c1829b09dd019e0f581c31485004e03f80670306004c79f80a91e920ec47a980e1063a0334019914b03d20e4c14c8a9a819b01fc033818300263cfc0548f4907623d4c18e80e10b660334087846f03d23d941c98299152e1bdc5bf8f66821f019c05492b5019a119c03f8013063a038479f8f4907623d4c8c08ebd2296043c0898983058608c40a4815307b644bc2604113802602a418e80cd00fe038479f8f4907623d4c8c08ebd1306479c161817c821f02a406680131e7e3d241d884ef1ea5033603f801301520c740708f3f1e920ec47a991811d7a1cac135407f80ce060c00980a9063a038479f8f4907623d4c03f81b903961cac392871f0726452c7b3849300663b542338405122e0f2c2fb88a680ff004c79f80a91e920ec47a980e1063a01fc40c82c308de093a03fc0a91e92019c009831d01c23cfc1d88f531b2a364c0668033229601fc0ba83fa819b02a47a4826700260c740708f3f07623d4c8c08e89015602bc7518f11019a452c0f481bb02920d8ca3683fe819b4ee40a481ba80cf004c054831d01c23cfc7a483b11ea6460475e90d5213643947758023006606d423781e903963a241c98f65072e16ac131881900ce10b40578f110232031a033ca910a460554066806f00ce1dbc3dd816881c3)) (q (ReplayFast.packedGroup 6 0x22d401b833f01760a4404e8297010a361c6c180431e9502161dc8d7b1aee3ccc021c1570cf2172436b887910fe20a43e180a9067e0214021864702fd02f60dc91a500e502ee2cf8290813b3be41dc8ef480ff06e4039807f219902160ab86790922123c14b86d710f221ec41488651126180432687650ec208043a387450ef60d6203fc00b037222d401180b5002e1cac03981750e4605848c48051009a0cfc03f8efd1d420a5c07791a51eba104c5c390f3194901fe00b872b016a3d1a039c0170e5602cc011c1cb002e1cac05a800b0e521c8c0dc86f50312479c014815f017a01fc03991e71afe3d046c08ee31e7a05d433c81550b92067c78488b501ea03ac07986d710f221ec44987610e86004c1c792410b724f641fc8e8100460dfc3b583a500ae3a6a03fc06300e7043c45a406384ee3b8a027d24f12023b8c1d98ee8807b06cc0a34037816a005c3958028803f3d7c7a683b31e81005e05a81b9010a50ec01b81cd05ae02140dc8017006e50ec0e6803d0c3e13940a68212802f002c00b801f009e06e40848037010a50ec392835f039a00f430f871f013a060c0e582d700c61d0c00986850cca18e42c881c90266145404c819d080203548a4807f1d55018e54080631995007e01b81b9010a50ec00b81cd0e3e00f400f90dd05ae0b4c62b401f806e021438f8725013a00f40e58305069e007c87e80850e3e02740c180370bee1a14842834c803f16444df86390cca08b40994017806e06e4042943b039a1c7c392803d0396187c03980bb005e052c06f80dd1c9e005c05f807b066a139400f8285230604ca05dc1b9010a50ec01b871f007a187c0398725013a072c14084030a2a037c9498684810b00dc0dc81cb014a0aac1d1833f021a02145c090cc813b069406481b90176072c04e81250366022a04ec0c5013a06e405d803d244a462415b861f01ea13ec30f40c9816a02ec0dc8037287601146c440c5874602ea04ec0bb006e027405a833e80e701cc1b040bb806e00f40dc81cb016a187c05d80c38656342c2168a9a8177073416b8f391e560a6412c40378396046c05a803721ca4fdc3b680c9051100de06180b50236072c05d80370cd502ee06180b50236072c05d8037806e490205dc0c30396479c05d9312817b031476640bb816a030c33a81b9034a05d405d81cb0416179432a93870afe069a01bc037005202f2061c5f7007a06e40b181cb229600cc8c091e705361c7c39281a5016a030c48b814102d219944db826b02ce3ac20b4c40508ce0f2c453416785ae08ca061c03d0372058c30f91810396479c14d871f02ea02d408d816701860d4415b8147128a4ecc8b3817682cf3c9c19c8f1882c700f40a540bb807a02ea08dc1b90396062204ec1b9287502164d88eb307723aea01dc03b1d9d01ce0e689b1010a00ea01ec1190079011e23c80df22020cbc964403d807a02d40e5804700e602f405280df08f2479ca034073808e06e48c493ce808f06e4a1d872500561c7c01e8149016a06e40e5804701be26c4039809d2296001408d8163041e02c20b1c34b06ca0bfc16091188237001404f409d81be22d40998361039a02140ce8ec2810b124c0868eb480e7037c9a082b9259648140038005026623a404e82c5282e260a023c725065e216c182807304dd00f605a81b9039605241b88107010a0d2408d803d014a1c943378149023606e4083834903960dc404280b502324d841b482fd216602940998047130608d40ae411b83720dc40e5914b0235053614c813b84ce02d479c41239da23b2c1dd8ed2803b07a40d782ce80370f2c1e6801d073e006a090c1ad1545047605180f1823a0cc41a580f1047a06c45368483036208f41a585d50cae1fe208ec0a3277227e4000c331047a06c40f380010b36183c1a5908d0ba9046e05a8028821f124c062ced307663b3a05ec289038626c40868ed307663b32044c23104ce06ea014c0a90052005403c84a7017a0a2408081b923ce052c2dd80c9028a04640c1814d07da24bc25140298152005403c80c508fa479c0148f471dca28340d082a5038500a6054801500f2031423e91e700523cf477188d5032a070c1528ef6805302a40878013018a11f40d28393002a01e405e828909de479c14c83b31dd200a42d3811b0386097408e87750f7e3a1c0918009038e381c0b48ea10f7202ac044411d8e5e0abc989411b815200548f38ee9021e004c03c80bd018a11f414484ef0e520b7c40c8f5f0e86098c0e7410f8152005403c80bd018a11f41448175034a13bc9ec813b22ca16e41f6860300120dc43708e07024a043c16f89830cb626da087c72f122221b204fc09f27720e2204fd3b92216027c92082c8818b005405480c5248219aa062c0a9002a0e8c2778175034a01e48f38009006600dc1b88e07024a19ac08d93d90b720fb4087851f10da0314397411b85be0a9408d811d141a284c1d980ab1d0d04767408f3901563a6a08dc9830511043e188873b0606146c39f84eb0f421b842f69385054a1cba073c01509dd01e6054801523ce069403c8917020e13bc3df9241071a05241c983a3017a15f4009881901ce1bcc39782bd08ea043c08d84b505121fbc08e8b27059a32a418f894a823b1fbc0688af5059a2cdc3a4894a821f004c144810f153e034450b410f8e8626a203cc175034a) (ReplayFast.packedGroup 6 0x1d60128075043e4694097407581d60094036c221023501960128d2b002e015c02a80652876469419d821f01d60882032cd2b00ae015400b8025009617e403283372806452c0818221000a19940d9809f136e2a6a032cd2b002e015c02a804b001622d401282570366052c08c806d088e3d1454d80c3070a1ac405780a301e2447c0554055802e009402a4057802e00940b7800d066e030c02b811b00b7009485f91df06e9015e00b8025009101561ef80488097009400b812e808300540d540318292041a013ce9d1d360eac74c4025816a00c40128669044a04940d7841d0082112c013804b00ae050c02a823f1556016c0328091016e1e343c8898512b90196612806b15ad016e684806b1635015e0d78025024a00c433486670082112c013804b0232111c30f8225083a05944cc808103ba07840fd823f222a4c840c78427155602e43c787f1130a1a5c1ac404b8232012c0b2808103f63382025c1430865009e0138031023208940d7841d27e22a0c07d8b02804f06bc0128125006219a433380130e86046402084470c3e009c09390d501b608fc02581ef00ae24cc990810113f9015e0d78669024e435401281b3024a0d1c98989a90b7a04f40d4838b048648b4003871d0552237a025c1af21aa26642629413048616f48d889a8804f06bc0128125006219a433380130e86046402084470c3e0e6433090bd00960f040138165133202040ee823f22b64c840ab84470c3e0e6416b93131352015c17482e5077609f41478efd040630d2013c1190626066411f82d700ae169401383dd289645b202bcf2f1dea3cd478b81951dc209ec45989a705c9012e85e834703bd01060d7804100960c4a02ac12d018226cc0348b16809701040188667002619a47a8859d0cc23d546c68119004a08940d98125035e06fc0fd823f009643540938f2d217a009c1ee8efb018e45b442f81a90f061ff41c084510336022c78e80551d3e4c8402b8203084e01d426e8c0a80ab4d344e188b31529012e018823f0cd206bc02a934d27a642f4025812712a6062a02ac0310cce010403281ef1dce08fc33480250366051c9e98f510f0e068478e4041806236343338669004a06cc09281af1d0a266404081dd03aa08fc0f0911527a6061c15690f28063009409a8125035e020c05a805b00fe3c3479d80a10cba198c7aa801301d203fc0828e8523c600c4020802f00aa105c14c8e9f0c3e05049a684bd01b248d449f405581322a6a020c99926d63d5479d8f0d2222215436d80d503fa105c0aa8a4c806326647aa8f3b1e1a00c4888807d120603547dd80550ba2105c020886b0f12025a082c06507ba07ac86a8f2c81ff026454840e9835e02d403f808106263a12050c0b500b601fc0d7812721aa063203fc05b016a01fc0d781a90106009409280a101b70204189816481430d5c04c8127088e187c0d98429245a110c080822b09ca0a8419a82e5022901fe04181af088e187c02d80b5004a036c0508099152203fc0fd82310bee17e4074851522e20414816871909ca08ec03f8f1681ff016c05a81af01020c4c1d340db835e439484d85b3048609942ed886e818304b44d98bda80b742f40418025024a06bc02d81df06160c542fa843505c635c202dc1a9016a020c01281b3024a06bc02d866302ce42fc8ef91d92876177400780051332051c99084cb0616030425583d10b1e1bac390822d13e5030614984bb018208b40ad405b835202d40418025036604940d7817d030204fc22584470732187c0b688f302ee12b407f851f0ffe001c02d8165028604dc396816305461af406d4137846204dc063416d804a04940d785e70956432c0b6800f0c0a19b20bbc4470c3e0e640c08ddb02c70264550413f816a060485e940c81d3198c32e8025036617e40bb9393014204fc1164083829200960d780250296046404180e9016a058c3ec834b02fe06c4198836b0542049a0bfc08100ba05967438e851aae0ed41dd8e8103be39fa074c0b50296020c01281af0cc619740c4859b00ba04640b285ef02fe426c74293b9088e03a20c4c8e321d602020bfc59b00ba0e9a0becd911afa0eec6c6417783ee005c32e81650bf217dc9c9830e82db06bc8cb800f21cd05a60cb851e82cf42f433481c482c3112418740f981f208c20aac9af199900960aa8161004a052a0b0ca2d02ab28fc0a5816302c2028c041815482c7052c0418a2c82c306bc05189991ab635640ab8e9b02c213148f180331d420ed474f81f5034505860d780a31332055c05a80d482af35646ad81af03be432c86690bf1d32161c75082410776088c74f4155835e39c45be806b157105360618f44823f046c223861f02de43941838049170242fa08dc2cf067604ba087c0170451043600b83030d360a2a084c4131f8503d620684171f89014e5a3845b171d014602990b500a20aea079c24513d503ae0d9814a81ab3a6474f83ad1d35032656a8b4d14aa308c2268c2c818b149459940bf96ea02445a240bd84920ef42468ed280e728340398a128177022450640ab9d0a3a0c1d88e80815310b408f88e4813b005c12792c500bd02160fb84fe80ff047c550407381560faa021c423046100de37a80a5039a1c2c02f835e80470d741614017816a005c39487230e560af40dc86f50016008c039918902c201fc05e8673044a))) (q (q (ReplayFast.packedGroup 6 0x142bf838c804f000c00a91e7003619cc01385e5077d009e02783728007005400b801b00ca009401f800302920464013914b22ba4ee42ef85d912aa0dcc20980391e25009e0018119007e0094032801b004e195c2c982d1010d009e00d8025000604640998015013a0d7ca1e8149007e019400b8013080609a403b874301420f341ad802701ae20c4a0d807b005e019c16e93d12231019e4ba808f05f1000e00a809d004a005c00d80030cbe1764463915d005b03e40994003808a07dc00a809d004a019400b801b005a4574a0185df0bb6000c332881908ce05ac05e84c08007005c016915d0bb6177c00a914b000a001c8c09403008a07dc04e803f004a019400d8003042e02c41b982e905d60c0413393d127aa26ac10d90fd0202029c1fc8955081e019a016c04503ee00fc0128065002e006c0168133010e0b442c989bf00ee0ba415391510981021e0998373010e3b8c0c88ef6810f10341d58f3280ef0734066819d1dca0eac771402d80ee006c00a809d004a0d7c01f8065002e0f4c332823f0026100c40c8743011208c47a5802d0276105c795802710ba1c5c22c8eb680ef006c00a809d004a0d7c032801707a601dc3328245002620640df85a30e8615b443080890ee63b9401691cf022501de012801b02665184116406580ca16d400a801700360094009804523ce2dfc0f286390c6a19940fb8133050205c40b98515098203e40a4868b225d019600a860f00ca460c01293fc80cb183c2da8017004a472a029c61f287a22d2022c01701cd00e644381910b5a3edc2099036803b08741a7821b061a06dc84985848037007400d90bd007204649e74039803a0d8c00e801b0072001404890bd0292227c0224039803a006c01c90bd06b6052403b80a3008b0dec5b24039808a00e40b992530afa432ca0d80250805007600d8039217a007402980bf02160e8c15b8a05016a0aaa00ec01b00720074029c01700c9007600d8039003a039c032401d85d2149c022801b00720194175827904f60ba400e90bd02160e5405c8351016a028c0298b65062e10f47978efd1ebe3aec4ef8f0f03f211640568a4e80a721341224045803642f4043804526260bac01292c50175011605f81490072006c0438053217a060c989894d016a283402284a10256284c1b1924f1202030418b843d1dd103062108593028902fe01c801b00c902f629382e881730d3c1ca4065804a0b3a029d0bd244a480402980e700ca187a029c0e7125a052485e8a1324024f4c091833d08960a540294087803600e485e8183002e0034866922507be4804008894d00ca22d41c983190e760fa4227816880cb048c9e98065091a0f1200dd43b0bba07dc03a85b5004a006a03ac0af0bf5006e01c90bf000a0044a1d91df217a060c043866504d2043c00d85b101c2046411d807517020bd40b54087a17e001400785dd051a42f40438373002e02e42bf85af007e03842018267064100e601c943b03ee030a01cd0bd007202f42f191a5232e033c0028025017e253498980c10f7e0d8c85e8a0d234a003440c8088818307dc1c1880b088613ac1fd40bf8b82479c204880a817b009401c807380e619aa03ad22502160bba039d0bd03060fb42dc893b00e6005c00a915301821a6c0724073a17a24ec506860f0f0a45949e983bd1b2201d405f892d244a01cc05e8aa2817f0ef46c8820480eb05649004039a17a085c069860f07e60fb42dc8785017e00e4965817323ce1b0c31680150326179c03a9201116a02f44ef40bfa17a085c0c1924f1202030405f8ee881a742f401289df113642f49e781830072479c4598957002a08e403a9225240202f41c940cf8b7222c2061c0af22bd030600b801509de479c4a684a0817f01d41de89de80eb503403a904c8173005c2fd40b788463c6a057c017044102a625381068143442c08e941a811b023405f409f81de387c3d784b50d21025e87193b901b902460a493b8806f00dc0458119004a2a4404b85dd217e0a3404840978232025c10f4041836a010201bc08b0232009401f80c3064e3ce400b80150c12029401b86711e9616bc20b85fb1d3a10540a4811c806f030c012808b007e0c9c00b801502321824052805f1e9a195c2ec80130bf61d0c2c083a91a361bdc01b83730c223d3a04bd1fb232e02464cc89b68117031c041c025152201fe03f80570c3d01fe00b84471e8a01f6133803e80eb034c786407190320b0c1084065a7a63b4c2468f6080b709cc36885ff15cd00fe032803f0232016c633868b194a0b2c0388d21163a03440a48b8701da1e0490b83291a5a07ec5f1405b80e2348403282d501fa2c7201fcccd00b6019437a8a9b163a06ec03282d9007e130c0fd92c5118e2f8c6338689046e033c18d932880b72a6c02d8071802a00fa02dc0650dea06ec0fd8081030a22e40128d0b163a02a4690403f804a016c0a4803f04be01fa02dc065007e07dc110844b004a05bc19b81ab02960464024811b040e177485f805b051a0984a0b8f2d00e22a4201fc02500ea50ec024803f00fa01fe03286f5037501f601280eb049900fe03a943b004a052403e943d0056426c061901f06e200fc14e407d80ca112c0a4811900ea16cc45a807d00fe1a2c032844b00ea1bd42fd85011eae1bdc7ac407f80ca1f3c08389f1203501f637a85db22b9) (ReplayFast.packedGroup 6 0x375c50c40018022002c002800700120002008c00b000a0d2c08c8081133206c44748149029e0744810910b0431003e0028149001600140038009001e0006474814f00020b9a007c00f002226cc01b401183f60c4a007c03f004a0cac741400980ae01ac02a4007804a05bc0078009000d003e002802502de005407b814900160d2c08c803f001a216c18c851700360c94534832b073615ba004c005004a052408c800b0a5207fc01588150d5a18bc311830905ce1ba44a38673205a0072003c8b5088e0014012816f002a0464005851700363cea002c00b004a00140a581b306a6001c00480490b6600442c485df0646003c1fb40118b6600942fd807504ae01aa007c00b000a001c0a583530012009402481410136003c30f85f70bb6177c025836d140a05ea007c5b3004a0b8404284bd0bb60102004d1df217e013401e40078296009400281b300d900160a58007008a005c0058025001200140a0810105d2281401381cd0ca64572002c009034a002c1a98125002a005c01e800f000a083433280130052014c0084029802a005c40c82c3049d004601280070076005c007804503ee005400581f30112017c7a58ef906be36242fe85a301c60d8424e8b7f0bb6147c2bf806526fd00160128007002e002c00286530cae44cc8ae874f005900160128007000a005c0058671043616bc1868b7f006a0e540e68de50161003e005802522ce177c10a88e10ce100260058353004a00a401e8009041208543394009800a001c01280a51bca005c0278029008a00541b686e70dca02ec2cc8070800f011400a80170016009485e810b094e052c1a9803d00960db404d91fb051a281485f857d0ce60aac0398386800b002c11f81b10086052c0088009000e0014005823f002a005c012800f21b6182401992c0801f002c11f81fb004a003a008c00b047e07ec00a8017004a04a4007c133013208c2002c04503ee002c0078011000a052c3128966808707c40a540418a2a058201ac00b057a446c5024027804a0ba45028076803f3a7479c84171e95002e01f805d001606cc012801f049a009c37a8221008601041b78f44803f009c37a8025001606cc0208035003e014e8ae807b21c9007e012800b0366010401a91e7008a009c16d86f500ba014c02781c305d6007c37282a70dce008c001825b1419007e00580270dea009402e804f264206cc020815f0dee007c9a687be80a70094014800b0366010401a91e7008a009c37a805d073a12940259312806b011401382db0dea01740058025006a00a405282ab073a1294025c2e906a20e5201ac045004e1bd4012800b0366010402e8035094a17742fd91330b0203842d780130006012a01ac045004e0b6c37a805d001600940e682e905d60d440809321276618fc3728b7f0bb64f2c01a85af046201640018133006e04e412281e103aa022a013c027004a002c0d9804100ba014c0fd8231002e0034057808300d607b41db82d714f501ae006801721ca04f439b405380ba08b41228027001606cc0298025002e02bc304820680a729fc50a8a9d03ae091a013c05d0016016401381fb048a009403e8f0a804f002c0d98027015e000c2c08589270e17ec02e802500a5009e013805d004a01fa013c00b00ba0164012802704b63c2a013c05d006e01ac012828700ba091401b8025133207840ee81d503c6009c04582eb119202dc01f4027804e0ba40c392db1965022e00581b3004a092c68685091b1236540d583d7002a35f4482810c80d701ac062898880bb0524005c00b0295010e02180c680a74a8c079400b8016028c01f802504ce28fc74e400b8016014c012816f00b9018e50c8aab15422aa419682db0909017650c8aab12c61e745504053804a0464051803f030a07eca1e81ff0196183c19589b714862a441e38e9d012614cc55e8dd680170464051803f004a0114029818503f6002ca1e80cb011601740a18317019208bc7b4405d81460b6c0468407099e018c02e8f6c811b028c090808d099e108c31d408b80a60614065943d03f6011408c80a31546290c548808b099e0dec7e08f6d044e25f2045c1fb0016290c0c280cb287a04640518143062e29541138f6880a722d42238025008a046400d8f3b2876054a025c08b04b63d3c7a68f2b0dee1d0c48a400d801a014c025400d804a0034047807b0741023e00b8053023500360fb8053002e003401282cf0356095c1b190d70ce9003600b8025001a047c0a640538e4e015c0298017003650ec2238f3a808f152c07784cf01a214bc24c82ed008e518c37d82f0810f09ec212407b8b12000a03bc03f00ee415407a905c80ef05e4084905880cb45ec001402f805e50b403d4063a77e387a00cca09003229d2023c9790a59009e1fa8c128037009c1c8802500360114024401b808e4394031846f0036014a031c0470b66504c1c880250156006c45a8aa303f62362029c61f005622d2023c391004a0114097402780a6006e14c803e8007006c0fb80030441006e001801b007e045c02940038036000c05980b5004d00e68f38046804f00548f38003002e006c01f8027023200e402780630cd6046431c80950b25018e0318a0d081a0ecc7ae404f940a0ba40e14039804e046400a91e7009e179401c404f807e000c00b9313141a0bac13392c5046100e610588830caa)) (q (ReplayFast.packedGroup 4 0x52400481f7001a004c0008025000610f42c0858900ea3d1a009c01301da08d459e4013846a2eda008c009000a0034000943d000e018a007c005023200240a48007004a0044017800f012e26da008c005001200c4012804505e601f4007c00d0dda00140188001287a22d40a481db10ee3b62006c007000a005c006805700aa00e40188110801300140a480070232009434580df0012005c006805700aa0d540944009800a046434580090022003c0038001287a1b2c0ae82351e29004600281190d16001c000943d0d96052401f84c905f2019c00189e3013e22d2007c00502321a2c0048007000250f436580df029200fc75f84c905f2016c033800313c6003c45a85bf008e2fa2007c069046a3dcc0a88f9e8013001c0028001287a1b2c01293c301be290c4c18975112e299a000c005029200440078a91000a001c00481190002290c009868b01be260c00a86cb12ea3df40378a18802b004400780070016001408c80130d16260c06f80090002290c1a5873b030a07fc01583330c5e188c9d8860f24ea1b343c280210cfe19f403081f702ea0144551813106ce3de40e08fda80270004008800f0016001401f80130a52001400580070012046401f802505ce008c04386530ce60cac2ef83728027290c5488a2d0032153487887ad0f22) (q (ReplayFast.packedGroup 1 0x2400081490306001c01f8025001e07dc0d5801104ce000c767912f0f7a02a403c8129136e007c32b82f6800700140078011004a046401f82671e16) (ReplayFast.packedGroup 0 0x12800b000a000441880050232)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30252 : (runProg 6 (evenMask 217) (s30252,get4 s30252 0) p30252).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [12] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [60] 0 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h4 h12 h20 h63 h64 h68 h72 h76 h78 h80 h84 h100 h103 h120 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30252 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,Z7269,(R u1 Z6 1)⟩,⟨Z1166,(R (R Z4732 u63 63) u127 127),Z1166,Z1166⟩,⟨Z1972,(R (R Z5520 u63 63) u127 127),Z1972,Z1972⟩,⟨(R u49 Z2693 49),Z6272,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3861,Z7830,(R (R Z297 u72 72) u78 78)⟩,⟨Z1353,(R Z4857 u72 72),Z1353,Z1353⟩,⟨Z2186,(R Z5653 u100 100),Z2186,Z2186⟩,⟨(R u113 Z2933 113),(R (R Z6722 u4 4) u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z557,Z4196,Z557,Z557⟩,⟨(R u93 Z1487 93),(R Z5146 u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2312 45),(R Z5786 u100 100),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 Z3059 64),(R (R Z6815 u4 4) u68 68),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z979,Z4518,Z979,Z979⟩,⟨Z1737,(R Z5287 u103 103),Z1737,Z1737⟩,⟨(R u113 Z2508 113),(R (R Z5996 u4 4) u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3375,Z6947,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3691,Z7495,(R u65 Z34 65)⟩,⟨Z1199,(R Z4772 u72 72),Z1199,Z1199⟩,⟨Z2032,Z5554,Z2032,Z2032⟩,⟨(R Z2760 u56 56),Z6428,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z3998 u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1390,(R (R (R Z4888 u63 63) u72 72) u127 127),Z1390,Z1390⟩,⟨Z2220,(R Z5684 u103 103),Z2220,Z2220⟩,⟨Z2970,(R (R Z6742 u4 4) u68 68),Z2970,Z2970⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4316,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1504 29),(R Z5173 u78 78),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2329,(R (R (R Z5822 u63 63) u103 103) u127 127),Z2329,Z2329⟩,⟨Z3087,(R (R Z6834 u4 4) u68 68),Z3087,Z3087⟩⟩,⟨⟨(R u20 Z1004 20),(R Z4564 u100 100),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R (R Z1812 u100 100) u103 103),Z5429,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2525 49),(R (R Z6024 u4 4) u68 68),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3452,Z7042,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3763,Z7645,(R u1 Z101 1)⟩,⟨(R u120 Z1236 120),(R Z4811 u72 72),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u45 Z2090 45),(R (R Z5586 u63 63) u127 127),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2780,Z6508,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4046 u63 63) u72 72) u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u20 Z1415 20),(R (R Z5092 u78 78) u100 100),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2241,Z5722,Z2241,Z2241⟩,⟨Z2990,(R (R Z6762 u4 4) u68 68),Z2990,Z2990⟩⟩,⟨⟨(R u80 Z755 80),Z4360,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1556 29),(R (R Z5221 u63 63) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2363 109),Z5854,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3158,(R (R Z6853 u4 4) u68 68),Z3158,Z3158⟩⟩,⟨⟨Z1107,(R Z4627 u103 103),Z1107,Z1107⟩,⟨(R Z1840 u4 4),Z5458,(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u113 Z2558 113),Z6075,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3501,Z7111,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3817,Z7733,(R u65 Z239 65)⟩,⟨Z1323,(R Z4833 u72 72),Z1323,Z1323⟩,⟨Z2160,(R (R Z5624 u63 63) u127 127),Z2160,Z2160⟩,⟨(R u120 Z2876 120),Z6636,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R Z509 u76 76),(R Z4154 u78 78),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1446,(R Z5120 u78 78),Z1446,Z1446⟩,⟨(R u12 Z2262 12),(R (R Z5752 u63 63) u127 127),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3034,(R (R Z6796 u4 4) u68 68),Z3034,Z3034⟩⟩,⟨⟨Z883,Z4442,Z883,Z883⟩,⟨(R u80 Z1646 80),(R Z5250 u103 103),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u80 Z2470 80),(R (R Z5966 u4 4) u68 68),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u64 (R (R Z3285 u56 56) u63 63) 64),(R (R Z6872 u4 4) u68 68),(R u64 (R (R Z3285 u56 56) u63 63) 64),(R u64 (R (R Z3285 u56 56) u63 63) 64)⟩⟩,⟨⟨Z1135,Z4688,Z1135,Z1135⟩,⟨Z1946,(R Z5483 u103 103),Z1946,Z1946⟩,⟨(R u113 Z2612 113),Z6150,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3574,Z7227,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3656,Z7309,(R u65 Z21 65)⟩,⟨Z1180,(R (R Z4756 u72 72) u78 78),Z1180,Z1180⟩,⟨Z1976,(R (R Z5531 u63 63) u127 127),Z1976,Z1976⟩,⟨(R u113 Z2720 113),Z6356,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z304,Z3877,Z304,Z304⟩,⟨Z1357,(R (R (R (R Z4867 u63 63) u72 72) u100 100) u127 127),Z1357,Z1357⟩,⟨Z2197,Z5657,Z2197,Z2197⟩,⟨Z2946,(R (R Z6726 u4 4) u68 68),Z2946,Z2946⟩⟩,⟨⟨(R Z562 u76 76),(R Z4216 u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1491 93),(R (R Z5150 u78 78) u100 100),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2316 109),(R Z5794 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 Z3064 64),(R (R Z6820 u4 4) u68 68),(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R Z984 u84 84),Z4527,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1760 u100 100),Z5295,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2512 113),(R (R Z6000 u4 4) u68 68),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3390,Z6973,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3712,Z7516,(R u1 Z43 1)⟩,⟨Z1203,(R Z4781 u72 72),Z1203,Z1203⟩,⟨Z2039,(R Z5560 u103 103),Z2039,Z2039⟩,⟨Z2768,Z6440,Z2768,Z2768⟩⟩,⟨⟨Z356,(R (R Z4010 u72 72) u100 100),Z356,Z356⟩,⟨Z1396,(R (R (R Z4902 u63 63) u72 72) u127 127),Z1396,Z1396⟩,⟨Z2225,(R (R Z5692 u63 63) u127 127),Z2225,Z2225⟩,⟨Z2975,(R (R Z6748 u4 4) u68 68),Z2975,Z2975⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4330 u100 100),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1508 29),(R Z5180 u78 78),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2333 45),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3094,(R (R Z6839 u4 4) u68 68),Z3094,Z3094⟩⟩,⟨⟨Z1042,(R (R (R Z4588 u63 63) u100 100) u127 127),Z1042,Z1042⟩,⟨(R Z1817 u103 103),Z5436,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2530 49),Z6046,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3458,Z7066,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3769,Z7655,(R u65 Z125 65)⟩,⟨(R u29 Z1255 29),(R (R Z4816 u72 72) u100 100),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2121 109),Z5596,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2809 u56 56) u63 63),Z6524,(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨Z455,(R Z4124 u78 78),Z455,Z455⟩,⟨(R u20 (R u12 Z1421 12) 20),(R Z5099 u78 78),(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨Z2247,(R Z5726 u103 103),Z2247,Z2247⟩,⟨Z2994,(R (R Z6768 u4 4) u68 68),Z2994,Z2994⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4368 u63 63) u127 127),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1580 93),Z5229,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2393 45),(R (R Z5862 u63 63) u127 127),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u64 Z3173 64),(R (R Z6858 u4 4) u68 68),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨Z1116,(R (R (R Z4647 u63 63) u103 103) u127 127),Z1116,Z1116⟩,⟨Z1894,(R (R Z5463 u63 63) u127 127),Z1894,Z1894⟩,⟨(R u49 Z2577 49),Z6082,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3527,Z7126,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z261,Z3824,Z7749,Z261⟩,⟨Z1333,(R Z4838 u72 72),Z1333,Z1333⟩,⟨Z2170,Z5632,Z2170,Z2170⟩,⟨(R u120 Z2885 120),Z6660,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u12 Z515 12),(R Z4162 u78 78),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R (R Z1464 u76 76) u84 84),(R Z5125 u78 78),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨Z2280,(R (R Z5765 u100 100) u103 103),Z2280,Z2280⟩,⟨(R Z3046 u127 127),(R (R Z6800 u4 4) u68 68),(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z908,(R (R Z4467 u63 63) u127 127),Z908,Z908⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5257 u63 63) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u80 Z2479 80),(R (R Z5977 u4 4) u68 68),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3318,Z6889,Z3318,Z3318⟩⟩,⟨⟨Z1143,(R (R Z4692 u63 63) u127 127),Z1143,Z1143⟩,⟨Z1953,Z5492,Z1953,Z1953⟩,⟨(R u113 Z2616 113),Z6170,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3613,Z7236,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3674,Z7351,(R u65 Z25 65)⟩,⟨Z1187,(R (R Z4761 u72 72) u78 78),Z1187,Z1187⟩,⟨Z1986,Z5537,Z1986,Z1986⟩,⟨Z2742,Z6382,Z2742,Z2742⟩⟩,⟨⟨Z310,Z3888,Z310,Z310⟩,⟨Z1368,(R (R (R Z4875 u63 63) u72 72) u127 127),Z1368,Z1368⟩,⟨Z2208,(R (R Z5662 u63 63) u127 127),Z2208,Z2208⟩,⟨Z2958,(R (R Z6734 u4 4) u68 68),Z2958,Z2958⟩⟩,⟨⟨(R u12 Z575 12),(R Z4224 u103 103),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1495 93),(R Z5159 u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2320 109),Z5804,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 Z3069 64),(R (R Z6824 u4 4) u68 68),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u20 Z990 20),(R (R Z4550 u63 63) u127 127),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1765,(R (R Z5302 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u113 Z2516 113),(R (R Z6008 u4 4) u68 68),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3397,Z6994,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3721,Z7571,(R u65 Z67 65)⟩,⟨Z1209,(R Z4801 u72 72),Z1209,Z1209⟩,⟨Z2048,(R (R (R Z5565 u63 63) u103 103) u127 127),Z2048,Z2048⟩,⟨(R u120 Z2772 120),Z6467,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R (R Z374 u4 4) u16 16),(R Z4016 u72 72),(R (R Z374 u4 4) u16 16),(R (R Z374 u4 4) u16 16)⟩,⟨Z1407,(R Z5061 u78 78),Z1407,Z1407⟩,⟨Z2232,(R (R Z5701 u63 63) u127 127),Z2232,Z2232⟩,⟨Z2982,(R (R Z6753 u4 4) u68 68),Z2982,Z2982⟩⟩,⟨⟨(R Z695 u16 16),Z4334,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1528 93),(R (R (R Z5186 u63 63) u78 78) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2337 45),Z5840,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3101 u128 128),(R (R Z6843 u4 4) u68 68),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u93 Z1070 93),Z4596,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1823,Z5443,Z1823,Z1823⟩,⟨(R u113 Z2550 113),Z6054,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3464,Z7091,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3794,Z7669,(R u65 Z129 65)⟩,⟨(R u93 Z1292 93),(R Z4820 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2136,Z5601,Z2136,Z2136⟩,⟨(R u120 Z2817 120),Z6544,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u12 Z472 12),(R Z4140 u78 78),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1426,(R Z5109 u78 78),Z1426,Z1426⟩,⟨Z2253,Z5735,Z2253,Z2253⟩,⟨Z2998,(R (R Z6772 u4 4) u68 68),Z2998,Z2998⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4420 u63 63) u127 127),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1591 93),(R (R Z5234 u63 63) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2412 109),(R (R Z5872 u63 63) u127 127),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R Z3206 u128 128),(R (R Z6863 u4 4) u68 68),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z1121,Z4664,Z1121,Z1121⟩,⟨(R Z1920 u103 103),(R Z5473 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2587 49),Z6118,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3540,Z7154,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z268,Z3843,Z7774,Z268⟩,⟨Z1341,(R Z4844 u72 72),Z1341,Z1341⟩,⟨Z2177,(R (R Z5637 u63 63) u127 127),Z2177,Z2177⟩,⟨(R (R u120 Z2890 120) u128 128),(R (R Z6713 u4 4) u68 68),(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨(R u12 Z520 12),(R Z4180 u78 78),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u29 Z1470 29),(R Z5133 u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5771 u100 100),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R Z3050 u127 127),(R (R Z6806 u4 4) u68 68),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R Z931 u84 84),Z4486,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5275 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2493 49),(R (R Z5984 u4 4) u68 68),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3327,Z6903,Z3327,Z3327⟩⟩,⟨⟨Z1147,(R (R Z4707 u63 63) u127 127),Z1147,Z1147⟩,⟨Z1960,Z5500,Z1960,Z1960⟩,⟨(R u20 Z2644 20),Z6191,(R u20 Z2644 20),(R u20 Z2644 20)⟩,⟨Z3617,Z7242,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3680,Z7375,(R u65 Z29 65)⟩,⟨Z1195,(R (R (R (R Z4767 u63 63) u72 72) u78 78) u127 127),Z1195,Z1195⟩,⟨Z1998,(R Z5542 u100 100),Z1998,Z1998⟩,⟨(R Z2755 u56 56),Z6404,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z340,(R Z3983 u72 72),Z340,Z340⟩,⟨Z1381,(R (R Z4881 u72 72) u103 103),Z1381,Z1381⟩,⟨Z2212,Z5674,Z2212,Z2212⟩,⟨Z2965,(R (R Z6738 u4 4) u68 68),Z2965,Z2965⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z4250 u63 63) u127 127),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1499 93),(R (R (R Z5164 u63 63) u78 78) u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2324 109),(R (R Z5810 u63 63) u127 127),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3080,(R (R Z6830 u4 4) u68 68),Z3080,Z3080⟩⟩,⟨⟨(R u20 Z996 20),(R Z4556 u100 100),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1788,Z5420,Z1788,Z1788⟩,⟨(R u113 Z2521 113),(R (R Z6016 u4 4) u68 68),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3434,Z7010,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3758,Z7608,(R u65 Z71 65)⟩,⟨(R u20 Z1218 20),(R (R Z4805 u72 72) u103 103),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u120 Z2070 120),(R (R Z5576 u63 63) u127 127),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2776 120),Z6474,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R (R Z379 u4 4) u16 16),(R Z4023 u72 72),(R (R Z379 u4 4) u16 16),(R (R Z379 u4 4) u16 16)⟩,⟨Z1411,(R (R (R Z5072 u63 63) u78 78) u127 127),Z1411,Z1411⟩,⟨Z2237,(R (R (R Z5716 u63 63) u100 100) u127 127),Z2237,Z2237⟩,⟨Z2986,(R (R Z6757 u4 4) u68 68),Z2986,Z2986⟩⟩,⟨⟨(R Z746 u16 16),(R Z4339 u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1535 93),Z5213,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2357 109),(R (R Z5846 u63 63) u127 127),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6848 u4 4) u68 68),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4618 u63 63) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1830,(R (R Z5453 u63 63) u127 127),Z1830,Z1830⟩,⟨(R u113 Z2554 113),Z6070,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3491,Z7099,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3811,Z7701,(R u65 Z221 65)⟩,⟨Z1307,(R (R (R Z4825 u63 63) u72 72) u127 127),Z1307,Z1307⟩,⟨Z2156,(R Z5610 u100 100),Z2156,Z2156⟩,⟨(R u120 Z2869 120),Z6572,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z505,(R Z4147 u78 78),Z505,Z505⟩,⟨(R u12 Z1432 12),(R (R (R Z5114 u63 63) u78 78) u127 127),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u12 Z2258 12),(R (R Z5742 u63 63) u127 127),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3023,(R (R Z6777 u4 4) u68 68),Z3023,Z3023⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4430 u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1627 u16 16),(R (R Z5246 u63 63) u127 127),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u64 Z2452 64),(R (R Z5958 u4 4) u68 68),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨(R u64 Z3276 64),(R (R Z6867 u4 4) u68 68),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z1128,(R (R Z4671 u63 63) u127 127),Z1128,Z1128⟩,⟨Z1937,Z5478,Z1937,Z1937⟩,⟨(R u113 Z2602 113),Z6136,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3550,Z7204,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z292,Z3852,Z7801,Z292⟩,⟨Z1347,(R (R Z4849 u72 72) u100 100),Z1347,Z1347⟩,⟨Z2182,(R (R Z5646 u63 63) u127 127),Z2182,Z2182⟩,⟨(R u49 Z2895 49),(R (R Z6718 u4 4) u68 68),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z550,(R (R (R Z4186 u63 63) u78 78) u127 127),Z550,Z550⟩,⟨(R u29 Z1483 29),(R (R Z5140 u78 78) u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2299 45),(R Z5777 u100 100),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3054,(R (R Z6810 u4 4) u68 68),Z3054,Z3054⟩⟩,⟨⟨Z936,(R (R Z4510 u63 63) u127 127),Z936,Z936⟩,⟨Z1723,Z5282,Z1723,Z1723⟩,⟨(R u49 Z2502 49),(R (R Z5990 u4 4) u68 68),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3337,Z6910,Z3337,Z3337⟩⟩,⟨⟨Z1154,(R (R Z4727 u63 63) u127 127),Z1154,Z1154⟩,⟨Z1967,(R (R Z5508 u63 63) u127 127),Z1967,Z1967⟩,⟨(R u120 Z2665 120),Z6212,(R u120 Z2665 120),(R u120 Z2665 120)⟩,⟨Z3633,Z7251,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3645,Z7272,(R u1 Z18 1)⟩,⟨Z1167,(R (R Z4751 u72 72) u78 78),Z1167,Z1167⟩,⟨Z1973,Z5521,Z1973,Z1973⟩,⟨(R u113 Z2708 113),Z6350,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3866,Z7840,(R Z298 u78 78)⟩,⟨Z1354,(R (R (R Z4858 u63 63) u72 72) u127 127),Z1354,Z1354⟩,⟨Z2187,Z5654,Z2187,Z2187⟩,⟨(R u113 Z2934 113),(R (R Z6723 u4 4) u68 68),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z559 u76 76),Z4202,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1488 93),(R (R (R Z5147 u63 63) u78 78) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2313 109),(R (R (R Z5787 u63 63) u100 100) u127 127),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3060,(R (R Z6816 u4 4) u68 68),Z3060,Z3060⟩⟩,⟨⟨Z980,(R Z4522 u103 103),Z980,Z980⟩,⟨Z1755,(R Z5289 u103 103),Z1755,Z1755⟩,⟨(R u113 Z2509 113),(R (R Z5997 u4 4) u68 68),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3378,Z6948,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z35,Z3696,Z7501,Z35⟩,⟨Z1200,(R (R Z4774 u72 72) u100 100),Z1200,Z1200⟩,⟨Z2034,Z5556,Z2034,Z2034⟩,⟨(R u120 Z2762 120),Z6430,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4002 u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1391,(R (R (R Z4893 u63 63) u72 72) u127 127),Z1391,Z1391⟩,⟨Z2222,(R Z5685 u103 103),Z2222,Z2222⟩,⟨Z2971,(R (R Z6743 u4 4) u68 68),Z2971,Z2971⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4318,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1505 29),(R Z5175 u78 78),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2330 45),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3088,(R (R Z6835 u4 4) u68 68),Z3088,Z3088⟩⟩,⟨⟨(R u20 Z1007 20),(R Z4583 u100 100),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5430 u63 63) u127 127),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2527 49),Z6030,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3454,Z7055,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3764,Z7646,(R u1 Z102 1)⟩,⟨(R u120 Z1242 120),(R (R (R Z4812 u63 63) u72 72) u127 127),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u109 Z2110 109),Z5587,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2785,Z6512,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4047 u63 63) u72 72) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u12 Z1416 12),(R Z5093 u78 78),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2242,Z5723,Z2242,Z2242⟩,⟨Z2991,(R (R Z6765 u4 4) u68 68),Z2991,Z2991⟩⟩,⟨⟨(R u80 Z758 80),Z4364,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1564 29),Z5223,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2383 45),Z5855,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 Z3169 64),(R (R Z6854 u4 4) u68 68),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z1108,(R Z4640 u103 103),Z1108,Z1108⟩,⟨(R Z1843 u4 4),Z5459,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2574,Z6076,Z2574,Z2574⟩,⟨Z3506,Z7119,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z244,Z3818,Z7734,Z244⟩,⟨Z1327,(R Z4835 u72 72),Z1327,Z1327⟩,⟨Z2162,(R Z5626 u103 103),Z2162,Z2162⟩,⟨(R u120 Z2878 120),Z6644,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4155 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1452,(R Z5121 u78 78),Z1452,Z1452⟩,⟨Z2269,(R (R Z5753 u100 100) u103 103),Z2269,Z2269⟩,⟨Z3035,(R (R Z6797 u4 4) u68 68),Z3035,Z3035⟩⟩,⟨⟨(R u20 Z894 20),Z4446,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u80 Z1649 80),Z5253,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2472,(R (R Z5968 u4 4) u68 68),Z2472,Z2472⟩,⟨(R u64 (R (R Z3286 u56 56) u63 63) 64),(R (R Z6874 u4 4) u68 68),(R u64 (R (R Z3286 u56 56) u63 63) 64),(R u64 (R (R Z3286 u56 56) u63 63) 64)⟩⟩,⟨⟨Z1137,(R (R Z4689 u63 63) u127 127),Z1137,Z1137⟩,⟨Z1948,(R (R (R Z5487 u63 63) u103 103) u127 127),Z1948,Z1948⟩,⟨(R u113 Z2613 113),Z6152,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3575,Z7229,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3660,Z7343,(R u65 Z22 65)⟩,⟨Z1181,(R (R (R Z4758 u72 72) u78 78) u100 100),Z1181,Z1181⟩,⟨Z1981,Z5533,Z1981,Z1981⟩,⟨(R u113 Z2726 113),Z6358,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z307,Z3878,Z307,Z307⟩,⟨Z1358,(R Z4871 u72 72),Z1358,Z1358⟩,⟨Z2198,Z5658,Z2198,Z2198⟩,⟨Z2947,(R (R Z6729 u4 4) u68 68),Z2947,Z2947⟩⟩,⟨⟨(R Z563 u76 76),Z4218,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1492 93),(R (R (R (R Z5156 u63 63) u78 78) u100 100) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2317 109),(R (R (R Z5795 u63 63) u103 103) u127 127),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 Z3065 64),(R (R Z6821 u4 4) u68 68),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R Z985 u84 84),Z4530,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1761 u100 100),Z5296,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2513 113),(R (R Z6002 u4 4) u68 68),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3392,Z6974,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3715,Z7534,(R u1 Z44 1)⟩,⟨Z1204,(R Z4782 u72 72),Z1204,Z1204⟩,⟨Z2041,(R Z5561 u103 103),Z2041,Z2041⟩,⟨Z2769,Z6454,Z2769,Z2769⟩⟩,⟨⟨Z357,(R (R Z4011 u72 72) u100 100),Z357,Z357⟩,⟨Z1400,(R (R (R Z4903 u63 63) u72 72) u127 127),Z1400,Z1400⟩,⟨Z2229,Z5695,Z2229,Z2229⟩,⟨Z2976,(R (R Z6750 u4 4) u68 68),Z2976,Z2976⟩⟩,⟨⟨(R Z692 u16 16),(R Z4331 u100 100),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1509 29),(R (R (R Z5182 u63 63) u78 78) u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2334 45),(R (R (R Z5836 u63 63) u103 103) u127 127),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3098,(R (R Z6840 u4 4) u68 68),Z3098,Z3098⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4591 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1819,Z5438,Z1819,Z1819⟩,⟨(R u49 Z2531 49),Z6048,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3460,Z7083,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3773,Z7660,(R u65 Z126 65)⟩,⟨(R u93 Z1281 93),(R Z4817 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2122 109),(R Z5598 u100 100),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2810 u56 56),Z6526,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z459,(R Z4130 u78 78),Z459,Z459⟩,⟨(R u12 Z1423 12),(R Z5100 u78 78),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u12 Z2249 12),(R Z5730 u103 103),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2995,(R (R Z6769 u4 4) u68 68),Z2995,Z2995⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),Z4388,(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1581 93),Z5230,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2395 45),Z5866,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3183,(R (R Z6859 u4 4) u68 68),Z3183,Z3183⟩⟩,⟨⟨Z1118,(R (R (R Z4648 u63 63) u103 103) u127 127),Z1118,Z1118⟩,⟨(R u109 Z1905 109),(R Z5464 u100 100),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2578 49),Z6084,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3531,Z7138,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z262,Z3825,Z7769,Z262⟩,⟨Z1335,(R Z4840 u72 72),Z1335,Z1335⟩,⟨Z2171,Z5633,Z2171,Z2171⟩,⟨(R (R u120 Z2887 120) u128 128),Z6664,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R u12 Z516 12),(R Z4163 u78 78),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R (R Z1465 u76 76) u84 84),(R (R (R Z5126 u63 63) u78 78) u127 127),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R (R Z2290 u76 76) u100 100),(R (R Z5766 u100 100) u103 103),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R Z3047 u127 127),(R (R Z6801 u4 4) u68 68),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z926,(R (R Z4468 u63 63) u127 127),Z926,Z926⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5268 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2482 u128 128),(R (R Z5978 u4 4) u68 68),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3319,Z6890,Z3319,Z3319⟩⟩,⟨⟨Z1144,Z4702,Z1144,Z1144⟩,⟨Z1954,(R (R Z5493 u63 63) u127 127),Z1954,Z1954⟩,⟨(R u113 Z2617 113),Z6180,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3614,Z7238,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3675,Z7362,(R u65 Z26 65)⟩,⟨Z1192,(R (R Z4763 u72 72) u78 78),Z1192,Z1192⟩,⟨Z1987,Z5539,Z1987,Z1987⟩,⟨Z2743,Z6388,Z2743,Z2743⟩⟩,⟨⟨Z320,Z3889,Z320,Z320⟩,⟨Z1369,(R (R Z4876 u72 72) u103 103),Z1369,Z1369⟩,⟨Z2209,(R Z5663 u100 100),Z2209,Z2209⟩,⟨Z2959,(R (R Z6735 u4 4) u68 68),Z2959,Z2959⟩⟩,⟨⟨(R u12 Z581 12),Z4230,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1496 93),(R Z5160 u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2321 109),(R (R Z5806 u63 63) u127 127),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 Z3070 64),(R (R Z6825 u4 4) u68 68),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u20 Z991 20),(R (R Z4551 u63 63) u127 127),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1770,(R (R Z5306 u63 63) u127 127),Z1770,Z1770⟩,⟨(R u113 Z2517 113),(R (R Z6010 u4 4) u68 68),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3399,Z7001,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,Z7572,(R u65 Z68 65)⟩,⟨(R u20 Z1212 20),(R Z4802 u72 72),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R Z2051 u56 56),Z5567,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u120 Z2773 120),Z6468,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R (R Z375 u4 4) u16 16),(R (R Z4017 u72 72) u103 103),(R (R Z375 u4 4) u16 16),(R (R Z375 u4 4) u16 16)⟩,⟨Z1408,(R Z5064 u78 78),Z1408,Z1408⟩,⟨Z2233,(R (R Z5706 u63 63) u127 127),Z2233,Z2233⟩,⟨Z2983,(R (R Z6754 u4 4) u68 68),Z2983,Z2983⟩⟩,⟨⟨Z696,Z4335,Z696,Z696⟩,⟨(R u93 Z1530 93),(R Z5190 u78 78),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2338 45),(R (R Z5842 u63 63) u127 127),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3102,(R (R Z6844 u4 4) u68 68),Z3102,Z3102⟩⟩,⟨⟨(R u93 Z1076 93),Z4612,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1824,Z5445,Z1824,Z1824⟩,⟨(R u113 Z2551 113),Z6056,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3465,Z7095,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3795,Z7670,(R u65 Z130 65)⟩,⟨(R u93 Z1293 93),(R Z4821 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2150,Z5605,Z2150,Z2150⟩,⟨(R u120 Z2820 120),Z6548,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4142 u78 78),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u20 (R u12 Z1427 12) 20),(R Z5110 u78 78),(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨Z2254,Z5736,Z2254,Z2254⟩,⟨Z2999,(R (R Z6773 u4 4) u68 68),Z2999,Z2999⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),Z4422,(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1593 93),Z5240,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2421 109),(R (R Z5875 u4 4) u68 68),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3207 u128 128),(R (R Z6864 u4 4) u68 68),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z1122,Z4667,Z1122,Z1122⟩,⟨Z1924,Z5474,Z1924,Z1924⟩,⟨(R u49 Z2589 49),Z6122,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3542,Z7175,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z270,Z3845,Z7778,Z270⟩,⟨Z1344,(R Z4846 u72 72),Z1344,Z1344⟩,⟨Z2178,(R (R Z5642 u63 63) u127 127),Z2178,Z2178⟩,⟨(R (R u120 Z2891 120) u128 128),(R (R Z6714 u4 4) u68 68),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨(R u12 Z521 12),(R Z4182 u78 78),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u29 Z1473 29),(R Z5136 u78 78),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5772 u100 100),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R Z3051 u127 127),(R (R Z6807 u4 4) u68 68),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z932 u84 84),Z4490,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5276 u63 63) u100 100) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2495 49),(R (R Z5986 u4 4) u68 68),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3328,Z6905,Z3328,Z3328⟩⟩,⟨⟨Z1148,(R (R Z4708 u63 63) u127 127),Z1148,Z1148⟩,⟨Z1962,Z5501,Z1962,Z1962⟩,⟨(R u20 Z2648 20),Z6192,(R u20 Z2648 20),(R u20 Z2648 20)⟩,⟨Z3619,Z7245,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3684,Z7381,(R u65 Z30 65)⟩,⟨Z1196,(R Z4769 u72 72),Z1196,Z1196⟩,⟨Z1999,(R (R Z5543 u100 100) u103 103),Z1999,Z1999⟩,⟨(R Z2756 u56 56),Z6406,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z343,(R Z3990 u72 72),Z343,Z343⟩,⟨Z1382,(R (R (R (R Z4882 u63 63) u72 72) u103 103) u127 127),Z1382,Z1382⟩,⟨Z2217,Z5675,Z2217,Z2217⟩,⟨Z2967,(R (R Z6739 u4 4) u68 68),Z2967,Z2967⟩⟩,⟨⟨(R (R u12 (R Z590 u4 4) 12) u16 16),(R (R Z4251 u63 63) u127 127),(R (R u12 (R Z590 u4 4) 12) u16 16),(R (R u12 (R Z590 u4 4) 12) u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z5170 u78 78) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2325 109),Z5814,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3081,(R (R Z6831 u4 4) u68 68),Z3081,Z3081⟩⟩,⟨⟨(R u20 Z998 20),(R (R Z4558 u100 100) u103 103),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1789,(R Z5423 u103 103),Z1789,Z1789⟩,⟨Z2522,(R (R Z6018 u4 4) u68 68),Z2522,Z2522⟩,⟨Z3436,Z7011,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3759,Z7614,(R Z87 u68 68)⟩,⟨(R Z1225 u56 56),(R Z4807 u72 72),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z5578,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨Z2777,Z6478,Z2777,Z2777⟩⟩,⟨⟨(R u1 Z408 1),(R Z4027 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1412,(R Z5088 u78 78),Z1412,Z1412⟩,⟨Z2238,(R Z5717 u103 103),Z2238,Z2238⟩,⟨Z2987,(R (R Z6758 u4 4) u68 68),Z2987,Z2987⟩⟩,⟨⟨(R Z747 u16 16),(R Z4340 u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1553,Z5216,Z1553,Z1553⟩,⟨(R u109 Z2358 109),Z5850,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6849 u4 4) u68 68),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u93 Z1088 93),(R (R Z4619 u63 63) u127 127),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1832,(R Z5454 u100 100),Z1832,Z1832⟩,⟨(R u113 Z2555 113),Z6072,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3495,Z7100,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3813,Z7703,(R u65 Z227 65)⟩,⟨Z1316,(R Z4826 u72 72),Z1316,Z1316⟩,⟨Z2157,(R (R (R Z5616 u63 63) u100 100) u127 127),Z2157,Z2157⟩,⟨(R u120 Z2870 120),Z6588,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4150 u78 78) u100 100),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u20 (R u12 Z1433 12) 20),(R Z5116 u78 78),(R u20 (R u12 Z1433 12) 20),(R u20 (R u12 Z1433 12) 20)⟩,⟨Z2259,(R (R Z5746 u63 63) u127 127),Z2259,Z2259⟩,⟨Z3028,(R (R Z6793 u4 4) u68 68),Z3028,Z3028⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4436,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u80 Z1638 80),Z5247,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2457 u16 16),(R (R Z5960 u4 4) u68 68),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u64 Z3277 64),(R (R Z6869 u4 4) u68 68),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨Z1132,(R (R Z4672 u63 63) u127 127),Z1132,Z1132⟩,⟨Z1940,Z5479,Z1940,Z1940⟩,⟨(R u113 Z2603 113),Z6138,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3564,Z7208,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u78 78),Z3853,Z7803,(R (R Z294 u72 72) u78 78)⟩,⟨Z1348,(R Z4852 u72 72),Z1348,Z1348⟩,⟨Z2183,Z5650,Z2183,Z2183⟩,⟨(R u113 Z2921 113),(R (R Z6719 u4 4) u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z551,(R (R (R Z4187 u63 63) u78 78) u127 127),Z551,Z551⟩,⟨(R u93 Z1484 93),(R Z5141 u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2302 45),(R (R (R Z5778 u63 63) u100 100) u127 127),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3056,(R (R Z6811 u4 4) u68 68),Z3056,Z3056⟩⟩,⟨⟨(R u20 Z941 20),(R (R Z4511 u63 63) u127 127),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1733,Z5283,Z1733,Z1733⟩,⟨(R u49 Z2505 49),(R (R Z5991 u4 4) u68 68),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3339,Z6911,Z3339,Z3339⟩⟩,⟨⟨Z1155,(R (R Z4728 u63 63) u127 127),Z1155,Z1155⟩,⟨Z1968,Z5510,Z1968,Z1968⟩,⟨(R (R Z2678 u84 84) u100 100),Z6224,(R (R Z2678 u84 84) u100 100),(R (R Z2678 u84 84) u100 100)⟩,⟨Z3635,Z7258,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3649,Z7275,(R u65 Z19 65)⟩,⟨Z1169,(R (R Z4754 u72 72) u78 78),Z1169,Z1169⟩,⟨Z1974,Z5526,Z1974,Z1974⟩,⟨(R u113 Z2713 113),Z6352,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3868,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1355,(R (R Z4859 u72 72) u100 100),Z1355,Z1355⟩,⟨Z2188,(R Z5655 u103 103),Z2188,Z2188⟩,⟨(R u113 Z2939 113),(R (R Z6724 u4 4) u68 68),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z560 u76 76),Z4204,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1489 93),(R (R Z5148 u78 78) u100 100),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2314 109),(R (R (R Z5788 u63 63) u100 100) u127 127),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3061,(R (R Z6818 u4 4) u68 68),Z3061,Z3061⟩⟩,⟨⟨Z981,(R Z4523 u103 103),Z981,Z981⟩,⟨Z1756,(R Z5290 u103 103),Z1756,Z1756⟩,⟨(R u113 Z2510 113),(R (R Z5998 u4 4) u68 68),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3385,Z6950,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3708,Z7503,(R u1 Z40 1)⟩,⟨Z1201,(R Z4775 u72 72),Z1201,Z1201⟩,⟨Z2035,Z5557,Z2035,Z2035⟩,⟨(R u120 Z2763 120),Z6434,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4006 u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1394,(R (R (R Z4897 u63 63) u72 72) u127 127),Z1394,Z1394⟩,⟨Z2223,(R (R (R Z5686 u63 63) u103 103) u127 127),Z2223,Z2223⟩,⟨Z2972,(R (R Z6745 u4 4) u68 68),Z2972,Z2972⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4320,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1506 29),(R Z5176 u78 78),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2331 45),(R Z5829 u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3092,(R (R Z6836 u4 4) u68 68),Z3092,Z3092⟩⟩,⟨⟨(R u20 (R Z1010 u4 4) 20),(R (R (R Z4586 u63 63) u100 100) u127 127),(R u20 (R Z1010 u4 4) 20),(R u20 (R Z1010 u4 4) 20)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5432,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u49 Z2528 49),Z6032,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3455,Z7056,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3765,Z7653,(R u1 Z103 1)⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z4814 u72 72),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u109 Z2115 109),Z5593,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2787,Z6520,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4048 u63 63) u72 72) u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1417,(R Z5096 u78 78),Z1417,Z1417⟩,⟨Z2244,(R (R Z5724 u63 63) u127 127),Z2244,Z2244⟩,⟨Z2992,(R (R Z6766 u4 4) u68 68),Z2992,Z2992⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4366 u63 63) u127 127),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1565 29),Z5226,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2384 45),(R (R Z5856 u63 63) u127 127),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u64 Z3170 64),(R (R Z6856 u4 4) u68 68),(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨Z1111,(R Z4643 u103 103),Z1111,Z1111⟩,⟨(R Z1844 u4 4),Z5461,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2575,Z6078,Z2575,Z2575⟩,⟨Z3509,Z7120,Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z247,Z3821,Z7741,Z247⟩,⟨Z1328,(R Z4836 u72 72),Z1328,Z1328⟩,⟨Z2164,(R Z5627 u103 103),Z2164,Z2164⟩,⟨(R u120 Z2879 120),Z6648,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z4156 u78 78),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5122 u78 78),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2271,(R Z5754 u100 100),Z2271,Z2271⟩,⟨Z3041,(R (R Z6798 u4 4) u68 68),Z3041,Z3041⟩⟩,⟨⟨(R u20 Z895 20),Z4462,(R u20 Z895 20),(R u20 Z895 20)⟩,⟨(R Z1654 u128 128),Z5255,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u80 Z2474 80),(R (R Z5974 u4 4) u68 68),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R u64 (R (R Z3289 u56 56) u63 63) 64),(R (R Z6875 u4 4) u68 68),(R u64 (R (R Z3289 u56 56) u63 63) 64),(R u64 (R (R Z3289 u56 56) u63 63) 64)⟩⟩,⟨⟨Z1140,(R (R Z4690 u63 63) u127 127),Z1140,Z1140⟩,⟨Z1949,Z5489,Z1949,Z1949⟩,⟨(R u113 Z2614 113),Z6154,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3589,Z7231,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3661,Z7344,(R u65 Z23 65)⟩,⟨Z1184,(R (R Z4759 u72 72) u78 78),Z1184,Z1184⟩,⟨Z1983,(R Z5534 u103 103),Z1983,Z1983⟩,⟨Z2731,Z6360,Z2731,Z2731⟩⟩,⟨⟨Z308,Z3879,Z308,Z308⟩,⟨Z1359,(R Z4873 u72 72),Z1359,Z1359⟩,⟨Z2199,Z5660,Z2199,Z2199⟩,⟨Z2952,(R (R Z6731 u4 4) u68 68),Z2952,Z2952⟩⟩,⟨⟨(R u12 Z568 12),Z4219,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1493 93),(R (R Z5157 u78 78) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2318 109),Z5797,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3066,(R (R Z6822 u4 4) u68 68),Z3066,Z3066⟩⟩,⟨⟨(R Z986 u84 84),Z4546,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1762 u100 100),(R (R Z5297 u63 63) u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2514 113),(R (R Z6004 u4 4) u68 68),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3393,Z6987,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,Z7535,(R u1 Z45 1)⟩,⟨(R u20 Z1206 20),(R (R (R Z4783 u63 63) u72 72) u127 127),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2043,(R Z5563 u103 103),Z2043,Z2043⟩,⟨Z2770,Z6456,Z2770,Z2770⟩⟩,⟨⟨Z363,(R (R Z4012 u72 72) u100 100),Z363,Z363⟩,⟨Z1403,(R Z5058 u78 78),Z1403,Z1403⟩,⟨Z2230,(R (R Z5697 u63 63) u127 127),Z2230,Z2230⟩,⟨Z2978,(R (R Z6751 u4 4) u68 68),Z2978,Z2978⟩⟩,⟨⟨(R Z693 u16 16),(R Z4332 u100 100),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1510 29),(R Z5184 u78 78),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2335 45),(R (R (R Z5837 u63 63) u103 103) u127 127),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3099 u128 128),(R (R Z6841 u4 4) u68 68),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u29 Z1056 29),Z4594,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1820,Z5441,Z1820,Z1820⟩,⟨(R u49 Z2532 49),Z6050,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3462,Z7084,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3774,Z7667,(R u65 Z127 65)⟩,⟨(R u93 Z1286 93),(R (R Z4818 u72 72) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2128 109),Z5599,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2811 u56 56) u63 63),Z6528,(R (R Z2811 u56 56) u63 63),(R (R Z2811 u56 56) u63 63)⟩⟩,⟨⟨(R u12 Z460 12),(R Z4132 u78 78),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u20 Z1424 20),(R (R (R Z5101 u63 63) u78 78) u127 127),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u12 Z2251 12),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2996,(R (R Z6770 u4 4) u68 68),Z2996,Z2996⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),Z4416,(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1582 93),Z5232,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2397 45),(R (R Z5867 u63 63) u127 127),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3202,(R (R Z6860 u4 4) u68 68),Z3202,Z3202⟩⟩,⟨⟨Z1119,Z4652,Z1119,Z1119⟩,⟨(R u109 Z1906 109),(R Z5466 u100 100),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2579 49),Z6102,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3533,Z7145,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z263,Z3830,Z7770,Z263⟩,⟨Z1336,(R (R Z4841 u72 72) u103 103),Z1336,Z1336⟩,⟨Z2174,Z5635,Z2174,Z2174⟩,⟨(R (R u120 Z2888 120) u128 128),Z6674,(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨(R u12 Z518 12),(R Z4164 u78 78),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1468 29),(R Z5129 u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2291 u76 76),(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R Z3048 u127 127),(R (R Z6803 u4 4) u68 68),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨Z927,Z4470,Z927,Z927⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5269 u100 100) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2491 49),(R (R Z5980 u4 4) u68 68),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3320,Z6894,Z3320,Z3320⟩⟩,⟨⟨Z1145,(R (R Z4705 u63 63) u127 127),Z1145,Z1145⟩,⟨Z1956,Z5494,Z1956,Z1956⟩,⟨Z2626,Z6182,Z2626,Z2626⟩,⟨Z3615,Z7239,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3677,Z7363,(R u65 Z27 65)⟩,⟨Z1193,(R (R Z4765 u72 72) u78 78),Z1193,Z1193⟩,⟨Z1990,Z5540,Z1990,Z1990⟩,⟨Z2752,Z6392,Z2752,Z2752⟩⟩,⟨⟨Z323,(R (R Z3979 u72 72) u78 78),Z323,Z323⟩,⟨Z1370,(R (R Z4877 u72 72) u103 103),Z1370,Z1370⟩,⟨Z2210,(R Z5666 u100 100),Z2210,Z2210⟩,⟨Z2962,(R (R Z6736 u4 4) u68 68),Z2962,Z2962⟩⟩,⟨⟨(R (R u12 (R Z586 u4 4) 12) u16 16),Z4231,(R (R u12 (R Z586 u4 4) 12) u16 16),(R (R u12 (R Z586 u4 4) 12) u16 16)⟩,⟨(R u93 Z1497 93),(R Z5162 u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2322 109),Z5808,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3071 64),(R (R Z6826 u4 4) u68 68),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u20 Z993 20),(R (R Z4552 u63 63) u127 127),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1773,Z5310,Z1773,Z1773⟩,⟨(R u113 Z2518 113),(R (R Z6012 u4 4) u68 68),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3432,Z7004,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3741,Z7582,(R u65 Z69 65)⟩,⟨(R u20 Z1213 20),(R (R Z4803 u72 72) u100 100),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R Z2053 u56 56),(R (R Z5571 u63 63) u127 127),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u120 Z2774 120),Z6470,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4019 u72 72) u103 103),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1409,(R Z5070 u78 78),Z1409,Z1409⟩,⟨Z2235,(R (R Z5707 u63 63) u127 127),Z2235,Z2235⟩,⟨Z2984,(R (R Z6755 u4 4) u68 68),Z2984,Z2984⟩⟩,⟨⟨Z724,Z4336,Z724,Z724⟩,⟨(R u93 Z1531 93),(R (R (R Z5191 u63 63) u78 78) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2339 45),Z5844,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3103 u128 128),(R (R Z6845 u4 4) u68 68),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u93 Z1077 93),Z4615,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1826,Z5449,Z1826,Z1826⟩,⟨(R u113 Z2552 113),Z6060,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3467,Z7096,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z194,Z3799,Z7697,Z194⟩,⟨(R u93 Z1299 93),(R Z4823 u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2151,Z5606,Z2151,Z2151⟩,⟨(R (R Z2839 u103 103) u127 127),Z6552,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z478,(R Z4144 u78 78),Z478,Z478⟩,⟨(R u12 Z1429 12),(R Z5112 u78 78),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u12 Z2255 12),(R (R Z5737 u63 63) u127 127),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3009,(R (R Z6774 u4 4) u68 68),Z3009,Z3009⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4424,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1606,Z5244,Z1606,Z1606⟩,⟨Z2435,(R (R Z5954 u4 4) u68 68),Z2435,Z2435⟩,⟨(R Z3208 u128 128),(R (R Z6865 u4 4) u68 68),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z1124,Z4668,Z1124,Z1124⟩,⟨Z1925,Z5475,Z1925,Z1925⟩,⟨(R u49 Z2590 49),Z6130,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3546,Z7176,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z272,Z3847,Z7780,Z272⟩,⟨Z1345,(R Z4847 u72 72),Z1345,Z1345⟩,⟨Z2179,Z5644,Z2179,Z2179⟩,⟨(R (R u120 Z2892 120) u128 128),(R (R Z6715 u4 4) u68 68),(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4183 u78 78),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1474 29),(R (R (R Z5137 u63 63) u78 78) u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2297 45),(R (R (R Z5773 u63 63) u100 100) u127 127),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3052,(R (R Z6808 u4 4) u68 68),Z3052,Z3052⟩⟩,⟨⟨(R Z933 u84 84),Z4502,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5277 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2499 49),(R (R Z5988 u4 4) u68 68),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3333,Z6906,Z3333,Z3333⟩⟩,⟨⟨Z1149,Z4723,Z1149,Z1149⟩,⟨Z1963,(R (R Z5502 u63 63) u127 127),Z1963,Z1963⟩,⟨(R Z2649 u56 56),Z6206,(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3620,Z7248,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3689,Z7489,(R u65 Z31 65)⟩,⟨Z1197,(R Z4770 u72 72),Z1197,Z1197⟩,⟨Z2030,(R (R (R Z5550 u63 63) u100 100) u127 127),Z2030,Z2030⟩,⟨(R Z2757 u56 56),Z6408,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z347 u72 72),(R Z3992 u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1383,(R Z4886 u72 72),Z1383,Z1383⟩,⟨Z2218,(R (R Z5679 u63 63) u127 127),Z2218,Z2218⟩,⟨Z2968,(R (R Z6740 u4 4) u68 68),Z2968,Z2968⟩⟩,⟨⟨(R (R u12 (R Z591 u4 4) 12) u16 16),Z4313,(R (R u12 (R Z591 u4 4) 12) u16 16),(R (R u12 (R Z591 u4 4) 12) u16 16)⟩,⟨(R u29 Z1502 29),(R (R (R (R Z5171 u63 63) u78 78) u103 103) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2326 109),(R (R Z5815 u63 63) u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3082,(R (R Z6832 u4 4) u68 68),Z3082,Z3082⟩⟩,⟨⟨(R u20 Z1000 20),(R (R Z4560 u100 100) u103 103),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1791,Z5425,Z1791,Z1791⟩,⟨(R u49 Z2523 49),(R (R Z6020 u4 4) u68 68),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3439,Z7017,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z88,Z3760,Z7637,Z88⟩,⟨Z1229,(R Z4808 u72 72),Z1229,Z1229⟩,⟨Z2083,(R (R Z5580 u63 63) u127 127),Z2083,Z2083⟩,⟨Z2778,Z6496,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z434 65),(R Z4042 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1413,(R Z5090 u78 78),Z1413,Z1413⟩,⟨Z2239,Z5718,Z2239,Z2239⟩,⟨Z2988,(R (R Z6759 u4 4) u68 68),Z2988,Z2988⟩⟩,⟨⟨(R Z748 u16 16),Z4342,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1554 29),Z5219,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2360 109),(R (R Z5851 u63 63) u127 127),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6850 u4 4) u68 68),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z1091,(R (R Z4620 u63 63) u127 127),Z1091,Z1091⟩,⟨Z1835,Z5455,Z1835,Z1835⟩,⟨(R u113 Z2556 113),Z6073,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3496,Z7103,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3814,Z7708,(R u65 Z232 65)⟩,⟨Z1321,(R Z4827 u72 72),Z1321,Z1321⟩,⟨Z2158,Z5618,Z2158,Z2158⟩,⟨(R u120 Z2872 120),Z6616,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4151 u78 78) u100 100),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1440,(R (R Z5117 u78 78) u100 100),Z1440,Z1440⟩,⟨(R u12 Z2260 12),Z5750,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3029,(R (R Z6794 u4 4) u68 68),Z3029,Z3029⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4438 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u80 Z1640 80),(R Z5248 u100 100),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2466,(R (R Z5962 u4 4) u68 68),Z2466,Z2466⟩,⟨(R u64 Z3280 64),(R (R Z6870 u4 4) u68 68),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z1133,Z4676,Z1133,Z1133⟩,⟨Z1943,(R (R Z5480 u63 63) u127 127),Z1943,Z1943⟩,⟨(R u113 Z2604 113),Z6140,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3566,Z7212,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u78 78),Z3854,Z7820,(R (R Z295 u72 72) u78 78)⟩,⟨Z1349,(R Z4854 u72 72),Z1349,Z1349⟩,⟨Z2184,(R (R Z5651 u63 63) u127 127),Z2184,Z2184⟩,⟨(R u113 Z2927 113),(R (R Z6720 u4 4) u68 68),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z555,(R (R (R Z4188 u63 63) u78 78) u127 127),Z555,Z555⟩,⟨(R u93 Z1485 93),(R Z5142 u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2303 45),(R Z5780 u100 100),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 Z3057 64),(R (R Z6812 u4 4) u68 68),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u20 Z945 20),(R Z4514 u100 100),(R u20 Z945 20),(R u20 Z945 20)⟩,⟨Z1735,(R (R Z5284 u63 63) u127 127),Z1735,Z1735⟩,⟨(R u113 Z2506 113),(R (R Z5992 u4 4) u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3372,Z6914,Z3372,Z3372⟩⟩,⟨⟨Z1158,(R (R Z4730 u63 63) u127 127),Z1158,Z1158⟩,⟨Z1969,Z5516,Z1969,Z1969⟩,⟨(R u49 Z2682 49),Z6238,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3639,Z7259,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3653,Z7276,(R u65 Z20 65)⟩,⟨Z1172,(R (R Z4755 u72 72) u78 78),Z1172,Z1172⟩,⟨Z1975,Z5527,Z1975,Z1975⟩,⟨(R u113 Z2719 113),Z6354,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z300,Z3875,Z300,Z300⟩,⟨Z1356,(R (R Z4866 u72 72) u100 100),Z1356,Z1356⟩,⟨Z2189,Z5656,Z2189,Z2189⟩,⟨Z2942,(R (R Z6725 u4 4) u68 68),Z2942,Z2942⟩⟩,⟨⟨(R Z561 u76 76),Z4206,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1490 93),(R (R (R Z5149 u78 78) u100 100) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2315 109),(R Z5791 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 Z3063 64),(R (R Z6819 u4 4) u68 68),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z983 u84 84),Z4526,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1759 u100 100),(R (R (R Z5291 u63 63) u103 103) u127 127),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2511 113),(R (R Z5999 u4 4) u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3388,Z6963,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,Z7506,(R u1 Z42 1)⟩,⟨(R u20 Z1202 20),(R (R Z4776 u72 72) u103 103),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2037,(R (R Z5558 u63 63) u127 127),Z2037,Z2037⟩,⟨(R u120 Z2764 120),Z6436,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4007 u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1395,(R Z4901 u72 72),Z1395,Z1395⟩,⟨Z2224,Z5688,Z2224,Z2224⟩,⟨Z2973,(R (R Z6746 u4 4) u68 68),Z2973,Z2973⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4326,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1507 29),(R (R (R Z5177 u63 63) u78 78) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2332 45),(R Z5830 u103 103),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3093,(R (R Z6837 u4 4) u68 68),Z3093,Z3093⟩⟩,⟨⟨(R u20 (R Z1014 u4 4) 20),(R (R (R Z4587 u63 63) u100 100) u127 127),(R u20 (R Z1014 u4 4) 20),(R u20 (R Z1014 u4 4) 20)⟩,⟨(R Z1815 u100 100),(R Z5433 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2529 49),Z6034,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3456,Z7057,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3767,Z7654,(R u1 Z104 1)⟩,⟨Z1254,(R Z4815 u72 72),Z1254,Z1254⟩,⟨(R u109 Z2116 109),Z5595,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2803,Z6522,Z2803,Z2803⟩⟩,⟨⟨(R u65 Z452 65),(R Z4122 u78 78),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u12 Z1419 12),(R Z5097 u78 78),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u12 Z2246 12),(R Z5725 u103 103),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2993,(R (R Z6767 u4 4) u68 68),Z2993,Z2993⟩⟩,⟨⟨Z776,(R (R Z4367 u63 63) u127 127),Z776,Z776⟩,⟨(R u29 Z1567 29),(R Z5227 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2386 45),(R (R Z5861 u63 63) u127 127),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 Z3171 64),(R (R Z6857 u4 4) u68 68),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z1114,(R (R (R Z4646 u63 63) u103 103) u127 127),Z1114,Z1114⟩,⟨(R u45 Z1873 45),Z5462,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2576 49),Z6080,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3512,Z7124,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z256,Z3823,Z7743,Z256⟩,⟨Z1330,(R (R (R Z4837 u63 63) u72 72) u127 127),Z1330,Z1330⟩,⟨Z2165,(R (R (R Z5631 u63 63) u103 103) u127 127),Z2165,Z2165⟩,⟨(R u120 Z2882 120),Z6656,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z512,(R (R Z4159 u78 78) u103 103),Z512,Z512⟩,⟨(R (R Z1463 u76 76) u84 84),(R Z5124 u78 78),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨Z2274,(R (R (R Z5760 u63 63) u100 100) u127 127),Z2274,Z2274⟩,⟨Z3045,(R (R Z6799 u4 4) u68 68),Z3045,Z3045⟩⟩,⟨⟨(R u20 Z897 20),(R (R Z4466 u63 63) u127 127),(R u20 Z897 20),(R u20 Z897 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5256,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u80 Z2476 80),(R (R Z5976 u4 4) u68 68),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3317,(R (R Z6876 u4 4) u68 68),Z3317,Z3317⟩⟩,⟨⟨Z1142,(R (R Z4691 u63 63) u127 127),Z1142,Z1142⟩,⟨Z1951,Z5491,Z1951,Z1951⟩,⟨(R u113 Z2615 113),Z6156,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3591,Z7235,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,Z7346,(R u65 Z24 65)⟩,⟨Z1186,(R (R (R Z4760 u72 72) u78 78) u103 103),Z1186,Z1186⟩,⟨Z1984,Z5535,Z1984,Z1984⟩,⟨Z2734,Z6380,Z2734,Z2734⟩⟩,⟨⟨Z309,Z3881,Z309,Z309⟩,⟨Z1360,(R Z4874 u72 72),Z1360,Z1360⟩,⟨Z2205,Z5661,Z2205,Z2205⟩,⟨Z2953,(R (R Z6732 u4 4) u68 68),Z2953,Z2953⟩⟩,⟨⟨(R u12 Z569 12),(R Z4223 u103 103),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1494 93),(R Z5158 u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2319 109),(R (R Z5801 u63 63) u127 127),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3067,(R (R Z6823 u4 4) u68 68),Z3067,Z3067⟩⟩,⟨⟨Z988,Z4548,Z988,Z988⟩,⟨Z1763,Z5300,Z1763,Z1763⟩,⟨(R u113 Z2515 113),(R (R Z6006 u4 4) u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3395,Z6993,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3719,Z7567,(R u65 Z66 65)⟩,⟨(R u20 Z1207 20),(R Z4799 u72 72),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2045,(R Z5564 u103 103),Z2045,Z2045⟩,⟨(R u120 Z2771 120),Z6465,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z369,(R Z4015 u72 72),Z369,Z369⟩,⟨Z1406,(R Z5059 u78 78),Z1406,Z1406⟩,⟨Z2231,Z5699,Z2231,Z2231⟩,⟨Z2979,(R (R Z6752 u4 4) u68 68),Z2979,Z2979⟩⟩,⟨⟨(R Z694 u16 16),Z4333,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1527 93),(R Z5185 u78 78),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2336 45),Z5838,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3100 u128 128),(R (R Z6842 u4 4) u68 68),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u29 Z1057 29),Z4595,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1821,(R (R Z5442 u63 63) u127 127),Z1821,Z1821⟩,⟨(R u113 Z2549 113),Z6052,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3463,Z7086,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3793,Z7668,(R u65 Z128 65)⟩,⟨(R u93 Z1287 93),(R Z4819 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2133,(R Z5600 u103 103),Z2133,Z2133⟩,⟨(R (R Z2812 u56 56) u63 63),Z6538,(R (R Z2812 u56 56) u63 63),(R (R Z2812 u56 56) u63 63)⟩⟩,⟨⟨(R u12 Z471 12),(R Z4138 u78 78),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u12 Z1425 12),(R Z5104 u78 78),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u12 Z2252 12),Z5732,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z2997,(R (R Z6771 u4 4) u68 68),Z2997,Z2997⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R (R Z4418 u63 63) u127 127),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u93 Z1590 93),Z5233,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2409 109),(R (R Z5868 u63 63) u127 127),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3205 u128 128),(R (R Z6861 u4 4) u68 68),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z1120,Z4656,Z1120,Z1120⟩,⟨(R u109 Z1917 109),(R (R (R Z5472 u63 63) u100 100) u127 127),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2586 49),Z6114,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3536,Z7146,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z267,Z3842,Z7771,Z267⟩,⟨Z1337,(R Z4842 u72 72),Z1337,Z1337⟩,⟨Z2176,Z5636,Z2176,Z2176⟩,⟨(R u120 Z2889 120),Z6680,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u12 Z519 12),(R Z4179 u78 78),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1469 29),(R Z5132 u78 78),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z5769 u100 100),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3049,(R (R Z6804 u4 4) u68 68),Z3049,Z3049⟩⟩,⟨⟨(R Z930 u84 84),(R Z4474 u100 100),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5271 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2492 49),(R (R Z5982 u4 4) u68 68),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3325,Z6901,Z3325,Z3325⟩⟩,⟨⟨Z1146,(R (R Z4706 u63 63) u127 127),Z1146,Z1146⟩,⟨Z1957,(R (R Z5498 u63 63) u127 127),Z1957,Z1957⟩,⟨Z2628,Z6190,Z2628,Z2628⟩,⟨Z3616,Z7240,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3679,Z7370,(R u65 Z28 65)⟩,⟨Z1194,(R (R Z4766 u72 72) u78 78),Z1194,Z1194⟩,⟨Z1996,(R (R Z5541 u63 63) u127 127),Z1996,Z1996⟩,⟨Z2754,Z6402,Z2754,Z2754⟩⟩,⟨⟨Z326,(R Z3982 u72 72),Z326,Z326⟩,⟨Z1380,(R (R Z4880 u72 72) u103 103),Z1380,Z1380⟩,⟨Z2211,(R (R (R Z5671 u63 63) u100 100) u127 127),Z2211,Z2211⟩,⟨Z2964,(R (R Z6737 u4 4) u68 68),Z2964,Z2964⟩⟩,⟨⟨(R (R u12 (R Z587 u4 4) 12) u16 16),Z4246,(R (R u12 (R Z587 u4 4) 12) u16 16),(R (R u12 (R Z587 u4 4) 12) u16 16)⟩,⟨(R u93 Z1498 93),(R Z5163 u78 78),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2323 109),Z5809,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3072,(R (R Z6829 u4 4) u68 68),Z3072,Z3072⟩⟩,⟨⟨(R u20 Z994 20),(R Z4555 u100 100),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1774,(R (R Z5312 u63 63) u127 127),Z1774,Z1774⟩,⟨(R u113 Z2519 113),(R (R Z6014 u4 4) u68 68),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3433,Z7009,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,Z7601,(R u65 Z70 65)⟩,⟨Z1215,(R Z4804 u72 72),Z1215,Z1215⟩,⟨(R Z2054 u56 56),Z5572,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u120 Z2775 120),Z6472,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R (R Z378 u4 4) u16 16),(R Z4022 u72 72),(R (R Z378 u4 4) u16 16),(R (R Z378 u4 4) u16 16)⟩,⟨Z1410,(R Z5071 u78 78),Z1410,Z1410⟩,⟨Z2236,(R Z5710 u100 100),Z2236,Z2236⟩,⟨Z2985,(R (R Z6756 u4 4) u68 68),Z2985,Z2985⟩⟩,⟨⟨(R Z745 u16 16),(R Z4338 u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1533 93),(R (R (R Z5192 u63 63) u78 78) u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2356 109),Z5845,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3104 u128 128),(R (R Z6846 u4 4) u68 68),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u93 Z1082 93),Z4616,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1829,Z5451,Z1829,Z1829⟩,⟨(R u113 Z2553 113),Z6062,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3488,Z7098,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3810,Z7698,(R u1 Z195 1)⟩,⟨Z1304,(R Z4824 u72 72),Z1304,Z1304⟩,⟨Z2152,(R (R Z5607 u63 63) u127 127),Z2152,Z2152⟩,⟨(R u120 Z2867 120),Z6560,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z495,(R Z4146 u78 78),Z495,Z495⟩,⟨(R u20 (R u12 Z1430 12) 20),(R Z5113 u78 78),(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨(R u12 Z2257 12),Z5741,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z3021 u63 63),(R (R Z6776 u4 4) u68 68),(R Z3021 u63 63),(R Z3021 u63 63)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4426,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u64 Z1624 64),Z5245,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u64 Z2441 64),(R (R Z5956 u4 4) u68 68),(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨Z3209,(R (R Z6866 u4 4) u68 68),Z3209,Z3209⟩⟩,⟨⟨Z1127,(R (R Z4670 u63 63) u127 127),Z1127,Z1127⟩,⟨Z1936,Z5476,Z1936,Z1936⟩,⟨(R u49 Z2591 49),Z6134,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3547,Z7177,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z283,Z3850,Z7798,Z283⟩,⟨Z1346,(R (R (R Z4848 u63 63) u72 72) u127 127),Z1346,Z1346⟩,⟨Z2180,Z5645,Z2180,Z2180⟩,⟨Z2893,(R (R Z6717 u4 4) u68 68),Z2893,Z2893⟩⟩,⟨⟨Z531,(R Z4184 u78 78),Z531,Z531⟩,⟨(R u29 Z1477 29),(R Z5139 u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2298 45),(R Z5774 u100 100),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u64 Z3053 64),(R (R Z6809 u4 4) u68 68),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨Z934,Z4506,Z934,Z934⟩,⟨Z1712,Z5279,Z1712,Z1712⟩,⟨(R u49 Z2500 49),(R (R Z5989 u4 4) u68 68),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3335,Z6909,Z3335,Z3335⟩⟩,⟨⟨Z1151,(R (R Z4726 u63 63) u127 127),Z1151,Z1151⟩,⟨Z1966,(R (R Z5507 u63 63) u127 127),Z1966,Z1966⟩,⟨(R u120 Z2659 120),Z6208,(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3632,Z7250,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3690,Z7490,(R u65 Z32 65)⟩,⟨Z1198,(R Z4771 u72 72),Z1198,Z1198⟩,⟨Z2031,(R Z5551 u103 103),Z2031,Z2031⟩,⟨(R Z2758 u56 56),Z6426,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z3994 u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1388,(R Z4887 u72 72),Z1388,Z1388⟩,⟨Z2219,(R Z5682 u103 103),Z2219,Z2219⟩,⟨Z2969,(R (R Z6741 u4 4) u68 68),Z2969,Z2969⟩⟩,⟨⟨Z618,Z4314,Z618,Z618⟩,⟨(R u29 Z1503 29),(R Z5172 u78 78),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2328 109),(R (R Z5816 u63 63) u127 127),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3086,(R (R Z6833 u4 4) u68 68),Z3086,Z3086⟩⟩,⟨⟨(R u20 Z1002 20),(R Z4563 u100 100),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1811,Z5426,Z1811,Z1811⟩,⟨(R u49 Z2524 49),(R (R Z6022 u4 4) u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3451,Z7041,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3761,Z7643,(R u1 Z100 1)⟩,⟨(R u120 Z1231 120),(R Z4810 u72 72),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u45 Z2084 45),(R (R Z5585 u63 63) u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2779,Z6506,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z440 65),(R Z4044 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1414,(R Z5091 u78 78),Z1414,Z1414⟩,⟨Z2240,Z5719,Z2240,Z2240⟩,⟨Z2989,(R (R Z6761 u4 4) u68 68),Z2989,Z2989⟩⟩,⟨⟨Z750,Z4344,Z750,Z750⟩,⟨(R u29 Z1555 29),Z5220,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2361 109),(R (R Z5852 u63 63) u127 127),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6851 u4 4) u68 68),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z1095,(R Z4623 u103 103),Z1095,Z1095⟩,⟨Z1839,Z5457,Z1839,Z1839⟩,⟨(R u113 Z2557 113),Z6074,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3498,Z7105,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3816,Z7716,(R u65 Z233 65)⟩,⟨Z1322,(R Z4831 u72 72),Z1322,Z1322⟩,⟨Z2159,Z5620,Z2159,Z2159⟩,⟨(R u120 Z2873 120),Z6632,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z4152 u78 78) u100 100),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1443,(R Z5118 u78 78),Z1443,Z1443⟩,⟨(R u12 Z2261 12),(R (R Z5751 u63 63) u127 127),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3033,(R (R Z6795 u4 4) u68 68),Z3033,Z3033⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4439 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u80 Z1644 80),Z5249,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u80 Z2468 80),(R (R Z5964 u4 4) u68 68),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R u64 Z3283 64),(R (R Z6871 u4 4) u68 68),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z1134,Z4686,Z1134,Z1134⟩,⟨Z1945,(R Z5482 u103 103),Z1945,Z1945⟩,⟨(R u113 Z2605 113),Z6148,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3572,Z7216,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z296 u72 72),Z3857,Z7821,(R Z296 u72 72)⟩,⟨Z1350,(R Z4856 u72 72),Z1350,Z1350⟩,⟨Z2185,(R (R Z5652 u63 63) u127 127),Z2185,Z2185⟩,⟨(R u113 Z2928 113),(R (R Z6721 u4 4) u68 68),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z556,Z4194,Z556,Z556⟩,⟨(R u93 Z1486 93),(R Z5145 u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2306 45),(R (R (R Z5782 u63 63) u100 100) u127 127),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 Z3058 64),(R (R Z6813 u4 4) u68 68),(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨Z962,(R Z4515 u100 100),Z962,Z962⟩,⟨Z1736,(R Z5286 u103 103),Z1736,Z1736⟩,⟨(R u113 Z2507 113),(R (R Z5994 u4 4) u68 68),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3373,Z6946,Z3373,Z3373⟩⟩,⟨⟨Z1160,(R (R Z4731 u63 63) u127 127),Z1160,Z1160⟩,⟨Z1971,Z5519,Z1971,Z1971⟩,⟨(R u49 Z2687 49),Z6250,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3642,Z7265,Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30252 ok30252)
