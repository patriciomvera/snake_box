import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s26816 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260777) (lf 57349) (lf 57349)) (node (lf 12148056197) (lf 9372080980121890029592) (lf 12148056197) (lf 12148056197)) (node (lf 114912455614601) (lf 139651667968076) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986798631) (lf 130851279847436) (lf 7986798631) (lf 7986798631))) (node (node (lf 9740205143286557491204) (lf 1134992876326379548) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 64325255864357) (lf 1008893184392413214) (lf 64325255864357) (lf 64325255864357)) (node (lf 794705) (lf 1130537656821645332) (lf 794705) (lf 794705)) (node (lf 16443662547) (lf 114360350015526) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013707411) (lf 112155286855744) (lf 12013707411) (lf 12013707411)) (node (lf 12416630964) (lf 1135019264605519912) (lf 12416630964) (lf 12416630964)) (node (lf 123709622509769) (lf 1130512370469748792) (lf 123709622509769) (lf 123709622509769)) (node (lf 141304359002337) (lf 8560118002699601379364) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 48932092846103) (lf 85772107743256) (lf 48932092846103) (lf 48932092846103)) (node (lf 175926223028284) (lf 1008905279020630068) (lf 175926223028284) (lf 175926223028284)) (node (lf 12986944728738600517712) (lf 140754334695542) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3391803))) (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (node (lf 1035927981061849222) (lf 1134992876326158364) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8560226109437932765320) (lf 1130480481410842632) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108541542600) (lf 135249460641806) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 13624254603) (lf 1134996726899245086) (lf 13624254603) (lf 13624254603)) (node (lf 9002857885867424759972) (lf 86867056263198) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309182611) (lf 13154345028) (lf 16309182611) (lf 16309182611)) (node (lf 69826975260759) (lf 108864805060676) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 99516071190675) (lf 13422362691) (lf 99516071190675) (lf 99516071190675)) (node (lf 94905178124558540946620442) (lf 900819985864507438) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810643) (lf 1130531062973005892) (lf 1810643) (lf 1810643)) (node (lf 3514795) (lf 1153049059096592422) (lf 3514795) (lf 3514795))) (node (node (lf 119309428007049) (lf 900803493189976088) (lf 119309428007049) (lf 119309428007049)) (node (lf 125907840344261) (lf 109963377180726) (lf 125907840344261) (lf 125907840344261)) (node (lf 1153045214564909264) (lf 135249057988616) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3293511))) (node (node (node (lf 11074084997) (lf 734172511369134104) (lf 11074084997) (lf 11074084997)) (node (lf 1400971) (lf 100066027552796) (lf 1400971) (lf 1400971)) (node (lf 100344237589254090412032012) (lf 1130533257969762312) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8389501005) (lf 6789140490831622602772) (lf 8389501005) (lf 8389501005))) (node (node (lf 1286285) (lf 10939269166) (lf 1286285) (lf 1286285)) (node (lf 135802102669491) (lf 123155906297886) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426781003847) (lf 15972810779) (lf 65426781003847) (lf 65426781003847)) (node (lf 1024123) (lf 127557308317776) (lf 1024123) (lf 1024123))) (node (node (lf 47832447000599) (lf 123158389325908) (lf 47832447000599) (lf 47832447000599)) (node (lf 9224227824150015983770) (lf 13422362670) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321741) (lf 1130538759688732742) (lf 6510321741) (lf 6510321741)) (node (lf 3375389) (lf 8560226106682844512324) (lf 3375389) (lf 3375389))) (node (node (lf 10478164998020038606868) (lf 9297969744653746339864) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1035945575462789314) (lf 13690830912) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990819) (lf 8560117987306438590472) (lf 1990819) (lf 1990819)) (lf 3424597))) (node (node (node (lf 4764917767) (lf 734173611149213724) (lf 4764917767) (lf 4764917767)) (node (lf 11142112669538808283150) (lf 1134992876326518812) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 5436432455) (lf 936833944174329870) (lf 5436432455) (lf 5436432455)) (node (lf 139654017663206) (lf 135249997512726) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 86871016292486) (lf 13087703092) (lf 86871016292486) (lf 86871016292486)) (node (lf 9076626847213796245654) (lf 109955995140136) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571270) (lf 972867689868099620) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445872513899808129212) (lf 17181769832) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 100615985488007) (lf 1135030259721961539) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362592303) (lf 1144031961552699438) (lf 4362592303) (lf 4362592303)) (node (lf 794719) (lf 140751984590875) (lf 794719) (lf 794719)) (node (lf 3211559) (lf 9076870049835984470086) (lf 3211559) (lf 3211559))) (node (node (lf 999903581552459926) (lf 9371846792941266337816) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 48933703852101) (lf 13422461000) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241445) (lf 8560262102494514708488) (lf 15638241445) (lf 15638241445)) (lf 3539291)))) (node (node (node (node (lf 1106053) (lf 3375473) (lf 1106053) (lf 1106053)) (node (lf 30239724216359) (lf 7379409283991684235292) (lf 30239724216359) (lf 30239724216359)) (node (lf 119311039013061) (lf 17046683732) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638257863) (lf 7969930265536739541004) (lf 15638257863) (lf 15638257863))) (node (node (lf 9740205152083657170948) (lf 810734798842003486) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 101716973740197) (lf 810734798640676894) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223433) (lf 1130494776001740822) (lf 6510223433) (lf 6510223433)) (node (lf 68727329415221) (lf 135251071254566) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 7748434236364146507923) (lf 123151745310784) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416614552) (lf 14362001448) (lf 12416614552) (lf 12416614552)) (node (lf 123159866687688) (lf 1130534360702631992) (lf 123159866687688) (lf 123159866687688)) (node (lf 17249059040) (lf 9003056033251550101540) (lf 17249059040) (lf 17249059040))) (node (node (lf 48932092846089) (lf 711652307095502872) (lf 48932092846089) (lf 48932092846089)) (node (lf 581699) (lf 9371909858729212428340) (lf 581699) (lf 581699)) (node (lf 1585320401457315920) (lf 6789068426640514777096) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3473729))) (node (node (node (lf 872488965) (lf 3441021) (lf 872488965) (lf 872488965)) (node (lf 57727112241189) (lf 900805692213280796) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663051) (lf 10402988040) (lf 1663051) (lf 1663051)) (node (lf 15638249672) (lf 7674593210272011567118) (lf 15638249672) (lf 15638249672))) (node (node (lf 42333143932939) (lf 10939121704) (lf 42333143932939) (lf 42333143932939)) (node (lf 9002857885867424645268) (lf 1134993975837982750) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327403610181) (lf 13288562758) (lf 64327403610181) (lf 64327403610181)) (node (lf 140204310421719) (lf 129755526299716) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 99516071190661) (lf 1144024264971190339) (lf 99516071190661) (lf 99516071190661)) (node (lf 1548443) (lf 12214255662) (lf 1548443) (lf 1548443)) (node (lf 1827027) (lf 1130537660042870852) (lf 1827027) (lf 1827027)) (node (lf 3293449) (lf 8560181064089500958776) (lf 3293449) (lf 3293449))) (node (node (lf 972878684850667656) (lf 810731499300438040) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 918844288368394372) (lf 1008906378532257846) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1925349) (lf 7969732104954111623176) (lf 1925349) (lf 1925349)) (lf 3457357))) (node (node (node (lf 11074183301) (lf 83565971005464) (lf 11074183301) (lf 11074183301)) (node (lf 1941675) (lf 1008892084880932892) (lf 1941675) (lf 1941675)) (node (lf 130305886871693) (lf 140747891343368) (lf 130305886871693) (lf 130305886871693)) (node (lf 16980484325) (lf 8781478922788425629716) (lf 16980484325) (lf 16980484325))) (node (node (lf 112710479093893) (lf 548910) (lf 112710479093893) (lf 112710479093893)) (node (lf 101717107859607) (lf 4295344168) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151126) (lf 16846323828) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056435) (lf 135253889826896) (lf 2056435) (lf 2056435))) (node (node (lf 87421443301523) (lf 1597524) (lf 87421443301523) (lf 87421443301523)) (node (lf 8389140541) (lf 963882476215304238) (lf 8389140541) (lf 8389140541)) (node (lf 8389369941) (lf 1130531063778312272) (lf 8389369941) (lf 8389369941)) (node (lf 3522845) (lf 8707836088069808390212) (lf 3522845) (lf 3522845))) (node (node (lf 846763051944411276) (lf 9371765728147973521432) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1035945575395639430) (lf 688192) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852597349) (lf 7969876220142187741192) (lf 7852597349) (lf 7852597349)) (lf 3408215))) (node (node (node (lf 11208302727) (lf 89620667023388) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567594819598) (lf 138548935098396) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7449665551) (lf 1071941932995690510) (lf 7449665551) (lf 7449665551)) (node (lf 17047609574) (lf 101166076067876) (lf 17047609574) (lf 17047609574))) (node (node (lf 1712271) (lf 100061195821110) (lf 1712271) (lf 1712271)) (node (lf 35737953558581) (lf 123151745286184) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002144061472918) (lf 1130511269750145062) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14093884496544902398014) (lf 134156391448686) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6715326495144419672198) (lf 16913031292) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4228309023) (lf 16912449582) (lf 4228309023) (lf 4228309023)) (node (lf 8523604055) (lf 1130537662458789992) (lf 8523604055) (lf 8523604055)) (node (lf 3359023) (lf 8781695128555888640080) (lf 3359023) (lf 3359023))) (node (node (lf 303139) (lf 9371864807339775852568) (lf 303139) (lf 303139)) (node (lf 48933166948361) (lf 9298122893429356281928) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547845) (lf 1153049057083326472) (lf 16443547845) (lf 16443547845)) (lf 3440993)))) (node (node (node (node (lf 1597573) (lf 3178869) (lf 1597573) (lf 1597573)) (node (lf 56628540203047) (lf 86871887822876) (lf 56628540203047) (lf 56628540203047)) (node (lf 119310502109321) (lf 139652339056726) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911015) (lf 90169483231246) (lf 16040911015) (lf 16040911015))) (node (node (lf 13490004101) (lf 900827138461597726) (lf 13490004101) (lf 13490004101)) (node (lf 134702322573477) (lf 98966650126366) (lf 134702322573477) (lf 134702322573477)) (node (lf 15101206729) (lf 1130537656955863062) (lf 15101206729) (lf 15101206729)) (node (lf 139104664461493) (lf 114361557975096) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 15944596496389) (lf 1597504) (lf 15944596496389) (lf 15944596496389)) (node (lf 499739) (lf 17046683688) (lf 499739) (lf 499739)) (node (lf 123159866572952) (lf 891820488761327684) (lf 123159866572952) (lf 123159866572952)) (node (lf 3195139) (lf 7674674288259443916838) (lf 3195139) (lf 3195139))) (node (node (lf 101715094462613) (lf 7895918115857467949080) (lf 101715094462613) (lf 101715094462613)) (node (lf 1630403) (lf 138550545711156) (lf 1630403) (lf 1630403)) (node (lf 141302345490641) (lf 101164197019656) (lf 141302345490641) (lf 141302345490641)) (lf 3178821))) (node (node (node (lf 1409392645) (lf 3359103) (lf 1409392645) (lf 1409392645)) (node (lf 31338833158153) (lf 10469359644) (lf 31338833158153) (lf 31338833158153)) (node (lf 1053954476615417994) (lf 1130494775062216712) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906726091) (lf 1153052356020912142) (lf 15906726091) (lf 15906726091))) (node (node (lf 1155211) (lf 109964249595944) (lf 1155211) (lf 1155211)) (node (lf 65424767508519) (lf 9298059819944828796958) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726248130400632900) (lf 16846028880) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140204310192311) (lf 17181474884) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 810733705035423890) (lf 963882476215304259) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1564827) (lf 117653516058670) (lf 1564827) (lf 1564827)) (node (lf 1728715) (lf 972886381565771846) (lf 1728715) (lf 1728715)) (node (lf 3244301) (lf 1153052358839484472) (lf 3244301) (lf 3244301))) (node (node (lf 221203) (lf 83568521232408) (lf 221203) (lf 221203)) (node (lf 1630279) (lf 9298167919530025418806) (lf 1630279) (lf 1630279)) (node (lf 1925351) (lf 6789149491433807593480) (lf 1925351) (lf 1925351)) (lf 3440975))) (node (node (node (lf 1105927) (lf 918817891968114712) (lf 1105927) (lf 1105927)) (node (lf 1941669) (lf 9298059818845317169180) (lf 1941669) (lf 1941669)) (node (lf 130306960629957) (lf 1130517865075179532) (lf 130306960629957) (lf 130306960629957)) (node (lf 1957999) (lf 1153040261795479572) (lf 1957999) (lf 1957999))) (node (node (lf 25840603750411) (lf 139648916504622) (lf 25840603750411) (lf 25840603750411)) (node (lf 135801968418983) (lf 123151745138728) (lf 135801968418983) (lf 135801968418983)) (node (lf 122610110881991) (lf 16846340214) (lf 122610110881991) (lf 122610110881991)) (node (lf 14020088513050138345532) (lf 130856380121176) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 100615985504407) (lf 14362632278) (lf 100615985504407) (lf 100615985504407)) (node (lf 1548469) (lf 1144026463994478638) (lf 1548469) (lf 1548469)) (node (lf 8389369885) (lf 1130538760359821392) (lf 8389369885) (lf 8389369885)) (node (lf 3473695) (lf 8707800060372300988486) (lf 3473695) (lf 3473695))) (node (node (lf 8117414155484147122316) (lf 963853888912883736) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57729259987013) (lf 15033172032) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693637) (lf 7674737322161552801800) (lf 7315693637) (lf 7315693637)) (lf 3539287))) (node (node (node (lf 13355835527) (lf 900827138327379996) (lf 13355835527) (lf 13355835527)) (node (lf 12148170899) (lf 86865713889310) (lf 12148170899) (lf 12148170899)) (node (lf 12322920488879407054862) (lf 747682760227078164) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 7315726417) (lf 118758262374436) (lf 7315726417) (lf 7315726417))) (node (node (lf 1712265) (lf 12214362166) (lf 1712265) (lf 1712265)) (node (lf 35737953558553) (lf 918844280247222312) (lf 35737953558553) (lf 35737953558553)) (node (lf 48934106603593) (lf 972868789379727398) (lf 48934106603593) (lf 48934106603593)) (node (lf 141304358953183) (lf 17181868148) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 7896026205551489900678) (lf 1144052852273938499) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8523341855) (lf 100067638165556) (lf 8523341855) (lf 8523341855)) (node (lf 8523603999) (lf 1130534364192292972) (lf 8523603999) (lf 8523603999)) (node (lf 3424565) (lf 8707908156658962727000) (lf 3424565) (lf 3424565))) (node (node (lf 1351843) (lf 1143997876692221976) (lf 1351843) (lf 1351843)) (node (lf 57729796874249) (lf 9372081006510169096264) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 90169349013516) (lf 7449944167) (lf 7449944167)) (lf 3539297)))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 900805692213231644) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107132035209) (lf 139654889193596) (lf 128107132035209) (lf 128107132035209)) (node (lf 9076870068535266164902) (lf 114358739402766) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1138699) (lf 1008893184392585246) (lf 1138699) (lf 1138699)) (node (lf 134702591025317) (lf 8264961087021922041886) (lf 134702591025317) (lf 134702591025317)) (node (lf 7718215763) (lf 16845684774) (lf 7718215763) (lf 7718215763)) (node (lf 134706416615604) (lf 130854232637496) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 29139004465157) (lf 139646432993344) (lf 29139004465157) (lf 29139004465157)) (node (lf 516123) (lf 1008905279020367918) (lf 516123) (lf 516123)) (node (lf 778323) (lf 972885277557686299) (lf 778323) (lf 778323)) (node (lf 3318163) (lf 8781587019075087368230) (lf 3318163) (lf 3318163))) (node (node (lf 119309428007063) (lf 83565971046424) (lf 119309428007063) (lf 119309428007063)) (node (lf 55531042086981) (lf 1008906378532094006) (lf 55531042086981) (lf 55531042086981)) (node (lf 141302345441489) (lf 118756383326216) (lf 141302345441489) (lf 141302345441489)) (lf 3293509))) (node (node (node (lf 4630683653) (lf 3473791) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 8264952078723155656732) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 1130517864806744072) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501035) (lf 127553281785876) (lf 8389501035) (lf 8389501035))) (node (node (lf 13758472331) (lf 327715) (lf 13758472331) (lf 13758472331)) (node (lf 93696104730989123407855654) (lf 1008893184392724510) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1761367) (lf 16846094424) (lf 1761367) (lf 1761367)) (node (lf 1112522164304265398) (lf 130855172161606) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1237015) (lf 1144026463994478659) (lf 1237015) (lf 1237015)) (node (lf 2056371) (lf 139646432968750) (lf 2056371) (lf 2056371)) (node (lf 1663131) (lf 1130533262130511942) (lf 1663131) (lf 1663131)) (node (lf 3211543) (lf 8707755023276515573828) (lf 3211543) (lf 3211543))) (node (node (lf 1269907) (lf 1143997876691910680) (lf 1269907) (lf 1269907)) (node (lf 98531217821732469624815622) (lf 13422362688) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990891) (lf 9002758780282980319240) (lf 1990891) (lf 1990891)) (lf 3162451))) (node (node (node (lf 4764803079) (lf 10939990040) (lf 4764803079) (lf 4764803079)) (node (lf 15906349221) (lf 112160655638556) (lf 15906349221) (lf 15906349221)) (node (lf 8707800064226900869260) (lf 10403037198) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909359) (lf 114359276273686) (lf 909359) (lf 909359))) (node (node (lf 3154239495) (lf 1008905279020490804) (lf 3154239495) (lf 3154239495)) (node (lf 135801968320663) (lf 98961684070440) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415255) (lf 2097403) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304224653533) (lf 129757942218856) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 118209782161559) (lf 1135024766928781398) (lf 118209782161559) (lf 118209782161559)) (node (lf 2072765) (lf 139646433132590) (lf 2072765) (lf 2072765)) (node (lf 16980353229) (lf 1071975465952673819) (lf 16980353229) (lf 16980353229)) (node (lf 3195173) (lf 8707836089169320017990) (lf 3195173) (lf 3195173))) (node (node (lf 86441664369572064459407374) (lf 1143997876692058136) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 44535120453641) (lf 918844280784126024) (lf 44535120453641) (lf 44535120453641)) (node (lf 6778560549) (lf 8781541966586139164680) (lf 6778560549) (lf 6778560549)) (lf 3391835))) (node (node (node (lf 7305658333200028598407) (lf 107212853379100) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8929043885775664726162) (lf 10603528222) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510223437) (lf 1130522263658627092) (lf 6510223437) (lf 6510223437)) (node (lf 7986913395) (lf 135250937036836) (lf 7986913395) (lf 7986913395))) (node (node (lf 5570207763) (lf 1144014371850010678) (lf 5570207763) (lf 5570207763)) (node (lf 31339638497305) (lf 1135017065582231592) (lf 31339638497305) (lf 31339638497305)) (node (lf 53332287332425) (lf 1130533259983028262) (lf 53332287332425) (lf 53332287332425)) (node (lf 9445881521099734106302) (lf 8560036937906308562980) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 31337759301653) (lf 702645109048705048) (lf 31337759301653) (lf 31337759301653)) (node (lf 139650796011678) (lf 12080119860) (lf 139650796011678) (lf 139650796011678)) (node (lf 17114587351) (lf 1130538762373087342) (lf 17114587351) (lf 17114587351)) (node (lf 3178809) (lf 1153052362060709992) (lf 3178809) (lf 3178809))) (node (node (lf 10773132748219717271556) (lf 123155503644696) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 128106595147973) (lf 117661435084876) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986864231) (lf 114358605185036) (lf 7986864231) (lf 7986864231)) (lf 3309923))))) (node (node (node (node (node (lf 90119) (lf 3309929) (lf 90119) (lf 90119)) (node (lf 15369412773) (lf 711654505716105244) (lf 15369412773) (lf 15369412773)) (node (lf 128107668906183) (lf 14362001492) (lf 128107668906183) (lf 128107668906183)) (node (lf 6912794663) (lf 135249326424076) (lf 6912794663) (lf 6912794663))) (node (node (lf 9740205152082650513412) (lf 1144000075715338268) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 64325255864341) (lf 10603577374) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750395977) (lf 140754333892628) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880275) (lf 118758396592166) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161191059) (lf 5637693504) (lf 14161191059) (lf 14161191059)) (node (lf 101717040857240) (lf 117653516222504) (lf 101717040857240) (lf 101717040857240)) (node (lf 123709622509721) (lf 1130522266074546232) (lf 123709622509721) (lf 123709622509721)) (node (lf 17249059068) (lf 1153022670682914852) (lf 17249059068) (lf 17249059068))) (node (node (lf 31337759285257) (lf 9297861658262689251352) (lf 31337759285257) (lf 31337759285257)) (node (lf 175926223028280) (lf 12080283700) (lf 175926223028280) (lf 175926223028280)) (node (lf 12986944728738600517712) (lf 76974940848136) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3350935))) (node (node (node (lf 1597587) (lf 3375485) (lf 1597587) (lf 1597587)) (node (lf 1035927981061849222) (lf 810733698323693596) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8560262138234951729288) (lf 1130481580922486792) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638249700) (lf 17181032462) (lf 15638249700) (lf 15638249700))) (node (node (lf 13624270987) (lf 1134993975838007326) (lf 13624270987) (lf 13624270987)) (node (lf 9002857885867424759956) (lf 963857187447767070) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1089988771729391762) (lf 16845930564) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 69826975162455) (lf 114362363281476) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 99516339626131) (lf 13423370312) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564861) (lf 918834384642424878) (lf 1564861) (lf 1564861)) (node (lf 1810635) (lf 1130533261996294212) (lf 1810635) (lf 1810635)) (node (lf 3547567) (lf 1153052357631524902) (lf 3547567) (lf 3547567))) (node (node (lf 828746454143238280) (lf 918817891967893528) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 112713432342661) (lf 9298059833138968330294) (lf 112713432342661) (lf 112713432342661)) (node (lf 1153045214430691536) (lf 17180983304) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3342663))) (node (node (node (lf 13221568645) (lf 878287699444989976) (lf 13221568645) (lf 13221568645)) (node (lf 1925291) (lf 918820090991345692) (lf 1925291) (lf 1925291)) (node (lf 100344827939109294114947084) (lf 1130534357481406472) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792429645) (lf 7305739396888977145876) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 13758603405) (lf 112161125400622) (lf 13758603405) (lf 13758603405)) (node (lf 105015777091751) (lf 9298167906335885885470) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426780905495) (lf 15973179502) (lf 65426780905495) (lf 65426780905495)) (node (lf 1040507) (lf 129756331606096) (lf 1040507) (lf 1040507))) (node (node (lf 47830836371463) (lf 688163) (lf 47830836371463) (lf 47830836371463)) (node (lf 1548349) (lf 1135017065582231598) (lf 1548349) (lf 1548349)) (node (lf 8389402717) (lf 140754334302278) (lf 8389402717) (lf 8389402717)) (node (lf 3391773) (lf 8781587035567761784900) (lf 3391773) (lf 3391773))) (node (node (lf 10478164998020038606860) (lf 9371756720948718764056) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 963880284776317062) (lf 1135019264605519936) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8929278100447367282850) (lf 1153022668803866632) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473749))) (node (node (node (lf 4765048839) (lf 711654507528044572) (lf 4765048839) (lf 4765048839)) (node (lf 11142328850567594852390) (lf 117658213859356) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7449747527) (lf 1130517865209397262) (lf 7449747527) (lf 7449747527)) (node (lf 139654017663206) (lf 17181098006) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1171597) (lf 100066497396790) (lf 1171597) (lf 1171597)) (node (lf 9076653869361651826838) (lf 112155286831144) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191327264458147414166) (lf 1044925283906158628) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9335178535360133824700) (lf 130857722298476) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 118208171532423) (lf 1144037459110920259) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362592287) (lf 15033172014) (lf 4362592287) (lf 4362592287)) (node (lf 8523620447) (lf 140754334449752) (lf 8523620447) (lf 8523620447)) (node (lf 3309863) (lf 1153055658313941062) (lf 3309863) (lf 3309863))) (node (node (lf 999903581552459918) (lf 918817892505059352) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 57729796874309) (lf 1135017065582329928) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443613413) (lf 8781623031379431981064) (lf 16443613413) (lf 16443613413)) (lf 3318163)))) (node (node (node (node (lf 1138821) (lf 3408241) (lf 1138821) (lf 1138821)) (node (lf 25841275035655) (lf 7526983236581629083676) (lf 25841275035655) (lf 25841275035655)) (node (lf 128107132035269) (lf 1144052852273938516) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 8560226075896518934540) (lf 15638257831) (lf 15638257831))) (node (node (lf 10268778631) (lf 819744752982736926) (lf 10268778631) (lf 10268778631)) (node (lf 101716973740181) (lf 7527082316872943042590) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709085556937) (lf 1130511268676403222) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727329169461) (lf 17181229094) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1220629) (lf 524323) (lf 1220629) (lf 1220629)) (node (lf 516157) (lf 15033172008) (lf 516157) (lf 516157)) (node (lf 1008925627905540248) (lf 140749837656120) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17249042656) (lf 1153049058962374692) (lf 17249042656) (lf 17249042656))) (node (node (lf 10330573028832560988180) (lf 6641539518842936737816) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 614467) (lf 123157382692916) (lf 614467) (lf 614467)) (node (lf 1585320401323098192) (lf 82472499068936) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3506497))) (node (node (node (lf 1409359877) (lf 3473789) (lf 1409359877) (lf 1409359877)) (node (lf 31338833174537) (lf 918820090991198236) (lf 31338833174537) (lf 31338833174537)) (node (lf 630859) (lf 16845438984) (lf 630859) (lf 630859)) (node (lf 15638233288) (lf 8781397854696597929998) (lf 15638233288) (lf 15638233288))) (node (node (lf 42333143932933) (lf 4295295011) (lf 42333143932933) (lf 42333143932933)) (node (lf 1499191) (lf 1144001175226941470) (lf 1499191) (lf 1499191)) (node (lf 48933972254741) (lf 16845946950) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204310421687) (lf 130855037943876) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 99516339626117) (lf 1144024269602144328) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056381) (lf 1144014369366392878) (lf 2056381) (lf 2056381)) (node (lf 1827019) (lf 1130538759554515012) (lf 1827019) (lf 1827019)) (node (lf 3326217) (lf 1153040264211398712) (lf 3326217) (lf 3326217))) (node (node (lf 972878684850651272) (lf 819738698689396760) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 8412634141899923931268) (lf 12214501430) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990885) (lf 8560027915313891016712) (lf 1990885) (lf 1990885)) (lf 3490125))) (node (node (node (lf 13221666949) (lf 89620398587928) (lf 13221666949) (lf 13221666949)) (node (lf 15906201765) (lf 10469507100) (lf 15906201765) (lf 15906201765)) (node (lf 121510062301381) (lf 140754333794312) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906676941) (lf 9002839851673342902292) (lf 15906676941) (lf 15906676941))) (node (node (lf 13758472325) (lf 1597486) (lf 13758472325) (lf 13758472325)) (node (lf 135802102669479) (lf 109955994992680) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748167) (lf 16509747227) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056427) (lf 17181573200) (lf 2056427) (lf 2056427))) (node (node (lf 100615582834835) (lf 138546787287107) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094074909) (lf 1008918473160097838) (lf 4094074909) (lf 4094074909)) (node (lf 6241820701) (lf 1130533262801600592) (lf 6241820701) (lf 6241820701)) (node (lf 3359007) (lf 8781695121958818873412) (lf 3359007) (lf 3359007))) (node (node (lf 990878240020267148) (lf 900803493190172696) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1646665) (lf 1008923970718318656) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 8560172030501967134728) (lf 7047258181) (lf 7047258181)) (lf 3424599))) (node (node (node (lf 13355786375) (lf 810737553593761820) (lf 13355786375) (lf 13355786375)) (node (lf 1466419) (lf 139648446742556) (lf 1466419) (lf 1466419)) (node (lf 12322920488879407054918) (lf 1130534357884059662) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 7449976937) (lf 107763145932836) (lf 7449976937) (lf 7449976937))) (node (node (lf 1155209) (lf 963877534855512118) (lf 1155209) (lf 1155209)) (node (lf 31339772813353) (lf 524328) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798001593970114710) (lf 891803996086911014) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14093884496544365527102) (lf 135255903092846) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 7895918115861830975622) (lf 17046986878) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8523341879) (lf 17046683694) (lf 8523341879) (lf 8523341879)) (node (lf 6376054815) (lf 1130538761970434152) (lf 6376054815) (lf 6376054815)) (node (lf 3457327) (lf 1153049061915164752) (lf 3457327) (lf 3457327))) (node (node (lf 319523) (lf 963853888913047576) (lf 319523) (lf 319523)) (node (lf 57729259970569) (lf 123158724870216) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547813) (lf 1153052355618258952) (lf 16443547813) (lf 16443547813)) (lf 3473761)))) (node (node (node (node (lf 1138823) (lf 3277173) (lf 1138823) (lf 1138823)) (node (lf 56628003266567) (lf 9297870667660967264284) (lf 56628003266567) (lf 56628003266567)) (node (lf 128106595131529) (lf 138553498501216) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781959) (lf 91268994875406) (lf 16577781959) (lf 16577781959))) (node (node (lf 110511187370117) (lf 918821190502998046) (lf 110511187370117) (lf 110511187370117)) (node (lf 103916265447589) (lf 9297969747952281223198) (lf 103916265447589) (lf 103916265447589)) (node (lf 123159329734856) (lf 140754333909014) (lf 123159329734856) (lf 123159329734856)) (node (lf 138554908754148) (lf 118759604551736) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 29139004497941) (lf 138549404860480) (lf 29139004497941) (lf 29139004497941)) (node (lf 1007677) (lf 819754091852234798) (lf 1007677) (lf 1007677)) (node (lf 778333) (lf 1130512371275055172) (lf 778333) (lf 778333)) (node (lf 3219847) (lf 8560118003799113007142) (lf 3219847) (lf 3219847))) (node (node (lf 119307280507029) (lf 8264852997332330070040) (lf 119307280507029) (lf 119307280507029)) (node (lf 1663171) (lf 139650057355316) (lf 1663171) (lf 1663171)) (node (lf 123709890961617) (lf 107761266884616) (lf 123709890961617) (lf 123709890961617)) (lf 3195205))) (node (node (node (lf 2483134469) (lf 3383707) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999397) (lf 1134992876326207516) (lf 57728185999397) (lf 57728185999397)) (node (lf 1679437) (lf 1130504670667014152) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 101165002326036) (lf 16040943819) (lf 16040943819))) (node (node (lf 13758472331) (lf 112161125400616) (lf 13758472331) (lf 13758472331)) (node (lf 65424767508503) (lf 9371846796239801221150) (lf 65424767508503) (lf 65424767508503)) (node (lf 102762089264516544363790356) (lf 14496235547) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1144050111280365782) (lf 114362497499206) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 810731505810817156) (lf 1008918473160097859) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 2056383) (lf 123151745286190) (lf 2056383) (lf 2056383)) (node (lf 2056403) (lf 1130522267014070342) (lf 2056403) (lf 2056403)) (node (lf 3522835) (lf 7674737355146901635140) (lf 3522835) (lf 3522835))) (node (node (lf 221195) (lf 963853888912736280) (lf 221195) (lf 221195)) (node (lf 5839069255) (lf 138550679928886) (lf 5839069255) (lf 5839069255)) (node (lf 1990887) (lf 7969741112153366380552) (lf 1990887) (lf 1990887)) (lf 3457359))) (node (node (node (lf 1006706695) (lf 89620398899224) (lf 1006706695) (lf 1006706695)) (node (lf 1548429) (lf 9371846795140289593372) (lf 1548429) (lf 1548429)) (node (lf 130305886822541) (lf 1130531059214909452) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449927727) (lf 8781695095570539806740) (lf 7449927727) (lf 7449927727))) (node (node (lf 2080497675) (lf 139646432993326) (lf 2080497675) (lf 2080497675)) (node (lf 135801968418967) (lf 376872) (lf 135801968418967) (lf 135801968418967)) (node (lf 122610110881943) (lf 2097179) (lf 122610110881943) (lf 122610110881943)) (node (lf 114852565098911132447113276) (lf 134154915053656) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 118208171548823) (lf 14362001475) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685058205) (lf 117653516222510) (lf 12685058205) (lf 12685058205)) (node (lf 15101305037) (lf 1044953871208480856) (lf 15101305037) (lf 15101305037)) (node (lf 3490079) (lf 8781587036667273412678) (lf 3490079) (lf 3490079))) (node (node (lf 1302559) (lf 1008889885857677336) (lf 1302559) (lf 1302559)) (node (lf 40136939708425) (lf 1135030259721961536) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693605) (lf 7969885227341442498568) (lf 7315693605) (lf 7315693605)) (lf 3178841))) (node (node (node (lf 11208417415) (lf 918820090991370268) (lf 11208417415) (lf 11208417415)) (node (lf 16308936883) (lf 900806791724859422) (lf 16308936883) (lf 16308936883)) (node (lf 12322920488879407022094) (lf 1130494775867523092) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 202317522370640) (lf 127554355527716) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 114358739894408) (lf 13087719478) (lf 114358739894408) (lf 114358739894408)) (node (lf 31339772715033) (lf 109956800512040) (lf 31339772715033) (lf 31339772715033)) (node (lf 48934106603545) (lf 1130522264866586662) (lf 48934106603545) (lf 48934106603545)) (node (lf 141304358953151) (lf 17181884534) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 7896026205551422750854) (lf 702645107438092312) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819292319) (lf 9371765743541136310324) (lf 12819292319) (lf 12819292319)) (node (lf 15101321431) (lf 1130537662727225452) (lf 15101321431) (lf 15101321431)) (node (lf 3522869) (lf 8781695132953935151192) (lf 3522869) (lf 3522869))) (node (node (lf 1368227) (lf 117657945423896) (lf 1368227) (lf 1368227)) (node (lf 57730333745161) (lf 13690896460) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986815079) (lf 91268860657676) (lf 7986815079) (lf 7986815079)) (lf 3162467)))) (node (node (node (node (lf 1204363) (lf 3342711) (lf 1204363) (lf 1204363)) (node (lf 100066766635142) (lf 85767544438812) (lf 100066766635142) (lf 100066766635142)) (node (lf 128107668906121) (lf 137998775836694) (lf 128107668906121) (lf 128107668906121)) (node (lf 1908841) (lf 118756785979406) (lf 1908841) (lf 1908841))) (node (node (lf 1006739467) (lf 10940039198) (lf 1006739467) (lf 1006739467)) (node (lf 134702591025301) (lf 100066161770526) (lf 134702591025301) (lf 134702591025301)) (node (lf 5704933395) (lf 12349300792) (lf 5704933395) (lf 5704933395)) (node (lf 1135041812513980596) (lf 134152767569976) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 46732801187861) (lf 918844288233209928) (lf 46732801187861) (lf 46732801187861)) (node (lf 1007679) (lf 12080021550) (lf 1007679) (lf 1007679)) (node (lf 778315) (lf 972885282054144068) (lf 778315) (lf 778315)) (node (lf 3326211) (lf 8560262118987189125158) (lf 3326211) (lf 3326211))) (node (node (lf 101715094446217) (lf 810731499300388888) (lf 101715094446217) (lf 101715094446217)) (node (lf 46734412128261) (lf 12214337590) (lf 46734412128261) (lf 46734412128261)) (node (lf 1013431976714764496) (lf 127552476479496) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3342661))) (node (node (node (lf 4630814725) (lf 3506559) (lf 4630814725) (lf 4630814725)) (node (lf 3154468875) (lf 98966515908636) (lf 3154468875) (lf 3154468875)) (node (lf 59928820162573) (lf 1130522262853320712) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742797) (lf 129752305074196) (lf 7315742797) (lf 7315742797))) (node (node (lf 10537246853) (lf 1335336) (lf 10537246853) (lf 10537246853)) (node (lf 93696104730989123407855638) (lf 10603888670) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426915254343) (lf 15570526312) (lf 65426915254343) (lf 65426915254343)) (node (lf 1144050110474928310) (lf 135253218738246) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 17044108140563) (lf 1144026468625399884) (lf 17044108140563) (lf 17044108140563)) (node (lf 1400987) (lf 918844280247222318) (lf 1400987) (lf 1400987)) (node (lf 9224371956932425629850) (lf 1071965573368102982) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3277079) (lf 8781541999571487998020) (lf 3277079) (lf 3277079))) (node (node (lf 1269899) (lf 810731500105793560) (lf 1269899) (lf 1269899)) (node (lf 127008023060679) (lf 1135017065582231616) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925315) (lf 1153012773199069192) (lf 1925315) (lf 1925315)) (lf 3293523))) (node (node (node (lf 1543626759) (lf 10201096216) (lf 1543626759) (lf 1543626759)) (node (lf 15906152589) (lf 9298077833243826683932) (lf 15906152589) (lf 15906152589)) (node (lf 8707854109071898132620) (lf 16845488142) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735147) (lf 118757322850326) (lf 8523735147) (lf 8523735147))) (node (node (lf 3154370575) (lf 12080021539) (lf 3154370575) (lf 3154370575)) (node (lf 7010591510958326464662) (lf 1008905279020367912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164807) (lf 747687708499165220) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664527037) (lf 130857453863016) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 100615985488019) (lf 15033172035) (lf 100615985488019) (lf 100615985488019)) (node (lf 16980091037) (lf 1008923970718318638) (lf 16980091037) (lf 16980091037)) (node (lf 14832738461) (lf 1130534362850115672) (lf 14832738461) (lf 14832738461)) (node (lf 3227941) (lf 8707908146763358076998) (lf 3227941) (lf 3227941))) (node (node (lf 105014031999119) (lf 900803493995544600) (lf 105014031999119) (lf 105014031999119)) (node (lf 57730333745223) (lf 112163608428616) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906709733) (lf 1153030365385375752) (lf 15906709733) (lf 15906709733)) (lf 3440987))) (node (node (node (lf 1122313) (lf 10940022812) (lf 1122313) (lf 1122313)) (node (lf 1482805) (lf 86865713938462) (lf 1482805) (lf 1482805)) (node (lf 663629) (lf 1044920335634071572) (lf 663629) (lf 663629)) (node (lf 7852679251) (lf 17181212708) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570224147) (lf 109955995140131) (lf 5570224147) (lf 5570224147)) (node (lf 35737953443865) (lf 1144024264971190312) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332287332377) (lf 1130537658029604902) (lf 53332287332377) (lf 53332287332377)) (node (lf 9445881521099733975230) (lf 8781397866791225835556) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 48929945346069) (lf 7379400274593406222360) (lf 48929945346069) (lf 48929945346069)) (node (lf 1441187619047702584) (lf 1144013269854847028) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 14967038111) (lf 140753461166107) (lf 14967038111) (lf 14967038111)) (node (lf 3211577) (lf 1153055660595642472) (lf 3211577) (lf 3211577))) (node (node (lf 10773348921001831055364) (lf 9298167903037351002136) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 110514274869385) (lf 123158993305676) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927751) (lf 118756651761676) (lf 7449927751) (lf 7449927751)) (lf 3342691))))) (node (node (node (node (node (lf 286739) (lf 3342697) (lf 286739) (lf 286739)) (node (lf 1026919682161262724) (lf 711654506118758428) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 119310502125705) (lf 15033172052) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040927463) (lf 17181016076) (lf 16040927463) (lf 16040927463))) (node (node (lf 79791760605869319544422404) (lf 89620801191966) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 64324987297813) (lf 1134993975837835294) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436448841) (lf 10403102742) (lf 5436448841) (lf 5436448841)) (node (lf 16309182643) (lf 127554489745446) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013723795) (lf 123151745286179) (lf 12013723795) (lf 12013723795)) (node (lf 101717040857240) (lf 123151745450024) (lf 101717040857240) (lf 101717040857240)) (node (lf 119311441666201) (lf 1130531062167699512) (lf 119311441666201) (lf 119311441666201)) (node (lf 141304291885280) (lf 8560262117887677497380) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 48929945329673) (lf 9371648634557661675544) (lf 48929945329673) (lf 48929945329673)) (node (lf 175926223011896) (lf 1144013269855010868) (lf 175926223011896) (lf 175926223011896)) (node (lf 1585320401457348696) (lf 78074452492296) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3375425))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833174565) (lf 819740897712652316) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262142083443769480) (lf 1130484879457419272) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 128108541542600) (lf 8560027918612425900046) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7453250302387237781643) (lf 1135014319085289502) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002839869819446395028) (lf 1008893184392560670) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327135158341) (lf 13288128539) (lf 64327135158341) (lf 64327135158341)) (node (lf 69826975031351) (lf 118760409858116) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 86321931657349) (lf 1135017065582231619) (lf 86321931657349) (lf 86321931657349)) (node (lf 1548467) (lf 963870381587218478) (lf 1548467) (lf 1548467)) (node (lf 2056413) (lf 1130534361507938372) (lf 2056413) (lf 2056413)) (node (lf 3178761) (lf 7305793459875714990136) (lf 3178761) (lf 3178761))) (node (node (lf 972861642219094152) (lf 963853888912687128) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 125907840311429) (lf 112162400469046) (lf 125907840311429) (lf 125907840311429)) (node (lf 106994141370981130044981282) (lf 6125057697579801018376) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375437))) (node (node (node (lf 10000375941) (lf 734173610880778264) (lf 10000375941) (lf 10000375941)) (node (lf 1400997) (lf 85767544635420) (lf 1400997) (lf 1400997)) (node (lf 114912724082885) (lf 1130537656016338952) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980484331) (lf 7674674278363839266836) (lf 16980484331) (lf 16980484331))) (node (node (lf 1679501) (lf 123156241842222) (lf 1679501) (lf 1679501)) (node (lf 105015777091735) (lf 138549069316126) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215151174) (lf 16846274670) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2072827) (lf 130855843250256) (lf 2072827) (lf 2072827))) (node (node (lf 47832447049751) (lf 1335380) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362575925) (lf 1144024264971190318) (lf 4362575925) (lf 4362575925)) (node (lf 6510321693) (lf 1130522267685158992) (lf 6510321693) (lf 6510321693)) (node (lf 3440925) (lf 1153035866970128452) (lf 3440925) (lf 3440925))) (node (node (lf 85837127663780156267462668) (lf 100065759117336) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1035937878814244998) (lf 117653516222528) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1876069) (lf 7305793433487435923464) (lf 1876069) (lf 1876069)) (lf 3539285))) (node (node (node (lf 9597689991) (lf 878288799225069596) (lf 9597689991) (lf 9597689991)) (node (lf 11142328842320922066958) (lf 123155772080156) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 5436399631) (lf 1044920335231418382) (lf 5436399631) (lf 5436399631)) (node (lf 16040935654) (lf 1153022669743390742) (lf 16040935654) (lf 16040935654))) (node (node (lf 1171593) (lf 107214598045750) (lf 1171593) (lf 1171593)) (node (lf 9076653868811560468630) (lf 5637668904) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571222) (lf 1130504672680280102) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2089087) (lf 135255768875116) (lf 2089087) (lf 2089087))) (node (node (lf 118209782210711) (lf 16912769148) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523358271) (lf 1135030259721961518) (lf 8523358271) (lf 8523358271)) (node (lf 6510338079) (lf 1130533264412213352) (lf 6510338079) (lf 6510338079)) (node (lf 3326247) (lf 8560262142076933308496) (lf 3326247) (lf 3326247))) (node (node (lf 8191210140077751713934) (lf 112160387203096) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 44535120437257) (lf 1144024264971288648) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676933) (lf 8781695088973470040072) (lf 15906676933) (lf 15906676933)) (lf 3375457)))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 1204357) (lf 1204357)) (node (lf 56628003282983) (lf 711654508668895260) (lf 56628003282983) (lf 56628003282983)) (node (lf 114912455598217) (lf 123159664394326) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577847527) (lf 8707836057283482812428) (lf 16577847527) (lf 16577847527))) (node (node (lf 13490004103) (lf 89620801388574) (lf 13490004103) (lf 13490004103)) (node (lf 134702591025331) (lf 810734799982854174) (lf 134702591025331) (lf 134702591025331)) (node (lf 14027432137) (lf 1130522263792844822) (lf 14027432137) (lf 14027432137)) (node (lf 13724904574675183108148) (lf 107764488110136) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 15944596496403) (lf 1335360) (lf 15944596496403) (lf 15944596496403)) (node (lf 499763) (lf 1135030259721961512) (lf 499763) (lf 499763)) (node (lf 123159866687640) (lf 140754334187576) (lf 123159866687640) (lf 123159866687640)) (node (lf 3162371) (lf 1153052357497307172) (lf 3162371) (lf 3162371))) (node (node (lf 10330573028832560988168) (lf 711652308303462424) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 680003) (lf 9298167918430513791028) (lf 680003) (lf 680003)) (node (lf 123710025179345) (lf 90169080578056) (lf 123710025179345) (lf 123710025179345)) (lf 3522881))) (node (node (node (lf 2483101701) (lf 3506557) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999399) (lf 963856087935991836) (lf 57728185999399) (lf 57728185999399)) (node (lf 15772262603) (lf 738675560167014408) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 1153022669206519822) (lf 7449976939) (lf 7449976939))) (node (node (lf 1207006482449645572) (lf 10939269160) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 31339772796967) (lf 7527172388865490616350) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327403610133) (lf 13959913552) (lf 64327403610133) (lf 64327403610133)) (node (lf 140204310323415) (lf 134153572876356) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 6641530511650192507012) (lf 112155823800387) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564851) (lf 109955995140142) (lf 1564851) (lf 1564851)) (node (lf 2056415) (lf 140754334285892) (lf 2056415) (lf 2056415)) (node (lf 3178765) (lf 8781695115361749106744) (lf 3178765) (lf 3178765))) (node (node (lf 237595) (lf 83567179055128) (lf 237595) (lf 237595)) (node (lf 1026930679425286276) (lf 117659958689846) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876163) (lf 9002749773083725561864) (lf 1876163) (lf 1876163)) (lf 3359055))) (node (node (node (lf 13221798021) (lf 810737553325326360) (lf 13221798021) (lf 13221798021)) (node (lf 1548453) (lf 1134992876326354972) (lf 1548453) (lf 1548453)) (node (lf 130306155323589) (lf 10403020812) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980484301) (lf 9076626827968315326484) (lf 16980484301) (lf 16980484301))) (node (node (lf 13758603405) (lf 138549404860462) (lf 13758603405) (lf 13758603405)) (node (lf 135802102669463) (lf 112155286683688) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415315) (lf 16510050422) (lf 135804250415315) (lf 135804250415315)) (node (lf 2072701) (lf 127557845188696) (lf 2072701) (lf 2072701))) (node (node (lf 118207768879251) (lf 138551552344148) (lf 118207768879251) (lf 118207768879251)) (node (lf 8389107765) (lf 13690830894) (lf 8389107765) (lf 8389107765)) (node (lf 8389369933) (lf 1071971067906097179) (lf 8389369933) (lf 8389369933)) (node (lf 3408159) (lf 1153049061109858372) (lf 3408159) (lf 3408159))) (node (node (lf 990895282651873428) (lf 918817891968090136) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 44535120453701) (lf 14362001472) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258149) (lf 8781532959386884407304) (lf 7047258149) (lf 7047258149)) (lf 3473751))) (node (node (node (lf 10134610055) (lf 85766202220572) (lf 10134610055) (lf 10134610055)) (node (lf 3691421747) (lf 9372080982320913285148) (lf 3691421747) (lf 3691421747)) (node (lf 12322848423588385046542) (lf 10403086356) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 7449976913) (lf 108862657576996) (lf 7449976913) (lf 7449976913))) (node (node (lf 14026907785) (lf 1008906378532118582) (lf 14026907785) (lf 14026907785)) (node (lf 31339772813337) (lf 138546787123240) (lf 31339772813337) (lf 31339772813337)) (node (lf 1777753) (lf 1130512369261789222) (lf 1777753) (lf 1777753)) (node (lf 115457101795695841518534718) (lf 17181818990) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 7896026205551489900690) (lf 17046683715) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4228243487) (lf 1144052852273938478) (lf 4228243487) (lf 4228243487)) (node (lf 1040479) (lf 140753058881640) (lf 1040479) (lf 1040479)) (node (lf 3506479) (lf 9076870055333542608976) (lf 3506479) (lf 3506479))) (node (node (lf 352291) (lf 10201235480) (lf 352291) (lf 352291)) (node (lf 57730333810761) (lf 138551887888456) (lf 57730333810761) (lf 57730333810761)) (node (lf 15369543845) (lf 1153055654153191432) (lf 15369543845) (lf 15369543845)) (lf 3490145)))) (node (node (node (node (lf 1204359) (lf 3309941) (lf 1204359) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 810733698323644444) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107668971721) (lf 139653010145376) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577781927) (lf 101164599672846) (lf 16577781927) (lf 16577781927))) (node (node (lf 13490135177) (lf 86867056287774) (lf 13490135177) (lf 13490135177)) (node (lf 103916265447573) (lf 819741997895434270) (lf 103916265447573) (lf 103916265447573)) (node (lf 1728595) (lf 11007123492) (lf 1728595) (lf 1728595)) (node (lf 1135041812513980596) (lf 127555697705016) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 46731190542357) (lf 138546787147840) (lf 46731190542357) (lf 46731190542357)) (node (lf 516147) (lf 98960341893166) (lf 516147) (lf 516147)) (node (lf 761931) (lf 936856480001851419) (lf 761931) (lf 761931)) (node (lf 3260675) (lf 1153022670817132582) (lf 3260675) (lf 3260675))) (node (node (lf 101715094462601) (lf 86871619387416) (lf 101715094462601) (lf 101715094462601)) (node (lf 1728707) (lf 9372080995515052818484) (lf 1728707) (lf 1728707)) (node (lf 141302345474265) (lf 108860778528776) (lf 141302345474265) (lf 141302345474265)) (lf 3227973))) (node (node (node (lf 4630618117) (lf 3408255) (lf 4630618117) (lf 4630618117)) (node (lf 57727112224777) (lf 1144000075715166236) (lf 57727112224777) (lf 57727112224777)) (node (lf 42336231399437) (lf 1130511267736879112) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234301610) (lf 114359142055956) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10537246859) (lf 112163272884264) (lf 10537246859) (lf 10537246859)) (node (lf 65424633159703) (lf 8265060166213724373022) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726248130400632852) (lf 14496784472) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144050111280365750) (lf 118760544075846) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 810733704834072708) (lf 13690830915) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1466539) (lf 524334) (lf 1466539) (lf 1466539)) (node (lf 1728667) (lf 1044943975603830854) (lf 1728667) (lf 1728667)) (node (lf 3277077) (lf 7969885260326791331908) (lf 3277077) (lf 3277077))) (node (node (lf 1286299) (lf 10200924184) (lf 1286299) (lf 1286299)) (node (lf 6912811079) (lf 139650191573046) (lf 6912811079) (lf 6912811079)) (node (lf 1892547) (lf 8560036922513145774088) (lf 1892547) (lf 1892547)) (lf 3490127))) (node (node (node (lf 1543577607) (lf 107212584943640) (lf 1543577607) (lf 1543577607)) (node (lf 1941693) (lf 918820091528314908) (lf 1941693) (lf 1941693)) (node (lf 8707854109071898132676) (lf 1130533258238197772) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1040495) (lf 101165136543766) (lf 1040495) (lf 1040495))) (node (node (lf 3154239499) (lf 98966985932852) (lf 3154239499) (lf 3154239499)) (node (lf 105015642742935) (lf 98960341893160) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804250415303) (lf 2097307) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304224719085) (lf 135254426697816) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 100615582834823) (lf 14362894422) (lf 100615582834823) (lf 100615582834823)) (node (lf 16980091061) (lf 123151745450030) (lf 16980091061) (lf 16980091061)) (node (lf 16980386013) (lf 1130531064315183192) (lf 16980386013) (lf 16980386013)) (node (lf 3522847) (lf 1153035867104346182) (lf 3522847) (lf 3522847))) (node (node (lf 10551960982613777399830) (lf 10201071640) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 48933703852103) (lf 16912449600) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852564549) (lf 8560181037701221892104) (lf 7852564549) (lf 7852564549)) (lf 3277145))) (node (node (node (lf 13355901063) (lf 918841536836894748) (lf 13355901063) (lf 13355901063)) (node (lf 12282388627) (lf 86867056066590) (lf 12282388627) (lf 12282388627)) (node (lf 1712209) (lf 1130511268542185492) (lf 1712209) (lf 1712209)) (node (lf 202317522337872) (lf 129753378816036) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 1204243) (lf 1135007172595253302) (lf 1204243) (lf 1204243)) (node (lf 35737953542185) (lf 963880277192015912) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332287348809) (lf 1044926383417786406) (lf 53332287348809) (lf 53332287348809)) (node (lf 141304358887615) (lf 6789149506826970382372) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1253401) (lf 702645107840745496) (lf 1253401) (lf 1253401)) (node (lf 17114325175) (lf 963869282075672628) (lf 17114325175) (lf 17114325175)) (node (lf 17114603743) (lf 140754334613612) (lf 17114603743) (lf 17114603743)) (node (lf 3359031) (lf 1153049062452035672) (lf 3359031) (lf 3359031))) (node (node (lf 1400995) (lf 9298122867041077215256) (lf 1400995) (lf 1400995)) (node (lf 114912455614661) (lf 1135019264605585484) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274567) (lf 101164465455116) (lf 7047274567) (lf 7047274567)) (lf 3195235)))) (node (node (node (node (lf 1335435) (lf 3449251) (lf 1335435) (lf 1335435)) (node (lf 126456052375714) (lf 1008892084880736284) (lf 126456052375714) (lf 126456052375714)) (node (lf 8560262142083443769540) (lf 137999849668635) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047028777) (lf 127552879132686) (lf 7047028777) (lf 7047028777))) (node (node (lf 2885787659) (lf 10603749406) (lf 2885787659) (lf 2885787659)) (node (lf 134702322458773) (lf 900806791725056030) (lf 134702322458773) (lf 134702322458773)) (node (lf 102158438002440724053245970) (lf 13153894427) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 138554908639412) (lf 135252279214136) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 83418980840614172431630340) (lf 1008916278633300040) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 417835) (lf 1135006070465789998) (lf 417835) (lf 417835)) (node (lf 104576584825608356753915930) (lf 1130522266879852612) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3449251) (lf 8781695105466144456742) (lf 3449251) (lf 3449251))) (node (node (lf 119307280490633) (lf 819738698689347608) (lf 119307280490633) (lf 119307280490633)) (node (lf 97926681079912863791333380) (lf 7527172402059630149686) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214564942040) (lf 129751499767816) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3162439))) (node (node (node (lf 9463472261) (lf 3539327) (lf 9463472261) (lf 9463472261)) (node (lf 7181033515) (lf 9297969746852769595420) (lf 7181033515) (lf 7181033515)) (node (lf 59928551661581) (lf 1044920334828765192) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389501029) (lf 130851816718356) (lf 8389501029) (lf 8389501029))) (node (node (lf 1155205) (lf 139648916504616) (lf 1155205) (lf 1155205)) (node (lf 101717107957927) (lf 1134993975838146590) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106488855) (lf 16846225512) (lf 48934106488855) (lf 48934106488855)) (node (lf 9372058511608756486326) (lf 17181491270) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 30238650343447) (lf 117653516222531) (lf 30238650343447) (lf 30238650343447)) (node (lf 2056363) (lf 109956800512046) (lf 2056363) (lf 2056363)) (node (lf 1810525) (lf 1130534361642156102) (lf 1810525) (lf 1810525)) (node (lf 3326231) (lf 1153030369411907652) (lf 3326231) (lf 3326231))) (node (node (lf 1286173) (lf 7527082313574408159256) (lf 1286173) (lf 1286173)) (node (lf 118210990497927) (lf 1144024264971190336) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925283) (lf 7231952413996934955016) (lf 1925283) (lf 1925283)) (lf 3375445))) (node (node (node (lf 2617368583) (lf 13087473688) (lf 2617368583) (lf 2617368583)) (node (lf 1062952877562298508) (lf 1008892084881096732) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 8707854107422429315212) (lf 1130511268139532302) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735143) (lf 127553416003606) (lf 8523735143) (lf 8523735143))) (node (node (lf 10671480971) (lf 12080930868) (lf 10671480971) (lf 10671480971)) (node (lf 9076653869361651925158) (lf 12080021544) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068487) (lf 882795697320525860) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445872513900345131196) (lf 134155988795496) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 118208171532435) (lf 15033983072) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564735) (lf 14362001454) (lf 1564735) (lf 1564735)) (node (lf 16980353181) (lf 1130537661385048152) (lf 16980353181) (lf 16980353181)) (node (lf 3309861) (lf 8781695123058330501190) (lf 3309861) (lf 3309861))) (node (node (lf 855771350710796430) (lf 109961363914776) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 48933166964745) (lf 9298077857433082495048) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443580645) (lf 8560226073697495678984) (lf 16443580645) (lf 16443580645)) (lf 3473755))) (node (node (node (lf 40134926082057) (lf 10469531676) (lf 40134926082057) (lf 40134926082057)) (node (lf 64324987412501) (lf 900806791724908574) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510223433) (lf 1130531059751780372) (lf 6510223433) (lf 6510223433)) (node (lf 7986896979) (lf 101166210285606) (lf 7986896979) (lf 7986896979))) (node (node (lf 82814444134824463330082835) (lf 109962102112320) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11511025036863824265240) (lf 1008918473160097832) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 48933972287513) (lf 140754334040102) (lf 48933972287513) (lf 48933972287513)) (node (lf 9445881521099197104318) (lf 9002758795676143108132) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 31337759301641) (lf 7526974227183351070744) (lf 31337759301641) (lf 31337759301641)) (node (lf 1441187619047702584) (lf 900818887158333492) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17114587295) (lf 140754334629998) (lf 17114587295) (lf 17114587295)) (node (lf 3277113) (lf 1153056760509939822) (lf 3277113) (lf 3277113))) (node (node (lf 88255274414891845003001860) (lf 138548666662936) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 119311039013063) (lf 9298167931624653324364) (lf 119311039013063) (lf 119311039013063)) (node (lf 7449927719) (lf 127552744914956) (lf 7449927719) (lf 7449927719)) (lf 3178857))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 711654507326717980) (lf 1368103) (lf 1368103)) (node (lf 128106595147913) (lf 16912449620) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577798375) (lf 7969876222341210996748) (lf 16577798375) (lf 16577798375))) (node (node (lf 9740205152083657170950) (lf 89620801241118) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 93091568025198314593337364) (lf 1144001175226794014) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510223437) (lf 16845553686) (lf 6510223437) (lf 6510223437)) (node (lf 2007157) (lf 130853024677926) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 123156241842240) (lf 14161207443) (lf 14161207443)) (node (lf 12416630936) (lf 688168) (lf 12416630936) (lf 12416630936)) (node (lf 123709622395033) (lf 1130533261190987832) (lf 123709622395033) (lf 123709622395033)) (node (lf 141304291885280) (lf 8781695104366632828964) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 48932092846101) (lf 711652306692849688) (lf 48932092846101) (lf 48932092846101)) (node (lf 565315) (lf 117659824472116) (lf 565315) (lf 565315)) (node (lf 1585320401457348688) (lf 81372987424776) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3408193))) (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (node (lf 22542605918217) (lf 85766202310684) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443753096) (lf 1130485978969063432) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108541542600) (lf 8781388847497343172622) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1155085) (lf 1144021518340046878) (lf 1155085) (lf 1155085)) (node (lf 9002857884217955877012) (lf 10603724830) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135158293) (lf 13288824902) (lf 64327135158293) (lf 64327135158293)) (node (lf 13798700558169410289718) (lf 127556503011396) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 99516339658901) (lf 1135017070347386952) (lf 99516339658901) (lf 99516339658901)) (node (lf 1548459) (lf 1008906378532012078) (lf 1548459) (lf 1548459)) (node (lf 1810587) (lf 1098986069003108379) (lf 1810587) (lf 1810587)) (node (lf 3211529) (lf 8560172056890246201400) (lf 3211529) (lf 3211529))) (node (node (lf 7969822186296669536392) (lf 10200875032) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1026932878649893058) (lf 9298077847537477845046) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1892581) (lf 6789140484234552836104) (lf 1892581) (lf 1892581)) (lf 3391821))) (node (node (node (lf 13221601413) (lf 878288798956634136) (lf 13221601413) (lf 13221601413)) (node (lf 1400973) (lf 963856087936139292) (lf 1400973) (lf 1400973)) (node (lf 130305886871749) (lf 1130538755527983112) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726093) (lf 8560117993903508357140) (lf 15906726093) (lf 15906726093))) (node (node (lf 10537246853) (lf 376867) (lf 10537246853) (lf 10537246853)) (node (lf 135802505339063) (lf 139648580960286) (lf 135802505339063) (lf 135802505339063)) (node (lf 103366625961301253300994070) (lf 16375832692) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2089211) (lf 134154378182736) (lf 2089211) (lf 2089211))) (node (node (lf 84023517546404981246148614) (lf 688195) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362575901) (lf 112155823800366) (lf 4362575901) (lf 4362575901)) (node (lf 6241820749) (lf 1044949473161969744) (lf 6241820749) (lf 6241820749)) (node (lf 3490077) (lf 8560262135479863541828) (lf 3490077) (lf 3490077))) (node (node (lf 121506572181645) (lf 9297978751853001097240) (lf 121506572181645) (lf 121506572181645)) (node (lf 8486466154191170060422) (lf 123151745450048) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315726437) (lf 7674728314962298044424) (lf 7315726437) (lf 7315726437)) (lf 3359063))) (node (node (node (lf 10134560903) (lf 89620666974236) (lf 10134560903) (lf 10134560903)) (node (lf 11142328850567594852366) (lf 9298167905236374257692) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7449747471) (lf 1130531059349127182) (lf 7449747471) (lf 7449747471)) (node (lf 17047609578) (lf 91270471270436) (lf 17047609578) (lf 17047609578))) (node (node (lf 14026924169) (lf 918834384642531382) (lf 14026924169) (lf 14026924169)) (node (lf 1515577) (lf 117653516058664) (lf 1515577) (lf 1515577)) (node (lf 9076770979996205891734) (lf 882796796832153638) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14093884496544902529118) (lf 17181802604) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 118209782145159) (lf 16912449603) (lf 118209782145159) (lf 118209782145159)) (node (lf 4228309039) (lf 1144037459110920238) (lf 4228309039) (lf 4228309039)) (node (lf 778327) (lf 1130534363923857512) (lf 778327) (lf 778327)) (node (lf 3162411) (lf 8707836094666878156880) (lf 3162411) (lf 3162411))) (node (node (lf 1335331) (lf 9298077831044803428376) (lf 1335331) (lf 1335331)) (node (lf 57730333745221) (lf 117661166649416) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676901) (lf 9003056017858387312648) (lf 15906676901) (lf 15906676901)) (lf 3408225)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 30239724199943) (lf 8264852999531353325596) (lf 30239724199943) (lf 30239724199943)) (node (lf 128107668906181) (lf 138552827412566) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911047) (lf 82472901722126) (lf 16040911047) (lf 16040911047))) (node (node (lf 10268778629) (lf 900806791725080606) (lf 10268778629) (lf 10268778629)) (node (lf 99517816152213) (lf 8264952079822667284510) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101206733) (lf 1130531059885998102) (lf 15101206733) (lf 15101206733)) (node (lf 139104664576181) (lf 108863999754296) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 29139004465171) (lf 548928) (lf 29139004465171) (lf 29139004465171)) (node (lf 499755) (lf 16912449576) (lf 499755) (lf 499755)) (node (lf 119311374549144) (lf 891820483057057819) (lf 119311374549144) (lf 119311374549144)) (node (lf 3187075) (lf 1153055656032239652) (lf 3187075) (lf 3187075))) (node (node (lf 84122774184073) (lf 711652309645639704) (lf 84122774184073) (lf 84122774184073)) (node (lf 1614019) (lf 9371954894725486215220) (lf 1614019) (lf 1614019)) (node (lf 141302345490649) (lf 91268592222216) (lf 141302345490649) (lf 141302345490649)) (lf 3547567))) (node (node (node (lf 4630585349) (lf 3539325) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241161) (lf 1008892084880785436) (lf 57727112241161) (lf 57727112241161)) (node (lf 13758980235) (lf 747682759421771784) (lf 13758980235) (lf 13758980235)) (node (lf 16040960235) (lf 8781587005880947834894) (lf 16040960235) (lf 16040960235))) (node (node (lf 10537246859) (lf 109955995164712) (lf 10537246859) (lf 10537246859)) (node (lf 31339772698647) (lf 109961766567966) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135043605) (lf 13959651408) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204310323383) (lf 135253084520516) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 702645114753925252) (lf 112163272949836) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1564843) (lf 5637668910) (lf 1564843) (lf 1564843)) (node (lf 1826971) (lf 1130517868967493702) (lf 1826971) (lf 1826971)) (node (lf 3195149) (lf 1153049060304551992) (lf 3195149) (lf 3195149))) (node (node (lf 253979) (lf 918817891967942680) (lf 253979) (lf 253979)) (node (lf 1026932878448541828) (lf 123157516910646) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876131) (lf 1153011673687425032) (lf 1876131) (lf 1876131)) (lf 3408207))) (node (node (node (lf 7231862348606289805445) (lf 878301993096364056) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351821) (lf 109961632350236) (lf 1351821) (lf 1351821)) (node (lf 114912724033677) (lf 1130512367516958732) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135037413930598604) (lf 1153022669609173012) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1171471) (lf 138546787147822) (lf 1171471) (lf 1171471)) (node (lf 100617327796375) (lf 5637521448) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748119) (lf 16509788278) (lf 119311441748119) (lf 119311441748119)) (node (lf 14020088513050675216444) (lf 129756868477016) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 87421443301511) (lf 139646433132611) (lf 87421443301511) (lf 87421443301511)) (node (lf 8389107741) (lf 1135019264605519918) (lf 8389107741) (lf 8389107741)) (node (lf 6241755165) (lf 1130534362313244752) (lf 6241755165) (lf 6241755165)) (node (lf 3440927) (lf 8560226107782356140102) (lf 3440927) (lf 3440927))) (node (node (lf 990895282651873420) (lf 83568521379864) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 48933166964805) (lf 1144031961552699456) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852630117) (lf 1153029265873731592) (lf 7852630117) (lf 7852630117)) (lf 3490135))) (node (node (node (lf 11208351879) (lf 85766403784732) (lf 11208351879) (lf 11208351879)) (node (lf 12282405043) (lf 86864505929758) (lf 12282405043) (lf 12282405043)) (node (lf 12322920481182422974478) (lf 738675560972320788) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 7449944145) (lf 114360215797796) (lf 7449944145) (lf 7449944145))) (node (node (lf 1712269) (lf 12215148598) (lf 1712269) (lf 1712269)) (node (lf 35737953558569) (lf 139646432968744) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332287348821) (lf 1130517866820010022) (lf 53332287348821) (lf 53332287348821)) (node (lf 141304358953199) (lf 135256305746036) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 7896026202252887867526) (lf 17047249022) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8523341871) (lf 8264961099116549947444) (lf 8523341871) (lf 8523341871)) (node (lf 778271) (lf 140754334580840) (lf 778271) (lf 778271)) (node (lf 3522863) (lf 1153052360450097232) (lf 3522863) (lf 3522863))) (node (node (lf 417827) (lf 1134990677303263256) (lf 417827) (lf 417827)) (node (lf 48933703852041) (lf 139651399532616) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892455) (lf 6789068428839538032652) (lf 1892455) (lf 1892455)) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3211639) (lf 1335431) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 85766202261532) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 119311039013001) (lf 9372081019704308629600) (lf 119311039013001) (lf 119311039013001)) (node (lf 15503777959) (lf 107761669537806) (lf 15503777959) (lf 15503777959))) (node (node (lf 900803497552822404) (lf 1008895937332641822) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 101716973625493) (lf 7527091324072197799966) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839167571) (lf 11141341222) (lf 5839167571) (lf 5839167571)) (node (lf 138554908754100) (lf 129754720993336) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 46732801155093) (lf 139648916504640) (lf 46732801155093) (lf 46732801155093)) (node (lf 516139) (lf 900818886352863278) (lf 516139) (lf 516139)) (node (lf 761883) (lf 1130517868833275972) (lf 761883) (lf 761883)) (node (lf 3293443) (lf 8781541983078813581350) (lf 3293443) (lf 3293443))) (node (node (lf 119307280507017) (lf 9297870665461944008728) (lf 119307280507017) (lf 119307280507017)) (node (lf 46734412161093) (lf 963870381587300406) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345474257) (lf 114358336749576) (lf 141302345474257) (lf 141302345474257)) (lf 3260741))) (node (node (node (lf 2483200005) (lf 3441023) (lf 2483200005) (lf 2483200005)) (node (lf 57728185999369) (lf 810733700471226396) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928820162629) (lf 1130512367248523272) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 118757188632596) (lf 1941613) (lf 1941613))) (node (node (lf 112710479093899) (lf 123156241842216) (lf 112710479093899) (lf 112710479093899)) (node (lf 93694038668630720082395158) (lf 112160789856286) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762974726248130400518164) (lf 14496522328) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1144050111280234678) (lf 127556637229126) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 810733705035423876) (lf 13691805772) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1466523) (lf 138546787123246) (lf 1466523) (lf 1466523)) (node (lf 2056395) (lf 1130531063107223622) (lf 2056395) (lf 2056395)) (node (lf 3162391) (lf 8560181070686570725444) (lf 3162391) (lf 3162391))) (node (node (lf 1302683) (lf 1134990677302951960) (lf 1302683) (lf 1302683)) (node (lf 4899528711) (lf 918844280247222336) (lf 4899528711) (lf 4899528711)) (node (lf 1892515) (lf 8781397851398063046664) (lf 1892515) (lf 1892515)) (lf 3539279))) (node (node (node (lf 2617319431) (lf 963877532842246168) (lf 2617319431) (lf 2617319431)) (node (lf 1941645) (lf 7896125283639350624284) (lf 1941645) (lf 1941645)) (node (lf 8117504253868195217548) (lf 140754333827084) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735087) (lf 108861718052886) (lf 8523735087) (lf 8523735087))) (node (node (lf 25840603750407) (lf 98961684193332) (lf 25840603750407) (lf 25840603750407)) (node (lf 135802505322663) (lf 900818886352863272) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441649815) (lf 2097275) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304224719069) (lf 17181638744) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 118207768879239) (lf 1135024762163740739) (lf 118207768879239) (lf 118207768879239)) (node (lf 1548445) (lf 688174) (lf 1548445) (lf 1548445)) (node (lf 15101304989) (lf 1130533263338471512) (lf 15101304989) (lf 15101304989)) (node (lf 3178789) (lf 8560262136579375169606) (lf 3178789) (lf 3178789))) (node (node (lf 10551960982613777399822) (lf 1134990677303099416) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57729796874311) (lf 17046683712) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564517) (lf 8707754990291166740488) (lf 7852564517) (lf 7852564517)) (lf 3359067))) (node (node (node (lf 13356032135) (lf 89620667334684) (lf 13356032135) (lf 13356032135)) (node (lf 16308920467) (lf 1008893184392364062) (lf 16308920467) (lf 16308920467)) (node (lf 5436448841) (lf 1130512368053829652) (lf 5436448841) (lf 5436448841)) (node (lf 202317388120144) (lf 130852890460196) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 1543675923) (lf 1135007169977540662) (lf 1543675923) (lf 1543675923)) (node (lf 35737953542169) (lf 13422362664) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287348761) (lf 1130531060959739942) (lf 53332287348761) (lf 53332287348761)) (node (lf 9445881521099734106334) (lf 7969741127546529169444) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 13745439023113) (lf 6641530511643681980440) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114325151) (lf 1008905279020466228) (lf 17114325151) (lf 17114325151)) (node (lf 15101321375) (lf 1130537662861443182) (lf 15101321375) (lf 15101321375)) (node (lf 3424567) (lf 9076870068527682142312) (lf 3424567) (lf 3424567))) (node (node (lf 1466531) (lf 9371909843336049639448) (lf 1466531) (lf 1466531)) (node (lf 119310502125765) (lf 1144026463994544204) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047274535) (lf 107761535320076) (lf 7047274535) (lf 7047274535)) (lf 3260771)))) (node (node (node (node (lf 1597579) (lf 3187075) (lf 1597579) (lf 1597579)) (node (lf 126455045701766) (lf 10469310492) (lf 126455045701766) (lf 126455045701766)) (node (lf 7969930299079227113608) (lf 138003205521435) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13282128667113555558440) (lf 130851414065166) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 9597722763) (lf 13087522846) (lf 9597722763) (lf 9597722763)) (node (lf 6936804533563976614036) (lf 918821190502973470) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134419) (lf 13154607172) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 17181376568) (lf 2023543) (lf 2023543))) (node (node (lf 86321931657363) (lf 13422362659) (lf 86321931657363) (lf 86321931657363)) (node (lf 1007659) (lf 100059853537326) (lf 1007659) (lf 1007659)) (node (lf 1827037) (lf 1044942876092203076) (lf 1827037) (lf 1827037)) (node (lf 3482023) (lf 9003056034351061729318) (lf 3482023) (lf 3482023))) (node (node (lf 119309428007061) (lf 83567179005976) (lf 119309428007061) (lf 119309428007061)) (node (lf 97926681115941660810297348) (lf 900819986669961270) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214564942032) (lf 130851011411976) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3211591))) (node (node (node (lf 10000343173) (lf 1335363) (lf 10000343173) (lf 10000343173)) (node (lf 10994736874783047434250) (lf 8264961085922410414108) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 100344827939109294114947140) (lf 1130531058946473992) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315693645) (lf 135249863294996) (lf 7315693645) (lf 7315693645))) (node (node (lf 13758472325) (lf 100066497314862) (lf 13758472325) (lf 13758472325)) (node (lf 101717107957911) (lf 117658348077086) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426915254295) (lf 16846258284) (lf 65426915254295) (lf 65426915254295)) (node (lf 2056315) (lf 118761215164496) (lf 2056315) (lf 2056315))) (node (node (lf 47830836387863) (lf 123151745450051) (lf 47830836387863) (lf 47830836387863)) (node (lf 2056347) (lf 963880277192015918) (lf 2056347) (lf 2056347)) (node (lf 6510321749) (lf 1130537660177088582) (lf 6510321749) (lf 6510321749)) (node (lf 3424537) (lf 7969930296323065118788) (lf 3424537) (lf 3424537))) (node (node (lf 10478164980977407000588) (lf 98966247473176) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 127008023044231) (lf 1008918473160097856) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990851) (lf 7305739390291907379208) (lf 1990851) (lf 1990851)) (lf 3391829))) (node (node (node (lf 2617434119) (lf 1135014318682636312) (lf 2617434119) (lf 2617434119)) (node (lf 61026049777679) (lf 10469670940) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898083468) (lf 891797947900542990) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735087) (lf 130851950936086) (lf 8523735087) (lf 8523735087))) (node (node (lf 10671480967) (lf 12080144436) (lf 10671480967) (lf 10671480967)) (node (lf 9076653869361651925142) (lf 12214255656) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116066455) (lf 891802896575283236) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445872513900345000124) (lf 135255500439656) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 118209782145171) (lf 1135030262339436640) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362592311) (lf 1135024762163740718) (lf 4362592311) (lf 4362592311)) (node (lf 6510338135) (lf 1130538760896692312) (lf 6510338135) (lf 6510338135)) (node (lf 3162407) (lf 1153049061244076102) (lf 3162407) (lf 3162407))) (node (node (lf 999886538786652302) (lf 9298059816646293913624) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 57729259986953) (lf 9371864833728054919240) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241477) (lf 1153035862943596552) (lf 15638241477) (lf 15638241477)) (lf 3490139))) (node (node (node (lf 9740061028098481635332) (lf 13087506460) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 31339638464533) (lf 918821190502826014) (lf 31339638464533) (lf 31339638464533)) (node (lf 663625) (lf 1130534358286712852) (lf 663625) (lf 663625)) (node (lf 16577896691) (lf 107763280150566) (lf 16577896691) (lf 16577896691))) (node (node (lf 10134659219) (lf 112161125400640) (lf 10134659219) (lf 10134659219)) (node (lf 101717107974297) (lf 13690830888) (lf 101717107974297) (lf 101717107974297)) (node (lf 12691760790363645214744) (lf 1130511270958104632) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 9408965512754617893054) (lf 1153012775078117412) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 48929945346057) (lf 702645110390882328) (lf 48929945346057) (lf 48929945346057)) (node (lf 1441187619047702584) (lf 112162266251316) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843297) (lf 140754334679156) (lf 1843297) (lf 1843297)) (lf 3359035)) (node (node (lf 10773348927598900822020) (lf 139648178307096) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 128107132035271) (lf 138552156323916) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986798663) (lf 129751768203276) (lf 7986798663) (lf 7986798663)) (lf 3211625))))))
set_option maxRecDepth 524288 in
private def p26816 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x42fe1c790bea15f42bc32750698e861d323c9d0690f25430e01784e8a17f012c85f50c183d6180c10b50238c16408a85fc40f075942f630386228bff0e242ff84bb077142ee1bb857d03c1201e401861e8ebf0abc141875f100d3ebe00480191f5d42e61298247068142de7f2879ea16b0a6c09950b38fc61d8a858c5c70c3d134e26984cf899e14ea857c5b90d2513a61c385d509520e7a273c4e70a5213a27f6c0771fd942b6255839ea15717a482f50a9871e3eba261c5ff09860ee2853c2c700b2429640180850e531f8c39450a3832e019c04b42e38c2601ac1e342e185c20cb4171504583d24112850c69304e61a5a403c1eb100d427e26b83c6a13b00240b548078bee017c10b43c187220f0239dc8070e750aa603883c4854b0aa419282a4a13715cc2cd4fe380ee3f8a84cc1530af6139284bc4d50781425620590938bbe18820b8c1711c66061474941718306062471b416d82e200540b6509185ea1a72847d08f212239cc1188e94a12308d411b8e68a11f366c6c882331b1942361b1856520791a764df82fb16f11a5e34e85ab0d2d02de00d80b71f6d422e19583230e021bf2844c59b0aea1c0c2d042c78bea187a0f1c329064615dc0f142c1858e0b041a0422386e6088a843c0ff02d53e7e13386c31f3d20163c1880483f707a401981fa9f8703fc09946bb8d8e1b1438246b78d6e16cc35d4777836e3f0c29d45a3871e154c1d745a18b46147c2d042bb857620dc40e8776a10b1ad435982d909c5420e16684e2839f06d40e750818aee166a096c28b025941fe0fa8241004941f61588216a0f7005c2e150798dea198a836c02d20d941de1c480630771204e4038812a0eb0a9c1845073809604ba838cfab0e4941be08384cf094541b60f483d9044e015c0fd906b81061d663ac906990421c9a833cfab0ff9419604190638f3a207c3925061896220a43e0c81d0f81417e1c7841100860eb282ec5c30d921a0c29d505b8c0a188a82cc0070eae207c386505786c20df282ac34706fd0e761c3839ca0a7207c3ce50518a4e14e422b504f800602b2826c1e903f5267615a899c8d031b24340504b870e172c1f1839ca0931cc43ad504784920d02340c6810a75411613f85cd006e07f23bcc5cb07ce187a3afc2fd0ebe207c3bc504381fe04ba820c42b0a82110281fc57d06ee1bf27d9c3731f6540f68198584a0771b1c2bc86b10df540e60d78369027a075281bc1af06da036c0eb501986c2406281ac58720670e04818c7ed0fde1e2a0f0c1b703c13e662a686411f3140be38e874ea05b06b42c284ad03811b862ac86e0a057120432a8f6e826f1b1436f86e10cfe178c2e141318262003409b471380960ea2388c0070e261c421e4c075079140a62c386eb204f3e443f2473f903a1cfa1e4c39109be184c1e450258bbe0e9a811c1f305920882810c5cd03f51be61ba86f8a03f07cc305821ea03b09bc16e501b809604ca80cc34907011dee805877aa02f006c0b5501581fe05ba37fc6c70dfd1df6403877c87870e441e1500587f24012809c5e508a20eba40ad0110c3d1c6638c881498d731ac634853aa023402c3ff500f8bda01341d5500d8fc61e62805c8210eb1402633f86b88787135c1fe83c2a00f0ffc802c6091fed276e25589daa00704041a0500180920a740994fff804a02960dd80a48fab201c3ea4ffd87220f0a7fbc39107893fb61c88ff68e973fb43a54fa18e3e1d423d9cfa10f653fee7f488229ff31b1c11186110c2a1bfa7fbc61707893fd630a82209fe707cc1114ff181fe05a27f7c48b0b351d1e2ab87468f5b1eb47f6c8330fc93fae1c883c890333f7c2c3473190321cc27f4c8330f591cd640387348ee719fc34947238e461dca7f3c6c50dc13f9641087929fc7185c11047c790661f1a7f0c7430fcd1c7e38f87b29fbf20943f347cf8fde1f3a38ec71d0f953f5e0da8fd69fbb1e643f1875c9f13156c7c44fd78aba3f5a37cc6c70df13f6e30f8fd98f2620843ff4fd786b6073a7eac8310ce518ae3b8881d105118a631485a70c553f4e2d985b90cc13f462d385a90cc13f3e390882c906320c44198808901b1c7c4064fcd9f22208a7e5c6c30ada19543734fc983ea07dc1a04f8f8d8619547c74fc78d8a0d6432686e29f6b1b047da4fc5834a0a2c0d447678f0e1d0e41387428e1f3eec1be423f8e1e1d9c11f4fc3820e07827e0c393072a14ea405c4970991032e065820104b919de40586769f7f0d241a38a509f7b06b42a881c09f7720943c34fb986a6049c0e64fb7839e072c1a981329f6b15443674fb3836e05440f04fb18bba18827d7c5e907593eb63ab8fab903e1d7a7d4c0db1f5119a67c583828ccf199c2d886689f53196470f4fa78f0a0df27d2c83d1f470df43c6c7230f191dbe391876e8fe71c3c3f985a49f3f3e7c3754fa1901e20e27cfc8390ed7203c3b5476990661da27cec0ff00493e6e0db81e29f3319cc368880b9016209641388249f2f1e147cac8330e953e4e41d87538fde1d4a7c8c83310613e3e1b2856d0dd63e361c08f8b906220cc3c24f89836a03343a3c357039d1c8639087469f0f12047c2c5610b0d0e162dc85b1036e07840a981510d7107360da81cc87070e1418583829f0706b42a2834703813e060d7856506c607522c5c6590ce916262c585130b113dfe178835f0705) (q (ReplayFast.packedGroup 6 0x147c27251618b4e3fda8afc0c508b145760a68108a2b7019c0ca8096a2b301a480f515789560e7a8aac5d9209a3f741cf51538bda08128a8c17b0d0212f43e9514fa08a173440a514da01607f2872c06b21c9452e09383530ab607328a4c5cd0c3d451e2fb822f0429117e02b822f21ed116622c852308bd446607f9119210d1a060308680a28b161439987e6a28703fc80d514184de0a7a89fc615220142162d8864e90431834410504b8c0a4312736c437209520ce708883308ca39ba419d0851066101c736513b86ea0d02419c8331c21389e3a18f829c4b0c9c0e74833906601ac737913b1c4a19bc89c8e26a27b0afc0b750d980be436289dc06b1cde119c7f5860f1ced44e63078feaa26f0ddc89ac57d1f3544ce2e5861e9f3300d47cc51318baa0e7a897c141077144b602185df075544ae295859ea25309c40845127806a17d47cc90e7a16e0ee286fc55308ae42ce295859aa14f01a440e5085a10a38427ffc1df0a523ffa842d02d106541062bb81de906720cc737502d80d63ff27ffc1dd03be0cb4197852b02123ffa810c57d03c93fe621780a49fa710e41ce4fb7a16643027ccc439209520ce2328e6c904f02bc01248219fa61aca40fc5771f351af615586bc903b184488047358e6a001a40dc617078d1b6e2f186da901f151481641079f82041a3fdc61521091fe61ef90a68fef1b047cc47ef836a3eda044c5f701111fb603190de8fc707cc7fc47e187b6206a3efc6050c49130e1c484c28fbb018c873412d820204b20f4c1e920411e3e23c9040838306b40e041d7835e075a369c6c10da507fe0f481fe83f307a40fc41fd83d207f20e1c1ad038507160d681c4837f06b40df41d9835e07620eac1af03a908660f5821887730e241dc421583d60852376c6c30dd91ba636186e88dcf1b0c37346cf8d821b3a368c6c10da11bae36186ea81fb1e3c07e47558f1e1d523a4c78f0e911e063f787808f6b1fbc3f647ab8fde1ed23c1c7ef0f551c6e3c1871a8e571e0c39547158fc61c5238bc7e30e2d1e863f187a08f53203c3d44771903a1dc2399c8270e650c8641383208f4f209c3d347b990661ee23bac8330ee91cbe410872e893b207c24e470d903e1c322d2c7fb0b491f6e3fc85a48fb31fdc2d2451d8fc214723ebc7db0a391eee3ee851c8f731f5c28e47818fbe1472399c7d90a3912763dc849c8e2b1eec24e43218f020c8207ec73301f9001e38a80068e1b1c3400347178e2e001a38dc71b000d449630783c0a247155c84050c180c6430216bc3dd05ad0aa61c882a8844707cc11141fb8ba607ea837c39520dd422e2ba908a8dc31b1437050378ade40da822c23320891c4e1c78712878701d41e15013871e404a812c38f20491d1e0da8746821306e408446f78d8e1bda37dc6c70df51bf636386fc843b07cc10e4431872610c20e4c1b50391072e0da81ca83a306d40e8420583e2081210dc1f304350ea61c783a8875f0e3c1d746358d9618d236fc6c50dbd1b7636286dc878f0e441e3427983ee09e2251c3950945077e0db81de83cb06dc0f241dd836e0772371c6c50dc53ed61a78fb487570e3c1d543a7871e0e9a39ec6130e79408e0399022a24301bc80f503b86ea40ea81fc6c7207d403e1c7900e9f8f15647e3511f866a0cbc16e421f804a16d410f511d8292009288dc57f0e11446606e8024842f17dc0f59067042d42d607f90b4a22f01a488050ad87ce42b288ac06b2227183c7fb42e3880a0e4426a82e2a22318bc32750d38bca434a3b2c7830ec9436611690d8a21f01a404b510d885e116a885c373060d442615e8340a20f18744d351058086104485150298ac640a23afc22d0ebd1f2e28e87cb09910226116808920cf419c30f510383e60b2c30a821ca20307cc10f40b78ab602da3cec79d103e1c94040422183e6088284bc613212d43fe3f387bf904e1efa856c3870b9642b2402c0570c3e201487b50f58ece0dea340c38921e9041e340853b020e128a87ec01b02690e7e1c3839ea1f7172430f50f983d6085a86cc1eb0bee43627fac2c9060d0b6603981f305b23fd27f1c1f31fc543de0158185010943d625e83b8a1df14743e5c7cb103a1f6a7f1c2c91fc5427e0388fea9037172416342218c2a0882402c8050e5513760cd90ee89b7137426d48178eca16943c187fa8feb01d484f473d872201d426f83c68d4f18241e2c39100d60f12002c5f90c5a1a9c40b881b10421e0c3fa873d0b4a00140a350f38baa12bc34650f1833a43be01f8096a17f177c85f477f90661dfc19050eda17203ca875c351054d41f683e86b8a1bf12f486f50e98b72199286fc3890456180c86f90e7855e43023e9c79d103e1f4c27f50e58722182420383c4a1c707cc7f150e18bba416a1d6c38f0759437e85983b8a1bb188c86dc5a90cc91cde40f8736a1b30abc10b50d3871e011c869428b852a0a2c1a0408983d6022286bc0f7028d427e30483910806427a86ac5b50b6e0092859d0b30f41434e22983aa89b7136c29d42d780b217fa168c2d105ae0d02823c255208d1e6641087f50b491b6e32786db208d1c6638c8798a12718241fc9092a1a31e4c04050cf881e18a2866c199060d41f62d586228113180483e4087810e0004044422185960882865c387005e0e7a864c62f0cc940560c89014a18f182c862c5db0c45) (ReplayFast.packedGroup 6 0x178c83a4c6f98de31c2670c329066e193c83a800f00224a041844cdf84a2338486a8ce70c4643548808cde99cf06e40dd92b899c301a4128808d0c52337e64a8cdd992e08a465d4c659a8e34d42328c6498f718343324c6f8a6a14bc09c84e318de31ec66e92c919c208a46a94cdd9a6a08a466f4c7b99ba08a468f4c6f98f608a46374c718a6a14bc09c84e319e233ac6738c71259312f4255817b13d54b1e2cc8fe6a1ef1e4c87b51958bd64652962c6090bc218923acc75920893eb67d6904ca587176401d906ba0d64132960c22701054ace0dc81bb25654afe03992bd8592086a1e0c5070a060f02948c07125214aee00480e09a7701bc0704c6b8aa20d3c3684c619f2e0dfa62fcc5f08ce119469d4c5f8a7214bc293853518c231ac2318c5e8e6b06e40da812e823b1cd408e52b78c1e4322698c4350f71346e2ed86248fdb0f743f64d119a224adc1e883e71a6134466888d1f07b6346a95bd2b71a694ae62d685af00494a7e2f28043081a4a7a94cd299193d4ade1e78d52a56b06e40dd838f00860092959c1f100820092958c60b0c454abe25585fea093412405652ad89724a92955c6050cc14aa6394880322654a9e204844d074d4a9602c83b8a5470a7409a52a18bca4a7a3cec79d098517ce2f9861ea3834704041529f889a0eaa94ec22b0312021286ac1b9037643528e2d1c503f54a6e1fe9112a533329c1e88cbaa52f45f41ce52958aca49b286bc4b9055601540bb90d6a527135416f5291837606dc07047d386c60dfa2ffc4bb0fa617fa947c61700ee4402946c6cb0c6614ea945c54523c54a267eb804524a54a1e0ae816300494a162b186c3035a15143995283871e0e4c22a52818d1e1a442e1527f86e615ec0b281e0a4fb16cc2d38698a4f7109c20f86091fd549e61b9815103b949de2bd815303bd11b623692758e3e1f32939c57b02a60782938c37302c20772937c5e9231a0eb406481d0a4db075c935c74b0b0949a61bb87089e9f3d046ee83d31e9d499e1f283e31bd13d167a28dcf07e23d32909c6c1242549961ad86de896b125c27984b4a477157491d52538aba494a92dc55d24b5498e2bc86faa4870d4c9215261892e1ee2909d2130da12f862548be0a4bf484c915523588f648d292ec8370dd1496e0939252a4b3030c7eb52578aaa15d4380859ea4ab0df43c28f912405494e1ad81cca4a33e2c374524f8186072a926c5730a06166a925c61504394926037821aa46748cc41452478cae49161b885710dd5490e09381c8a3ab0db432c856f0856036c8ea51d384ce474c23851f7821647da920c54d0da11a0e34184a29fe30b240398ff08edb1db4133523f80e6086a3b6c7530ed948f608581c8a4770d6c7f352398d1618aa18ac37d062a0a1a91bc10b096548d61b286550ada3f52919c7c1096948c638b87daa45f0d9437452038ada480a916c48f239d48ae1a6868b0d9d48a61ab80c10392047c09291cd0a46022c012907f244f039405252078aaa0d642ba870106ea3f9c37d86fd0c8a481a912c48f0aa6166a90fc0bd243d488e2b783712405488617a837ca43f02c4012521d84de0a8a90dc48f018a19348f952198a56116a90bc457242b17941d652138f0220b2908c37d241f3eec368520d8caa3f523c1c783087d1d1e215843e816b155c05a459d8aea1c042ce40b58e8e073402280b5023e0092315c34d0c561b3a905c611043948263cc879ea4030d5c90052078c1a04da902cf910dd5480e32a86eaa403155c8e651ff8ade036c0ec51fd824e0a8a8fdc80d0ce947e60608fd6a3ef1a1c15142b984120ae28fac42b08e147ce859845aa3e3195c7eacfd50dd547be7d08470a3db15dc7d951eb9f26075a8f4c7b308d5479e2b6842b23c1479632f86eaa3ab475423851e382260702315c62b050d478637587b308e1477e41587a9088710ac22151dd8f0220ea8edc7c1096147662b683b30d4a13c424b84c4a3af1a9437451d59f4207628e9c76f0f6d1f3e3e7883aa3a3184c1e247838f0620b28e7c4310a75473606081cea397178c34a85b90c9d472603a8ffca38f4614140877aa38b1d6404341c7808a04d40da81c70a753e760368f9ca387180c10a51c18e52200c87d51bf805a46f639381e9a01607a28ddc057010546e62ba86faa36f01c488950ad805643dc3c990aca26312bc89847bb8e3e1eea8dac06f103946ce3948803236317dc30f50e98b6643a28d7c02b07d2455a8d6c7850701464e2f69192a357178482d518b8092462a8d4c0490bd60a7410251a78f9213128d2c0470751468e1fb83aca34300ac0c187f8a33f17b402683aea33b00bc042519b8b7216a434c51998052020a8cbc02900a6020a099c0ff052e04ca8cac2990409464e02683aca323200c3948082a31f111422584d189a2132c29d48078e52201a8a3c25f228d463602590a8a31717848c4c297040946161409184a30f17641ce51778c1245da838c5fd005241c28c2c5d703f93f4e2ec8fd2a30710b431a51818c1218928bfc26f05bd45f63cd872b01051dee3bd82fca2f717f402b907184be020c8388214a2f31054314517787fe0aa2313c6090806189a8bac3cb0c5145ce039901ea2e3093488085a7040a0a2412283410586086a8b7c245068145b6386916b8e5a02b28b4c05f055e43e28b3c7c10fad45968a687fea2c7))) (q (q (ReplayFast.packedGroup 6 0x36323a7c74f26cf1cfc0c55365853e17ac15152d186e60b72918c26f25a11b4e2a686410da508461b28380841f08441079230a6c73eec7da5361886e461a9afc6b9102536d62bd816503c91db632c876c8e431c8441d4db1a66e0b7a6d2cdb11b4a08cc6da5331a662364473e822f1d2936ee3028dbaa6b3152c9ac51e18ada47829aec4631d1d4d6e2a5834726b304540e05357845239f298ed31d17a14d5608a84b4a6a716d42dd8660a687182c9a153518026086a9a7c34f1f794c4e1b88571262649129a6c6551dd937461e88dd0a69709bc16d53498cbe3df29a3c1e100da3e6a9a2c3510256031c0e453438c464cee1a8933aa6831a4c150533fa0b6188c6ddc6070dfd0c7618e8dbaa67b176c2ee92e8a677080c2ee82a0a67334346b78237189514d629a8c28a66f18540379100a66b128c29d5333a66608c41158e66a667363c1128d8ca6634cc4116822b1b354cc674282371b1d41f6303907ca65f08cc7334e0f80de01cc707532d80e62072995c0691fe54ca6969882e901713cc405532782720782992cbeb09fa3012991c00904350c766d782291bd10ade1af82f106fd0986130831d056d4bde2be837725ed4c8613880ff053d1b3e1a486cea63f1ac437f531d93f20bec585531b8e123a7a98cc5390c694b2e1a892cb053d4c5e197825ca3cb15b48f241998332078298ac42b076611b2989cf9303a94c460fb91faa61f3f3c6a352198a3e4862986c6cb04860d0288ec14f223944d61bb80cf22694c2e2a8834f03823f3c7da530996160bbc5d747198cf21c623d5c7ab0f154c1e0399100a60b15f47d95303981a13cc60253018d260a8a97fc1230256009297ec76707014bee7cb8380a5f30d841b18a80a5ef1f8c0379134a5eb169c86d52f382420092978c1e10eee05ba38cc719226147ee13880248f1347ec3c4476da06e0db43b652db8d5e4b6a709cec11cde08a47404e119c2638441148e1c95330d8c1af8a98964f0d8459352ef8ece0e0a976c23904b92c9e1af8b2684e709cc1a052eb8b56169c35c52e9a5960a9a973c3411f92090c2e1428986a20a248b752e5808e0eba971c06904354b868108c7b207d4b7e1448340902715f41bb86fe8fb31a3440987d8a5bb0a2412e52db8d56170a8c1c24323054b661af870ea5af15ac0eb52d586c6075a969c78d07014b461b98340a59f05142b581d4a483190492052cd85f60e0a965c33504b90a3e147825ca5930dbc8f850298d8640a268dc3d11a35276e1f489daa53b015c94e50ad87ce42b290dc555243541c602e9070816f002c05b51818bd246022f9c36f23c9175e2e485f283fb175c0fe4c5f88ea317a8fec35323f9478e1a591e288bf0fcc22f514780ae451a7e9c0331fa5455601d9154a2af00e48ab513d820a44f207ec1b101f91c561c68714893b0e3424e423f83da08fa3afc1790ebd4a862b892a0a3af0dac8eb4d47869e351a8c3c03b230d470e03191c2a457152491550c387d2430a898c03922613fc60c88ff0a39b0d5c8e6459d8aaa16728d1c04b2345425e1c89096898701842614cf58bd233d2932c55d24c944b6209912c903701dc40d52b98c1a1ae295ad223204e3e1a957c541254f121c2c3520d8ac6120490652a186e21ba28fbc34f0aa21d0c41281c123ee3ed2937c549022a0d3c0e051d78ad2475a8e5c57506ea1bea8c0c3a70ab649ba893c5711f2a3e440ea82b30dd143ce2b18584816b0d5c05a50d58182490a857c13d1f0141ee2af85450b09047604d8031023941d62b5813f03a940862be83770df5147621585470a39354e0a8837305b5351e2a881c29a6b156c0e746e18c9a1b8268fc3772041114622384510a75346e01785cb0ff217d42e582c7005e1ffc3fe8fe520a60e7c27992a48447088c0f0446d8ace125c23684c69a2300b42e687f899eb012c1d746a788261a9a678c06701fe063c0b74ceb8c1e1982673c5e3215d07f614281fc99c717949534ce1855e085a66fc06d01c132d664f8cb5079e329a663c5d90076331a66ec03b0bb2413266dc01920f5331e1ce8fdd2099325620592a098e314bc19887010df9276e0c289da98df172c1ce4c3d87ea4a82617c60f0cc9206640c86d0985b1b54381473581c203ca110c04b0e69024e110809318790cde19b8c288e331c6487946258c22432229acc9b046e32ea19bcc95046a32ea110c22119ea089c6714221845e08d466d4093985e08a4616403d8c16346a013c093004e431c64b4027804e326c112803c8127009c64d8cbb046600f2013c52f0a6a009c0ba819b03420654312809303e6088495a84e5218e025440d8d11190a329c65a8c6d193e333403092ae8127189401383370bb618a404990d50c4518960458026866f337401ec2511929009e1288027037206dc642806702d605a416682c9192a3374314852f0a6a101c20d84e0804f337c0138043008200f401f83370b5216c43238645189a325464f85d901e232b421c8c6f03fe1d7480691871f320f2c3128cba98df31b413d82852396331a632c5db23010cde66f8009007a00fc02080430a7214bc29380f10122039422b8c710b4e193c67086d50b3e18a41838511066e184c1108c6e866f04e4198833718c93386194833720e93196172861718ca34446568ca7189a32d464f8061097a449a638ccdf007e0104194833719c2) (ReplayFast.packedGroup 6 0xe44794544597c23112a21c4d90d921b1c30a86b28267012409944d58d921b1c26a544187a244c226ac61309aa1acaa1fc5cb07d6432a9d7c6c90d8a3ede14c93ae983b1b2436386b30d6a12e41558c1c9b6b1b1436387031add30767db907683671b2c36483911b6906c60d881b3183a07ac38b543d84a2348aa1dc0ff032605baa1cc5eb286950de2e387f8a86b1b243628692a8671b1c33352a3809a4a8aa15c60f2856310aa18c66b1dc950be32a8b44a6a71b1c9a9542d887a0e72675c6cb0d8e33aaa15c66b2853094462054278796464a8cec3eb2339509626b91c8a847508c1eb83e31a25508e69783d11a2d50862fa85f719d9507e2e585c91a5150762c984d09033121c3208818a837172c1e882c69ccf363411a822f1ccd354e08a8d5326b150661b08381061e099aa0bc657205150561b185652069504e2b285432781203e3c3878b0e8620943da880f1f69494608a934f1fc249421cfc02f0ba20e7a827c351261a199203fd04f00fd4b0601692c0a0ef180c83b532b85564caa142c2851c8950467348e7d044e3642a07c03b03fd503697e8f82a4a313bc83d421186ca15a49288210a7934f24917540b90360b6a9bac01526e9502609e83691b654b761a8833525b941a69a7906903a919ce339880d0fd547be06d91ee8edb036c3b65233a4561a2c919540786960702688c2351a2102de0da80b6a3cb0dbc8f241fd806e07f2a02c5dd25614a2e1a5928aa37f08bc8df52138692484a88cc06d223120662a18818a7ff0d1c9ff54038a7e48162b192050b094fe626b93f8a8030d941b0835f16551c863908f82843f07cc10f53ffa1ea070a8aec12122b94ff62f483aea7f70d8c83a508780e6421a82ac36320a94fe603a83c68e971d2c2c34f298c2e170a77cc29d27e136fe2298ef89b7b36f41e88dbe9e4f3c9c1e98f2896072c0c57984ef15e92c0e27c84f516054fde97483a89ba73cd46e953f58ac640d29f9c3472069374e6e48dd31bc14fc61aa86e2a7934f2441d5205a40a1f929f7c32d06460a829f6d03107054fae21e8df8a7d3040c09753e78aba1b8a9f2c365205148c60db9230a7c7464c1278458a7c34bfc0e653df872a16fc2da86b509d53d1e1a381c29e6b3cd47a383d31ead4f7679a8dc91ba70f446e94f3587be0fac79a494d8a8614fc4a64211869208429edc5e92141457624f915ca7b305649a544a189424c029ebc04b05494f563528bcca7a713ec5ac4bc5a7a6273c27b8bc4a7a713ec27789d0a7a315142a0853f14a94ba602692e8a79f150429f892ea79b0d5494086e285630ac456f42238c2a0b6411140bf817e00929abc26f06ea0b6a979c36d15914576138915ca2070d8c1c04f13a2063c4c18352e7868e4232972c5430a8a150452d4f1b80de3c6c92452dfa6ae39a239ec81306ee1cf40f0526b86a24b9a89fc5430a8a14fc530513b808a4bca78dd13f1e270dd437f4f018bca0e9a77cc5e525c93bde01f92f3012d2a6e5538a9b14f13bd6094804e8e971d2c0ea4db38aca49ac0ea4daba6522f72149c29325bd369e363826f227536966d58db31b4e08a411a8da49b6736ac11b822d1b49369e6d3822f1de936ae6d58db3044a08c46d24db39e26089c6e04dab9e023be41158daa9b533c6c6d48229046a36ca6d4cda9045e3bda78dcf051bc2089c78d52e986a2011c02592e8a7734ee44f984ef13d94d969b28bcca79709c40908108a3f73f248fd8340a7931ed42c353c7865a1bfa9e2c5b30b4e1a4a9a0c1f103ee4d02994c34926521b3a69ac0c31a694d062e085af26814f0e2b283632783161c3a581d6a77f2f2427c8bb895370bbc54d53bd93aa13ec5e4529586da4a5215cc36705714eee2a185410a7e2fd29b2c4ef179149b62b2836324d94c069b29300a77313dc27d8c02a76f157c26253b589ee2f329d9c015001204d29d8c5bf0b5a1a627e6c5f31f9a49029d7c5eb0d29031e06381250391436e30290da970304545c053ad804e09729d5c21b25c601cc0d153a9835a06bc50753a7819e49e29d2c3b3042d03262ad812501913e967d291d69f770d24174922b1f76415a9d1c2f517a11bb61b586eca71f044c9c74287868a0a1a064c0c903954e861a486d0a0bb184c82e539f904a49029ced3671dd91b861ac86e0a5df0bdc97791e2a63f4c7c5c5539b86b20d029ccc2830e994e5e2f3864ea72b1cec0a3536986ca4da29c9c3471f1d4e462db85bd0cc11bb62b486eca71f045c52e538d826238ca9c5d3851f9e48aa9c3c34f270d4e2617b90f523c54e1e41a883d05063e8a9b3c6550cb22d9a15dc1410575062e09f818aa63f2f4417b89f89f7b0dd498f4db58c12170a6d8c3731b69354e9b3874485070d3c141471ba07e40841c28c7a85770dac35282bb23ad046608781190e350c5e93c81511b62354a134c5e104090996134831704c90a0e3a188251f7a0a0c7da53858696152c08d81c0a59f0da496753838b4e1a529c0d24b24161bfa9bfc2351e5d454e0269152a6fb177434a5357a6ae3a529bdcbaf182a1a94606537986ca480a9bbc6110cc14dd6004812ea6e7012c14f53718ae20dc40ea512786e2449a992d32513f14dbe1af837aa6db20343a8536b8b7216c435c53699f4a1baa8f5d24506e215c48f546ed8d4a1bb26c7c16102b60092139c6c904e536366cd8d8f0452)) (q (ReplayFast.packedGroup 6 0xcac40b8c448657017429b85250d8a12a45f18641067e2f62185c06109da1d941d88423164a0c2c3358d76861701745f041b1986609441178bf719ca19ac5928d0881db1d9403084ed076203c4211805d0a6e149411b8c352852094407691a9049e309422e8c21095610f45ec40ed986a13b41d884232889018e020832b0a4a063c82180ed039d018602e879900c21ad43fd81b11a3a340c6af8063046e08b461d8cf30c2a445a031cd031abe307c2e485f507621b2435f852d0d8e14cc87d87ff0ffa200c7f28fab20a61ca4a2085c518f230ec615806321b2085c83b8c8d055612e467841b18ff61ad4030879900ba0c2c20b84550da2312c68685c90bea43ec3ff87fd10063f948298d81036234b2368c4550616105c0308765267106c602c872907121afca2485c5005e306ca2181b086171fec3cc847500ba1b143638cd90b322fac5f78bed0a86158c2c087e50fce3e4441286e90dce0c2c33586d08ff71d9465e47cb81e230fa3cfc43d15fd1ad6a1c8cc88b8b17d401790cb28924a941ce84970ace10ac2a387ca859701640158183010908667d586cb0d921b1c4588afb0b8618543068ce91a4a197c8e140618ff64ebc03084551afd01863fd879900c211546c040618ff61d9402e86cb0d921b1c22a85c5104217d43cf86b30d6a12e426c82ab05960184331821880c333a46398c8922620184873479f8ff6115430a8cfd0c1a1fec9d7805d0eca11542e288210d8e086415586b709721e7c83b42198ff64ebc22a8c2304311e7e60e879e98471d8460ecfe51845086603185f521820864117865901e2310a410c6c71a4231f489887911f56414c41085ef0c2a183467b8d6700c641dc25c8c310d6d208636486c70d661ad425c82cb20ee33da2e2c76500ba1b243638c0b052e067c2e285a70bce0c1435982cb097203c44108d21187e359467b802f20ee1e7c7f2824f073a10f46294821989633f41178c1c8ff71e643b283b100ba1b2429686c70a66355468e8d5f0bea4ebc6ae87fb18f2302c2d386b321061ad23fdc3b10d9214cc363852d0ff633cc03191310f223eac82990770972208435b8d5b18630aac32c821898571fec6794ad795f22bcc3458ad6984f00bc04147998f32115465c4b258d961b1c9bb47998f321d946b78d7d1a5a09446ba85cb00ba2c941278c57087a31bc3c88fe520a61ffc26182c71926309c9968cfc984f08bc0788c4a964b00d41278c568f332c943cc866b04a235d2611cd7f1a5a51046414c0b809246223ccc25108aa1e645924bf79a0e08dc6204b258eca355422a8d6e902f08bc67d47998cd6355a3b2c817082a178412886230c0e50d43b285330a5a0ec42708d731a46355c3cc8ee48ecb205c20a85e1286a1d94128905b0c46181c59285ef25620f841c4862d17ee34a468e8ce91a56173c0f582d70cf248225fbc6c50d8e2fdc3818d6297ef308c36286c7095219545fb86411815308e36286c70e0635fa592c05d1a4a356c6b88d79005e174416b879f1fca13a48ab8d77235231fa40bc0e90bc21f7c662846918b51d963b284190c511d962f083b10a5a14cc61a8765188a18a431184150c0e30ec2708c470f3312a425d8c028ecb1784a1a405da2ea017222ac5990d750f8629b852504a20cfe127845c867b14dc292845704b6115202eccbd067a01741ef8c2a80bb0174655433d867a019402e83cb01e20f843b2833f0bc21f7c3cc83cd18c611a46a7479998ba11a469247658b4a403a19fd423067d0f8602e825101e20f2c29b8525049e116c80794230c5234da19ec04100ba0f2c04b833d071e16b42da820501e20f2c195833907c2508c3b28fb11a6e0cfe69083cd1a910cf619f801b03e2487c29b833d244e0cfe02083cb067214cc0f88025067e01741e585370a4a094407880eb08b6403c1f0c79907c234cc1e68d4487c30f841e78d2e8f33344c68b83d51a390cfe85190f10211017602e81b307960cfc8c98d208b4b14dc2928251049e116a19fc05d07960cfa1dfc07725350cfe8c98ceb01eb3494335943c80bb0e4436585370d920cfc29683330a4a1b1c19c81f1070e01742e583eb0b4a3ca482e85c30bde183c07a805100ea01c403583bf184e0b946118c31188e310c15a825f03d62c9459582190cb61a8440b40f580ba0fac0f885a507960f9c1f180f50d921b2c1c8942b0b8503d60f88391067a14dc19c8533008203d40788d448ecb43c40d082a28b4b01741f383eb079617ac2f385a70b960e1c154916100a201d403b806b184e30c461d8c41188a308c2fb8ceb188618b412f85a509aa311a2d2c1eb0cf20ad42d287650431046608c85a480bb06cc1e58799187e01ac8b081b30f3230fc1e5806b00820e4419e8537067214cc0f88f29040a33dc02e8d4907c2355407ad0a321e20424012921f244d01760f5827b012e05d41c3833d0a6e0ce429980e701da319c62980a500ba009477b80f5021231f408e90a3095635520d9c1f10bc206ca3ccc3e907ca0e1c1e58d491aaa4a4c9d784d51ad235ac2ea86790786323c02a944b21c633dc15a860119d603a46338cf703d61b1c6b3825f04322cac3b0865b0f31512e26a833306723fb4172529387960f0c68283330672323c9498cf705b60abc1158adea527438c949881aa89301540be919ca88f109c7fb4e6d805e39b2794c6cb0d92) (ReplayFast.packedGroup 6 0x13b41a7855112ba2554283849710ba4d6408a86078e8a1f0425945a58a02257225dc4790c0e11d42d244ab924617bc25584750d3612ec4a085510d6a1f9c2d2c82518d60e3c3a185a51a8d1ad62768614897711d425d892e8d3712ac49184af0c0f1f9c30385ef09da15444ae86158ac21612303c475097624da2ffc36506fd17be23a85eb871e0e4420e85e78b6a16b431144bb8aa612ea2e2c43b1d511696053863708b224da299c479126d12ae21c8437095513a67e78c6a895f1d0c412934f095e3ed226ac68702164c2a25fc6c70aea3f0225ec59919aa16642c6859319b23f0225dc393071e4a0c22b8637014e12ae9878c6a88bb12a4255930a88ab0e3c75843e18586442219ec1170226286a19ccad9142a04544cd430b80d2137217ec05307e2020a171cfab20a644bc87c42df80b200b483542b180aa1e7207ac5d101e906c60d88ecd1d7e0f5c75a421f8c3a29e210cc2191cae12fc75d4219897a12ec73041b381ee41620d8c1b11d820f6c75941b187da0f5475b41a7912e036c4624041961618745f5401f803e0102076c7e71f0d018e2059192803f007c8c9848d233d01861a7870f18d501761fd902c8083007c2d2919e803f018494780ed00c206cc020807b003e01740f880631a4233dc01785d1086e07ac02b839d0f221e6c3958083045634149d78d690432359c0d885fd034d08661c886cb0d921b1c3078fd10b8506c663384671acd069e69085d1070e11d40388ceb1ace18b43f986791ad6184c26a944680c7018c076c06103660e44020805d0d961b240f882df1a46359401780ed1ae2183c2e185eb1ae6069c67c85f7045e015c8e041a785be018407680891ae103b616f801f00c206cc3378d6480c3007c23a833d00c203b40d38d3881db018468980ed1a6e007c23a804100f6108419e805d0d961b1c21b8af1045e33b49bb866b1a7903b603080ec8083010403081b301db007c23a833d0d961b1c0d38d390cda0c2a020c01f00c2010469b82df0ce234e2020c01f08ea0cf410f82b10082069c620404185be086407681b100820b7c6ab81f10d921b2c1c88d710c1e170c2f58d730952007c23a833d08722fca16fc01f08ea0bf20d8c3910d961b240f88d231a4a179c30785c281db19bc00f40418082007c23a833d00ba0ccc19c840505c606c407690a321c610e46438b9d19320ad466842b1843e007c23a833d034e359210fc063197906c6035840505c6025c85181a105bd022603b881c80c719c400fc06100c6022400f87cb0366115200fc0890362018402e845d1a2634dc1c385d10bc2007c8c593af18ee34fc89887910c4617bc30286070c1634f46a08ced0c5a19e40f587f2803f018419983391a02007c303860b1a8233b416e822b0561007e0308d010bc206c436586c903e2170c00f80611a260f8412788b5087a313a00fc1f10d921b2c2f085c30022008c00f8cdb00c208ac10f8cec88bb06cc0448db4867f1b1436387028113018419f80891a2633ac6924089867e018c044845d09d233ac62144e988024454662445d80c211560788c3681130cfc031806108ba34f401781b10b8e018402e86cb0d8e350c5928ced284208bc02b84551a0202246a0860d0cc51156030805d275e115469f82d91a65117619f8ceb19890cfe33581b086174aac69e42d989d23f643bc41b184a232fa031c33d00c6069c6a5406380c234bc0d98d49036201846758d2e80c3018419e81a700c20b641858d491a96018c0d8c66b1a9d018e16c80610a660b640308d4b03620c2c6a485cb00c6017436586c7006a10f407a879526ee1cc4677822f1872039416b8c628617018419e81a70bc20b640d88061067a017436586c903e2352c1858d4f0bf618b419f85c30c0e182c6a88cef08ba14ce1278c5088bb07ac2e883890d8e10f407a879120a61fcc83b86a118010cfe16c80611a960c2c6a781b1067a1b1c1278c51087a195449d432b895e2522185c6cb0c0a1b1c33042d9a8660b6217ec33d034d0b662318cc485af026c056421981d631520d8c061067a1b2c36282191a4217840d882191a42018468b86cb0d8e19b49558d248433018468b806308c611946928c5d236a33a411780e5186906c63278d2280c70184031833d0d961b140d893971a4506c60d8806100c634843388d168363178403080631a2e1b2c36481f10cda349430293530b85069e36586c5272d018e030833d00c6093c62882510f3e352a07ac0352859018e0318437087203b6127825118a9018e030833d15fd0186a1c87fb0bea03b403084ed0eca0ec402e86c90d8a1b1c0f8941f034e34a430f87fd1002414c3be8681191603d42568c7500c6108c61a8ad705ae4a9413d82971a5612e42798cff04320bf42d386bc81eb13b402e80f4834f1fec07680611a3617d402e81a7095212ac6228c8100c61de464887fd20a61a020d3c0ed160d03d657980f1084503b603084ed0eca0ec402e86c90d8a03c421180ed1a4230fc02c80f50bd646a463e869b13b606142558299034e17fc6828d6b04560b6467b40f58eca03b469080f100c213b41d8842300ba2f846b440ed81e203b461a822f19d22c9407a40ed81da03c436486c503623edc128806109da1d941d880f108460174363830b1ae63104254822f17ca33e459286551ae10c2e03084ed0eca03c41d884230616)))) (q (q (q (ReplayFast.packedGroup 6 0x1e7c211401992ba16ec011801910260dd437f8579127605ac8bf88470a1a3a4a423c85d12220bdc47042b18ef2313c2dd802300320ac47798da11d3a1c2440981691cc222d40be8857109e211a158c7790b760e440118019072a0ac40b4816f0af6204c270879f11cb1c24629479f8ef2313c1e585bb07220e3c20a87091dc23bb47588ebd1b463a7c11b802f18950ac63bc895d189e0ac43cf870908ea16ec409856110ba22d449d85890fca3e54472889e916b0e441ca88b48f3f398c6d1879f1d3d0ac63bc8c4f07962f841c8838f1d663a8c6cb8e591d2200bc0be82b08ef312443bc8c4f0b6a16fc2c8850124ae1acc01180190cc205ac1c8838f084230d4615901f05c130d62dd8391186923ae2318ec88ef312442c885010ef2314a432c5250a5a167a3bcc5910b2a1de422ec023003206dc0da816b08ba12bc43288eb190931561ba86fc98a71ba47654c519dda3af42318eca989f0e441c785b50b5a188c21084230922311c183870906ea16ec62786ff0af21432627c3070d621432625c0590bf6020c3929053077212e42864c478b760e447768ebd08c63b2c23480e91c45311638587090afa2082621c5630be531061b7941690bf3a24775825f1c41210e09e836888bb210c22e885e8d3713b434d4c3f863a089c11a8f20987708dc1198dae92ab2524277895492d325a4470868b129130e62348e18986f119470f46e98b760e443748ebc986b3b2475d8c3388c63baa618c0c508ad30ae479896f0d4a2552612c549092e045c9194c2386e60782610d0ef1015246e23c847d1235307e28f84ea902f205c9454bf79b9e2fdc6ed4c1d887210dc6ff4c1b85ce45fa5fbc3d11bd12f9675193eb1d8519ce3398588914f499c7a248a587220e3c65e8ca307a232aa432c8a510c90e4e2b18565114d03361c9838f0ab6033422b4be1890225722ddc5bb0b6a19925ecc34707012e761a4903c92b34fec7cb87d291d704fc4ac46cb8d960e441c78ea31d660f4476048e5a07223ac1b188e491d740e483a88ea909f05144274b258a8a0d1ca0a4af18a860d24a0a4ad9a73e1e1a43cc5450a7e21e2452c45d11492b5e1ef8dc6942b0ecc23549db879614442cb499ba0620dfa465c89f206e232a4a0c1b50ab63f0249dc85d09ee255249bc47b23bd1af62dd85b50afa0ddc7d981e10cca1af2497c3910af6054c93f93de90eb21d47938dc0888711ec221492ba09e1bfa0e8c35b03a122d62bc84ea91630ddc93948918ab6493a43acdbd07be0fac79248719d1e36441ef8e9490ab0f4c6cd470f869a1c3c91548218d8a06d42ae8fc08ecf1d9c0e042b786920ada40bcfe10b1120061b792048ff70a9c0cf82a08f974ccca0847c1a04e16023a4c7490a391d9606d8e308b23179c2c846618aaa1b141c983950cc11b46368846908c638a2368cf1908ca38aa330c1b70f8116461c8838f0b22124420e45918b2e16ec2da87cb0d8a15542ce892b0cc219543688eed19861642368c597125619542dd85b50cc242042cd852f0eca1b4476247cb8b2e12bc493469b9246165e34d85968f8315dc29d469b81e21a6a3cfc17d0566213a3a5d0ff09651a6e1c783910e961a6c3cecf3507ba0fcc1f48f368f330f3c1ed8dca8e970e3c1c883cb0b6a16b43a593dd0c4237823a5c5ad0b6a0f2c1c88799079e1d2a3ccc5ad0b6a0f2c1c78dc9072237141ed86211b951df61f38dd48e970f9c3108dd48e8b3a9475a83d31b310da62b283690e951af62da85bf02a64d7a257c45d0d9a16ec2d686bd095e154c2ab864f10ea190423d8ec2895f117436684af0d7a1d143bcc4bf0e051d9625f892b0b7616d41c886610caa3ae23a2cecb07223af425785bb0b6a21fc2ab84bf0cc21ba62318eec8da324ac448846508c647aa35ec49108aa117425788710aae12fc49585bb0b6a1af42c8866126991af6248845508ba12bc4388557097e24ac2dd85b50cc2195466244af836a21fa22ac391071e115222ec391071e1174257845588aa1b4435e8cb5194e0f3425d46d1872232ac1e8869b19791af635e8393072a16442cb858f0d7f165429d459787221a6c0d8459187260e542c885970a751af622a83911d7a1af41e784bb1dad115622a8391071e328c7588ea1193e0f542d28ea4895f12bc1c783911d42117435f869b1d4e0f7c6c980f11d4512be22e86bf0d3612bc1e883d31b3603c476044af88ba0e4435f869b1d6e0f9c4ae85890fce12bc4a446bf88ba1afc365c391071e1b2c75083d71d4d1b2e1e683e31d6d1afe34d845c8d7b0e441c78eb1079a3af235ac1151c6d1a6e1e585b50b5a188228dc3eb1ba113a6274934e897b15ac1b181d4864307b40f78320895715443c18c6a88bb146c4ae84ab08ba12ee25e8cad19621694765445d8956248c2488ebf0d3606f4011801112460e441c78491083e025409784bb0956006422e88550b36420471a857302f605ac72c469b897612ac34d845d12911a6e75f85971dad146e25585511f0a146c49b8923071e1f9c3a188251a8e31ac0538637091a116228dc4bb0a361f9c3a188251a8e10f4635451b895615447c244bb89560e3c75184ab08aa2574491848d126e0d3c2a888192482190428d878288ab12ec22a838f0b22165c6518c9f1f8112ee1c78ea28957248c25584ba8b4b16542c78fc0897725242f784bb0b4a) (ReplayFast.packedGroup 6 0x1a8c350862d02310b764b281f303ee0b9c17082dd02720c8c1b99341113623749cc81d4842325ac4b2895111de1a941084cad83e60bfc9a58323268132ae2a186ce994f4d8c1bf4853836e214a651c34721ea4d6a445c36306be222a46ac5630dd521de380926490d713ec4aa48538d8e0ddc7e4484190d62104429486b90d621dc46a41d18aba074248ec47f0902247264cc5b70b5e188a649c965109b237434589448d6b13ec35a4841909a046c4204877822621da648c1f3002e00840fb816b25a205ba3a2d1e51f16415a1e7c3cf0e89323e2a991f2991b399c6c68e85044e39ca645c3b309e211b2435c115022e21aa644c5bd003a16349164c8786964e2210bc48b0b4100062e691b1042e1ffc000914c8ef706d4362835b1f910b6e2db81f30b8207dc16d82e106ea1aca13fc27f208a061c3bd4c838e123f9a37cc89f0df1320623d91f498ff182484f4c7d8f32371263ccc6103a9318e009800918c531de36085490e6531d62bb894888e70ecc2394c73827e13dc6d94c679f2e40da631c577114a037c0ef4c5f89ee1612356c6ad0d52170a373c4f720f51186361846108c61ccc41a86e698bb0d2490783808ecf0d1c3b3801898b7042c3a1934e98af0e5c21f4c539f2a3e02627c5790ded312e1b28c47868a15449c4474f86c61d3c0ea4c459f2a40da4edc5750aaa1bec4ed86fc987347bc81b4c3589221682615c3e50bf50966016822700ae3eb487c424b849609641a04c1f8aea199a5f0c5cb00ae08bc8d9919c97b300bc1f28057252d2f2e04f804500212f1e7cd8b9d8646073a4edc60d1fce18bc09b496f82ee1a6a4b4c0711ff925761a4910292ab14fc2c2411da69e04746a3494d892e157c26349498aa6123c2cf49418c220f8410e493b8d72369c359492f808e36fc1d785e90dc5028631880a1086100460088f9c924f00449f04923802249aa48dc01127992446008931091e700448fd48e5802244ea470c0111ded232e00892fe916b00446c748a58022447244fc01125b502d600880b490ff0044959487980224a1a42ec0112501215e008921e909f00449034847802248a2413c011223120860088ffe8f83004483f4137802204da2e1c0110b85009600880248f4717dc02b85cd046200b43d190f90f820214176916523611f062e688068f4717dc2e6823120cd1e7e8df85ee8f2700c407b916c8ef3064c26b83f70a1d1bc687b91ae879f1bc46ca83cf1b251bc61f483dd1d411ba60c991428d9701a487846c9892e1af62a492328d3700b402a80848cc30ba49b745ffa3a2138a2fdcfd30f2646622f7c057258117ae1f98af68bcf1b2436285e90d2516d619f8cd88b2f196432a8b608a131964a1744cf95f62b2c2d68a72895f040c3bb8323039911560db85572246133c0f04327a5fa070a0dfc115037d02fe19a8327053d02ce00880b3017d0e5600880bb104d0e4e72a8d9102ee38ca19ec9a715ba0bdc5754339867a0ce2066cbc501990e46006909c86570cac1c88e09086e381a1c8c43b087a3cfa195cf671c1a10e47a440cd978e2f2c27989d28023033422a895d095e227c2b280110f161ed42da8584802324442578011113e0d8c1c08347068a21fc86a88e0819b12bc44f845512ba255422a895d0aca13b4066891107220e542bc84e302723e047ca87e506561a6c2f5847510f2161a195c0cd0af211544ae86c7104225044a685870bde246a066c0cd0d360e4c2f385970d3e0cac284891112de0d9422a895d00220e441ca89490a7e36cc09c8c1f1f710e4e22a895d095e0e4c43c85850fca3e5446545e7922225bc22a895d095e0e4c917883b0f6a16fe24085888b5b47947c990368b2f0cac066891108aa2574491894911c214fc23e8345282914260668455124614242cb40cd88aa25742d6845512ba24444b784af0726033423a85870fca14ce7c89378865712bc44f40cd922211544ae84af0bd613b4066832b24da227a195c4550e122574299832a819b25bc22a895d21e61fc43c685bf019a21fa2dfc91112de0d945ec45b588aa25742d6d3cf1f1221e22c8c345244111562c88455124512be00886bd12de16b42578011125e21fc4ae887912220d944aa86150fe21e345ec45ad802216b492d84af2762311493245ad802212bc35e892f002216d42d685bf0d661c143498ef31de230ac4b4826f05fe47f2257c591095e198422a89268b23004428385908b770d942b185a58a862e7225fc7090dc112ee2a290f32062006222ece270fcd0e3e1a282f706fd0cae2dd83911eaa11a47b742b189121f042f940238aea1bda008c0111246008c4ae85910b6a00442d6862107220e3c45286cb2532164c2c68fc0804715fc4ed8011124500661a385fe8023004400c85910b7614041c882b10976008c38186c50b4a039462f40238b2216543808022856300642c886e90975008e22e84be803300444ae80f1090216ec1c88ec51d66039461c40118ef2313c00c82b1188e1b1c0118011071e1bc438588210bce3a3464d8fc10dae04bc74d832b1c65179e488895d0e161bc4410885d05e221fc4798545068e1ac449d86150fce1d0c9ac8948856300643bc8c4f079616d42df86b3263612e438485bb07220e3c7768eb11d7a368c2fd802f00b24a943d1872b0102020c17d89108033313c3bc82b100320e441c788e50bce)) (q (ReplayFast.packedGroup 6 0x104e3388ec880f33fb475d406380c601e42078e210bbe11a203cc06300f23684205ce210d4e3aec2ef84130cd901e603180791c42177c4cd840b08d31f7c8498eeb08d23aea4cdce211d92119465a407980c6388403c8e6100ea3aec3adc2690bbe102c336c7df07df11a477540799c7e3b540c2806300f604e40d2807b1daa07e473c866d1d1201e4113860907f2268484a83ef1d9119b6710860b00ee425421dcebb04d3119476441f980f6093c0fc80790c16425407941f987f2464a031ce3f00c601b4032807100de39846d08ebb1d1205dc01590cf1daa266c1ee866d20c641da031c063219e3b52031ccd1199a07e473c90051d76407c744804d1c7e03946d0802b030a0f74128824f04d23b94701824d048a19b439387250e5e414c83b821900c63b2421d80ad013203840ed88f28cdb015c04041f98cda4484744407f83f21d6c3ae87310e5201fa336ccbd1d760fe48db91771dd63b243368c651dc932f665c80e91d9132e60728da1044e0f6407185ef08c6380c3938eeb2016412c0fd8ee4996b401475d4cb183fa3bba3cfc0e51b420fc43cf4cad880a105c653c8eb1d75325e8538c938cd63baa62cc61b18b203c420e4c5988023b2462c8e89045239e41288c5b8ce23b9262cd0a7189719bc7754b9d81d6380a4edcbcb1c7d266e0368071043125960048ffc92b30d6c9f3495183be077428f8b9c89a314ec268858d0a150ace006800902dd051e07b82b302f2051a4a6d28b1fc21b9a4a2c3472079249e1a492fa82f70d1c3c287871f2a1d0c7c0817b0381245e11b91a091df017c477491389de2532125c01f049506fe2a581be8f330f743cc4907846e512228dc3e30a350a0e1ac82828267064409944498bb2503a050c449014123fe323918291fb100488a420f83d6083a47cd34725e123be1168ce091c73c049fb48dd86a6249a468c25127c50a2600f82889183007c8b8473d8afa1cf2149c01f052511c61b085130a2a11c48e987b7061e4b4a45bc99b0b0922361b192f2911731143f248698e02276a430c6c52735214e32f8eec909b00cc824904c908312442839080907f17645ec413d827a212a334c669248d0a1e174826d050d0a0e0fa81f105051f661ac825c8ecf1c2477646d1a06e225a12fcc9718b2097c66146b3868e5032350c2e70705133e1b293f4897b07cc78a8f311c5a399412f813d910e04f445f446788b210c216dc56925910a0e326825c82d716f42db9079064616bc0f981f503e20b6c0b5825d018203ac07780c5050649a416e862319190b76456888510ce22dc25e88b2850716dc2d781f303e20a0c1b9837720820b7446088ad11c6245c10486571df636dc11a86231e390b762db85af03e607c403085552102188c8668da511750a0e2db85af05060184380862305ba3b8c76286711db50b762db85af0c4607cc0f88c8d1152195c45e42839182223447f80db0cb211ec717416b85ba0b6c2de85b720f20d740f3816b0506133c23388c11f522232267c8691f522182233c637068e0e043c287870f163e5441287b518d6119c81b88970a8a3e1a233c8cd0c9a1a821e7c88510ce22dc1d5c48116490a0e1d588ad0506495c03043ab8b6e16bc0f981f10c46384c708846703e607c47438e7704523b6a0b5c1e705ba16f42d7800f08ea03c43598599091e124432783ab0e0205aa141c283115905ae2db80171fee05ac1e784ce8d6705ac456888510ce2c9445b46a3868e153c0e046a1918a18b64348887118612f62438b2485bb0ddc12b863705b616f42db907906ba0b7423a80f1097a230448b856d23e112f60f3837706ba05ac14142dd86ee0dcc31b835d03e6079c079887b05ba230445688e3122e195c8f2856d241a082441a8fd5120e1b44412847f08f63c5c63588fd11fe101490d891285bb0ddc1b9835d03e60a0c16e88d111f219641048e8685bb0dcc1a3835d26f220f43c6837d05de23ba141c63705050b6e1ae832303ea005c0f8801d01ca038c12e863703ce03841bb816b115a0a0e45e920d246a22dc459864d00c1079e2de85af23f23e24327416b8b6e07cc0f890c51919046642c82f111dd01864b2806110f61a8403085af001e00842e081f703e204bc34990ea80c325142d785c10d26018408c887b02d60bfc0f382e7068e152c1bf87870e860704085862c83cf0d74939888a82d7079c4b2411980c221ec08c896502d60d741b192731135079e4a2938b11b905ae2a88c93265104660f9806126820c8c9ec9273111621ec0f889650aa20d1c1c082dd2651018608c896510f605ac030836306be226c8f688ee80c315441a381f503e2329c9ff8061014e18dc12e8351192505ae173895102d6237414182e90e9a23bc8f682db113604e425e416b86a2079a08cc85910f604644b2816b10a615441a892ef11b905ae00b802102d6216435182e705e20b6c47746a390b20d1c4a8895911351a864268841261518b60fb81f121d5135632c91d285bb1a1c3c38c5b054908462478c8e83cf07dc0f882a109aa0a7a08cc87b068e16dc0f385c10d6608444b58365107e25944a8856905ba046442c8ca3189600640308ca70f0a173c7c886eb245e18b435186a10fb104662b489650aa220fc1b2834703ce47b444d87d318f20184653876727fe1e1409c81430b9e3e547c88cad03ae4a8492288dd0136) (ReplayFast.packedGroup 6 0x1e602b83cb2331019e015804b199a019c11b82351d3a230473c406780ce2074775406780ca3aec2fa8063079600ac0258ccd00f23b540338e9d118239e495e8e6102fe1a04831869a80f3018c20488ea80cf06246888e79049e09447018ee5005250da032c06307ea3b24625806307ea3b243128c5a80c700ac025918d1dde1724031806500ce01e46d091931cf200b48c2900b0ffe4854772866b1dd602dc1638ebb00ee444a05bc3f307be0fc476a8ebb077e3b2203cc1fd016e3b54033806500c600ac8c68eef00f200ac8c68eef230a00cc5ce4079a0161ffc3f08078816f019c365802a80cf00ac8c68eef00ca172474491931cf202dc47787a31cc236840c78066816f00ac08191931cf23a240328063231a3bbc05b8da107be00b475d91850ef21d5c7308fab21b102de744802b0206464c73c804b242a3b940328063033a019c73090d90ec2402c0fd8b9c80cf012c1d685af01fe019c05b802482073b540d983f307b60fb46d08ebb1d924a7c47e8c931dc901960158e9d00ca011c73c406580ca3a7205bc04b0e2602dc821406580ca36840818e8903660f7c03c41b380c62bda081c0651b4200b4031802b231a3bbc2e48057020605d40cf8ed507e642948d8410380ca368403181030bd63b52081c21500ca3684015804b199a334438983ad0b4e040c1ef83f11d763b248c783c6820700ac02592151dca1c4c0328da100ae17dc0318ccd19a2268420981b3089e111422581031c0613440fd8ebb0eae0b8c07f8e60842b00ac025801520361c4c09782951a6906ce025901b0e2604bc14a844f0896073a032c02b09ba019421d40638056085474e80471cf208d41148da106163a22023c5ed181500ae0318edf008e3a7401581b3042b08cc0fe41b383663aec01582151cc20fbc0238e9d00c63b7c71f827f1dde245c3af8da11d12429c77582cb81e223aa13fc02b03663aec0238e9d04fe018c76f8e3f215636848c983df05961d6473c402b83663aec0238e9d04fe018c76f8e3f079610446d0802b046e060c1658727201641143fc4215842a0fbe0318edf0b9a07f210ac1b31d76011c74e827f00c63b7c71f8917220a36820d9c27f07ee06cc0fed1931cf106ce13f83f7008e3a740318edf1c7e00dc11981b31b4242ac77781fd1cc21d7c0bc8e89238e185c99541fda7f203c43078c4b1d9106ce0d980471d3a018c76f81fd1d1208543d141fd84fe0fdc7f641b380c601460288ede808f018c76f804700a317d40448eba808f333466880471d12014473c804d049a4a3c4608ebb00de0914710806b92820fba028c27f008e3a240358da103662074775805107ee10246534051808e3a2413f806b1b4206cc40e8eeb00c63b7c11a80511c06434ca1841b380c63b7c11a8e3f04fe01bc03b80731c423aec73083df08ca25bc76487270812402c7d78cb080d7010c20881a1221d01460238e8904fe38fc0288eef21563684035881512de465c7308e0f257901ae0318edf1c7e06cc1f887391d92402c4024051808e3a2413f80631dbe38fc0fe87570e6e014403581b387960f7c75d8fe321c6206c86b8e6080a338fc0fe900b0ffe018c8a48ede808f06cc0238e0303d6117c73c80631dbe08a425680511b42015c8cc881580c63b7c71f8037237906ce0f5845f1cf2018c76f8229095a01446d080570366380c8df91988367117c73c80631dbe08a425685cd1c7e06cc777881503f906ce0318edf04fe17a41d783ad089e0fdc7648ebb0f3e3362028ce3f006e09fc0218411215603940d09105012e03ac4578eef1c4239840288e0303fa026c0d944ad88be39e413f80631dbe0854035cda1008601aa10ac3cb00c63b7c114820704fe015c1ef83f11d763b242568009008e4a6c70188050eae3eac10a80e910bd201613f81fb19c63b922f8c0ef1c0512b661e8ee500c63b7c649860f0cca16a41d6445fa84e117a035c3cb0342025c078806b1d920f5c75d445f809a09fc0318edf08be08bc6d0841101ca068404b843b81e23884035843a88bf01341288ee5049e380c8ca8eef00c63b7c71f845f08d2368222fc5c900ae00c48c8861e84ff018c76f8e3f1daa266c6d083f3095a3aec13f8e9d0112117c73c804d232a4a3c7778e890b9208bc402445f80c63b7c2568ebb01123b544cd8da107e638fc2e6823508be2014744445f80c63b7c4cd8da1046a12b475d827f1d3a38fc76a818507e63f8c03b81a5103a268477583f50cde3b22044c5f70be23a240448eea84ff12b475d80631dbe3b544cd8da107e638fc11b845f1cf21e8c13f8e890556438a22fc0631dbe3b544cd8da1046e12b475d83f31c7e4a3c74485f708be1ca440190b1196912b671f8ed5133636840c280631dbe0fcc01585f5095a3a7411b914f0ff31fe473c85c7196b094477244ad80c63b7c2fa8e3f1daa266c6d0818507e600ac6668cb51cf201348ca8eef0b9212b43fc9151045e39847448073118132d60c28d1093373b544cd8e79197e3aec0318edf0bea32d42e68e3f19923a7467087a11006187c1148e89214e3bac337866b1d924a7c7724ce180c63b7c2fa80430d0239848ad840d19b703947648cd988ca3882664c233229d32fe76a899b1cf2018c76f8cb507f62bdc1148cbd9fda3a2265ac0631dbe0fb4632c0f11d91266e1288ee500c619b676f846981e2))) (q (q (ReplayFast.packedGroup 6 0x1a4744822f1b4231642028417007101a60088edf00d239e411a8c971b4101a60088edf00d22074649406980223b7c6668cd100de01a403b8e211b423aec11b8e9d049a09140354047808e36840438cd1199a004476f82371d3a08bc74482351cf20944772866b1dd6040e90582bd058603f6126916e810f040c0158eaf008e368401780111dbe200c39480fd1c0604cc76482fd010d04ce2f880fd80563abc0238da1005e200c39480fd1d76465c71082a90c2e46ec74440fd80563abc0238da100223b7c68d941b01fa3b52081c02b1d5e004476f85cb058e187c75d80111dbe17dc65e40fd8bea01643fe880320a61ca4952919d097205d428740d58daa339a031c05700aa3a247f18e6080a30044028404780c6011c75d406380c632f2033c4691dc9018e0318e79196a0044336406380223b7c11480670ffe018a033c02b1d5e00ec0088edf045207a2031c02b1d5e172c8d8404781e2336a008c0111b4218a420c840700730194764401180563abc00883e907ca011c76a401180723a240158eaf00c6019c0088e3f01aa46ac73c40d580ae176411386f08023019c03180111d3a00e4744918b1cf2438401580fd1d5d019e03180111d3a00e4744802b1d5e019c06a918b0bba39e407eceef044e03f206ac02b1d5e00e4744806300223a74033918b1cf2089c06a8eef01fb12a48aa40d580223a7403380d50b66188a06ac29b0d31019e01c8e8900c600ac75780671dca174471f91af00ae00bc0c290d080cf00e47448067044e02da033c067016f094473c406780723a2477580671d9203bc7019071013303a4710406780723a2402b802b1d5e00bc2fd917b010e380a031c0391d12015c0158eaf005e3b540338e79044e45e476485fb1c0601e4031408781c6388203cc60521b9019e76a85e10c4e3aec2f091791d92416c6194047a2f23b22008c0391d12015c0158eaf005e332c667822b008e39e403380110ec21d8c7f287290f424a740428ed502ea060c0be8e3f1cc203fc3fa90011d763bbc83b85d50ace0e74865842b0a8e12946104067808e39e40158eaf07960f4c9628eba802300e4744822b00ae00ac757802f22fa011c73c802b1d5e00bc0088ebb00ce398403a90071d9201e42e88cb480f300ac757839d086e10e4772825b1c05019e0238e7900723a24115802b1d5e45a42fe8eeb20963b9407a8102802300e4744822b00ae00ac757802f20ca00e4744822b21820ab48e187dd008e39e483b80111dca412c32c8eea8023159c02b802b1d5e00bc0f58ccb199e17441cf839d092e151c21580110fae1c9c38e929d0991004621585671cc207c40158eaf070e332c66784970732151c3eb871d0992455c71f806700921c4404c80d500223882023c0391d1208ac0158eaf008e1c9c8058cdc80cf126c07e851c80c7038c775917b1c41011e01c8e8900ae00ac75780470456309a023c0391d1208ac0158eaf005e0f2c1e983e91d763b5430487f51cc23ec40be82af238e3bba01cc04700f245646d0802b1d5e018c71f80392242388402980870e4e3f940334087a2ea020203cd1591b42018c71f818302ee3a748118e6080c7011c031860b010e10541ff80791da9021e04391791da9021e03184b91036182c03cd3070431018e031804700f2368420c830a80f300ac75790231cc2019c3cb87d522f2501476a8eef07d205fc25484fe80cf00ac7579179280a3b548618eee808f3b24890928f008d018e3148063251e3aea031d1591b423a7430583b12242407c983821d1c423984938817d04d210540d484e71366036c4c8404799b23aea015c0471dbe00ac6d080e50815011e0158da100c61034764804700cb3aec23280e51c41011e0158da10d4e0fec0318ede8057011c76f80671cc200ac75d8075200900ae01580471dbe019473c918b1d3a012c0338e6122e63a2411590bf1daa06240f883dd00f238845e580111c06026401480870e4e1cbc8cf8433015901e6023875b1dbd019e01580471dbe42fc76a80651cf2462c74e813900ce3aec3f68e89203e01bc0fc40678056011c76f85df00960fe41d64065808e3b7c03290931d7501960238edf00ca089c0334065808e3b7c03280679d1244843ad8e2080cb00ac0238edf217e3b541ee804b00ca3b2464a8ee50ba60b7a032c0471dbe119465c8e20808f00ac03183cb008e3a240328ebb0bea019c67a8eef00f2102476a80b71cf208d468887e1031205fc3fe8e9d1cc2414c03982c9255a405205bc067233d01e605b8ec880cf011c74480651d7601e40338ec8816f011c74480651d76019e2328e2100de019a03cc063079600ac204844f089a3b547018ee500f239e411a91c502ea05fc05b8e6080f3112c227806308120e840238e8900f600ac02580671816005403981a90fde04ba023c063079600ac2fb822f00f2011c39387252016414c0d981fd08120fd4227844d1daa3aec7018ee50d0207ec73081331cf107f603181b3074201e401581fd181639e20fecec9036601ec3cf86711dca114c07941b3808e1ca4401822f00c60f2c0158cf51dde17248d8404780c60f2c02385ef1cf102de07f804b089e112c3f79042808f01e4023802a80f308bc03183cb1d3a1e8c73c80b700f2040e1278e02816f17dc03183cb00561c943948fab1006436487d8e611dde03fc67a8f892545) (ReplayFast.packedGroup 6 0xe341c585490f72208c1ed43ed8aa63fba1edd24112690f3e1b891dd24050f1e2a8854d10e50efe3208c6a873f190425543958a0e216c28084ed070e0e341ca87bf12a615ac15a87d10eaa4fec1cf8947078e25b41df886f0a96045425943bf8ad60ad43e8875527f60e1c1c681bd10ee1a1c1df84b0878f15ac15a87d10eaa04fc9b843bf8a8e240492c886e873f14041ca895309da15ac15a87d10eaa4fec4a381af071a0e2c63b8914872b14042b787c909da0ad44a9436986ea097a1a1d1db0fad0ad61c68389027e131a12cc2b504b10cc61988f4d07a63d7a198c3eb07be3cf2194d09106790c761c5838d0e650c5627d922b0d7a20b428c87b510d50c2e33a883124890bf67468e9507a23a3a176c34925b21b3a171c2e305da0bc45bc42e3937e0ba44ea42df8aaa1b8a134c25b1c4a02920fcc1f904d10b7608f825a85b315dc0f581e08597113478042c9836a12bc29d42c786c240d2161c357039d0af61369238855f178c3188088801f003c5e542ad801e318a14ac00f0df10a0e00786ac84bf003c434425b801e0e52059c00f016507f600788dc83ef003c48d41f5801e23920f9c00f11c107c600788ca83d7003c45a41e9801e22920f3c00f113d069e007887882d7003c42e4169801e215a0a8c00f109d04f60078846816b003c05a4137801e209a08cc00f104102de00781368113003c2e14025801e0092043c04d232901960e481cb0646147c0f0406186de3e7a010c3531a69005e6339018801f24340328859002e003c04381eb00420d8c030825b12bd0186010836303e221ec0da836309022bc40308f950f0a0e047bf8343011223d2030d0371199008645088970692150c05b8150802f16f42db8665002d0076240865901b611c49e14017801e226c0078017003a038404380650042018436381f303fa0d6408c877b1f92097c3164119802e0074070837502d6120408c88bf027a230c2a08368823319643b240618b7a16dc0fa801703ee007433280e1118a069c32c8c6903d238c2010c5bd0b6e1994638908b011204641c187851f2a0084425903710890086638908b011204643808017004205a400e80e1060e12f2007c087001e0ddc0fa81f7036e2182007c0870b7a16dc332903f00ca1c2c007802100c244dc2ab81e684b70d241c087851f2a1b4446241f18a8a0d1c0a8c3810f161ed47c34065810e0544032808704b616dc2d781f303e20f3c311828301e23232141c5b70b5e07cc0f88623191a384c04a891c84b71b1c01085c103d61c042aa92570b3a335428184a3191107ae032806082a316f42db85c1217622c40a8866526bd079e07187ee80cb079c032408792d6195404341e982d62182043c90d272216dc2d7862305061b140fe835904b605ac0438fc903d203ac0f5425b83fa07cc0f88f231e1a3de411488b3246a11ec31b8f6f01de096a141c5b70b5e188c0f981f10e063c8c7868f79045222ea13fc3310a5e1bf2134cc1d1bed096e0fa81f10fb1086604d884c842b3d144538f6b07d6377a032c1f503e2030403241fd818a0a0a043c6c503fa16f42db81f303ea07dc0f8816b10c2021c1ac88a9036e097416e80e30e02198c12f41fd8b7a16bc0fa81f70c9e1b140b58861010e22a44568867036e0d841a382dd110a1c041c088bd0f0a3e4492341f997ca30742e241eb83ea07c419493ac83d307cc0f88c99012506ce1128f2082673cbc78a82291e0502de1b08363110d026661f831d1dfe08bc78540898d8e0dd47e44087836a0d5c7e44085a022413203bc4ef207901be1a88da680d71c0c7764069a0de14ea033c829105e1dc43c6831480cb0d5c12e40638a86317202ac5590dc50146905924b0ded011e1b29254808b140484d403b8402244201cc2d5059e0d02015c439079a461c85b84c28023004476f802b1d5e00e41f58da107c6319201cc02b1d5e004476f803b1b42011476480390e4e3f947368f991dca095c7014039802200ac01d8047008a109c2108ec91d5e368401780391dbe0bf4710807100a2015c744861700a901460088047005600ec0228421084e36840288e9d1d5e3b7c4838e6109ae00bc01c8ec905fa3884042919902ea060c7018c9113b501460088047005600ec02284211d5e3684017803900c64644008802b00a23abc01c91331dbd01160158eaf0072004476f85cb008a3aec2fa8fdb007636840228ebb00b200e40158eaf005e0194042817500223b7c68d85f5008e108c2e58ccb199e50fc63785470c3e1ff42159053254a12e424b85670fae1c742648139027e0504286858d14f2308c56f406580223b7c0228ebb0bea00ac7578039255101160088edf0112026402383fd1daa004476f803900563abc01d8da1005e0b6477785cb100e00ec6d0803900223b7c0158eaf00a642b471f9197233a380c0ba818902fe011474e90b51cc1015602a8feb09ae398201dc0111dbe019c63282511cf201a477590a71d12004476f85f700563abc01d8039008e01ac77782d91daa1014032406b8c5e00ac75780390bc63bcc36a864f0866331a034c0111dbe011c3378ec908020b2c75d403980723b9403580691b4101ae0088edf046a02da034c0391dca011c0348eeb00223b7c0158cad18b101a60088edf00d23a2411480b680d3004476f8251214e39e411a8da08073011c01580111dbe)) (q (ReplayFast.packedGroup 6 0x228c4b0894b08be11a4259913711ee1ef44b887c70d4a4eda143c325023e04940858387071a1b041a184b30f7a1f143e387230182049c08f81250216074c252889911b211a434588ed050e2422252c11f024a0e244898139113a122e22f89508687074c49f889508be11a489b88e9129e0c76352831c864b03041ab81c884d3051415a832504d215ac0d7838707120d5c06091f90392252c08581250686097a237c53f0a8224b2222c3f919410d0e6508ca9196e0fdc1d4432584d215ac0d781d3070e0e341c58961127e24cc92983f90a8e042c25987bd19421ee2134d0d50ad606bc21d81cf83a624fc1a188d8828b0ad40e9855b01863ee40e78fd7112203241928323023e07740a2889912c2159c49f88d9035e0d0a0a2c10b028a11144b341dd839e0c8c22f81dd178e053c13481e888bf037c22f4469a4f2106422fc0dd004911161c688950d7a22220a2c55f021612e41c38389035e10ec4a5825f194232a465b814507ee1ba40cf940b11ed10ee3608543082d05161c6838902890d0e3608387071a0e2c2a4868b0685097e1c3838d071614fc12f42b5856a216a20cc0df24e1105e1c6838b035e451218ec55f071a0e249db831d0e3a0c6492e4311871a0e2c2c284170fca0c4c18887b8856b0ad44a34417871a0e2c45b831906364512134c52b04d10ad615a841487f30d6c2ae892f03a2012c67a83af0bca256215ac2b5082e12e41fc44178a7e15a4361838d071645121fcc1d3070e0e246598ca50832327215ac2b510fa0fe44b3896d082e227220cc3f70a15105e2a486c10972074c1c6838b07f6143420b8cb30abe451220bc1d311b20d4c0e98389071642ec69a9137027224cc067847b08d910560e9895a87f30e1c1c6855d06b60fe42af853f08761efc3f384810b050fe60e989631132003e85d8fd724a6003c89b42b583a60e341c581af07f215ac09f82b50fa21c743aa81d506361f5c29f8908863b0e341c4831c8803123c84041d383a6243a0fed137236e1cf20e9c1d3126a154c247840112da15d42cd840112da074c49a848f03fa248492b89670d820d2420a887d0aa2105c281894712a6111420c889c888b13b41c4838b226e42ec067813908fe11b220bc41509da111220ac40112da074c49a848f24ae259c276838d112234d4085835311be1af44a3440183fa10044904145828a4b3c81784c6880311fc2b6838907161002209c4e30c260aa21fdc387071a48ac3459060863b0c748d342af8dca0aac20b425fa2ce12ca0e9c25f03a60d8c1fd41d388f60e544b381d312da0d6c3628557036a07f41c3838910ee1c041b4918124763cf495b80230c2619fc35c82af09b50e561c3838b0829074e0fe8395082624a40e9847524ad104e24281d287f315ac15a902f27f50e5612f887d12ce153c320841283a7097c2b7825f10fa153c0e98433072a0d8c0d7838d07160fe42cc8caf0f72117a1fcc87d04be0d1c2a78363035e0e341c58cd707f10ffe2a68c5c84bf11a444e825f24020ffc441836507f50ffe380903f204218341ff866487f70e241c5847b0ada0fec901446992ce0e1c1c586410a9a0d24920882b0f5211ec21f43ffa07e18cc2dc837721761b1c8108577036e15542ce928d0eee1364251425f84be0ffa203c78907010ffe1a38f8f12d90f1e4b283a884bf11ec1a3854f070e0e2c1ff825f06460d741bb88a30aaa1c047f384070701097e1ff8575078e0d6412f43ff870e0e2c1cf43c7868e228c1e38361119d0f1e0fe8389071624942428f9b119e033c32c83810f5611ba1cac395126a0f1c44083ff0b3a220a1e3c9670b3a15bc1e344078f0e18dc203445f868e46b21e3c3c70d8625b21e3c54f068e0d8c0d7838d07160fe21cac1fd072a0f1c360834908330d8c0d7838d071615bc1fcc78107f1104e0d7838d071615bc9094395870e0e2c447889310c612141cf41fd872a22740fe890f0aee117c2a98c7507da2104276841908261c0a22fc4910aee07f448783870cce117c42090810b3e13b44b68419126a1c0c43e865508f60d6c7eb892f1e85117e0fe86670922243c29e85570aaa117c4698971127211361a4847b0899117e361838d071615b432a9379106a1ccc0d68d4d08f621ca229c6412469113e28080450b42112e2aa870283fb0e5444e84910aea495c4878377226e4d1c06e844b089e13b42838967128e254c20c885b10fa30942ab81fd11bd113e248890f22460fb443e8967119224d423d8347089b19643fb444b8922243c280927f1162448c43e88c9128e23c442d836105e2328a222c41910f910ee91b81cc882b0d242a686410829108e34384b08833251c42d8387071a152c08a860726b5105e35b86a5002110563c19240881711ec8f043cf8f7e12ca1cac3cf072a16744b6840b121d104e92c887c88170f3c2aa8491008a19549898139244620f43c683ff072a102c04a840d8d4206a2205c83b0ea60dc490d885120ea24c2203c7a7087d10061fd937887ff15c41c4838b08f6488c1fdc65523d10fe63c5838087eb0d243e943ef8c8231721e7c39512ce0fbc1e7848b07b7154c84443cf8d8206bc1c6838b092215bc1ed8901123215341e743db872a06bc2ba859b1206155c1ed834f10dd0fbe1ca8c350ade259c1a48395035e1c0c2ba83ed07b60e341c5892d0a9a190490943db8d82) (ReplayFast.packedGroup 6 0x966300825884f31bec13c86fc8e2f0e8c2104713987637a2388c56123e90a163338c7b24c50a0614082848e1b15e47de46f9884a107c2ef905a824b36c499181248de309040524225a5be0894116932e844b39cc1128e848367010c9fe4133826606cc11682331dfd06ce0d98f0a82e305c46c38d91030e3662374c5a7210906e60dc90028da3150c2a089e68d97009412d80a48d7b150c2a08b4e8d5b036c2fd46ab890e310228ec86b1fc249ba0b3c88b1f0d032e1a880ca82bf059c0af851c8d4f0e9c2f488e28c6b18d40fb42838dde0a0a350c1a721751a6e1af836116511a061438a6a89f3293c27c8a5e850723fc141467fa4563f7c7c346798a7e297a26dc4db158919b62a18545149919862a2853f1489139627284e102ae444a316cb930c5a3022323c5632791104e0a9857b08264262317d22b14a118b69c28a6a8c3f3acc76083d107be3a8c0218d968c17182c30bc61707a2215230bceb707d63652305cea11d4e0f7c6c946078a8a18161a382c68a3b147405c80248bfb464c90a825c84f31aa497a8279261a0a0a2fdc565278117de37f86110cc917be8cd8958814718cc051843085c717bc1718b9a8be726d427d8b568be331ec37e45ef85c6271417b8b708bd72ca45b482b71369176659482f11369173e8da85bc8b8b2de45ea868b1791170e1a2865505ee4da22e0c52122c50a3e19a828e8b7b09bc17245bb8c96191c044451d8a3a00922dcc365071d0a4614888608b6f080415345af8cbe2cd228dcf4f0a362b5c799455b8ab6272417489c28b070d245ca455b85e20bdc5b94315822e0c52198c33117ed14763e08ff88a33148c05245178486097224fc01b093e473a289c3450cc105360ab814c800b3e449508f951f0232ac9d083f50cf2173c89380048a170bdc27fc4fb116d0bb6174868b05d91376187826289b72aec3458a90829b053401244d18f820d02193c347064d133e13a90b881db1d0c07644c38f5a320225ec73b000d12c632c8c8087db141c1f644af872e11021fdc36507f512b61d18458818f0d5c06344ab8d0614ea222c44508dd12a63e593310bc24cfa08ec10900490196032811c841f0194107400780ca001a252c0650e190016032800488df01943ed446980ca1fca222c0650e2d10fe7c591e483f307e45f2443b822a41a220bc5991d4910562a891e287fb158416343fb86c22d821fcc6971da509ce139893a872b0d3440c438d84123c521c5c26f062d027e1b982d9013e207a1c4c65f08f2479a1c3c56f0cb2036c81b8fa119010d6e2868ed686870d947c685f286370c24170431188f2197c9f242dd869e133a143c4810caa4f92130c2030541034602d80d103cb1d0c41281e484bf0db424080db28250796032834f0aa24d3c0e192410f2505161a487f681931dd43b4835f04120982032c41500ca05140f28065019210520e9c61303a5019648784150ac201920f2c1e51162097a032c065068e10542a281ad071a0e2c8a2831b2079079644e890f050e1054032854503ca505215ac3590dc20e9c78085e90db9097e12f896c850f01941a3890e84bf10540328545071a0e2c94280ec83cb120420a41d39fd60f240388d1e839f0dd435586fe80cb074c032895a824b15ec0d381e480cb21f4092806512ce073c06481251fae494c0a2894709f224841de82dc83bb0a0c6178c4e839f0d6c69a838707120fe47504065824a01940a2412785d21c3a032c90f024a019415a896d128e150c360838d0716032449a88b12296227446f81af0aca497a032c12500ca03264a984ef128d030e44880c30ab6032408f81dc80cb073c092894700ca13b409382870ac6150c360838d07161ee412f4127824e4574921825b02ae022c0d24287835e227212fc8232456237a0e7c125028b216c27d8946824b073c20a8145024907362bd845f03be097c5e341458b76243a092c967028a073c20a887d039a496408585630d86074c1c3838d07120e2c14381250a8216043f287e70f721e9c21f863712b233d468c8d0f1a2a0ff428842878216158c23c8125824a24b20e6d25310f9051648781cf082a158c37286c310fa05140e9838d071607341439253129614fc8a2870519a50a1e2b186c30216049c09288d706220a1c92c894a8623105c188889505d249fc4744125870e0e3409241cd870e0e344ab9253021624f4092c53f0e962552032c15324e649dc1968323024a01940e680bb0a42042422f4125824a047c22f431d865e02920e7c415028a21f40e7896712da251c007889d0aca14fc1c3841724b2111212fc0af034d073e4a9896d082a073c20a889d0d9a1b041c390bb02c6057489b825b08be251c2b0831d0216012c095825f11be1a5c3458d26863b150c0e4835307f6237a15ac487072909a624f815d024644a20e7c5650875051643e82b5028a09a40e792532512047c143834308de22540078469129e23a4361831c88df494c7eb810b014e0e1c1c6838909661ef43e187c70f524edc237878f112511be929811f1fae029c9448387001e11a423786a50f1e239a237c3870f1e24e21a1d253023e042c94481d3070e0e341c4893f113212cc00784690f7a258c47687c70ad21a94262428783a611bc49f85471265073e0e982870a7a144c28b93bb1f72073c4b0428783a60e1c1c68389064a042c092811f050e))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdd413781b7261a080c10081e703d6204c2e78d1e8bd72cdc3028aa887f30c642a080050bd62f3427b857f07f2196a2f5c5eb000a190a1fcc00f0b8a14341fc418b83162a9a32dcaa70c0a2cd2189c0db252906fe0d6849726b206fc08a83128bd715042af84f70b0a1f9c3a185eb16f1190e5238b75276a11e440b42c386220e3a091c0c106ae4d1416181c90832149409187c124610c663218319000a1504608855f09ee196a32ec55f09ee16143f8878d2599196e2c287f10f1a4b3458846479f22310a321c3190a820a1a259c78b0f6a4aba189c4b3062634c20c5c4f7031518ae5518843172d0c6618c8b39098315fc33386590ecd0c6631584f70abe150424385810fca1f9c7c88fe90d8610ac32a8fcb240611ac26083190e6518ae0028c110a8200142438c411661181e9ea8b9a8a33146459a460586da31ca0bdc70b207505e61a385450aca0d8c0bd8585116e05e46d945f9a7da3e1a2f7c3470fe20d7c1788fa2830312042c3417b868e17bc0bd87d30e82060462945ef9f060d1c0bd81870fa517ae9458a4a8b130d8c651458386123a7c17cc33d05f21a7226ac4870ac210ac26a406181b60182275c54317fd139e32f847d2051117632a8a8682f305e422e44c385e2354a25ec7c10d950e261b7838881930bbc06444b7844e20fa0bdc54502f50a3e1a8828e85b30dcc16c42af89720aba253c4f3184911862b68460893f0d8c63c44558ae6115224ec34f101d00061148000867305d419c44958cae13eca01446f8a8a4b9a1fac36106be2c8a1d8c36106c629fa1cdc36106c62a0a188c36106ca0d8c54342ed8a860d2445b42b786920d1c52d4005890200120b1c36106ca2d42050c545068e22da00cc2f10d150016176831102c6006425c80a10d7a001415b85650b0e1fc43c68b6907ea0bec56943998c824e8215bc6bd150e2a141b285630692161c3f8878d06fe0bec5374005936e26e44c483650ac64f949e185870fca1f9c3f88f95104a1e340ea805b000904ee17b834526d1006618880190a822d3200cc311169a006415b83b102c60e6c18883630aca161c3f28f9503aa04ec9e1805b0fce1efc3d3864727ca17e436181af08561ccc33e88c716ae13ec1cc43b1862226d21cdc31105da2daa00cc3110032051e2a285411455006625c831102c60adc1b182ed16d600642b285870fca1f9c3f88f950e861e340ea839b146100661b18565135e21244ba85410c8e161c9e187e50fce1fc47ca87430f1a07547c18f47003203dc02d8147006202a425e43998a82034c32d83990e8e1e3c31b80a712b20744343810b096d0e6e1a38f8302f21f4a1ccc39b07321112176c2ed169a0c460b1801d056d0bb61768163056e15942a0858706221f947ca90af0af22ca47de86b10ca20d8c2b285410b0e1f947ca81d502723fa40d7842b08d60ec427384eb09da12543dc831321190c464da82ed82c60adc2a080db27850ade05082b7156d018e3208062856f058c05085610a82161c3f8878d132a4b3453c42798482090c2184163966a2f0405085410ac2161c3f28f95206e2a9a07cc36d0d59028607c8b4d01f2028424f856117fe150c1a482c681f3127c05080f90a8209a493f82792802058c17682b70f161ed42c385890ac64f4a15bc38f16260adc58e42ed936e26c44d482ed1355058e93f82690a82058c2a0856106224a9c2ad87f10f1a0e3c2c1837e81f3130c25c860501f215042b092a70fe21e342378a33146a17bc1a483650c8e0e3c1bf837302ca1a7c60d8a2288df15042b092a70fce20943a187e5085612e40d68f8326b6478c0868b690d824e8436787b90c8619ec24e88110d1903e62a08975109226e44db81ad0ac210ac36193e50c8e4a9c32d865d0fca1f9c3dc8743104a19f47c193a10d9e03e432184a708dd130e2a08561254e1f947f484c30fe21e3431585ea8bdf28cc15b8a248143028424f85ef169a29641a3854507f917be2f7849f0a82158495387e70e861f947c886050c0e1c149bc8a348c0f4de44dc46058a82158430286808bdf17bc2b0800f093e2d343038a588bdf15042b0800f093e17bc35d85410ac24a9c3f3874314621c169ad8b568d77127c007862b8ac2150495387f10f1a1f947f484c30c5617ba345c34726dd18ae3028f7f148117be4da8605130109e60db857f04f111be38a846e8abb1f947c88519a3ca2f5a261c57b1f7a36c432884c2893f2f0459a849f0a8231045eb449f8a82158495386590fca3fa489a8c8082c749fc1348163093d09b60d381e082c709a493f857b0aba033c7cd81df06460cbc0ae816304b614640e481a7009209b42ad91e5106a20949d0863704b909b61a49057087e09b22aec55d0712156a2aec38904db27244e189f10d1609b41ab80c1247a18aa24fc9c71382280417483450e8909e685d815d0af60ddc134927f06ae1c2c13c40a18afe003c24f80a084d315ec134855d017602bc22f81a703bd15762bd82690256122c0d3845f0a31130e067871086a71964261412b86a604ac0e440a18af61b1491d855d1fae4a2405082c90399127e2bd81b50e0a1aec2ae8fd724a64a240e681230592127c05085ee8a333e6c1978519178d1ce67a98f6907a23d0a39bc3eb17c11ca6748935d1d31049692481248e47010c1d746ab8a821aaa092cdb126a20492300c6571001) (ReplayFast.packedGroup 6 0x9243e0850d260609e415382a125d200fc7fa82cd102644dc33280e91b760cac6d48afc84f31b1436b8279020d114e2298bd08da72ccc5178b55164e328a367cb99164e28fc6518ba88d770d1c1a1467ba33e07e2315c62b15811826780860886af2f441ab83fe8c571aec5fd435797f62e2c5b1836123f20d5c532448b82ea04c42458e33170228e22a6c155029605a21ffcbd10a9a0ffc0ec8b270dc21c243678347217644dc09c80cf26122ebc5b18b0b01923e9a2c8d27722ba117a0fac1e90a42147c0f081df065a037c22f81f502110ffe2a681d90dc20ffc384454d8d9e0d1c560836316c612f697d903684c715a4131448b82624e3c7194049809200fc6d28ae888e739dc3ef8e7288a729946518c0486ab0d54641441388fe11ca1ffd30513f1073e87481ce87df1c545c54399890a315a1abc54f190d0d3637687b30af50986209927683b32fec07b826103b20d5c5e9834d0ada3f34599434d869a0d3c5bb90d514910d5e1f7826103b203dc1ab845306ca2b0c5338b65068e195c0238399274e1cea1abc365239a0d5c86a80c70182148c29e81c9023e053c5618a8f14ee0d2432082f52421053e060845f0916053c25e43ef84c2076407b857107de15c41b291cd21aa14f42a683490c823f3490883ff163115361b28b65161a2e349238f8b0b210fbe1b2854d0a9e0d1c1a183ef16c915365338a2f06923f320eccbd104c2076407b438b8d86125c8ee86ec83b347e42a682e70e2a4c240ec8ac107162e2a2a6d1f914ca0d1c023444386ca3e921c5c37307150ffe17a8ad0864f153c193420d868e18aa0ecc57114ca0d1c1a18b6281f7196423d842b0c82153436081af0ade0db464091d30f5e1edc187823b047a1e9c41287330eaa1dbc22187470da6076413280350baa19ec07d820b041a1112130c3ff17a105ae13783590d5e079c0b5826087ff03dc371873f07fd1d2e06482ef0e931e1482b474585ea1c3a39fc64118250ffe1ff8c17089a2d9a39ec70b0e210ffe385871115820d8c1ff8c128e772ec41778b0c8e37022c0124715a7462c2a388c57d06ee1c6a371cc1501ee1b3c3718b63164e0d1c35d8ac1116244dc60680cf0ace12c49848fa30f6d1bee25887b70f1a415a371c0f7260a1aec56046cfa3f22992365c0db09611af61ba901d22fe4cb437f4121824204a401246bb870e2d8a2eec2a50daa4b2a0f7cdbb0bba188a0f6c1ed03de1dfa35cc4f126291ab66d289a680c315c4030440b88561954205469d8ace4982257c6b71ed911de2a3842b08ee12ba33ec36f0cae10ac23d867c80c3197c030468d88f64b22266c6fd0df643a43068c7b0d721334946457b8ace10ac23b8a1484db15ec136468b892e1d2233ec0db23c119ce4d586a51365196e18382248c574e1417a90f481ef03dc4fc45eb83ce1bfa1fcc26f054d03de90089d501ee0fe44f287010bd626d44ff849113020d1c22783430ad227ca1fcc3f913c918268cf825c8bbb0d6432485dd0dc517ae2f584850c52441c760859901e23b346cd866707ba0fa476d8eb71d4e1964947900f191a26622f5c9cb12f64e4c4f045e38c920b7a25ac3470ae20d0a1fcc3f901ee0d642aa8fe70c6e12d22e3cdd30f3a31f2275c979139e046c4dd44b593aa48d44ff44a7884e182420f43f981ee05461ac85550e023f9c12886df24ae167467186450bc6054424880f122f20c1c287908f03ba182c4d043998856102a07bc9fd07322792032c0f700c90e664ea8349248220bc3c69019136907461a48f8e828315341cc412b86b6062c25a812b01b200145fc84f70abe003c0a08ba51782030417881d102161d3c55b418b82560d6c06c8005096a2fe40c584eb0b8d05060a0813f152d04ae1ad84b507f204ac1fc835b096a001406c800f17f22ffc2538b7e825742ec20c913702b6096c095845e87f3001406c8bf909ee16fc00280d907f22fe225ac0d9000a29645fc86e70fce1d0c25a8bc08b8f06d41fcc7e51f2a2f049fd8ab686b70fe427b80050afe1c241ad44b5a6b62fca259c78d0b71129e2538bf287f3001406c8bf8871f014c961431984e60cd4827431386da2cd2131c1410d4a202a0dac55f18bd036606c91f9036906fe23c941483170d5c060818a836b00142bf93b90a1a1c2c76b41238ac212ca06cc541000a048c0da84f70abe16143f8878d01b24b34518854109ee157c2c287e70f7e1d0c3f281bf159d03662a084f70abe16143f287f10f1a1fac4068fe90ed20d84966848108560b1c32c84b10b1619cc7bf830f08d603642e393a504c506d623c854116ba06d4531424b86c20e3a031c36100c506d61a383fc831b00145e6418ba17644dc15981370391048e091818a817f091405f418b8632062c2be83770a8200149da92f7060e2f342af85850fd22e6c39f814115d60bcc0c6807b0951062e0028541036a13dc0c59409154d06d62a084870c5503e623c80f883172c7c3028a9482470fe42a080050cfa0c4c2af84f70b0a1f9c3f4873f0f7e06d4137835106320dd42a080c10246196c2f581d1021612d4343895904960a84173818a8bd71504091865b09ee17ac24b855f000a15fc286870b1ac210ac63b43138a822cc40918aa3178a0c4a33ec005179a150427b855f0b0a1f9c3df87430fca2f240df8a4a8cb72a843028b2e8c871b1c1a892310482)) (q (ReplayFast.packedGroup 6 0x53a0c3c145030e04ac4df4187828a061c0f7800f04fa28ea0f7c1ef028a07d42a18349042507d67c48a3c83df05144df8145172207d45c14187828a061c1ad89be830f061c0a281ef24b228ea0f7c361050a07bc4e18b89172a157c27b85a4850b0d840f789c3172a150c1a4856124fe2e142ad84fe83df158c8f2883b0f6a07bc4358f8912ed07be7c48a36830f05141a38361137e061c5c94145828a0a140f780d9015e0ae40a38b5d169a28c4594855f06be11e49f94319a1d2028c99a40d9936a03645a641ef84d207bc0024285828a00841428a3105721514594856106be0c5e24093f283df1644458815307de023c09484ed16d628c40f781a2850b00840a28a31028a0a144da8b5d0dce1f9c3a18704861f15141438b6c850b051414284150a8a26d459485ef1f0d0a1693f8347280217cc18787f10f1a0a12187c5450c290a162ec837e8197408481f860d06ee1aa42dd82850b52090c85d833b06ae032c26f84d90df20eb48af42b986e609bc17f831683df0b9c25d414586c20d541bb857d028a003c15c88b1260a44dc85d934725ee033c06e8139029204840f4808f0e2215840b482011dea1774173819903de4f4424093f314b2290450f84d501920c3c3a441ef8ab20e8c0f781d90632287c27c8da886330d1c23442b9828a003c1b082b9000a4f4409589e51302122c4f942b9828a003c1b081d903164ee42b081d11302298c32e8a1e831709ac1bb8415060e062a135c64d001e42ec1ab816122bd062e062864d1f8e06dc0b541458afe1cf42bf826b0e1640fc0c5865113fa2794243814484d70d441bb81b70afe3e24385903f20421834288831920421a7c7c48351082a4bdc18382b904d6290450f82f107190ae618389c5134e0bbc1c6426b86c2406435987850f0e04543ba91f717562c1c13582f1057114461b089fd14d21acc08a8c06895b123406f845f016612b225fcc8d15ed11a681e8c8d160510561bb8db10e1a1ac40b285ce86ab10542bf835523f211a425f870914d630049e88347090e0b1c765855f01d249dc60843558ab219341aa44bf86c204ac00289e913ee26142a0848b890e157c9f94469a3f215fc2b1848b08d21c243708c4327a2296452f883b090e1ed42c084ed09de0fbc531448ba3f215fc234870913021b8409544698ac61aea20ac57f07ff1c1c33386591dd909f61a3827c83eb158428e40bb84823fe2057cfb9248602ec05781f487df1644094859102a6023c0d2427d8a8a084a0c3c65f0a8a158c902936911aa061c390423f89de2d5a109c561040f120416341d98a8a19e20e8c5451289066e1b691fe823b0d8c106410f811e066c08e40d7a2721be2018c03117a1012686d87de806300c40248b8f006e07445c640d181921e12024c031163201241ab8659226e033c85d8139067600dc5c681d91f1228e42a8836115b6406462e87850c6e1da4064915f04ca2dbc8a98207260a0c243e5409d86c640643c287871f2a075c06881d4809300c401b804880630ffc0ec8f8907de0e0c3c38743104a48ac018841514b900c60188037013a1c1c333939c813b0e0c3c3882524561e1485d813913f24c1489b80cf160a2d540648ba880634be40ec8f89068a0e043c3882524561d0c3c287691f2a1b0421993a90642122c6358fb51a8e4d3c31c863d0d1200c4087827d0efe0274056872d094a11a411f82130ca6099406b8ab8891728bc81b8a0e88a7034c02d81e487ff00dc609432b865636b4784822f1df90d9e6ec8de507a237321abc0e9226d0cee072913686570cac11482351b710cae78f82271bcd0a46036901719bd07660ec8175006e1c2c2c142798016002439a41ff80164aea012c091011a0092024cb8d16322ddc00b8a8e806f00dc25f8048806f00dc2be8377009247e40db864d0ab203147e383ff02ea42ec0f78279226e4d1c06e80e901ca457c0b0816b060e0a647fa81eb02ca0e8c28693031ffa01047418f711eca3c147ab8de10ba641b20b5d2cb017e0a420b0c0ff20e500de02486e1006e1c220afd24925c603ca01bc3ff009200dc1ac8d3502c100de1ff8175009203143268279263a3f1c348868f04f60d6421986c504de0dd40b5829b0532097419d82430482248c0f3815f0b7a184469d870d006d057e02480c50c9a0d6412e82411f8e10cc1ff817519be00dc386815f21c207fc1d180410a224c9476641ff818a457c078804e806f05d428693031ce23b3c6fd8e371c3600dc2e9809b209207fa0b5c16b017e326c037416b86ea0d648d4825d048605ac35e917f223e15e4843427987fe05d498f830900920ffc1ac8d350915098e13187cf0dd901261ff91f902c20d5c024862b23f20ffc13c927f02ea4c74532850d2606301479581150536394213cc62b00920d5c1ac86c52462092436e416182ea4c7436986cf06ce114a024c62b0e121b640b092f707fe05d418390bb0afa49a498e91f9036e0d5c36986cf06ce0cac36b81ef00920914148404982ea17748218049007e09e236cc0e3226d0cae384862b217649a40db835706560804122886104e2117c89b432b8c561c242be926907fe05d498e91f906ae0d6499082a1054a04bc01f80bd051e1b640f7804904f3369450e8ca316090586384862b217615f493481b706ae0ffc0ba83590d8a09bc918864302b605940b0930d2172) (ReplayFast.packedGroup 6 0x254031857f0e12199c0c3817917ae2a9c28c8aeb0cbe20e4240902b1bd6203433a80e9046e49e41808f3082f3018c1a5856102f1061e2b0854516d62cd41b2831682f3018c2a28206828f059c59c40f9860206aa073c1e919bd00860108063168209f45dc40bb8dde1392010c02100c6151424e806300421224592402180c6039c13d8021015e02ec2af8aa707360742073c0e700c615142bf80f9166a2a9c39e9137116213e40678561030e2f041a9861481f3039c03180f904fa2a0a091c0af152102860318b2906be0ba42b080a081f315fc89b90bb116207f498280dd03d203e423e849302d6187a07cc73d0e2213bc7e340e781ce018c07c8bbd04fa2d1207cc0e700c6158c5a086bb1771039e03180f901ce018c2a28123094a0c3c24482dc81cf018c07380f997ae09f45b540e78afe1c2437080630a8a039c24080f91882019207cc5630a8a0d2c95a8aa706862a0a073c57f0e12018c2a280e7094a02bc03180f91699039e07381788247158c0318545166a4efc15840e7a4fe49e44b480e71d7a368c1e983df1d62409477040f98a8a120c07c8bd702462ed207cc5630b0e1f943f88f910f1a146428984a5165102ee27a80bb1521031e518867d14d5018e0a380c7239a43548fc8f890a7a018c0df856509162f041ca80f8837f2a245548a9f0ac20e52031c147239a14f47c491f900c607041a281bf003a2d3c33f8b4680c7051c8e6853d1f1247e486a80c700c60d1455b848707fa2a0a031c0651526018c54542138a2a15620a3ca4b028e007451841478426150c0a3827325ca28cc238848c828f0a1c1098541085a282c0a38471890244dc32c80cf08e110b62bc857d14210a1e109854109fe2962109c579068a10b4143857f0e7a084a216c5790d0216041a28213226e4c14067842c8b0315e41a282130af215f452c4213842628122bec27b09f10a1e2b08481050e0b1c51a4579838202bc508442d8ac210b41a286fb14610e662a383988abb469430444138ace104a15ec5490579156e25c86068ab315bc61c40fd803e03f228ec48101ed0dc61b1837084bf04ac12f45118da203da05dc27b004102e605c80ba80b709ec02d435b82ea0d6a095c17502550b762a282dc8a1b42ec2844067868a019a204c409075913fe88d86e0891b28cc32c84810afe1c1c536866720564794246883914a220340fa8a2089f31b847e3857f09df466c384926924fa22c4982857d0cca402437f44e7883e31fc21344d58c46109a22ec65908b913163a08823270a18ba0b9d3b3035203fc0b944c19d62368c77087371d1512f65e48397177112ee1b08a8486e30dc41b68b3881f32f0c07c8b36893b127459a44a586de139a24ec36d01b611f42fd448b82ce0192091c1230a2511e68eb846f9f16144a234d3850e861f9c29f8f86885b0ba4520441589de1b221c6c38d0e26370a1c6c38d26fe3c0a1c6c23118763c2a1bfc197217501de13d807684d704ac4ea425f8a8a15044be41f19ba6171c3ce87990ef906d68cf93d682f3120476540fb80ea0512066c1f1039101de0108065015e03340bc81b5003a0d842af80fb132e263c1a48076836b263412f89d682f305e41bf801d09ee157c13981b50fe21e341b0901903a2284a0bcc37f0cda18145548a0724a22a82066c0af00ca00841358995003a12e42bf80cd02f109ae0108065015e0dfc0958fc70d0e09ac1b6860520ea151429f86611f2a286c3c292cc84d709ac0da87e70fe21d0c3df878d071a4b34501935b14e90e36503935515410dfe7c4812a83df2a840f78aaa86ab023c38d42858a8203e2139c5430a8a284a135c5450a7e28320f7c53f0c0103ee2a1853f1579036606d80fa804303640e0802083a70d1c1b684bc83830074032402180ca03640108a4b0a8a059a06cc0af00ca0084553827d1421008606c802121aa04ac4f94179988a1f942df40d9a1aa008400240659636016e0bc854301b205d40578a830aca231c59a83630692249c7c081d721aa28c4032805b0e861e1c4ae4065869212741c0405b80b601940e04179815e2a0c5b480d924b615942408b35146207641b193f281b3036458d411f894a45aa06cc0af01b217cc0108b35023e26242378974823f2a0c0bc8a30815f02bc08f8b34824316cc9c140cba5d6204a057c0af023e2de2057c11f015e0484065418b854a4f6c77a414583a644e44094121a17644dc06e81e9011e0ddc2be93470242052415c92f724e615fc1a88169040205140c585dd033205ac9b28da915d5062e1a8870b0289032e057811f019505ae2be837720fa07bc40940cb93aa032c1a890bb0afa0ddc36381b70afe4ed40a2870b0256003c7e385590d22041c99f850d085a09ac0b5864303ce17dc19d818a82d7032c1a88145025615fc38580c504d605aa0c5cda9142e1ad457240cb8afe032c002416b8afe0ddc1a881450e1604ac7e3864d036e0c1c0b540cb83161c2c06541f58c3a19d20f7cdbb21b905161bb81b7207e408463d860d048609ca057c11f028a02bc5eb4187979a13d45dc40af8afe1c2415c8667015e1adc3039348815f02bc1f784ed0cc218020a7c4610989051608f814513aa0d6c0108a4a828b047c2b08545277a15742c2411f823e051458d411f828a130413e811f001e28ea08fc187098215fc39e40c7864a4734063811f0a46))) (q (q (ReplayFast.packedGroup 6 0x3da014c8711fda364474a83f31d260fac7468871266200a409d8e1480534cc473e8d911d2a0fcc74983eb1d1a0fc47488871028600a43b04143a28e3a6430791130cca00242d4840880531cbc80580291cd2050c1658e968053093c8078df5086600a416b414383f603bc6fa413b9cfa0aa42d38613284a468c0088e5505c20e4c0d1899c81a710ac3dd8c80813b00142b783490d8241543c281ed013a2d6c2b58349093e41540a187850f0e07947ca80d325ad049e1cb8f3a81a32d141c38bde818f47247fe902d2766069205bc56b0139019e2a9840080cb02dc063806514c6303c9c58c0280cb0194018c00500610196063834500ca02dc03391ed0aee034460c8bb316d244dc17480cf20ae159c32c87851fd212c42098bff07da2fb2068c13b217644dc067813923da1a6c0688b29024e2d5a068c0d11f761c3c17a8ade81a32eac58380d10a2504ee8f6869b176a0ba43878c0880cf02dc063813b00ce2b141b18c07041a2c3a033c0b7018e04ec0a38abb09b6046c915806705ea29e20a3c56b2716250c04e8b56827729a409d8a1123da29045188fbb14bd04ee1b18a6914be1c3c17a8a1e818f001403280b714762e1c5c88b93171615d40638a91055a47b41bb90bb226e1f8c58d814908be11340478b7f091e0fb40b58add060223446d240c791b615ac063412b9b764252091c5531861019605b812300ca298c0958c0e80cb02dc09186e50e0601940958569068a0d0c5b4412b86ca4e1c9bc4065800a29a4532806518ea28c42268a5880cb0d145188005142229942b48fcd14b201940bc81808247001405b86e50e0628ec5c38b911716048c5488c75163611345bf41238ad2236c063c09d163502de0638123016e2e4a091c0c714762e1c1a3856906862c6a063c0c7000a00dc2aa80b7181229ac08d854b02462b1c31687411f2a40dc5b5412398220ab44208ffd0cce2dac5f7865909e20ecc23f81231ea6123c60040b7800a00dc1ac85550e023f9c36f864524fa02dc8648022818f04ac1a280c7157e15c41a18b5c818f00142b486e50d860d1401b8147035e04ec0c085072436031c1a18b57169a1a2c9c240c7818e29620c0c343168104ee2b48365068a05e41a1813b16ad05e651892470cae036c41c871f0825051e1b28abb142204ee90188350e864e12095c00506ca00dc2aa82ad23da21040958bad08de480a095c0051ffa1b9435b803702563f1c2478063243649f47d890a9009a42ac7f9830108f2369456f412b8dca199c1b2812b0caa480c1d988391ec21c7c352857b174904ae23c8ba081db14cc3a040af800a00dc3808710814300145f54077967a2c5c59082bd16850196283821680b700145604021800a2d8a00ec00526f5003e5e88005800a008400e80af001e016c2dc87870e864a2c0bc8a3080430084032400f800a003a032c0051369016e59a80058142019400e80af000a01dc8f2805b10790016002866701420d6c032857f24b21c1c42940a1803a02bc032817901da00842b189810a8a02840c040ed84f600844bc91e50a8a20d43a184eb280d02861a2836f20650196002812b003a02bc03280ed04961e1c3a1928b14d50196002812b06b615fc92c83fe803b00740328a8280ef4a2c323874080cb0284032836f003a008403b813b092a2a3209dc36f0ac6001409d853f09f6051c0f7413b9542197c09d40a1804200744ca40658142007600e8187031a01942b292b50a7e170c597418d803a00844da4187803a001401089b900ca159459c82c30f161ed44358b5882570084095401d8b5a00720a3c3450a15007600e80050cb2051c2408212825700144ff40ed800a2f5a050c005158d003e5b58005800a008403b80af1522003c00281c0801f0014010807716f1001600281d9001e028417b85f88143001400780ed1495003e01089ed004200142348980800b001492c800f02563e24050417b86c612ea050c0a1001e061c0c682f702ea09ec2bf817b06061c2c74f40a1801e061c0c680a101da298a050c55f09ee25340508a30831b0c545e44187801e15fc5ea913f14d225346438c0f06be05ec5d9400f801e05e67c48004801f00840078981271627b2076c54501da4a2a0b1c6cb1f42066a091c4970af60e5c1e787ae8183156c5eb40a185ee0d8417640638c9a457a02dc4b31495003e01089fc800b00841358005004201dc095800f00ca0a144de400f800a04ac010800f003a26ba007c345000a159409580210a82048c4da40058042018c050812b0042016c00289cd031a26b42af86ab072a276400789d6800b0084095805b01420d14002800f0a22158428e82c701810016010812b00b60014050c12b0042016c09580a100422752091c487058d0286010825f014103064d78395136d0286010812b0ac214744da8345058d00160108077000a04ac19291f901824734085812302c6147c05080cf12a23e6c7e1816786e60aca0b1c9d113ea27ac1fd87451349048e4f189e7139a058c3a289a28143028420a89f1071226c2050c9b707122802031c12b1329016e03b80af1315008603180210a8a059c031802107562cd2010c063004209ec02d80af04fa2a9a010c123004202840bc8aa715d64c1497b835709022e6c180820905d63c420bcc27d00c50286091802115062cd4458930516ba08fc05040218042) (ReplayFast.packedGroup 6 0x1dac26e403f96ae02a44da9201166a00fc034807724fe500407682f1194628c2076d40106be289203bcb6100ee48045164077815226cc076935a807f01a45ae80a9136a49fc59a8069022a42ec09c80a9029e28c40db857706ee49fc05a913701ba09b485d815d03fa4d1c363855704d2096c17183030396042c025803f00ee21d46dd862106ae16a42ed846708a9053e1a38b41165213f426141158152124492b8b5d008a154c2ab80f716d228c408a84e90c822d32095c5550a1e4202034c497166a02a42b380690cce04ac2198547085603dc279814f16d61b0c32a9379106a1ccc6ac85991af5053e034812b085611ec2a386670ace125c59a814f0d8619549bc8d4d23b9053e5b580698ace2cd405490bb0272053c92b80690ca2204c34f81ad01ee202c3e4882516d205045a641ada4ae42ec09c857706ee4d1c89b86c70ace125c25c855300ce098c0c684ed11f250ec264842911221f240d6874314664d6c4db4069966a053c92b90bb027244dc067857706ee4d1c3638567097202a40a381bd00d2154c033818d11f250ec214889116d206b651885490d82125c0d687810f1626d400c8b2880d3033c2b380f700d232045a6406982721b1c2b387af0f621d0c412871d26b6202c34f881321d2028c0348a2b028228ca034c577036e155c0349122837b495c89b80cf0152098c0de4147828e49d420941bd968606f459d42638a1e019a0decc811ff605020a7d0bb027244dc06780a908ea124424780f709e6053c215846d07662d020a7c0a9091e03dc279849108ea42ec09c9137019e1b1c25c8577036e2cec0de814708da1f243e684290e861c7c9ad8413145619442ab82c90956204a095c567092e12e459a80a90aee04ac248848f01ee2d4459d84f30caa4de40de8263106e2c8c38e8373264e131a095cb35029e04ac40f414f86460d741b9814f06422d445958d3505e2328c51a43218caa098c1af8b231a6a28920a7c3730646199c2b38497097202a407b89b900ce34d432a93790ce613b44ba8837035a152c38e814f095d04ae05489b501ba2dac59a865526f2098c41a874326b62d3463a8b2914621c0c94482d881f70dcc40f857703c249fc2478067031a143a05ac5550e0213342ce40a981f62dac07d866716ae0ab48f685770152154c24780c307da49347fe86b70caa2d7424b81a3164228a435281ad0a963db42308f6081532d3405491ed165102a607d8667025610ac2b6865506d62d5c2a39379081620d4067882524ee05040548cc1071502a65ab82ad16be02d42aa8a2d108202a459f412b8caa11ec1b58b5702562cc493b80cf081504ae215856d0a8e0d341c58b2d0922353207dd1ed116244dc85d80fb01ba05241aa812b0922141c0b5842482572d04458812b07662d720dec3b3169104ae09590bb116203ec23f8b4d091e3aca095c0af16d206f424284332176052489b80dd06aa02bc45880fb06ee47b42bb86410e220c8409583b316a504ae7a8859902550c861bb86e92192204c1c292eb0c9d04ae7a88dd71eb20fcc1f48f5b02563ce20dec8b1226e033c85d8139090a02bc0de8397166a19042a3814110561ea43a341bd8d722d7a054c347090a0e5c215839f0a9e10cc0de81ad06b6033c89b9041103e04e41b9835f01ee49dc03283650f4a1ef423b8747015602a431b863b0c7e0dbc36192030caa15b441a88390e660c8438f8499093611ac1da83b708890dbe5b68b610aaa4fc424b84f108450d967c887c726f2051c5b0435fa6b6328c3a082f11f224de4595435b868e10cc1ad80f725fa4d6a1adc40b090a0e5c215839f06b62db445890bb16be04e4645435b881602bc5b543538a060fba1a5c67718d50d16565849104950d0e5768ad515ca4e2c50b432598da30a40bb8c8483073a5c6ce81831c750c761138c2a862f0a6418443159d0e08bc6cf430f806e1c2a0cac3512679043e0ca810e860b12849e541139d8a072473b85e102264ac4743822b1d32462c71e81851da2433c75585d104a23b8a0e4c2271d0e44841878e1f1da218a4201811788ca3ae2089cec50bc24ac4743822b060a3a6413d918b049e09448a98e3d03f2116412681170226072452a43058bc205d41158e99231638f40c281771da2397c3138eb90c06433c755830500da30da182c24f1c02462c71e85e1198610e41ce879120a64a9425c913d0c4642f42d980110e323ba414c830526fa09141628860861f06240bf8e992046397a17bc5750b46166a17ac56b027e10ea002c00525f10bb60029366806f001401b40f7800a03da020c00500810bae00293a885d3001454c42e1800a4c2216ec00513250b5e0028a80859700145b242c7800a2ff2161c00514cd0af60028ab88563001450742a9800a2ad2143c00515490a1600289d284fb00144824273800a2f4a135c005177d097e00289fa84970014568423f800a29da10bc00515d1084e0028b0c841b00145244207800a28720fdc00515f907be0028b4a83d3001451741e5800a2cca0ecc00515850746184833d03830ce471941bfa13e10920d1c3b308fe3d4a0cdc31d0299058e2b78162831b037407d837702b607ac01284ad0e2e176c99f418791621c0a0c0c5270a4a133c0b44179868e2c041fa92fd1a8d051e2b3849709e20ecc2634143800a299209dc0051d26364472a81a902fe)) (q (ReplayFast.packedGroup 6 0x2bbc538867d159101de06480f100ee1554926813d01160194063408b819201dc2aa80b5014a03c49269257012a04f404780a1011606740a6408b8142032403b8555016a0d64078925701ca03ac04a808f011603b405d85290a5e1bc41aa891103e64f2c0a5829f06f203f2050c0c901ca03ac07881a1014202ec37840c7819201dc2aa80b5012a18a4078925701ca03ac09e808b018e052418081a101da02ec29486f106aa09d408740c7812a49345dc819d018e06c205ac0f1016a42020a4c08f012a01dc1ac8055019203c42aa924d0292029202ad215075242a402a414997720d64078925701ca03ac03181490d0e0b7c31b825110662f040a78151090a0a020a8cb75162a2dec242856b259105260a486d517722f042428ec6829f2a8c54e8a7b1556121416d414d86b203ac07880bf0bba17f412888d1029207e46008ab70ae2053452b86bb169105362b58b4d0d76296208ac1f917b501de06480e501d603c409e80770e06168428181a1033a065c0a386f1029a0d4408a414d8d2e046477841478a4644aa08cc0650b89030e2a98949243214ac90b40bb8a4642ca05cc5c1249900e601c923e80ef032407880e501d6025409e808f011618a405d924d211206840ce8077028e0534128883301721a5c2e283431dba08cc74d40b9827a025407880eb01ca032405d90890342067403b808b011e18a40a3814d04aa065c0618119017204520a6c459029307e45e04147a42a464c82f92cb0b4e0d0c093d101044901de06480f1017642240cb819d0342493404a862901d603940619137027a023c0328351017e17f408a81bb1ff201bc08c902d00ee0bf40fc8a9b07620adc1c087851f2a40dc5a6407783f201da08cc25101aa0a9203bcbdd00ee2cea08ac08f01160d5448883048177025431480f101d6039406480c30aea44dc2da813d011e022c29085230a4e14f42a9859507521bc41aa80bb205a04640c7915b020a04541a880bf11e60a7c151835d0dea09443438127036207e46d54127812a18a40788bd501f211fc39c8659166904563148114823318a49e5811580ca2f540d880f9976e23ec54e8b2d01b22b8205dc521017605342ff85230b82066c37f40a5819203c42d08197033a0394075855506b2167c7f386df0a5214ac3248249014a0d5408493cb04ee1a62061c5a1032e067428180c30aea167c2908523014a0d54084832d04ea09dc8dc92b90df9032604a86290191039e0ec82c7070e0b2a064c037012a010638580411dc102861aa915d011e022c48880f1012a043c0d086290a4214a42cd80370e160284020902d1ed63dd41ea8f5e818715d419782430be246e2060c4910a0e03b2023c7071dd900fe0238667008e00fc01b870705da3bb205ac08b011e065c0ce80eb01ca0462059c36701660f7c1e98f4a81673d741f58f3a808f00fc023406988fe146a023c0370e7900fe0238503003202a401f80af055a199c0348ffd0cb202cc23f93791062162a059c503182230241d981a31eba123c81281271801011e00c80a9007e02bc0348659015e199c02386291ee5011e15680af008e3ff42bb80ed0cce18a47ae80f107ba3792057c0b5226e037485d814906aa039c05788b106ee1b1c1568577036e123c03380c3016606640c98065018211648c992ca818309241a8820103160d02054c2ad007e00640548553091e31d4033924d0c523ff406086590cce01a43818f5d1ed23f1c03183d921563792060c0a900ce123c31491ed055a086c2a9924d0aee00fc00c8377226e42ec1bf8199019e04e44688da515ca2b9c32c81468153006405480b5a176052489b80dd06aa039c45881fd23da15dc3888629016a16540f8804b0d4e03e205ad0bb029244dc1bb86c7036e02d418c8812816b06dc1c28683239d02a68f6803f0cb2199c03480470d6e18a47bb806b8c0e03045e740478a06032200ccbb900320284023806b015e0542035c0a1240202847df801900d600fc85d8139226e033c5d0874b15ed01de2268bda80d7011c05091ed24fe098c07b4047814200640ba804724fe01ac2878357224501ae02380a9149d011e00c8377014215dc0db80b50142006489b920100d6293a00ccbb9022a2fbc00c804713ba2e841788be708860c3415d4047808e028200cc14f02a6277405080770aaa053c0ae81ad17722fbc08a803f087e00620d6d289039900665d08019149d01de050870318ea01da08acbb90142142408a92010152294a08ac0a106e6207c0678115007d053e5f780a1007e15dc5dc81df0a1a033c08ad379107220f43b5878d283103b62d0844b0b35032693b82610a4203a4840406b8192199c284806a8193033c0548347014200fc85d813901da40643c287870e864d645cf80c915e503b65d1874b15f102a60508373103e03a405091ed24fe15dc1b981e1015203b409c8347025604545f48af909e60bec6a9411582562f8a076c9df01ee123c09540a9814215dc1b981e1103e03740f591ed007e27742a8834706c2311c80c93290f0e1a1c3a19359269e042c5be826f06a216da03bc03f00ee15b40548bbb176e190434640a997b600fc2268bec80ef2ef45ef844d17e101a68f680470c3a2bac56f8b1126f220dc41e871d0f1a144c56e8b0723b20d4c5844047977214248f6803f15ee0d845f78ba123ca0bbc1048839008e) (ReplayFast.packedGroup 6 0x19643148080800f001c00a8077002600fc0168629003a020676d8d9b1d9a4bd41f483a71d4d001e32c80070caa2daa003c00700ee004c01f802d002a48042ce801d16d202bc518400780ee004c01f802d000e19645a6407f8caa19645a8401d8c3a02d2003c00700ee004c01f802d002a480400e859d0cce18a46cf8ed107e63b6a02fc3e707d2379200ec2b7003a036c1b18acd08fe1874203401d803a2b342b7847f0c3a4b549b68674803b005c0e98a5a800f01dc009803f005a2f0400a8175240201dc009803f005a001c30e847f003a05245ea859d16721954185401da402005403b8013007e00b423f8175000e19642b786cb1fd220240fa400788fe06bc4468ae315ca285c4558ac90cb215bc21586cb23aa0e5c2a580db0f5e1edc8e987a70ede0c7c11e823b08820e6413280d3015618fc02f849b0932125c003820f27290056900803f002601dc00a802d003a2cb41c38bb6803b0d8c00e859d0a1203442b886eb262620f409c878d081900767df801d004500b624780c5191e437c07981ff2429008e59d801717b9007600e83871685007656c895c802b2a745048a7d068e3e3c55985750b3a4894558844d1559004e03b801d0a06141c31480130aaa0d6401680150aea1c0402882b51fce008c12884bf0c52182a00ac02d003a140c00a806596222c241578ade80ab0d64062806301e607fc02a401580ca187403f802d003a141c01f837900260d642aa86c50c5201dc00a8081016e32ec2478599051a4c3436d8fe680cb00b400e8507007e0de428186b700260d642aa86c50c52480403b80a9002201ac032808b016e0a641468c8d066e42e4924886101e6092496340b786b2155436f82df0b32095c12880f324923232045d331211e4eac1288ef8805b0074283808b1772007490085030a0e00fc009835906d2022c05485550c5201dc03282ff04de423c016824f04a23f9c2cc8063022902a657a8ae115f629cc50c8acb0ad61aea045c01306b200741b48507007e4804045821f0c3a287c5888ad3096a2baa045c01d0a0e004c1ac836900fe0bfc3148077002a0074283803f00260d641b4807f05fe09bc016862900ee054424780b480ff0074281920100ca2bac30e801d2402140c0328bc9003a480428180650026141c03b808b0c52292c59a8bd716f201fc32b811b24fa466c3318de51ca608c48d48f0681170074900850300ca004c283862914962cd45eb8b790cae046c03f927d2336198c796819f1ca501fe1ac85551f8e1b7c16f8bc10b323c040a9402da3264dcc02a4015a662423c94791930c15004e00e8507005a02a4016801d2402292c00a807f005a2f5405b80130c6e053a009c01d0026166403b80c501e6141c468807f0b2a18a42819201221a457c69d80e11f5e022c08c832a829f187423f834a816f00540168bd500fe18745e080af890a19041a5407f95d600b600e8507002a004c38180af0a064804016821f0c3a287c5698b0f117202dc584402d803a4804281806504f6141c00a80130b3218a403b8175029e05748c986a70866031423f8e6f1c163774016807e82bb0074283801500261664314807702a3366c76083e51d4d053e00e92010a0601941a88507002a004c381858f0b3218a403b8151029e0574127912507824f1430993c70ff505760a7896901e5054600e8507002a004c38180af2402140c032858f0b3218a403b86a7018a03cc04591b51e35022e283919306a236940ff921521524b743fd40819b363b041ec83e51d6e3a9c94791931919005600e85070a06480400a803f149e247c5578bed17ce02dc5a04015803a141c5dc4013803a141c0098bb900ee0074283809d0c52140c900817500ca1a9c040928f02a1004e03b801d0a0e02742da86290a06480404580650d4e085419885930b1a0f047fe85b30b62004c00a84310946335429d409d891e031463a80f303fe030a045c01d0a0e01dc04e808b232618a4281920102ea1a9c1e3869702323dec6f68f0f1a223d8a045c5070b6a18a428182150662123c07485930b1a50941e08ffd208216cc2d88013002a022c21884a30c3a35b429d4153897a12147a041518c5213020a7c51b029e0f941e68dd4829f372c1ec8f36813b00742ba89490a0e140c900807702ea008c04e414d97aa052455340f981f22f520a4c90b15d62cd406c8bc0813b18a404e808125ea0e9a040c33119a63b8466b8ebd1d62368c02c85f50b9600bc04087270e4a3f94805905321960e741dc854708561a7426284491cf6093c1288e05087a3b9a04ec62918aa1bdc9b592eb0c9e3b84776866b1dcd008e84b91250045007601b801d0a0a010200ec03121aa00dc03b870b027a043c00e8149029a003c170809d00b6050e0e98142829b0ba40f2836d050d027617581e5059607a404e82d682970364135414986a20bfc1378375029209fc07e930d071a4cec14a414986ea09bc17f835121d24c040c9935722fe184463d904f0b52342c62492b1046e35b200ec2ed0cce37ac00e82ff04de3cc411b822b1ef24d0c791401d8d6e007209ec0370e160ae439e86b705da199c00ec01d1ef9043e11f82170496074c10340c98b5e196459c40c788be410205acaff14f20e1c569408b81162b8a052cbb7165a058c54e40a189ce03ca04ac3590c8a145a047d0810e69010631480408117)))) (q (q (q (ReplayFast.packedGroup 6 0xeb48cf83f711fe1c0c35b861903ed010600380f7018a154c2478041003e0944122824d221a08448af845b243201348a985310a72051c04980d101e6037c22f891111e60ddc0ed8109053a035a049c00701ee154c247804104a2031422d81470a7209140498121062e035e7e38702815701141d64093800e480407b848f0aa60314020825108b6051c055915f0422433c88680930e063f1c85580f31a764cc2049c007240203dc2478553018a0104128845b0156457c10890cf0a72454c122806f02be024c20893308127001c46880f68083010400380f7091e154c06292010126115c8af806320a214ac0a3863704920414055870302420364311933f278a4fbc09880d681b3001c07b80c5091e024c828915f0492018c2a98457028e1c0c06c8121860e01bc18440d9800e03dc2478553018a024c22b814700c648048af81050e0602ac12a824920a2010406c813100de048206cc0f7091e154c22b81470e0602ac31b852b01ae03648a0812182be089206cc6950242073c10e822481af0a944ea8329132a0d8c06b89ef01b2260a08ec0f31a76369208dd425214601a208cc0091ffa01a4072881f02ce077a082c00701ee123c049915f04aa09242a980c508ae051c29b852b20a2018c86f804101a61c0c89b83770676037c99f8341020a117c02781190032509403441198a0203eca1d4093800e03dc24780c5012615dc03390cf01a203cc06e80df02320e8c16c821b060e1ab208cc00701ee123c06280930aee019c06880f318ea034c0ed90cf134e045407d93810cb5045624780c50aee019c06880f318ea034c0ed90cf000e143c0b2812501fd034e06290bb03c21c0c32680ae81a3039488281de8127001c07b8093219e02da049c041000e03dc24780c52402034406986c70aea02ac32d81cf06ea04540798da501260c24137806f124609043578cdf05c90456003804101ee417c05b40ff800e02dc18381331b4a1c0c8558fc681a7034400380f72402034c91289490e0602ac7e390ab1919034e00380f7091e0314069921881b304744e040d7869248442a8854912fd034e00380f70c9a03440209201016e1c0c055905f0131034600380f7091e154c062920102be03442d08865028e252422d852f049209541f080ab071a010c208910e81a3001c07b80c5091e057c05c88ff0082154c05b858f01821c0c7e3864d2156443469d80f281830dd42f540b9a36a429c07940b7891e154c90d90888083001c07b848f0aa6031490085a725ea192c886821122be116c2f685e907420e940a38fc7008102be19193168083143c381870d043a1a8418380410157261c4b9899903a6267a053c13103a1028675584491ced023e55b8bc114b216245f9408b9cba05dc71c40818ce219ac7624077a67642f2035c24f04a219ea02dc2fb05e62e6a020c7cb044a1044314403f80760c1c8218021038100ee17d82f115bd00b635b806b00210086183829e802b00ec07e401397ea1a8c530400f801e004c5e48aa714960bd45e6401386262a9a007c39b06920df490887870e864d3c3208a58800f00fc02d8015005a004c007800709221684900807701020d24010870321121b1c02085270a7a154c05380bd048e022c0d481a505ce0a2c085835d06fa48443c386410e86071452c408b8116023c20f85df05ed023e849807524f5022e212842700ea0bdc2d38fea8103016c009800f000e12441ed808b048e029c040853d0a4e016c016803f02f600541a88013001e001c24885a124021c0c6d38a69064e4ffc0bc82ef174d022e02d8015005a004c00780070922168403b802100821c0a040c05b000e003c2488013211100fe02d803f17a9016e00a8351005a003c0098007092202ec03b85550b3a486c926866700b624bc1238257094e18d202dd21b092203cc05081ff075e4ff42f1403f8d9a00540168013001e001c24885a1240201dc0108703211214f42a9803f0082029c5e08641126e0efa020c49101e602840ff82f70b4e177c0df403f940e289c50b886d01b2290a00ac02d001e4804003801300ee005401f830102e606aa01fc0770026001c0079201005a0054248803f21120d6490d8041034a4ecc93d892f009643f40474041a4360d6424881550a9a023c93d800b0482467c1d7864904b900fe03b8013000e003c900802d002a124405d85210a3e1494060803f06ea01040d282cd02aa035c37f4041801e001c28f80c106ea01dc0099201005a005424893b3030249ec079804b21fa038200ac491017615cc926844f0a42149401f8015060100fe0d581a901fe071c13c8134805b004c007800700ee21042aa84910b42061c156857723da03040b58145084900861a88013001e001c24885a100ee15cc926915d089e489429085250a4e1554010815702d203cc0ff87c1005a06ac01f8341051e1ba480990c9083e137c37f403f86a21bcc27083bb00b6097467393ee805b064401684e1077600fc196804100b7467c10184d480830d4412e8ce7054d00fe1a882890dfe097497a9110805b1bcc26f8289084a065485e4021a49a149c292852122ba15cc1a885a1034a3f1427180b902520ef437984d0802b056435880b8801f00c4009800f07de04f2007c02100b6003c01890d50285001e00380370081001e01f8015000e087c009803f002a01dc01680071506) (ReplayFast.packedGroup 6 0x1143148edb07c6003c16f825704a2380473b80a11fba3f4a007c0d501023b8a005c27b1d56002c14c80d51cee02842878ee30eba0f2c806936080170d646628cc31dd20b7c2ea82570492094470082c107c239dc0088e870056096475c8d9f080a40b2004c00900360084076801b00424894004919f003e001c900813106a233d4839810105420b9c005804b0b36168c97a85550a7a042c02083070e1a003c5ea817b07061e1c3a18013194629a2010c01f0096002400d800b00824804003852d0a5e15d42b98c1f004200cc173812d0086013422e859706e241d47ca878507060322026ced11b3e05fc72f4043800e05b409b82c521d900ce0108c1f0ae615d400f801b001601049008033004a11742cb813f1b16396c0c48e548067001c0b040259da23a640c48d9e8043006c05b801f19ea002400d851f21120d6416f85e50e45007e004801b00824804003801f01ca008405b830905f200942b9805d00a90096896830922a6010c2cd85a3014e0ea411285a7011a4402010c02106a2007c0758009003602ec07286f1016e06cc15282a3201e09c40124021803e006c00380b7060e467c0d9800c803f002c004801b008205c4003801f016e0c1c8cf8085001a03cc0ff93fc803f0c240b8401b808248040038021003e104400d81310612019a00dc01f08220084004800b00824804030801b24ae15d40268325072602fc0378032809b1b1c003804b04424fa4839808719ea114408085e90ee64f1414e80c5015e24aa00dc01f082200240059201000e024c026907326ea33d400d80c50e69013604985e900c20d4400f840f08221404010800900160104900839300ca45040428251009a467c07985a3221a34ec998809514e22b242d68aee812701841a8801f08221404010800900160104900808707264874032c05b00c9021e1a8800720e64dd400d810101c20a8412780f280c30d4400f841107ee00240059201000e0184025822120e60a6c9ba801b01c203cc062824704ae0ebc09082df25ea1c0c6284061800e0c1c00480930bd2018492b8575039e1a4a030c01f00120fdc3338c51003e002c0048411000e0c1c04280f303fe024c9fe85e90b46021c1a8840f240230b412e910d047234ec6468061012b2b4c50f81d314f101865388ac900c22bba049c01f000e0c1c0428411008200841928351001200341288245233e486416f81210e062522042c0c5017a093c9fe800c80ab3a4474784651c29007e00f80070086443c04b90ab01d6002402092012326417c1d4937525ea177c7e380c30a1e1c0c3868307054a0894053401f8042002400580412402001c8c9801f018a154c04e805501e618a40ff83ad2152485497a910d01c24dd428787030e1a0c1c1c982a5023a0cf2033c2f9072500ce01d805b15d500b61ba81e70b7a0c6a010c0090016441401680210b2a007c06280f303fe337c90a910c805b001c9008161220a002400580410a02103c0b68391005a031414880f2805b467c9fe83af001a169c0538309260e3692010d1050012002c04e801f8752469413c400d86a20fe2004c491091e403c07880412402001c1d383a90d4e40942d3800922023234053400b801603a42478491103e078c197855c8017003400f8577036e001c005830706120b641b9835104de012c98682a70bd2008492b80c1278a413a010c021001606dc003800d060e0dcc184835104de4c34218857703c2007c16c804b054e49fc33380ed0bce143c08383f70b2a3142006c021003e15dc0209201000e002c006825301d602f407186d900ce027c40f81df247e0cb40d391a5081e00b46d2803e801b002c010801f0aee01049008007006603940338085001a16542aa8093015e07840b092cb0b05024e6739013036a160a006c577036e167c38186c5012a10c429d80930492179478080d5075e14040da800d0096128c17c86850726076c430409386b21b142bb81b7015e0b7c0f084d3020d021600392010082039403380df0016008400f9257217605841bb86c70aee06dc04280ab074e4cfc069850105f20acc0e7906f012614ec2ca91cb0446369419c8e4e812710c405185b10c6244040c18da5012502ae3638577036e16ac2d4906f08621afc970408586ee0b641d7826d25ea032a033c57701da05c40b090ba806715dc07991370066077a005c5770016006c05880dd018e03cc89b8033a20a03b2010c01f0aee001c062806701a203cc06e80210c960e841d280af04da143a010c007004200cc07d83068067001c9008067004242ec0b09257018a15dc0688c75219e007c02080ab21d21bbc05c8da501a60be434a83391c8e37bc6c48e451c96393472085cd00660fc404285d681a70d4414f90a1054902ae01090bb06ee154c36380c50aee019c06880f301be31d4867801f00824804003881311fe0a0c11181e71b4a50ec47c844703064b2c17c80938672391c3358e488043199c062857700ce31d400f80412402001c069870306b2193412e833502c2024c0958115284a05941838021067a0ce47228e4308c63922049d201003e15dc63a80d3000e019c38180c50c9a0d6412e833501a203cc06e90cf008214041d182d902be03fc01f802c803f15dc0db801f049e0944122824d0bda01348a985a3015648c4840859f02be034486780f301ba037c47983770cce)) (q (ReplayFast.packedGroup 6 0x106416682d3103e05a407e80e508be013c005842100ee04c2005c00b0a11000e2bb81b7000e00240008651226e0ddc19d90bb1026495c03682230792000c314806900323234254824505260c22001d0bb10260f2489b80dd06760ddc2bb8003083e4cfc28092eb031a02aa005c62900d1000e19d90bb10260f242104001800215d40048041000e000c0058013001a006c0118edb004a178473b80331b3e00440728c36804b330c99f832f06ea048402d8e98804711d492b800725ea416c65d805322223b6421b801f017237f401a80f50f2a1cc4056809b1c3a039464680232661006e75580791d4d004e1e580131d560124753401387960f941e6801125ea004c3ef8d9a80271f7c88a8eb680233b6c6cf90e51d710036005800300020024008800d1d55004623a92570032002497a905b004a44dc70e802d01d600bc00884651d6d0036001800b00823b6c00d802b008639dc12885e11dc64ac42e88bd91d0d002e000800308ea495c36380090082186c00583e30b9600340098d9f00960064210928f1d0e015c5ec92c3086601ac73b404b998611d46cf8315006608dc73b8e99049e091412683e102bd00361f1847524ae00340258019803200f2025c4750c360f8c006804d25ea495c029911100b200640254059983a10dc1278d9d046a39d2029c0c501720112026d2f524ae0024075833b214e00bc01e80450097008407c40458012001c8af9051049209440908224807b2b845658af9002e29ca006d2f507c6186c23a9257001200340129137005a03ac0178cc700221074280883304a2457c05a401180124adc008402d8012009407980c5016900960728421084e183c280909e801b11d430d8009000e007c05c800d01ca108464693312522008a00fc00701d6091c127908f066e0482006c47524ae43a497a86930c361b1c9008007017203cc0468091003e0894184830706a200341ba9043025e00b412181b8803f01040038251048a21fc102812100de016c3388e9680170004001847524ae00240038c9f1d564bd487486931d5a002c6c980eb01ca429c6fb802f1c2e39fc00f8229045a39ac7468023848a048200fc5c90012086473582510023457c57f400b88ea002c30d800900f6108495b86711d51002e23a92570d8e0024900801f0016364c0088ae114322b2c57c83610ce2154462e400ba5ea11d407580e5067600bc70b800b22be4adc2328ea0803f0fc41eb8d93222a3a82001c0010aea1b1c0048003193e3aac75192f501e203a4247849106ae1f7c6c98e171d4e004400f83f30c163a9420b91250996164c94681dc803f00940054011993e08d411b822f1cd63a340818e7e80070004004801125ea007c92b80230796000c82d8ec080474bd401187df1d81008e00183eb07a2365c88a8eb280074bd40118df9017200d4740802f18de1e543cd87310e5602b4001809b1c3203946cb822f010500be219911103f1008e075824f01c6365c7378e19046a0e3a010c0231559007e00890e925ea000436380412402001c07880ef01d2123c24883570fbe007c0108bdb0022123c248800106ae1b1c97a90e901e21f7c0039201008203bc074801f004200bc0128235046e08bc01e8df1189a37cc0818df4807b124421a8aaf0ab22d02017d2f50fbe03a407780f11b063614005843d1b3a09443128c8d004b0d141c38a7280430fac30b83e7185244943078d99283a18cc044401f8fbe366c6fe8e1d00420fa430b801f1d9900863ef8d9b00a6002c21e8ed904a218942398c8d2585007e889942526ea022a008c0011d8a03c407780e9091e12441ab8d9f1c02387c00883eb0c523b6a008c053001610f477182511cee4b0c11382351d0e00f476d400b9676036c55640018012010433380010a5615dc008801f0042367c012802f1d8a12442c6804d1da204e40058189014a2cec5ef8669155900be0048001004a004400f8667008215cc2bb8d9f005e480423a83e5008639dc127825101e63b8c0408edb1dda044c63f858f083e02a2021c3e5198e00ce0e482351db500960088667004a3b14015c43708723b8c12b8e00804b010400085730aee007c008852f0a5a199c00380ef0b1a38040268025087a05b415f8ee3058a411a010c48f0245007e00886670025004633380091d55003e21c84b6801718a402f80b30786378c1f58f728003199c00480411d56330c00580011d32004476280f101d212440128d9f1c3e50940298eb907a6003c743923f00e60b3c16a901f01fa423c00f40119d32330c0088d9f07ca003c743928f247e01cc16782d5203e3ae407e908f00b2007e9618e76801f00bc02b822b01064b0c3938e771fca093c1288e0101ea3b8a000c00b0012199c7558041000e0004762800f002303ac0728010801f199c00380410012002c0008ec5198a330c7558d9f06120c1c7fa82bf058a3a1c14490b900ae39dc18e8e008003199c07880e90922367c00f800f1d563b440c283e91c7a3fc47438309060e18a413d829705563b6c0008e76803f442c40f400b8012199c75580411cbe007c0058e98803f05f400dcd9f002703c407580e51d8a00467008e1f006a10e404d80ad0e621e547cc8edb21ca045a005c6670082002c078804d001f1664776400b8cce397c0768eed0cce3b140048eab000e1654183870306120d64031827b0016) (ReplayFast.packedGroup 5 0x34314800b0006010400080c908ba0c44007844f016a165c17d8012801b002c00180410012000400680c908ba0c4400780b505f60044284844f0b2e004e83a8f950f0a0e0a008c07f003a3b047538151087203ac6fe400f8016002409180630e06051a006c00b0006001c0208009000219442ba800d01d60044009800f016a489447f915f20a2192c20282490242030401d872880270034008808d01d6002c92b8003000e480402080090036004c0fc814d05f6023a009c24904a2009c3748121024d0046006800b24ae000c00380410012000432880130036006400882fb02990066009801b001a0394075800b24ae000c0038041001203e417d801880370034075857500160024000865111fe457c022864b01824b8a00cc02103f2092401386e902420f1402a401180220c1c386902d0a1e06c2009c00b24ae000c000803d001e02d400680eb0aea002c00380410012000432888ff22be414432582490182048401d80119d223a541f18e8c801f1964564400d8016495c2ba800300120004328800d001e031409180f3085e0384038842100d200f2007c0010ca2002c2ba800d000602d2006c007001a007c0af80f306ea4cdc37f400b8006001c02080090002194407880ef091e1244314800b016a15d4006800f1e26423a007c575001a1b1c122824d001e14d401c801106ea0b4437f40118aea016c02885990275003e18492bf02420a5c192400d991a4cc4128824506120c1c090820326320302005c6290a12182c947807f016a323403e82511b26360c21e8d9c8007001c0208001000603c4074849106ae207c284862901920dcc183803b0051000e2bb80070082002400080030192002c0ef81e101c603941b98011060e057c01d82511bea3a347488d911cfa003c734400b8006001c0058075001a0c24183835102b605a400882490025003600180010aee03b400584d7000e480402083c9284a101403a87f5251e032400c815b06e605a400682510021006601d8e910cde3a52005c577000603b400080c9000e0104004800b0a1218a408d811924fe0c1c01d82fc8017002c0018001019206dc00392010082002400c842101d60394048801103c6207c1248251065a0ccc1b980390cb600fa00cc0030aee03b400080c9036e001c9008041083600640f1881f01e60cb4197833306e602f41278039060e1f2c01f40198aee000c076841b089e001c900804101c601b40ed9121002209241288255001a0c241838013a4620cfc4324011800200248af81f900fd00363e5800d05f20ce49c6400d86a24c8480e816e801715dc00180ed036e00040049201000e136435b815b06e6))) (q (q (ReplayFast.packedGroup 3 0xac417d8ca30579002e1a486c112ba1e143c38f9503da15bc00b81d703aa114c0f44009806e03dc004800d00160bec11f824b070e07ea006c03701cd002e002834906f61e1c412800d00160b5a006c141002e07ba004c009042d002e22682a8801309f413981e502960a1a001c33b0db20d5c187903f25ea02e482d8098800300240209201000e002c0068629001e15d492b8001018a437c8af90510c96106c1248251218e188c99f8121278a1f2c9f780a68003003c0058003000e48040208001016a495c0a6865105f6004438683071d2211ec047401185f6495c966808f0f0a1e1c7ca882502822b149fd8c0e801f) (ReplayFast.packedGroup 2 0x79410b8659000e44dc1bb80dd01be005400140078cce011a002c001006e001c00484331f12043c002828504fa09cc0f28287041a1db432c80db206e0d3c2a8823b0e9a1d443a1876b03864d3c1328111021a082c08f4005821e001400581d90596097c161903705f60d1c630400b800a043c175800b05ba)) (q (ReplayFast.packedGroup 1 0x40188351006e1b6489b8377019e037406f8015019a000c1258213040e40641b086590aa21e1462e87690c6e4bb41334009800a06dc0008031006e) (ReplayFast.packedGroup 0 0x200dc00182ed000d000e0048005036e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26816 : (runProg 6 (evenMask 217) (s26816,get4 s26816 0) p26816).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 54] [12] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h39 h56 h60 h64 h72 h80 h84 h87 h88 h96 h103 h106 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u86 := (R (R (R u88 (R (R Z1249 u84 84) u87 87) 88) u96 96) u120 120)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u22 := (R u86 Z1095 86)
  have good : Claims4 f s26816 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3797,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u86 Z926 86),Z5056,(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1851,(R (R Z5815 u60 60) u124 124),Z1851,Z1851⟩,⟨(R u49 Z2590 49),(R (R Z6942 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z163 u8 8),Z4183,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1322,(R Z5230 u87 87),Z1322,Z1322⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6224,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u113 Z2927 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4519 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),(R Z5388 u84 84),(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨Z2273,Z6500,Z2273,Z2273⟩,⟨Z3293,Z7516,Z3293,Z3293⟩⟩,⟨⟨Z575,(R (R Z4918 u60 60) u124 124),Z575,Z575⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5633 u106 106),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R Z2456 u64 64),(R Z6712 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z986 u84 84),(R Z5086 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1867,Z5956,Z1867,Z1867⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7080 u16 16) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z227 65),Z4246,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1355,(R (R Z5261 u96 96) u106 106),Z1355,Z1355⟩,⟨(R u109 Z2128 109),(R (R Z6311 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3011,(R (R Z7444 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨Z488,(R (R Z4579 u60 60) u124 124),Z488,Z488⟩,⟨(R u29 Z1483 29),(R Z5522 u87 87),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2314 109),Z6548,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3337,(R Z7622 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z611,(R Z4942 u84 84),Z611,Z611⟩,⟨Z1750,(R (R Z5669 u60 60) u124 124),Z1750,Z1750⟩,⟨(R Z2486 u80 80),(R (R Z6791 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4050,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 (R u86 Z1076 86) 93),(R (R Z5135 u60 60) u124 124),(R u93 (R u86 Z1076 86) 93),(R u93 (R u86 Z1076 86) 93)⟩,⟨Z1946,Z6012,Z1946,Z1946⟩,⟨(R u56 Z2748 56),Z7204,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u86 (R u72 Z287 72) 86),(R (R Z4378 u87 87) u96 96),(R u86 (R u72 Z287 72) 86),(R u86 (R u72 Z287 72) 86)⟩,⟨Z1390,(R (R Z5304 u60 60) u124 124),Z1390,Z1390⟩,⟨Z2203,(R (R Z6333 u16 16) u80 80),Z2203,Z2203⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7462 u16 16) u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z522,(R Z4656 u106 106),Z522,Z522⟩,⟨(R u93 Z1499 93),(R (R (R Z5548 u60 60) u87 87) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2331 45),Z6596,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3451,Z7742,Z3451,Z3451⟩⟩,⟨⟨(R Z694 u16 16),Z4989,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1812 u103 103),(R (R (R Z5722 u60 60) u96 96) u124 124),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2519 113),Z6833,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4122,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1169 u24 24),(R Z5176 u106 106),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u39 Z1978 39),Z6138,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z7305 u16 16) u80 80),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),(R (R Z4460 u60 60) u124 124),(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨Z1410,(R (R Z5363 u84 84) u96 96),Z1410,Z1410⟩,⟨Z2236,Z6374,Z2236,Z2236⟩,⟨Z3208,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3208,Z3208⟩⟩,⟨⟨Z555,Z4703,Z555,Z555⟩,⟨(R u29 Z1555 29),(R Z5576 u87 87),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6649 u64 64),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3500,Z7792,Z3500,Z3500⟩⟩,⟨⟨(R Z773 u80 80),Z5020,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1829,(R (R (R Z5771 u60 60) u106 106) u124 124),Z1829,Z1829⟩,⟨(R u113 Z2552 113),Z6863,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3826,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z941,Z5063,Z941,Z941⟩,⟨Z1855,(R (R (R Z5851 u60 60) u106 106) u124 124),Z1855,Z1855⟩,⟨(R u113 Z2604 113),Z7009,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z167 u8 8),Z4203,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1335,(R Z5236 u96 96),Z1335,Z1335⟩,⟨(R u56 Z2047 56),Z6244,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2953,(R (R Z7421 u16 16) u80 80),Z2953,Z2953⟩⟩,⟨⟨Z455,(R Z4535 u96 96),Z455,Z455⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z5405 u60 60) u84 84) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6520,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),Z7554,(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z585,(R Z4923 u87 87),Z585,Z585⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5642,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6753,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3876,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z993,(R Z5105 u87 87),Z993,Z993⟩,⟨Z1871,(R (R Z5970 u16 16) u80 80),Z1871,Z1871⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z7099,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z256,(R (R Z4258 u84 84) u87 87),Z256,Z256⟩,⟨Z1359,(R Z5266 u96 96),Z1359,Z1359⟩,⟨Z2150,(R (R Z6315 u16 16) u80 80),Z2150,Z2150⟩,⟨Z3037,(R (R Z7448 u16 16) u80 80),Z3037,Z3037⟩⟩,⟨⟨Z499,Z4587,Z499,Z499⟩,⟨(R u93 Z1487 93),(R (R (R Z5529 u60 60) u87 87) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2318 109),Z6560,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3357,Z7699,Z3357,Z3357⟩⟩,⟨⟨(R Z616 u80 80),(R Z4966 u87 87),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1760 u106 106),(R Z5688 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2507 113),Z6799,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4065 u87 87),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 (R u86 Z1125 86) 88),(R Z5143 u96 96),(R u88 (R u86 Z1125 86) 88),(R u88 (R u86 Z1125 86) 88)⟩,⟨Z1960,(R Z6026 u64 64),Z1960,Z1960⟩,⟨(R u86 Z2778 86),Z7244,(R u86 Z2778 86),(R u86 Z2778 86)⟩⟩,⟨⟨Z291,(R (R (R Z4411 u60 60) u87 87) u124 124),Z291,Z291⟩,⟨Z1394,(R (R (R Z5329 u84 84) u87 87) u96 96),Z1394,Z1394⟩,⟨Z2212,(R (R Z6340 u16 16) u80 80),Z2212,Z2212⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7466 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z539,(R (R (R Z4664 u60 60) u106 106) u124 124),Z539,Z539⟩,⟨(R u29 Z1504 29),(R Z5553 u87 87),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2335 45),Z6608,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3458,Z7749,Z3458,Z3458⟩⟩,⟨⟨(R Z718 u80 80),Z5001,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1817 u103 103),(R (R (R (R Z5735 u60 60) u96 96) u106 106) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2524 49),Z6841,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4134 u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1173 u24 24),(R (R Z5190 u60 60) u124 124),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u39 Z1996 39),Z6154,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R (R Z2838 u87 87) u103 103) u120 120),(R (R Z7400 u16 16) u80 80),(R (R (R Z2838 u87 87) u103 103) u120 120),(R (R (R Z2838 u87 87) u103 103) u120 120)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R Z4487 u106 106),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1414,(R (R Z5368 u84 84) u96 96),Z1414,Z1414⟩,⟨Z2240,Z6412,Z2240,Z2240⟩,⟨(R Z3234 u64 64),(R (R Z7483 u16 16) u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z559,(R (R Z4724 u60 60) u124 124),Z559,Z559⟩,⟨(R u29 Z1565 29),(R (R (R Z5584 u60 60) u87 87) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2394 45),Z6664,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3536,Z7804,Z3536,Z3536⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5028,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1833,Z5777,Z1833,Z1833⟩,⟨(R u113 Z2556 113),(R Z6873 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3842,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z954,(R (R Z5070 u60 60) u124 124),Z954,Z954⟩,⟨Z1859,(R (R Z5861 u60 60) u124 124),Z1859,Z1859⟩,⟨(R u113 Z2614 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z180 72),Z4216,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1342,(R (R Z5244 u60 60) u124 124),Z1342,Z1342⟩,⟨(R u72 Z2074 72),Z6284,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2990,(R (R Z7436 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨Z470,(R (R (R Z4544 u60 60) u96 96) u124 124),Z470,Z470⟩,⟨(R u29 Z1471 29),(R (R (R Z5416 u60 60) u84 84) u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2294 u106 106) u124 124),Z6534,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3319,Z7580,Z3319,Z3319⟩⟩,⟨⟨Z594,Z4931,Z594,Z594⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5650 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2469,(R (R Z6782 u16 16) u80 80),Z2469,Z2469⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1003,(R (R (R Z5112 u60 60) u87 87) u124 124),Z1003,Z1003⟩,⟨(R Z1920 u103 103),Z5980,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2713 113),(R Z7169 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u86 (R u72 Z276 72) 86),(R Z4276 u84 84),(R u86 (R u72 Z276 72) 86),(R u86 (R u72 Z276 72) 86)⟩,⟨Z1369,Z5275,Z1369,Z1369⟩,⟨Z2157,(R (R Z6320 u16 16) u80 80),Z2157,Z2157⟩,⟨Z3044,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3044,Z3044⟩⟩,⟨⟨(R Z508 u106 106),Z4599,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u93 Z1491 93),(R (R Z5536 u87 87) u96 96),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2322 109),Z6574,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3375,(R Z7729 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4972 u87 87) u106 106),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1765,Z5700,Z1765,Z1765⟩,⟨(R u113 Z2511 113),Z6807,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3683⟩⟩,⟨⟨⟨Z88,Z4087,Z88,Z88⟩,⟨(R u88 (R u86 Z1134 86) 88),Z5155,(R u88 (R u86 Z1134 86) 88),(R u88 (R u86 Z1134 86) 88)⟩,⟨Z1967,Z6072,Z1967,Z1967⟩,⟨Z2787,(R Z7277 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z314,(R Z4418 u87 87),Z314,Z314⟩,⟨Z1401,(R (R Z5335 u84 84) u87 87),Z1401,Z1401⟩,⟨Z2220,(R (R Z6344 u16 16) u80 80),Z2220,Z2220⟩,⟨(R Z3182 u64 64),(R (R Z7470 u16 16) u80 80),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z544,(R (R Z4682 u60 60) u124 124),Z544,Z544⟩,⟨(R u93 (R u86 Z1531 86) 93),(R Z5558 u87 87),(R u93 (R u86 Z1531 86) 93),(R u93 (R u86 Z1531 86) 93)⟩,⟨(R u45 Z2339 45),Z6624,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3464,Z7771,Z3464,Z3464⟩⟩,⟨⟨Z722,(R Z5006 u96 96),Z722,Z722⟩,⟨Z1821,(R (R (R Z5744 u60 60) u96 96) u124 124),Z1821,Z1821⟩,⟨(R u49 Z2528 49),Z6848,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4152,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1286 93),(R (R Z5197 u84 84) u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z2001 39),Z6182,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u56 Z2852 56),(R (R Z7404 u16 16) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R (R Z4503 u60 60) u124 124),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1419,(R Z5373 u84 84),Z1419,Z1419⟩,⟨Z2244,Z6422,Z2244,Z2244⟩,⟨Z3243,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3243,Z3243⟩⟩,⟨⟨Z563,Z4731,Z563,Z563⟩,⟨(R u29 Z1569 29),(R (R Z5595 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2398 45),Z6676,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3566,Z7818,Z3566,Z3566⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5041 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1837,Z5788,Z1837,Z1837⟩,⟨(R u49 Z2576 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z962,(R Z5078 u84 84),Z962,Z962⟩,⟨Z1863,(R (R Z5872 u60 60) u124 124),Z1863,Z1863⟩,⟨Z2626,(R (R Z7074 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z194,Z4235,Z194,Z194⟩,⟨Z1348,Z5253,Z1348,Z1348⟩,⟨(R u45 Z2089 45),(R (R Z6300 u16 16) u80 80),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z7440 u16 16) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z476,(R Z4551 u96 96),Z476,Z476⟩,⟨(R u29 Z1475 29),(R Z5516 u87 87),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2302 45),Z6541,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3326,Z7608,Z3326,Z3326⟩⟩,⟨⟨Z601,(R (R Z4938 u84 84) u87 87),Z601,Z601⟩,⟨Z1729,(R Z5658 u96 96),Z1729,Z1729⟩,⟨Z2478,(R (R Z6786 u16 16) u80 80),Z2478,Z2478⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3884,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1042,Z5122,Z1042,Z1042⟩,⟨Z1937,Z6000,Z1937,Z1937⟩,⟨(R u56 Z2736 56),(R (R Z7196 u16 16) u80 80),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u86 Z283 86),(R (R (R Z4301 u60 60) u84 84) u124 124),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1382,(R Z5293 u106 106),Z1382,Z1382⟩,⟨Z2189,(R (R Z6324 u16 16) u80 80),Z2189,Z2189⟩,⟨(R Z3049 u124 124),(R (R Z7457 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z512,Z4619,Z512,Z512⟩,⟨(R u93 Z1495 93),(R (R Z5541 u87 87) u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2326 109),Z6584,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3424,Z7736,Z3424,Z3424⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4978 u87 87),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1789,(R (R (R Z5714 u60 60) u96 96) u124 124),Z1789,Z1789⟩,⟨(R u113 Z2515 113),Z6815,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4110 u60 60) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z1139 86),(R (R Z5162 u60 60) u124 124),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z1973,(R (R Z6110 u16 16) u80 80),Z1973,Z1973⟩,⟨(R u56 (R u39 Z2797 39) 56),(R (R Z7299 u16 16) u80 80),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u39 Z319 39),Z4451,(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z1406,(R (R Z5345 u84 84) u106 106),Z1406,Z1406⟩,⟨Z2225,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2225,Z2225⟩,⟨Z3198,(R (R Z7474 u16 16) u80 80),Z3198,Z3198⟩⟩,⟨⟨Z548,Z4688,Z548,Z548⟩,⟨(R u93 (R u86 Z1535 86) 93),(R (R Z5571 u87 87) u106 106),(R u93 (R u86 Z1535 86) 93),(R u93 (R u86 Z1535 86) 93)⟩,⟨(R u109 Z2363 109),Z6637,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3489,Z7777,Z3489,Z3489⟩⟩,⟨⟨Z750,(R Z5011 u96 96),Z750,Z750⟩,⟨Z1825,(R Z5754 u106 106),Z1825,Z1825⟩,⟨(R u49 Z2532 49),Z6852,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3735⟩⟩,⟨⟨⟨Z139,(R Z4164 u106 106),Z139,Z139⟩,⟨Z1304,(R (R (R Z5205 u60 60) u84 84) u124 124),Z1304,Z1304⟩,⟨(R u39 Z2032 39),Z6208,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u49 Z2895 49),(R (R Z7409 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u1 Z415 1),Z4510,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1427,(R Z5380 u84 84),Z1427,Z1427⟩,⟨Z2253,Z6432,Z2253,Z2253⟩,⟨Z3259,Z7495,Z3259,Z3259⟩⟩,⟨⟨Z568,(R Z4910 u96 96),Z568,Z568⟩,⟨(R (R Z1604 u87 87) u96 96),(R (R (R Z5605 u60 60) u96 96) u124 124),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨(R u109 Z2420 109),Z6696,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3581,(R Z7839 u64 64),Z3581,Z3581⟩⟩,⟨⟨(R Z904 u22 22),(R (R Z5048 u60 60) u124 124),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1847,(R (R Z5804 u60 60) u124 124),Z1847,Z1847⟩,⟨(R u49 Z2586 49),(R (R Z6938 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3799,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u86 Z927 86),(R Z5057 u84 84),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1852,(R (R (R Z5840 u60 60) u106 106) u124 124),Z1852,Z1852⟩,⟨(R u49 Z2591 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z164 u8 8),Z4187,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1323,(R (R (R Z5232 u60 60) u87 87) u124 124),Z1323,Z1323⟩,⟨Z2041,(R Z6232 u64 64),Z2041,Z2041⟩,⟨(R u113 Z2933 113),(R (R Z7416 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4527 u96 96) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1462 u96 96) u124 124),(R (R Z5397 u84 84) u106 106),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨Z2275,Z6508,Z2275,Z2275⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z7521 u64 64),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z579,Z4919,Z579,Z579⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z5635 u60 60) u106 106) u124 124),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R Z2457 u16 16),(R (R Z6716 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3873,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z988 u87 87),(R Z5102 u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1868,Z5960,Z1868,Z1868⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z7081 u16 16) u64 64) u80 80),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z233 65),Z4247,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1356,(R Z5262 u96 96),Z1356,Z1356⟩,⟨(R Z2133 u106 106),(R (R Z6312 u16 16) u80 80),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3016,(R (R Z7445 u16 16) u80 80),Z3016,Z3016⟩⟩,⟨⟨Z491,(R (R Z4580 u60 60) u124 124),Z491,Z491⟩,⟨(R u93 Z1484 93),(R Z5523 u87 87),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2315 109),Z6552,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3339,(R Z7629 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R Z612 u80 80),(R Z4943 u84 84),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1751,Z5670,Z1751,Z1751⟩,⟨(R Z2487 u80 80),(R (R (R Z6792 u16 16) u64 64) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4052,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 (R u86 Z1077 86) 93),(R Z5139 u96 96),(R u93 (R u86 Z1077 86) 93),(R u93 (R u86 Z1077 86) 93)⟩,⟨Z1948,Z6016,Z1948,Z1948⟩,⟨Z2751,Z7239,Z2751,Z2751⟩⟩,⟨⟨(R u72 Z288 72),(R Z4386 u87 87),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1391,Z5305,Z1391,Z1391⟩,⟨Z2209,(R (R Z6334 u16 16) u80 80),Z2209,Z2209⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7463 u16 16) u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z530,(R (R (R Z4661 u60 60) u106 106) u124 124),Z530,Z530⟩,⟨Z1500,(R Z5549 u87 87),Z1500,Z1500⟩,⟨(R u45 Z2332 45),(R Z6600 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3452,Z7744,Z3452,Z3452⟩⟩,⟨⟨(R Z695 u16 16),Z4990,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1813 u103 103),(R Z5723 u96 96),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2521 113),(R Z6838 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4123,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1170 u24 24),(R (R Z5180 u60 60) u124 124),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u39 Z1983 39),Z6140,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R (R Z2835 u87 87) u120 120),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R Z4470 u96 96),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1411,(R (R Z5364 u84 84) u96 96),Z1411,Z1411⟩,⟨Z2237,Z6378,Z2237,Z2237⟩,⟨Z3209,(R (R Z7479 u16 16) u80 80),Z3209,Z3209⟩⟩,⟨⟨Z556,Z4707,Z556,Z556⟩,⟨(R u29 Z1556 29),(R (R (R Z5578 u60 60) u87 87) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2385 45),(R Z6652 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3505,(R Z7795 u64 64),Z3505,Z3505⟩⟩,⟨⟨(R Z774 u80 80),(R Z5022 u106 106),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1830,(R Z5772 u106 106),Z1830,Z1830⟩,⟨(R u113 Z2553 113),Z6865,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3827,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z942,Z5064,Z942,Z942⟩,⟨Z1856,(R Z5852 u106 106),Z1856,Z1856⟩,⟨(R u113 Z2605 113),Z7010,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z172 72),Z4206,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1336,Z5238,Z1336,Z1336⟩,⟨Z2067,Z6256,Z2067,Z2067⟩,⟨Z2965,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2965,Z2965⟩⟩,⟨⟨Z459,(R (R (R Z4541 u60 60) u96 96) u124 124),Z459,Z459⟩,⟨(R u29 Z1468 29),(R (R (R Z5409 u60 60) u84 84) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2290 u106 106),(R Z6530 u64 64),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),(R Z7556 u64 64),(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R Z588 u16 16),Z4924,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5644 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6764 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3877,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z997,(R Z5106 u87 87),Z997,Z997⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z5972 u16 16) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z7103,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z265,(R (R Z4269 u84 84) u96 96),Z265,Z265⟩,⟨Z1360,(R Z5267 u96 96),Z1360,Z1360⟩,⟨Z2151,(R (R Z6316 u16 16) u80 80),Z2151,Z2151⟩,⟨Z3038,(R (R Z7449 u16 16) u80 80),Z3038,Z3038⟩⟩,⟨⟨Z502,Z4588,Z502,Z502⟩,⟨(R u93 Z1488 93),(R Z5531 u87 87),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2319 109),Z6564,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3359,(R Z7717 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R Z617 u80 80),(R Z4967 u87 87),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1761,(R (R (R Z5690 u60 60) u106 106) u124 124),Z1761,Z1761⟩,⟨(R u113 Z2508 113),Z6800,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4066 u87 87),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 Z1128 86),(R (R (R Z5145 u60 60) u96 96) u124 124),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1961,(R Z6028 u64 64),Z1961,Z1961⟩,⟨(R u86 Z2779 86),Z7245,(R u86 Z2779 86),(R u86 Z2779 86)⟩⟩,⟨⟨(R u86 Z292 86),(R (R (R Z4412 u60 60) u87 87) u124 124),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1395,(R (R Z5330 u84 84) u87 87),Z1395,Z1395⟩,⟨Z2217,(R (R Z6341 u16 16) u80 80),Z2217,Z2217⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z541,(R Z4667 u106 106),Z541,Z541⟩,⟨(R u29 Z1506 29),(R Z5554 u87 87),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2336 45),Z6612,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3460,Z7755,Z3460,Z3460⟩⟩,⟨⟨(R Z719 u80 80),(R Z5002 u96 96),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1818,(R Z5738 u96 96),Z1818,Z1818⟩,⟨(R u49 Z2525 49),Z6842,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4138,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1254,(R (R Z5191 u60 60) u124 124),Z1254,Z1254⟩,⟨(R u39 Z1998 39),Z6156,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u56 Z2841 56),(R (R Z7401 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z4492,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1415,(R (R (R (R Z5370 u60 60) u84 84) u96 96) u124 124),Z1415,Z1415⟩,⟨Z2241,Z6414,Z2241,Z2241⟩,⟨(R Z3235 u64 64),(R (R Z7484 u16 16) u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z560,(R (R Z4726 u60 60) u124 124),Z560,Z560⟩,⟨(R u29 Z1566 29),(R (R (R Z5585 u60 60) u87 87) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2395 45),Z6668,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3540,(R Z7807 u64 64),Z3540,Z3540⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5036 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1834,(R (R Z5780 u60 60) u124 124),Z1834,Z1834⟩,⟨(R u113 Z2557 113),(R Z6880 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3847,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z955,Z5071,Z955,Z955⟩,⟨Z1860,(R (R Z5866 u60 60) u124 124),Z1860,Z1860⟩,⟨(R u113 Z2615 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z182,Z4219,Z182,Z182⟩,⟨Z1344,Z5245,Z1344,Z1344⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6292 u64 64),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R (R Z2993 u106 106) u124 124),(R (R Z7437 u16 16) u80 80),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨Z471,(R Z4546 u96 96),Z471,Z471⟩,⟨(R u29 Z1472 29),(R Z5509 u87 87),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2297 45),Z6536,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3320,Z7582,Z3320,Z3320⟩⟩,⟨⟨Z595,Z4932,Z595,Z595⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5651 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2472,(R (R Z6783 u16 16) u80 80),Z2472,Z2472⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1004,(R Z5113 u87 87),Z1004,Z1004⟩,⟨Z1924,Z5988,Z1924,Z1924⟩,⟨(R u113 Z2719 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u72 Z277 72),(R Z4278 u84 84),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1370,Z5276,Z1370,Z1370⟩,⟨Z2158,(R (R Z6321 u16 16) u80 80),Z2158,Z2158⟩,⟨(R Z3046 u124 124),(R (R Z7453 u16 16) u80 80),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z509 u106 106),Z4603,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u93 Z1492 93),(R (R Z5537 u87 87) u96 96),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2323 109),Z6576,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3410,Z7733,Z3410,Z3410⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4973 u87 87),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u39 Z1770 39),(R (R Z5705 u60 60) u124 124),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2512 113),Z6811,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4094 u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 (R u86 Z1135 86) 88),Z5156,(R u88 (R u86 Z1135 86) 88),(R u88 (R u86 Z1135 86) 88)⟩,⟨Z1969,Z6080,Z1969,Z1969⟩,⟨(R u56 Z2794 56),Z7279,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R u39 Z315 39),(R Z4419 u87 87),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1402,(R (R (R (R Z5337 u60 60) u84 84) u87 87) u124 124),Z1402,Z1402⟩,⟨Z2222,(R (R (R Z6345 u16 16) u64 64) u80 80),Z2222,Z2222⟩,⟨Z3183,(R (R Z7471 u16 16) u80 80),Z3183,Z3183⟩⟩,⟨⟨Z545,(R (R Z4683 u60 60) u124 124),Z545,Z545⟩,⟨(R u93 Z1532 93),(R (R Z5566 u87 87) u106 106),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2357 109),Z6630,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3465,Z7772,Z3465,Z3465⟩⟩,⟨⟨Z724,(R Z5007 u96 96),Z724,Z724⟩,⟨Z1822,(R Z5745 u96 96),Z1822,Z1822⟩,⟨(R u49 Z2529 49),Z6849,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4155,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1287 93),(R Z5198 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z2002 39),Z6184,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R Z7405 u16 16) u80 80),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R (R Z4504 u60 60) u124 124),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1421,(R (R Z5375 u84 84) u106 106),Z1421,Z1421⟩,⟨Z2246,Z6424,Z2246,Z2246⟩,⟨Z3244,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3244,Z3244⟩⟩,⟨⟨Z564,(R Z4905 u84 84),Z564,Z564⟩,⟨(R u93 Z1591 93),Z5597,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2409 109),Z6680,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3570,Z7819,Z3570,Z3570⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5044 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1838,(R (R (R Z5799 u60 60) u106 106) u124 124),Z1838,Z1838⟩,⟨(R u49 Z2577 49),(R (R Z6933 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3857,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z983 u84 84) u87 87),(R (R Z5081 u84 84) u106 106),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1864,Z5890,Z1864,Z1864⟩,⟨Z2628,(R (R Z7075 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4242 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1349,(R (R Z5255 u60 60) u124 124),Z1349,Z1349⟩,⟨(R u45 Z2090 45),(R (R Z6306 u16 16) u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z2997 u106 106),(R (R Z7441 u16 16) u80 80),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z478,Z4556,Z478,Z478⟩,⟨(R u29 Z1476 29),(R (R (R Z5518 u60 60) u87 87) u124 124),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2303 45),Z6542,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3327,Z7612,Z3327,Z3327⟩⟩,⟨⟨Z605,(R Z4939 u84 84),Z605,Z605⟩,⟨Z1730,(R (R (R Z5660 u60 60) u96 96) u124 124),Z1730,Z1730⟩,⟨(R Z2483 u80 80),(R (R Z6787 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3885,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1056 29),(R (R Z5124 u60 60) u124 124),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1940,Z6004,Z1940,Z1940⟩,⟨(R u56 Z2737 56),(R (R Z7197 u16 16) u80 80),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R u72 Z284 72),(R (R (R Z4302 u60 60) u84 84) u124 124),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1383,(R (R (R Z5295 u60 60) u106 106) u124 124),Z1383,Z1383⟩,⟨Z2197,(R (R Z6326 u16 16) u80 80),Z2197,Z2197⟩,⟨(R Z3050 u124 124),(R (R Z7459 u16 16) u80 80),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z513,Z4620,Z513,Z513⟩,⟨(R u93 Z1496 93),(R Z5542 u87 87),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2328 109),Z6586,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3427,Z7737,Z3427,Z3427⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4980 u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1799,(R Z5715 u96 96),Z1799,Z1799⟩,⟨(R u113 Z2516 113),(R Z6817 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4111 u60 60) u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u86 Z1140 86),Z5163,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z1974,(R (R Z6112 u16 16) u80 80),Z1974,Z1974⟩,⟨(R u39 Z2801 39),(R (R Z7300 u16 16) u80 80),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z4457 u60 60) u124 124),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1407,(R Z5347 u84 84),Z1407,Z1407⟩,⟨Z2229,Z6350,Z2229,Z2229⟩,⟨Z3202,(R (R Z7475 u16 16) u80 80),Z3202,Z3202⟩⟩,⟨⟨Z550,(R (R Z4699 u60 60) u124 124),Z550,Z550⟩,⟨(R u93 Z1536 93),(R Z5572 u87 87),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2364 109),Z6640,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3491,Z7782,Z3491,Z3491⟩⟩,⟨⟨Z767,(R Z5014 u106 106),Z767,Z767⟩,⟨Z1826,(R (R Z5758 u60 60) u124 124),Z1826,Z1826⟩,⟨(R u113 Z2549 113),(R Z6855 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3737⟩⟩,⟨⟨⟨Z141,(R (R Z4178 u60 60) u124 124),Z141,Z141⟩,⟨Z1307,(R (R Z5224 u87 87) u96 96),Z1307,Z1307⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6210,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u49 Z2901 49),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4513 u96 96),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1430,(R Z5381 u84 84),Z1430,Z1430⟩,⟨Z2255,Z6440,Z2255,Z2255⟩,⟨Z3260,Z7497,Z3260,Z3260⟩⟩,⟨⟨Z569,Z4911,Z569,Z569⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5607 u96 96),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2421 109),(R Z6697 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3582,(R Z7841 u64 64),Z3582,Z3582⟩⟩,⟨⟨(R Z906 u22 22),Z5049,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1848,(R (R Z5808 u60 60) u124 124),Z1848,Z1848⟩,⟨(R u49 Z2587 49),(R (R Z6939 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3800,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z933 u84 84),(R Z5059 u87 87),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1853,(R (R (R Z5844 u60 60) u106 106) u124 124),Z1853,Z1853⟩,⟨(R u113 Z2602 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z165,(R Z4190 u84 84),Z165,Z165⟩,⟨Z1327,(R Z5233 u87 87),Z1327,Z1327⟩,⟨(R u56 Z2042 56),(R (R Z6234 u16 16) u80 80),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u113 Z2939 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4533 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z5398 u84 84) u106 106),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2277,Z6512,Z2277,Z2277⟩,⟨(R (R Z3313 u96 96) u124 124),Z7546,(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨Z580,Z4920,Z580,Z580⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5637 u106 106),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6733 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z991,(R Z5103 u87 87),Z991,Z991⟩,⟨Z1869,Z5964,Z1869,Z1869⟩,⟨(R (R Z2677 u84 84) u120 120),Z7089,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z244,Z4248,Z244,Z244⟩,⟨Z1357,(R Z5263 u96 96),Z1357,Z1357⟩,⟨Z2144,(R (R Z6313 u16 16) u80 80),Z2144,Z2144⟩,⟨Z3018,(R (R Z7446 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z496,Z4583,Z496,Z496⟩,⟨(R u93 Z1485 93),(R Z5526 u87 87),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2316 109),Z6556,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3351,Z7688,Z3351,Z3351⟩⟩,⟨⟨(R Z613 u80 80),(R Z4946 u84 84),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1757,(R (R Z5677 u60 60) u124 124),Z1757,Z1757⟩,⟨(R u49 Z2505 49),Z6793,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4054,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u86 Z1122 86) 88),(R (R Z5141 u96 96) u106 106),(R u88 (R u86 Z1122 86) 88),(R u88 (R u86 Z1122 86) 88)⟩,⟨Z1951,Z6020,Z1951,Z1951⟩,⟨(R u86 Z2769 86),Z7240,(R u86 Z2769 86),(R u86 Z2769 86)⟩⟩,⟨⟨(R u86 (R u72 Z289 72) 86),(R Z4402 u87 87),(R u86 (R u72 Z289 72) 86),(R u86 (R u72 Z289 72) 86)⟩,⟨Z1392,(R (R Z5310 u60 60) u124 124),Z1392,Z1392⟩,⟨Z2210,(R (R Z6336 u16 16) u80 80),Z2210,Z2210⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7464 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z531,(R (R (R Z4662 u60 60) u106 106) u124 124),Z531,Z531⟩,⟨(R u29 Z1501 29),(R Z5550 u87 87),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2333 45),Z6604,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3454,(R Z7747 u64 64),Z3454,Z3454⟩⟩,⟨⟨Z696,(R (R Z4999 u60 60) u124 124),Z696,Z696⟩,⟨(R Z1814 u103 103),(R (R Z5732 u96 96) u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2522,Z6839,Z2522,Z2522⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4124,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1171 u24 24),(R (R Z5184 u60 60) u124 124),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u39 Z1984 39),Z6146,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R (R (R Z2836 u87 87) u103 103) u120 120),(R Z7352 u64 64),(R (R (R Z2836 u87 87) u103 103) u120 120),(R (R (R Z2836 u87 87) u103 103) u120 120)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R Z4472 u96 96),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1412,(R (R (R Z5366 u84 84) u96 96) u106 106),Z1412,Z1412⟩,⟨Z2238,Z6408,Z2238,Z2238⟩,⟨Z3211,(R (R Z7481 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨Z557,(R (R Z4722 u60 60) u124 124),Z557,Z557⟩,⟨(R u29 Z1557 29),(R Z5579 u87 87),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2386 45),Z6656,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3506,Z7797,Z3506,Z3506⟩⟩,⟨⟨Z776,(R (R Z5026 u60 60) u124 124),Z776,Z776⟩,⟨Z1831,(R Z5773 u106 106),Z1831,Z1831⟩,⟨(R u113 Z2554 113),Z6870,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z943,(R Z5066 u106 106),Z943,Z943⟩,⟨Z1857,(R (R Z5854 u60 60) u124 124),Z1857,Z1857⟩,⟨(R u113 Z2612 113),Z7017,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 Z174 72),(R Z4210 u96 96),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1337,(R Z5240 u106 106),Z1337,Z1337⟩,⟨(R u72 Z2069 72),Z6268,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R Z2970 u60 60),(R (R Z7434 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z460,(R (R (R Z4542 u60 60) u96 96) u124 124),Z460,Z460⟩,⟨(R u29 Z1469 29),(R Z5410 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z6532 u64 64),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3317,(R Z7563 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R Z590 u16 16),(R Z4926 u96 96),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5645,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2466,(R (R Z6779 u16 16) u80 80),Z2466,Z2466⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3878,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z998,(R Z5109 u87 87),Z998,Z998⟩,⟨(R u109 Z1905 109),Z5974,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2682 49),(R Z7127 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),(R (R Z4270 u84 84) u96 96),(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨Z1362,Z5268,Z1362,Z1362⟩,⟨Z2152,(R (R Z6318 u16 16) u80 80),Z2152,Z2152⟩,⟨Z3042,(R (R Z7450 u16 16) u80 80),Z3042,Z3042⟩⟩,⟨⟨Z506,(R Z4595 u106 106),Z506,Z506⟩,⟨(R u93 Z1489 93),(R (R Z5532 u87 87) u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2320 109),(R Z6568 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3372,Z7719,Z3372,Z3372⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4968 u87 87) u96 96),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1762 u106 106),(R (R Z5695 u60 60) u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2509 113),Z6803,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4070,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 (R u86 Z1132 86) 88),(R Z5146 u96 96),(R u88 (R u86 Z1132 86) 88),(R u88 (R u86 Z1132 86) 88)⟩,⟨Z1962,(R (R Z6042 u16 16) u80 80),Z1962,Z1962⟩,⟨(R u86 Z2780 86),Z7246,(R u86 Z2780 86),(R u86 Z2780 86)⟩⟩,⟨⟨(R u86 Z293 86),(R Z4414 u87 87),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1396,(R (R Z5331 u84 84) u87 87),Z1396,Z1396⟩,⟨Z2218,(R (R Z6342 u16 16) u80 80),Z2218,Z2218⟩,⟨Z3158,(R (R Z7468 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨Z542,(R Z4668 u106 106),Z542,Z542⟩,⟨(R u29 Z1507 29),(R (R (R Z5556 u60 60) u87 87) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2337 45),Z6613,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3462,(R Z7758 u64 64),Z3462,Z3462⟩⟩,⟨⟨(R Z720 u80 80),(R Z5003 u96 96),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1819,(R (R (R Z5740 u60 60) u96 96) u124 124),Z1819,Z1819⟩,⟨(R u49 Z2526 49),Z6844,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4145 u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1255 29),Z5192,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z1999 39),(R (R Z6174 u16 16) u80 80),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u56 Z2843 56),(R (R Z7402 u16 16) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u72 Z392 72),Z4495,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1416,(R (R Z5371 u84 84) u96 96),Z1416,Z1416⟩,⟨Z2242,Z6416,Z2242,Z2242⟩,⟨Z3237,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3237,Z3237⟩⟩,⟨⟨Z561,(R (R Z4727 u60 60) u124 124),Z561,Z561⟩,⟨(R u29 Z1567 29),(R Z5586 u87 87),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6670 u64 64),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3542,Z7813,Z3542,Z3542⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5039 u60 60) u106 106) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1835,(R (R Z5786 u60 60) u124 124),Z1835,Z1835⟩,⟨(R u113 Z2558 113),(R Z6882 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3848,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z959,(R Z5075 u84 84),Z959,Z959⟩,⟨Z1861,(R (R Z5867 u60 60) u124 124),Z1861,Z1861⟩,⟨(R u113 Z2616 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z185 72),(R Z4227 u106 106),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1345,(R Z5247 u96 96),Z1345,Z1345⟩,⟨Z2083,(R (R Z6294 u16 16) u80 80),Z2083,Z2083⟩,⟨(R Z2994 u124 124),(R (R Z7438 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z472,(R Z4547 u96 96),Z472,Z472⟩,⟨(R u29 Z1473 29),(R (R Z5510 u87 87) u96 96),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2299 45),Z6537,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3323,(R Z7587 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z599,(R (R Z4934 u60 60) u124 124),Z599,Z599⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5652,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2473,(R (R Z6784 u16 16) u80 80),Z2473,Z2473⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3882,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1005,(R Z5114 u87 87),Z1005,Z1005⟩,⟨Z1931,Z5992,Z1931,Z1931⟩,⟨Z2731,(R (R Z7194 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R u86 Z281 86),(R Z4280 u84 84),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1380,Z5280,Z1380,Z1380⟩,⟨Z2159,(R (R Z6322 u16 16) u80 80),Z2159,Z2159⟩,⟨(R Z3047 u124 124),(R (R Z7454 u16 16) u80 80),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4611 u60 60) u124 124),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u93 Z1493 93),(R (R (R (R Z5539 u60 60) u87 87) u96 96) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2324 109),Z6578,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3417,Z7734,Z3417,Z3417⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z4976 u60 60) u87 87) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u39 Z1771 39),(R (R Z5706 u60 60) u124 124),(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u113 Z2513 113),Z6812,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4096 u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 (R u86 Z1136 86) 88),(R Z5158 u106 106),(R u88 (R u86 Z1136 86) 88),(R u88 (R u86 Z1136 86) 88)⟩,⟨Z1971,Z6084,Z1971,Z1971⟩,⟨(R u56 (R u39 Z2795 39) 56),(R (R Z7296 u16 16) u80 80),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u39 Z316 39),(R Z4442 u106 106),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1403,(R (R Z5341 u84 84) u96 96),Z1403,Z1403⟩,⟨Z2223,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2223,Z2223⟩,⟨Z3195,(R (R Z7472 u16 16) u80 80),Z3195,Z3195⟩⟩,⟨⟨Z546,(R (R Z4684 u60 60) u124 124),Z546,Z546⟩,⟨(R u93 Z1533 93),(R (R Z5567 u87 87) u106 106),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2358 109),Z6632,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3467,(R Z7775 u64 64),Z3467,Z3467⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5009 u60 60) u96 96) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1823,(R (R (R Z5750 u60 60) u96 96) u124 124),Z1823,Z1823⟩,⟨(R u49 Z2530 49),Z6850,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4156,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1292 93),(R (R Z5201 u84 84) u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2030,Z6196,Z2030,Z2030⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R Z7406 u16 16) u80 80),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z406,Z4506,Z406,Z406⟩,⟨Z1424,(R Z5376 u84 84),Z1424,Z1424⟩,⟨Z2247,Z6426,Z2247,Z2247⟩,⟨Z3246,Z7490,Z3246,Z3246⟩⟩,⟨⟨Z565,(R Z4907 u87 87),Z565,Z565⟩,⟨(R u93 Z1592 93),(R Z5602 u96 96),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2411 109),(R Z6688 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3572,(R Z7822 u64 64),Z3572,Z3572⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5045,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1845,(R Z5800 u106 106),Z1845,Z1845⟩,⟨(R u49 Z2578 49),(R (R Z6935 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3861,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z984 u84 84) u87 87),(R Z5083 u84 84),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1865,Z5902,Z1865,Z1865⟩,⟨(R u56 Z2647 56),(R (R Z7076 u16 16) u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4243 u60 60) u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1353,(R Z5258 u96 96),Z1353,Z1353⟩,⟨Z2107,(R (R Z6309 u16 16) u80 80),Z2107,Z2107⟩,⟨(R (R Z2998 u106 106) u124 124),(R (R Z7442 u16 16) u80 80),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z483,Z4570,Z483,Z483⟩,⟨(R u29 Z1477 29),(R Z5519 u87 87),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2312 45),Z6544,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3333,Z7619,Z3333,Z3333⟩⟩,⟨⟨Z606,(R Z4940 u84 84),Z606,Z606⟩,⟨Z1735,Z5663,Z1735,Z1735⟩,⟨(R Z2484 u80 80),(R (R Z6788 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3886,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u29 Z1057 29),Z5125,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1943,Z6006,Z1943,Z1943⟩,⟨(R u56 Z2745 56),(R (R Z7198 u16 16) u80 80),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u86 (R u72 Z285 72) 86),(R Z4310 u84 84),(R u86 (R u72 Z285 72) 86),(R u86 (R u72 Z285 72) 86)⟩,⟨Z1388,(R Z5296 u106 106),Z1388,Z1388⟩,⟨Z2198,(R (R Z6328 u16 16) u80 80),Z2198,Z2198⟩,⟨Z3051,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3051,Z3051⟩⟩,⟨⟨Z518,(R Z4651 u106 106),Z518,Z518⟩,⟨(R u93 Z1497 93),(R (R Z5544 u87 87) u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2329,Z6588,Z2329,Z2329⟩,⟨Z3430,(R Z7740 u64 64),Z3430,Z3430⟩⟩,⟨⟨Z671,Z4982,Z671,Z671⟩,⟨Z1800,(R Z5716 u96 96),Z1800,Z1800⟩,⟨(R u113 Z2517 113),Z6829,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4112 u60 60) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u86 Z1146 86),(R Z5173 u106 106),(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z1975,Z6132,Z1975,Z1975⟩,⟨(R u39 Z2804 39),(R (R Z7301 u16 16) u80 80),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z4458 u60 60) u124 124),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1408,(R (R (R Z5349 u60 60) u84 84) u124 124),Z1408,Z1408⟩,⟨Z2232,Z6362,Z2232,Z2232⟩,⟨Z3206,(R (R Z7476 u16 16) u80 80),Z3206,Z3206⟩⟩,⟨⟨Z551,(R (R Z4700 u60 60) u124 124),Z551,Z551⟩,⟨Z1553,(R (R (R Z5574 u60 60) u87 87) u124 124),Z1553,Z1553⟩,⟨(R u109 Z2365 109),Z6644,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3495,Z7783,Z3495,Z3495⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z5018 u60 60) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1827,Z5759,Z1827,Z1827⟩,⟨(R u113 Z2550 113),Z6857,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3738⟩⟩,⟨⟨⟨Z161,(R (R Z4179 u60 60) u124 124),Z161,Z161⟩,⟨Z1317,(R Z5225 u87 87),Z1317,Z1317⟩,⟨(R u39 Z2035 39),Z6212,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u49 Z2907 49),(R (R Z7412 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z429,(R Z4514 u96 96),Z429,Z429⟩,⟨(R Z1437 u60 60),(R Z5385 u84 84),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2257,(R Z6448 u64 64),Z2257,Z2257⟩,⟨Z3261,Z7498,Z3261,Z3261⟩⟩,⟨⟨Z573,Z4912,Z573,Z573⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5610 u106 106),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2424 109),(R Z6700 u64 64),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3585,(R Z7851 u64 64),Z3585,Z3585⟩⟩,⟨⟨Z907,(R (R Z5054 u60 60) u124 124),Z907,Z907⟩,⟨Z1849,Z5809,Z1849,Z1849⟩,⟨(R u49 Z2588 49),(R (R Z6940 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z936,(R Z5062 u96 96),Z936,Z936⟩,⟨Z1854,(R (R (R Z5850 u60 60) u106 106) u124 124),Z1854,Z1854⟩,⟨(R u113 Z2603 113),Z6994,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z166 u8 8),(R Z4198 u87 87),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1330,(R Z5234 u87 87),Z1330,Z1330⟩,⟨(R u56 Z2044 56),(R (R Z6236 u16 16) u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2946,(R (R Z7419 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z447 65),(R Z4534 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R (R (R Z5400 u60 60) u84 84) u106 106) u124 124),(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R (R Z1464 u84 84) u96 96) u124 124)⟩,⟨Z2286,Z6516,Z2286,Z2286⟩,⟨(R (R Z3314 u96 96) u120 120),Z7553,(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨Z581,(R Z4921 u84 84),Z581,Z581⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5640 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6749 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3615⟩⟩,⟨⟨⟨Z35,Z3875,Z35,Z35⟩,⟨Z992,(R (R Z5104 u87 87) u96 96),Z992,Z992⟩,⟨Z1870,Z5968,Z1870,Z1870⟩,⟨(R (R Z2678 u84 84) u124 124),Z7091,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z247,Z4252,Z247,Z247⟩,⟨Z1358,(R (R (R Z5265 u60 60) u96 96) u124 124),Z1358,Z1358⟩,⟨Z2146,(R (R Z6314 u16 16) u80 80),Z2146,Z2146⟩,⟨(R Z3023 u60 60),(R (R Z7447 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z497,Z4584,Z497,Z497⟩,⟨(R u93 Z1486 93),(R Z5527 u87 87),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2317 109),Z6557,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3352,Z7691,Z3352,Z3352⟩⟩,⟨⟨Z615,(R (R (R Z4949 u60 60) u84 84) u124 124),Z615,Z615⟩,⟨(R Z1759 u106 106),Z5678,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2506 113),Z6795,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4056,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u86 Z1124 86) 88),(R Z5142 u96 96),(R u88 (R u86 Z1124 86) 88),(R u88 (R u86 Z1124 86) 88)⟩,⟨Z1956,Z6024,Z1956,Z1956⟩,⟨(R u86 Z2770 86),Z7242,(R u86 Z2770 86),(R u86 Z2770 86)⟩⟩,⟨⟨(R u86 Z290 86),(R (R (R Z4409 u60 60) u87 87) u124 124),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1393,(R (R Z5311 u60 60) u124 124),Z1393,Z1393⟩,⟨Z2211,(R (R Z6338 u16 16) u80 80),Z2211,Z2211⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7465 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z536,(R (R (R Z4663 u60 60) u106 106) u124 124),Z536,Z536⟩,⟨(R u29 Z1503 29),(R (R Z5552 u87 87) u106 106),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2334 45),Z6606,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3456,Z7748,Z3456,Z3456⟩⟩,⟨⟨Z715,Z5000,Z715,Z715⟩,⟨Z1815,(R (R Z5733 u96 96) u106 106),Z1815,Z1815⟩,⟨(R u49 Z2523 49),Z6840,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4126 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1172 u24 24),Z5185,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u39 Z1987 39),Z6148,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R (R (R Z2837 u87 87) u103 103) u120 120),(R (R Z7398 u16 16) u80 80),(R (R (R Z2837 u87 87) u103 103) u120 120),(R (R (R Z2837 u87 87) u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z386 72),Z4479,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1413,(R (R Z5367 u84 84) u96 96),Z1413,Z1413⟩,⟨Z2239,Z6410,Z2239,Z2239⟩,⟨(R Z3232 u64 64),(R (R (R Z7482 u16 16) u64 64) u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z558,(R (R Z4723 u60 60) u124 124),Z558,Z558⟩,⟨(R u29 Z1564 29),(R Z5580 u87 87),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6660,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3517,Z7798,Z3517,Z3517⟩⟩,⟨⟨Z830,Z5027,Z830,Z830⟩,⟨Z1832,(R (R Z5776 u60 60) u124 124),Z1832,Z1832⟩,⟨(R u113 Z2555 113),Z6871,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z953,Z5068,Z953,Z953⟩,⟨Z1858,(R (R Z5860 u60 60) u124 124),Z1858,Z1858⟩,⟨(R u113 Z2613 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u72 Z178 72),Z4215,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1341,Z5242,Z1341,Z1341⟩,⟨(R u72 Z2071 72),Z6272,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2979,(R (R Z7435 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨Z465,(R (R (R Z4543 u60 60) u96 96) u124 124),Z465,Z465⟩,⟨(R u29 Z1470 29),(R (R (R Z5415 u60 60) u84 84) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6533,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3318,(R Z7565 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z593,(R Z4930 u106 106),Z593,Z593⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5646,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2467,(R (R Z6780 u16 16) u80 80),Z2467,Z2467⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3879,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z999,(R Z5110 u87 87),Z999,Z999⟩,⟨(R u109 Z1906 109),Z5978,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2708 113),Z7148,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z275 72),(R Z4275 u84 84),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1368,(R (R Z5274 u60 60) u124 124),Z1368,Z1368⟩,⟨Z2156,(R (R Z6319 u16 16) u80 80),Z2156,Z2156⟩,⟨Z3043,(R (R Z7451 u16 16) u80 80),Z3043,Z3043⟩⟩,⟨⟨(R Z507 u106 106),(R Z4596 u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u93 Z1490 93),(R (R (R Z5535 u87 87) u96 96) u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2321 109),Z6572,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3373,(R Z7722 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4970 u87 87),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1763 u106 106),(R (R Z5699 u60 60) u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2510 113),(R Z6805 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3682⟩⟩,⟨⟨⟨Z87,Z4076,Z87,Z87⟩,⟨(R u88 (R u86 Z1133 86) 88),(R (R Z5154 u60 60) u124 124),(R u88 (R u86 Z1133 86) 88),(R u88 (R u86 Z1133 86) 88)⟩,⟨Z1963,Z6068,Z1963,Z1963⟩,⟨(R Z2781 u120 120),(R Z7247 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z300,(R Z4415 u87 87),Z300,Z300⟩,⟨Z1400,(R (R (R Z5333 u84 84) u87 87) u106 106),Z1400,Z1400⟩,⟨Z2219,(R (R Z6343 u16 16) u80 80),Z2219,Z2219⟩,⟨(R Z3181 u64 64),(R (R Z7469 u16 16) u80 80),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z543,(R Z4671 u106 106),Z543,Z543⟩,⟨(R u29 Z1510 29),(R Z5557 u87 87),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2338 45),Z6616,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3463,Z7770,Z3463,Z3463⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z5005 u96 96) u106 106),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1820,(R Z5742 u96 96),Z1820,Z1820⟩,⟨(R u49 Z2527 49),(R Z6847 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4147 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1281 93),(R (R Z5194 u84 84) u87 87),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z2000 39),Z6178,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u56 Z2846 56),(R (R Z7403 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R (R Z4502 u60 60) u124 124),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1418,(R (R Z5372 u84 84) u96 96),Z1418,Z1418⟩,⟨Z2243,Z6420,Z2243,Z2243⟩,⟨Z3242,(R (R Z7486 u16 16) u80 80),Z3242,Z3242⟩⟩,⟨⟨Z562,(R (R Z4728 u60 60) u124 124),Z562,Z562⟩,⟨(R u29 Z1568 29),Z5593,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z6672 u64 64),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3543,(R Z7814 u64 64),Z3543,Z3543⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5040 u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1836,(R (R Z5787 u60 60) u124 124),Z1836,Z1836⟩,⟨Z2575,Z6906,Z2575,Z2575⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3852,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z960,(R (R Z5077 u84 84) u96 96),Z960,Z960⟩,⟨Z1862,Z5868,Z1862,Z1862⟩,⟨(R u113 Z2617 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z191 u84 84),Z4234,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1347,Z5249,Z1347,Z1347⟩,⟨(R u45 Z2084 45),(R (R Z6298 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2995 u106 106) u124 124),(R (R Z7439 u16 16) u80 80),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨Z475,(R Z4550 u96 96),Z475,Z475⟩,⟨(R u29 Z1474 29),(R Z5511 u87 87),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2301 45),Z6540,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3325,Z7601,Z3325,Z3325⟩⟩,⟨⟨Z600,Z4935,Z600,Z600⟩,⟨Z1723,(R Z5657 u96 96),Z1723,Z1723⟩,⟨Z2475,(R (R Z6785 u16 16) u80 80),Z2475,Z2475⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3883,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1009,(R Z5120 u106 106),Z1009,Z1009⟩,⟨Z1936,Z5996,Z1936,Z1936⟩,⟨Z2734,(R (R Z7195 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z282,(R Z4294 u84 84),Z282,Z282⟩,⟨Z1381,(R (R Z5282 u60 60) u124 124),Z1381,Z1381⟩,⟨Z2162,(R (R Z6323 u16 16) u80 80),Z2162,Z2162⟩,⟨(R Z3048 u124 124),(R (R Z7455 u16 16) u80 80),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z511 u106 106),(R (R Z4612 u60 60) u124 124),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u93 Z1494 93),(R (R Z5540 u87 87) u96 96),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2325 109),Z6580,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3422,Z7735,Z3422,Z3422⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4977 u87 87),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u39 Z1772 39),(R Z5708 u96 96),(R u39 Z1772 39),(R u39 Z1772 39)⟩,⟨(R u113 Z2514 113),Z6814,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4100,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u86 Z1137 86) 88),Z5159,(R u88 (R u86 Z1137 86) 88),(R u88 (R u86 Z1137 86) 88)⟩,⟨Z1972,(R Z6100 u64 64),Z1972,Z1972⟩,⟨(R u56 Z2796 56),(R (R Z7298 u16 16) u80 80),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z317,(R Z4443 u106 106),Z317,Z317⟩,⟨Z1404,(R Z5342 u84 84),Z1404,Z1404⟩,⟨Z2224,(R (R (R Z6347 u16 16) u64 64) u80 80),Z2224,Z2224⟩,⟨Z3196,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3196,Z3196⟩⟩,⟨⟨Z547,Z4687,Z547,Z547⟩,⟨(R u93 (R u86 Z1534 86) 93),(R (R (R (R Z5569 u60 60) u87 87) u106 106) u124 124),(R u93 (R u86 Z1534 86) 93),(R u93 (R u86 Z1534 86) 93)⟩,⟨(R u109 Z2359 109),Z6636,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3488,Z7776,Z3488,Z3488⟩⟩,⟨⟨(R Z748 u16 16),(R Z5010 u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1824,(R (R (R Z5751 u60 60) u96 96) u124 124),Z1824,Z1824⟩,⟨(R u49 Z2531 49),Z6851,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4162 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1299 93),(R Z5203 u84 84),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z2031 39),Z6200,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R Z7407 u16 16) u80 80),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),Z4507,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1425,(R (R (R Z5379 u60 60) u84 84) u124 124),Z1425,Z1425⟩,⟨Z2249,Z6428,Z2249,Z2249⟩,⟨Z3258,Z7494,Z3258,Z3258⟩⟩,⟨⟨Z567,Z4908,Z567,Z567⟩,⟨(R u93 Z1595 93),(R Z5603 u96 96),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2412 109),Z6692,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3575,Z7838,Z3575,Z3575⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5046,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1846,(R Z5801 u106 106),Z1846,Z1846⟩,⟨(R u49 Z2579 49),(R (R Z6936 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3866,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z985 u84 84) u87 87),(R (R (R Z5085 u60 60) u84 84) u124 124),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1866,Z5926,Z1866,Z1866⟩,⟨(R Z2652 u60 60),(R (R Z7078 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4244 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1354,(R Z5259 u96 96),Z1354,Z1354⟩,⟨(R u109 Z2122 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2999,(R (R (R Z7443 u16 16) u64 64) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z486,(R (R Z4577 u60 60) u124 124),Z486,Z486⟩,⟨(R u29 Z1481 29),(R (R Z5521 u87 87) u96 96),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2313 109),Z6546,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3335,Z7620,Z3335,Z3335⟩⟩,⟨⟨Z607,(R (R Z4941 u84 84) u96 96),Z607,Z607⟩,⟨Z1736,(R Z5665 u106 106),Z1736,Z1736⟩,⟨(R Z2485 u80 80),(R (R Z6789 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3963 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1065 u22 22),Z5133,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1945,Z6008,Z1945,Z1945⟩,⟨(R u56 Z2746 56),(R (R Z7200 u16 16) u80 80),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R u72 Z286 72),(R Z4374 u87 87),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1389,(R (R Z5300 u60 60) u124 124),Z1389,Z1389⟩,⟨Z2199,(R (R Z6332 u16 16) u80 80),Z2199,Z2199⟩,⟨Z3105,(R (R Z7461 u16 16) u80 80),Z3105,Z3105⟩⟩,⟨⟨Z519,(R Z4655 u106 106),Z519,Z519⟩,⟨(R u93 Z1498 93),(R Z5545 u87 87),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2330 45),Z6592,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3434,Z7741,Z3434,Z3434⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4988 u60 60) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1811,(R Z5720 u96 96),Z1811,Z1811⟩,⟨(R u113 Z2518 113),Z6830,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4116,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1167,(R (R (R Z5175 u60 60) u106 106) u124 124),Z1167,Z1167⟩,⟨Z1976,Z6134,Z1976,Z1976⟩,⟨(R u39 Z2807 39),(R (R Z7303 u16 16) u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z4459 u60 60) u124 124),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1409,(R (R (R Z5360 u60 60) u84 84) u124 124),Z1409,Z1409⟩,⟨Z2235,Z6366,Z2235,Z2235⟩,⟨Z3207,(R (R Z7477 u16 16) u80 80),Z3207,Z3207⟩⟩,⟨⟨Z554,Z4702,Z554,Z554⟩,⟨(R u29 Z1554 29),(R Z5575 u87 87),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2383 45),Z6648,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3498,(R Z7786 u64 64),Z3498,Z3498⟩⟩,⟨⟨(R Z772 u80 80),Z5019,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1828,Z5760,Z1828,Z1828⟩,⟨(R u113 Z2551 113),(R Z6862 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3739⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4180 u60 60) u124 124),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1321,(R Z5226 u87 87),Z1321,Z1321⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6220,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u113 Z2921 113),(R (R Z7413 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4518 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1442,(R (R (R Z5387 u60 60) u84 84) u124 124),Z1442,Z1442⟩,⟨(R Z2266 u60 60),Z6496,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3263,(R Z7500 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z574,(R Z4914 u106 106),Z574,Z574⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5622 u60 60) u124 124),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2435,(R Z6708 u64 64),Z2435,Z2435⟩,Z3589⟩,⟨⟨(R Z908 u22 22),(R (R Z5055 u60 60) u124 124),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1850,(R (R Z5814 u60 60) u124 124),Z1850,Z1850⟩,⟨(R u49 Z2589 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3794⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26816 ok26816)
