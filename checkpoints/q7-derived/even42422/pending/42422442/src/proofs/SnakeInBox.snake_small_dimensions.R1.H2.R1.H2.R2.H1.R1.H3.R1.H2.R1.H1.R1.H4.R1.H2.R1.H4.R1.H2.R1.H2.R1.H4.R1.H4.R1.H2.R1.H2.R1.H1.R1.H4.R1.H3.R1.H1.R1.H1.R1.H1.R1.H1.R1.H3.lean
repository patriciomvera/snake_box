import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s19035 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1376320) (lf 57349) (lf 57349)) (node (lf 10773348927599370608674) (lf 118758262923300) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 1744981) (lf 3260709)) (node (node (lf 92918464454791) (lf 963886874261880896) (lf 92918464454791) (lf 92918464454791)) (node (lf 11142328850567661961254) (lf 138003206406212) (lf 11142328850567661961254) (lf 11142328850567661961254)) (lf 8523603999) (lf 3228009)) (node (node (lf 44533509398543) (lf 1130485979237498892) (lf 44533509398543) (lf 44533509398543)) (node (lf 352283) (lf 114358605185036) (lf 352283) (lf 352283)) (lf 1621353597059760200) (lf 5829873768000938803216)) (node (node (lf 118209782161559) (lf 1130512368053829652) (lf 118209782161559) (lf 118209782161559)) (lf 127008023044231) (lf 2023641) (lf 10201579544))) (node (node (node (lf 872488965) (lf 7822239236948668891180) (lf 872488965) (lf 872488965)) (node (lf 10847144912192639614982) (lf 936839992360697894) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 1761367) (lf 3506487)) (node (node (lf 42333143932939) (lf 13691240524) (lf 42333143932939) (lf 42333143932939)) (node (lf 64325255864341) (lf 1130531063107223622) (lf 64325255864341) (lf 64325255864341)) (lf 1876163) (lf 3449251)) (node (node (lf 1543675923) (lf 1044920335097200652) (lf 1543675923) (lf 1543675923)) (node (lf 9224227824150015983770) (lf 114360215797796) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1639370194458083372) (lf 92368640999440)) (node (node (lf 31337759285257) (lf 1130504671606538262) (lf 31337759285257) (lf 31337759285257)) (lf 630859) (lf 1007723) (lf 810733703289798684))) (node (node (node (lf 11074183301) (lf 11543756844) (lf 11074183301) (lf 11074183301)) (node (lf 128104447385737) (lf 138001863180336) (lf 128104447385737) (lf 128104447385737)) (lf 14564368537) (lf 3293509)) (node (node (lf 95118293082253) (lf 138005084799003) (lf 95118293082253) (lf 95118293082253)) (node (lf 65424767508519) (lf 1130538760359821392) (lf 65424767508519) (lf 65424767508519)) (lf 15638241477) (lf 94569275613228)) (node (node (lf 86321931657349) (lf 747682759824424974) (lf 86321931657349) (lf 86321931657349)) (node (lf 4362592287) (lf 14497218640) (lf 4362592287) (lf 4362592287)) (lf 1958097) (lf 79169669562384)) (node (node (lf 1269787) (lf 16845668388) (lf 1269787) (lf 1269787)) (lf 8707854109071898132676) (lf 3178761) (lf 10470015004))) (node (node (node (lf 11208302727) (lf 954863182198341686) (lf 11208302727) (lf 11208302727)) (node (lf 90673421238059478307651596) (lf 1130511270958104632) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 2056395) (lf 3391835)) (node (node (lf 139279) (lf 1130512367248523272) (lf 139279) (lf 139279)) (node (lf 35737953558553) (lf 1130538762775740532) (lf 35737953558553) (lf 35737953558553)) (lf 6912794663) (lf 1597504)) (node (node (lf 17044108140563) (lf 1071941932995690510) (lf 17044108140563) (lf 17044108140563)) (node (lf 581699) (lf 972891881070002232) (lf 581699) (lf 581699)) (lf 16443547861) (lf 702645113209454616)) (node (node (lf 8117414155484147122316) (lf 15570526312) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 6510223437) (lf 3490073) (lf 116558836432926)))) (node (node (node (node (lf 1138821) (lf 11275321416) (lf 1138821) (lf 1138821)) (node (lf 95119098552453) (lf 1130533259848810532) (lf 95119098552453) (lf 95119098552453)) (lf 1531270608053633044) (lf 3211559)) (node (node (lf 92919001325701) (lf 786496) (lf 92919001325701) (lf 92919001325701)) (node (lf 4362477585) (lf 1130533261996294212) (lf 4362477585) (lf 4362477585)) (lf 193520556818512) (lf 3195245)) (node (node (lf 44533509398537) (lf 1130493675819008012) (lf 44533509398537) (lf 44533509398537)) (node (lf 1548459) (lf 114358739402766) (lf 1548459) (lf 1548459)) (lf 15638257833) (lf 702640711002193936)) (node (node (lf 118208171532423) (lf 138003206012948) (lf 118208171532423) (lf 118208171532423)) (lf 1035945575395639430) (lf 2007257) (lf 92369446305820))) (node (node (node (lf 2483134469) (lf 11543248940) (lf 2483134469) (lf 2483134469)) (node (lf 819747502366670982) (lf 1044926383417786406) (lf 819747502366670982) (lf 819747502366670982)) (lf 135804250415303) (lf 3506491)) (node (node (lf 42334217805837) (lf 14362083414) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702591025317) (lf 1098987171132375110) (lf 134702591025317) (lf 134702591025317)) (lf 1990891) (lf 3359103)) (node (node (lf 7748434236364146507923) (lf 1130534357749841932) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362575901) (lf 13288128560) (lf 4362575901) (lf 4362575901)) (lf 15906676941) (lf 6641602564839673528336)) (node (node (lf 101715094462613) (lf 1130512368188047382) (lf 101715094462613) (lf 101715094462613)) (lf 15772262603) (lf 14093884496544365527102) (lf 954848888547180572))) (node (node (node (lf 1105927) (lf 98962489475124) (lf 1105927) (lf 1105927)) (node (lf 1044936279962468488) (lf 138002668585008) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 1827037) (lf 3293511)) (node (node (lf 112710479093893) (lf 698139315229851656) (lf 112710479093893) (lf 112710479093893)) (node (lf 93694038668630720082395158) (lf 138005085618292) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 15906676901) (lf 11275624512)) (node (node (lf 117108257235077) (lf 1130504671069667342) (lf 117108257235077) (lf 117108257235077)) (node (lf 8523341879) (lf 15839461484) (lf 8523341879) (lf 8523341879)) (lf 1908945) (lf 918813493921644560)) (node (node (lf 221195) (lf 1269808) (lf 221195) (lf 221195)) (lf 8707854107422429315212) (lf 3358987) (lf 918826693564137502))) (node (node (node (lf 13355835527) (lf 7896161326730020814902) (lf 13355835527) (lf 13355835527)) (node (lf 1062944631225090188) (lf 1130517868027969592) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 14832803997) (lf 3318163)) (node (node (lf 711647915559436422) (lf 138003205914632) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 101717107974297) (lf 107761266884616) (lf 101717107974297) (lf 101717107974297)) (lf 15638257831) (lf 1597536)) (node (node (lf 47832447000599) (lf 1130538755930636302) (lf 47832447000599) (lf 47832447000599)) (node (lf 46734412161093) (lf 972891882009526342) (lf 46734412161093) (lf 46734412161093)) (lf 2023543) (lf 810731500642664472)) (node (node (lf 10551960982613777399822) (lf 15973179502) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 6510223377) (lf 3473693) (lf 10604232734)))) (node (node (node (node (lf 1204359) (lf 1376352) (lf 1204359) (lf 1204359)) (node (lf 99517413499013) (lf 1130537657895387172) (lf 99517413499013) (lf 99517413499013)) (lf 134704738771093) (lf 3375405)) (node (node (lf 756688309476966532) (lf 13690830920) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 7717969971) (lf 1130537660042870852) (lf 7717969971) (lf 7717969971)) (lf 843877) (lf 3178869)) (node (node (lf 114908697059469) (lf 828747552983023628) (lf 114908697059469) (lf 114908697059469)) (node (lf 1564843) (lf 9932505108) (lf 1564843) (lf 1564843)) (lf 1908905) (lf 6346391609265000529936)) (node (node (lf 7896026205551489900690) (lf 1130537656821645332) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 40136939708425) (lf 16443449529) (lf 7527046286976412385308))) (node (node (node (lf 4630814725) (lf 94566456295468) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981061849222) (lf 1071947981182058534) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 8191327264458147414166) (lf 3375425)) (node (node (lf 95117487743115) (lf 137998641618964) (lf 95117487743115) (lf 95117487743115)) (node (lf 9002857885867424759972) (lf 138003206504528) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 7047258181) (lf 3473791)) (node (node (lf 46731190542357) (lf 1130538755796418572) (lf 46731190542357) (lf 46731190542357)) (node (lf 11658630518499183001628) (lf 114361557975096) (lf 11658630518499183001628) (lf 11658630518499183001628)) (lf 1067481769849749676) (lf 774698309201002512)) (node (node (lf 119307280490633) (lf 1044920335768289302) (lf 119307280490633) (lf 119307280490633)) (lf 44535388872717) (lf 3195139) (lf 954848888547246108))) (node (node (node (lf 4764803079) (lf 954862082686779444) (lf 4764803079) (lf 4764803079)) (node (lf 15772000427) (lf 129752774836272) (lf 15772000427) (lf 15772000427)) (lf 1810587) (lf 3539277)) (node (node (lf 7526974222789667537028) (lf 738675560167014408) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7010591510958326464662) (lf 1130534363923857512) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1892455) (lf 94568939323436)) (node (node (lf 117110136348821) (lf 1130512367651176462) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819292319) (lf 972891879862042662) (lf 12819292319) (lf 12819292319)) (lf 16577880275) (lf 116557896908816)) (node (node (lf 1269899) (lf 13154607172) (lf 1269899) (lf 1269899)) (lf 7449747471) (lf 3522833) (lf 774706005782396958))) (node (node (node (lf 1122313) (lf 963870384271835190) (lf 1122313) (lf 1122313)) (node (lf 3288686631) (lf 1130534360702631992) (lf 3288686631) (lf 3288686631)) (lf 794719) (lf 3473761)) (node (node (lf 86871083442310) (lf 1130534357481406472) (lf 86871083442310) (lf 86871083442310)) (node (lf 12416639129) (lf 972885280778911752) (lf 12416639129) (lf 12416639129)) (lf 16577781959) (lf 6346364587667236257808)) (node (node (lf 87421443301523) (lf 738675560972320788) (lf 87421443301523) (lf 87421443301523)) (lf 117111747289221) (lf 16577880247) (lf 819738703521300504)) (node (node (lf 999903581552459918) (lf 747687708499165220) (lf 999903581552459918) (lf 999903581552459918)) (lf 14027432081) (lf 3408159) (lf 918828893258481708)))) (node (node (node (node (lf 1335435) (lf 7822230229749414133804) (lf 1335435) (lf 1335435)) (node (lf 8412490009117514285188) (lf 882796796832153638) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9003002018649834406036) (lf 3522863)) (node (node (lf 80396297311661228071944203) (lf 1032264) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 16308953267) (lf 1130517868967493702) (lf 16308953267) (lf 16308953267)) (lf 942115) (lf 3162487)) (node (node (lf 936828446616682632) (lf 891797947766325260) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 2056371) (lf 127553281785876) (lf 2056371) (lf 2056371)) (lf 9224444023324234301610) (lf 86871082516496)) (node (node (lf 1253401) (lf 747682760361295894) (lf 1253401) (lf 1253401)) (lf 57729796874309) (lf 1108019664322756792) (lf 774704906270769180))) (node (node (node (lf 13221568645) (lf 7896161321232462676012) (lf 13221568645) (lf 13221568645)) (node (lf 101716168335497) (lf 1107976778201088038) (lf 101716168335497) (lf 101716168335497)) (lf 9076798001593970114710) (lf 3522881)) (node (node (lf 112711552835723) (lf 10402881584) (lf 112711552835723) (lf 112711552835723)) (node (lf 9002857885867424645268) (lf 1071971070926241872) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 7852564549) (lf 10939990040)) (node (node (lf 99516071190675) (lf 1130485979371716622) (lf 99516071190675) (lf 99516071190675)) (node (lf 103915929829532) (lf 14497120324) (lf 103915929829532) (lf 103915929829532)) (lf 16040960233) (lf 98965710602256)) (node (node (lf 972878684850667668) (lf 1130534358420930582) (lf 972878684850667668) (lf 972878684850667668)) (lf 130306155323589) (lf 3449251) (lf 954848891365916700))) (node (node (node (lf 4764917767) (lf 12080382004) (lf 4764917767) (lf 4764917767)) (node (lf 59926672416805) (lf 134150821412912) (lf 59926672416805) (lf 59926672416805)) (lf 1826971) (lf 3391829)) (node (node (lf 7527046286980976582788) (lf 137997836484616) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 9076653869361651826838) (lf 1130534364192292972) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7047274535) (lf 11544059948)) (node (node (lf 7822230218758660702340) (lf 138003205963790) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1441187619047702576) (lf 1071957873766367280) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1675403390463279156) (lf 9664708624)) (node (node (lf 846763051944411276) (lf 13959913552) (lf 846763051944411276) (lf 846763051944411276)) (lf 12322920488879407054862) (lf 3277079) (lf 10603724830))) (node (node (node (lf 9740205143286557491204) (lf 589888) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 2886000655) (lf 1130512371275055172) (lf 2886000655) (lf 2886000655)) (lf 8523604055) (lf 3162467)) (node (node (lf 26939175854093) (lf 698136016963354636) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416524441) (lf 78074720927756) (lf 12416524441) (lf 12416524441)) (lf 1908841) (lf 7526956208386795044880)) (node (node (lf 100615985504407) (lf 1130504671472320532) (lf 100615985504407) (lf 100615985504407)) (lf 1026937276495052932) (lf 1112522164304265398) (lf 954846689523990552)) (node (node (lf 1351843) (lf 1130504672546062372) (lf 1351843) (lf 1351843)) (lf 16309199059) (lf 3522847) (lf 963870387090407478))))) (node (node (node (node (node (lf 90119) (lf 11275321408) (lf 90119) (lf 90119)) (node (lf 10773348923200854310916) (lf 138003206144036) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 64327135158341) (lf 3309861)) (node (node (lf 92919001325703) (lf 14227767360) (lf 92919001325703) (lf 92919001325703)) (node (lf 11142328850567661961230) (lf 1044942876092203076) (lf 11142328850567661961230) (lf 11142328850567661961230)) (lf 14967038111) (lf 3260777)) (node (node (lf 26939175837705) (lf 10403020812) (lf 26939175837705) (lf 26939175837705)) (node (lf 94905178124558540946620442) (lf 129751768203276) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 197919140266056) (lf 6346382602065745772560)) (node (node (lf 100615985488019) (lf 936833944576983060) (lf 100615985488019) (lf 100615985488019)) (lf 126458200121538) (lf 2023609) (lf 6346391615862070296604))) (node (node (node (lf 1409359877) (lf 100067101294636) (lf 1409359877) (lf 1409359877)) (node (lf 100616656707719) (lf 1130517866820010022) (lf 100616656707719) (lf 100616656707719)) (lf 47834326425623) (lf 3178809)) (node (node (lf 24740957921293) (lf 963886876946251860) (lf 24740957921293) (lf 24740957921293)) (node (lf 64324987297813) (lf 1062958374113345606) (lf 64324987297813) (lf 64324987297813)) (lf 1876131) (lf 3187075)) (node (node (lf 82814444134824463330082835) (lf 1062934733606715404) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1548349) (lf 129753378816036) (lf 1548349) (lf 1548349)) (lf 15906726093) (lf 92368641196048)) (node (node (lf 1261038683667218452) (lf 882790749182656534) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 7181279307) (lf 2056435) (lf 819740898383806492))) (node (node (node (lf 13221666949) (lf 7896026217641687826484) (lf 13221666949) (lf 13221666949)) (node (lf 828755251310133384) (lf 108862053597232) (lf 828755251310133384) (lf 828755251310133384)) (lf 119311374647448) (lf 3342661)) (node (node (lf 112710479126669) (lf 698134917183275016) (lf 112710479126669) (lf 112710479126669)) (node (lf 65424767508503) (lf 138004280311912) (lf 65424767508503) (lf 65424767508503)) (lf 15638241445) (lf 107213927809068)) (node (node (lf 99516339658901) (lf 1130494775464869902) (lf 99516339658901) (lf 99516339658901)) (node (lf 8523358271) (lf 127557308317776) (lf 8523358271) (lf 8523358271)) (lf 1941737) (lf 918813493921579024)) (node (node (lf 237595) (lf 11141341222) (lf 237595) (lf 237595)) (lf 8117504253868195217548) (lf 3211529) (lf 774711505488019486))) (node (node (node (lf 13355786375) (lf 12214337590) (lf 13355786375) (lf 13355786375)) (node (lf 130303739076749) (lf 891813891691561016) (lf 130303739076749) (lf 130303739076749)) (lf 1663131) (lf 3440987)) (node (node (lf 253967) (lf 936833943771676680) (lf 253967) (lf 253967)) (node (lf 35737953542169) (lf 76974940848136) (lf 35737953542169) (lf 35737953542169)) (lf 16040927463) (lf 112163272884296)) (node (node (lf 30238247673875) (lf 1130534357884059662) (lf 30238247673875) (lf 30238247673875)) (node (lf 1614019) (lf 972886384317087812) (lf 1614019) (lf 1614019)) (lf 16443547829) (lf 86871619387416)) (node (node (lf 1302559) (lf 16846225512) (lf 1302559) (lf 1302559)) (lf 5436448785) (lf 3375389) (lf 117658348077086)))) (node (node (node (node (lf 1204357) (lf 13691584588) (lf 1204357) (lf 1204357)) (node (lf 125905692598437) (lf 1071946881670430756) (lf 125905692598437) (lf 125905692598437)) (lf 1531287650685304852) (lf 3260711)) (node (node (lf 92919001391241) (lf 8456503360) (lf 92919001391241) (lf 92919001391241)) (node (lf 35737416605713) (lf 1071964473856475204) (lf 35737416605713) (lf 35737416605713)) (lf 23623114846) (lf 3244397)) (node (node (lf 10035389090457605750796) (lf 747682759690207244) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1548443) (lf 14496677902) (lf 1548443) (lf 1548443)) (lf 15638257833) (lf 702640711539064848)) (node (node (lf 118209782210711) (lf 1044920335634071572) (lf 118209782210711) (lf 118209782210711)) (lf 1035945575395639430) (lf 2007225) (lf 11275567132))) (node (node (node (lf 4630618117) (lf 94566456229932) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981128999074) (lf 1130531060959739942) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 119311441649815) (lf 3522875)) (node (node (lf 80999653353768227677749252) (lf 14362329174) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915996881045) (lf 1130537660177088582) (lf 103915996881045) (lf 103915996881045)) (lf 8929278100447367282850) (lf 3383707)) (node (node (lf 1220629) (lf 1098963530625744908) (lf 1220629) (lf 1220629)) (node (lf 4094074925) (lf 13959299120) (lf 4094074925) (lf 4094074925)) (lf 15906676909) (lf 774698305577123856)) (node (node (lf 119307280507029) (lf 936833944711200790) (lf 119307280507029) (lf 119307280507029)) (lf 13758980235) (lf 115457101795695841518534718) (lf 10469507100))) (node (node (node (lf 1006706695) (lf 12080119860) (lf 1006706695) (lf 1006706695)) (node (lf 1044936279962452104) (lf 16846094384) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 1810643) (lf 3342663)) (node (node (lf 112711552835717) (lf 698140414741495816) (lf 112711552835717) (lf 112711552835717)) (node (lf 93696104730989123407855638) (lf 138005219836022) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16443547845) (lf 1376419)) (node (node (lf 117110136316053) (lf 882790748645785614) (lf 117110136316053) (lf 117110136316053)) (node (lf 516127) (lf 15973679214) (lf 516127) (lf 516127)) (lf 130857723298000) (lf 9664266256)) (node (node (lf 1286299) (lf 1007664) (lf 1286299) (lf 1286299)) (lf 8707854109071898083468) (lf 3490059) (lf 11275583518))) (node (node (node (lf 11208417415) (lf 116560447045686) (lf 11208417415) (lf 11208417415)) (node (lf 1062952877763674252) (lf 138003206307896) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 14832738461) (lf 3375457)) (node (node (lf 711647915559436422) (lf 1130531058946473992) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12416639157) (lf 108860778528776) (lf 12416639157) (lf 12416639157)) (lf 16577847527) (lf 1597566)) (node (node (lf 47832446984211) (lf 698140415546802196) (lf 47832446984211) (lf 47832446984211)) (node (lf 97926681079912863791333380) (lf 1044953874094161990) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 69826975031351) (lf 98966247473176)) (node (node (lf 855771350710796430) (lf 16846274670) (lf 855771350710796430) (lf 855771350710796430)) (lf 53331750395977) (lf 3490077) (lf 810742502201393196)))) (node (node (node (node (lf 1335431) (lf 1376382) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 1107975678689460260) (lf 125906229502117) (lf 125906229502117)) (lf 134704470204565) (lf 3457325)) (node (node (lf 756688309946753158) (lf 112158642372680) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 12282405043) (lf 1107993270875504708) (lf 12282405043) (lf 12282405043)) (lf 876647) (lf 3195253)) (node (node (lf 114908697059465) (lf 1130504670935449612) (lf 114908697059465) (lf 114908697059465)) (node (lf 2056383) (lf 101165002326036) (lf 2056383) (lf 2056383)) (lf 7449976939) (lf 6715326490739862650896)) (node (node (lf 7896026202252887867526) (lf 1130538756333289492) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 57729796874311) (lf 1908953) (lf 7822194192156302082076))) (node (node (node (lf 9463472261) (lf 7822338316140471222316) (lf 9463472261) (lf 9463472261)) (node (lf 101716168335525) (lf 1130534359494672422) (lf 101716168335525) (lf 101716168335525)) (lf 9076798002144061571222) (lf 3408193)) (node (node (lf 112709673787531) (lf 2056219) (lf 112709673787531) (lf 112709673787531)) (node (lf 9002857885867424759956) (lf 1044949473161969744) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 7047258149) (lf 3506559)) (node (node (lf 46732801155093) (lf 698139315632504846) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685058221) (lf 129754720993336) (lf 12685058221) (lf 12685058221)) (lf 1957999) (lf 6715425569931664982032)) (node (node (lf 119309428007049) (lf 1130531059885998102) (lf 119309428007049) (lf 119309428007049)) (lf 59928820162573) (lf 3219847) (lf 10469572636))) (node (node (node (lf 1543626759) (lf 98964502806580) (lf 1543626759) (lf 1543626759)) (node (lf 1053936882281627786) (lf 138004547862576) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 1827027) (lf 3408207)) (node (node (lf 7527046280383705464964) (lf 747682759421771784) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9076653869361651925158) (lf 1099005862830047336) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7449944167) (lf 107213927022636)) (node (node (lf 6641530511650192507012) (lf 936833944174329870) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11806208975238779568176) (lf 1071975469710950438) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 9224480056519836713138) (lf 954842294296150032)) (node (node (lf 1279038238836817932) (lf 16845930564) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 7449698375) (lf 3358995) (lf 98966650126366))) (node (node (node (lf 40133852274697) (lf 12214599734) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288653839) (lf 1130537659237564472) (lf 3288653839) (lf 3288653839)) (lf 8523620447) (lf 3490145)) (node (node (lf 86871016292486) (lf 1130537656016338952) (lf 86871016292486) (lf 86871016292486)) (node (lf 101716973658265) (lf 972886380290555912) (lf 101716973658265) (lf 101716973658265)) (lf 16577781927) (lf 6641512492847125954576)) (node (node (lf 100615582834835) (lf 1130493676355878932) (lf 100615582834835) (lf 100615582834835)) (lf 1026937276964839618) (lf 16577781975) (lf 10201071640)) (node (node (lf 8191210140077751713934) (lf 90170355744804) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 14027423888) (lf 3440927) (lf 11544100908)))) (node (node (node (node (lf 1335443) (lf 98967589650476) (lf 1335443) (lf 1335443)) (node (lf 8412526037914533249156) (lf 1130511269750145062) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9002984002601856041108) (lf 3359031)) (node (node (lf 9597722763) (lf 116561923440716) (lf 9597722763) (lf 9597722763)) (node (lf 1482805) (lf 118760544624710) (lf 1482805) (lf 1482805)) (lf 106994141370981130044981282) (lf 3252619)) (node (node (lf 114358941237388) (lf 1130512367516958732) (lf 114358941237388) (lf 114358941237388)) (node (lf 1400987) (lf 972891878788300822) (lf 1400987) (lf 1400987)) (lf 1941613) (lf 774711504548495376)) (node (node (lf 13745439023113) (lf 1130494776001740822) (lf 13745439023113) (lf 13745439023113)) (lf 44535120437257) (lf 2056315) (lf 810733699129049116))) (node (node (node (lf 10000375941) (lf 954857687458938924) (lf 10000375941) (lf 10000375941)) (node (lf 128104447402121) (lf 1130538757541249062) (lf 128104447402121) (lf 128104447402121)) (lf 14564384981) (lf 3547567)) (node (node (lf 86321394720901) (lf 107762542403652) (lf 86321394720901) (lf 86321394720901)) (node (lf 1499191) (lf 1130534362313244752) (lf 1499191) (lf 1499191)) (lf 7852564517) (lf 10940022812)) (node (node (lf 117108257235091) (lf 10403037198) (lf 117108257235091) (lf 117108257235091)) (node (lf 1564735) (lf 127556503011396) (lf 1564735) (lf 1564735)) (lf 16040960209) (lf 810727106220032016)) (node (node (lf 7969822186296669536392) (lf 1130537656955863062) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 114912724033677) (lf 3482023) (lf 117658213859356))) (node (node (node (lf 4765048839) (lf 12080627764) (lf 4765048839) (lf 4765048839)) (node (lf 59926672416781) (lf 138005084799024) (lf 59926672416781) (lf 59926672416781)) (lf 1728715) (lf 3424597)) (node (node (lf 1171471) (lf 882790748243132424) (lf 1171471) (lf 1171471)) (node (lf 1515577) (lf 1130537662727225452) (lf 1515577) (lf 1515577)) (lf 7449927751) (lf 12080930868)) (node (node (lf 7822230220957683957892) (lf 1044920335231418382) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1441187619047669808) (lf 1098979471933243440) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 13724904574675183108148) (lf 702645109048705048)) (node (node (lf 990878240020267148) (lf 16846028880) (lf 990878240020267148) (lf 990878240020267148)) (lf 12322920488879407022094) (lf 3326231) (lf 86869874835486))) (node (node (node (lf 9740205143287027277830) (lf 8456306752) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 4228177935) (lf 936856485035114564) (lf 4228177935) (lf 4228177935)) (lf 6376054815) (lf 3195235)) (node (node (lf 44531361898509) (lf 698139315498287116) (lf 44531361898509) (lf 44531361898509)) (node (lf 516157) (lf 81373255860236) (lf 516157) (lf 516157)) (lf 1621353597059760200) (lf 7822104113566684741648)) (node (node (lf 118208171548823) (lf 882790749048438804) (lf 118208171548823) (lf 118208171548823)) (lf 1630279) (lf 2023669) (lf 112160387203096)) (node (node (lf 1368227) (lf 882795697320525860) (lf 1368227) (lf 1368227)) (lf 14295916691) (lf 3178789) (lf 100066833203254))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 112161460944968) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348927598900822020) (lf 1044925283906158628) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 64327135043605) (lf 3326245)) (node (node (lf 84122371432581) (lf 116556688949312) (lf 84122371432581) (lf 84122371432581)) (node (lf 4362477613) (lf 1130531062973005892) (lf 4362477613) (lf 4362477613)) (lf 14967029918) (lf 3309929)) (node (node (lf 44531361882121) (lf 16845471756) (lf 44531361882121) (lf 44531361882121)) (node (lf 1564861) (lf 7674584201973245181964) (lf 1564861) (lf 1564861)) (lf 197919140249672) (lf 6641530507245635469328)) (node (node (lf 118208171532435) (lf 1130517865612050452) (lf 118208171532435) (lf 118208171532435)) (lf 117661100425350) (lf 16577798361) (lf 86871887822876))) (node (node (node (lf 2483101701) (lf 819749698637578284) (lf 2483101701) (lf 2483101701)) (node (lf 127005875314855) (lf 118758397141030) (lf 127005875314855) (lf 127005875314855)) (lf 65426780905495) (lf 3359035)) (node (node (lf 42333143965709) (lf 14227865684) (lf 42333143965709) (lf 42333143965709)) (node (lf 99517816152213) (lf 1071965573368102982) (lf 99517816152213) (lf 99517816152213)) (lf 1892547) (lf 3219847)) (node (node (lf 10134659219) (lf 1130533258238197772) (lf 10134659219) (lf 10134659219)) (node (lf 4362575925) (lf 11140464678) (lf 4362575925) (lf 4362575925)) (lf 15906726061) (lf 11275468816)) (node (node (lf 1261038683667218440) (lf 1130511268676403222) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 5167996939) (lf 2056427) (lf 7896026204447548293148))) (node (node (node (lf 13221798021) (lf 100067638165556) (lf 13221798021) (lf 13221798021)) (node (lf 1044936279962468516) (lf 138001997414448) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 1007711) (lf 3162439)) (node (node (lf 112711552868493) (lf 698136016694919176) (lf 112711552868493) (lf 112711552868493)) (node (lf 30239992635415) (lf 138004548747372) (lf 30239992635415) (lf 30239992635415)) (lf 16443613413) (lf 98967322124340)) (node (node (lf 117108525703317) (lf 85221681004558) (lf 117108525703317) (lf 117108525703317)) (node (lf 516151) (lf 134154378182736) (lf 516151) (lf 516151)) (lf 15906709713) (lf 9664200720)) (node (node (lf 253979) (lf 16845684774) (lf 253979) (lf 253979)) (lf 8707800064226900869260) (lf 3293449) (lf 819747501761806366))) (node (node (node (lf 10134610055) (lf 12214403126) (lf 10134610055) (lf 10134610055)) (node (lf 846771849111306380) (lf 1130512370469748792) (lf 846771849111306380) (lf 846771849111306380)) (lf 9224371956932425629850) (lf 3473755)) (node (node (lf 87420906365067) (lf 1130517864806744072) (lf 87420906365067) (lf 87420906365067)) (node (lf 1405154423445291032) (lf 78074452492296) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 16577798375) (lf 786467)) (node (node (lf 30238650343447) (lf 1098963530759962638) (lf 30238650343447) (lf 30238650343447)) (node (lf 1630403) (lf 972891881875308612) (lf 1630403) (lf 1630403)) (lf 16443416757) (lf 7527046284777389129752)) (node (node (lf 10551816850382935736334) (lf 15838961772) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 6510223433) (lf 3391773) (lf 10603986974)))) (node (node (node (node (lf 1335429) (lf 14362673238) (lf 1335429) (lf 1335429)) (node (lf 99517145063557) (lf 1130534359360454692) (lf 99517145063557) (lf 99517145063557)) (lf 134704738771141) (lf 3309863)) (node (node (lf 684626317392527492) (lf 1032256) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1466419) (lf 1130534361507938372) (lf 1466419) (lf 1466419)) (lf 193520556818512) (lf 3285391)) (node (node (lf 10035389090457605750792) (lf 85221546786828) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 2056381) (lf 90169885884436) (lf 2056381) (lf 2056381)) (lf 1908965) (lf 7822122127965194256400)) (node (node (lf 6715326495144419672198) (lf 1071941933398343700) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 44535120453701) (lf 16443580633) (lf 92369446748188))) (node (node (node (lf 2483200005) (lf 918828887084433452) (lf 2483200005) (lf 2483200005)) (node (lf 1035920284480454790) (lf 1062940781927301158) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 135804116066455) (lf 3277117)) (node (node (lf 81000834017446539126980612) (lf 1032288) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 134702322458773) (lf 1130538759688732742) (lf 134702322458773) (lf 134702322458773)) (lf 7315726437) (lf 3408255)) (node (node (lf 15944596496403) (lf 1130537656284774412) (lf 15944596496403) (lf 15944596496403)) (node (lf 4094074909) (lf 15838576688) (lf 4094074909) (lf 4094074909)) (lf 15906480301) (lf 7527046280379342618640)) (node (node (lf 101715094462601) (lf 1130517865746268182) (lf 101715094462601) (lf 101715094462601)) (lf 1679437) (lf 3162371) (lf 85770363207708))) (node (node (node (lf 1543577607) (lf 98964502741044) (lf 1543577607) (lf 1543577607)) (node (lf 368683) (lf 127553751547952) (lf 368683) (lf 368683)) (lf 1810635) (lf 3375437)) (node (node (lf 112711552966797) (lf 10402988040) (lf 112711552966797) (lf 112711552966797)) (node (lf 101717107859607) (lf 1062977065811017832) (lf 101717107859607) (lf 101717107859607)) (lf 16443547813) (lf 810742501865848876)) (node (node (lf 99516339626117) (lf 1130511268139532302) (lf 99516339626117) (lf 99516339626117)) (node (lf 1040447) (lf 135255768875116) (lf 1040447) (lf 1040447)) (lf 7986913395) (lf 112159850332176)) (node (node (lf 1302683) (lf 2056240) (lf 1302683) (lf 1302683)) (lf 7449747527) (lf 3244301) (lf 92369580965918))) (node (node (node (lf 13355901063) (lf 954863185017077814) (lf 13355901063) (lf 13355901063)) (node (lf 8707709974640019669132) (lf 1130531062167699512) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1826911) (lf 3408225)) (node (node (lf 79174434898054) (lf 1062934733338279944) (lf 79174434898054) (lf 79174434898054)) (node (lf 101717107875993) (lf 114358336749576) (lf 101717107875993) (lf 101717107875993)) (lf 16040911047) (lf 5756068777307456864272)) (node (node (lf 47832447049751) (lf 1130485979774369812) (lf 47832447049751) (lf 47832447049751)) (node (lf 97926681115941660810297348) (lf 1044953874765250640) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 13798700558169410289718) (lf 810731504266543128)) (node (node (lf 999886538786652302) (lf 16846323828) (lf 999886538786652302) (lf 999886538786652302)) (lf 53331750395921) (lf 3522845) (lf 819749701456150572)))) (node (node (node (node (lf 1597575) (lf 810742495758942252) (lf 1597575) (lf 1597575)) (node (lf 6641602578041397330052) (lf 91269867372582) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9003002018649834406084) (lf 3359023)) (node (node (lf 756688309946753156) (lf 116556688949320) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 12148170899) (lf 1130538759554515012) (lf 12148170899) (lf 12148170899)) (lf 942183) (lf 3277173)) (node (node (lf 114908697043081) (lf 882790748511567884) (lf 114908697043081) (lf 114908697043081)) (node (lf 1466539) (lf 114359142055956) (lf 1466539) (lf 1466539)) (lf 16040960235) (lf 711647910256951312)) (node (node (lf 7896026205551489900678) (lf 16845553686) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 44535120453641) (lf 1777849) (lf 7895981168451274506268))) (node (node (node (lf 10000343173) (lf 112161729380396) (lf 10000343173) (lf 10000343173)) (node (lf 92919941079177) (lf 1098969578946330662) (lf 92919941079177) (lf 92919941079177)) (lf 9076770979996205891734) (lf 3473729)) (node (node (lf 95118293049483) (lf 90170356359204) (lf 95118293049483) (lf 95118293049483)) (node (lf 9002839869819446395028) (lf 1130531063778312272) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 7315693637) (lf 3539327)) (node (node (lf 46732801187861) (lf 1130484879860072462) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685058205) (lf 108864805060676) (lf 12685058205) (lf 12685058205)) (lf 1040495) (lf 810727102059282448)) (node (node (lf 828746454143238280) (lf 1130533258909286422) (lf 828746454143238280) (lf 828746454143238280)) (lf 59928551661581) (lf 3293443) (lf 85770363273244))) (node (node (node (lf 2617368583) (lf 112162266251316) (lf 2617368583) (lf 2617368583)) (node (lf 1417261) (lf 130852286480432) (lf 1417261) (lf 1417261)) (lf 1827019) (lf 3457359)) (node (node (lf 7527046286980976582794) (lf 1130494775062216712) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 9076653869361651925142) (lf 1108013062084804712) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7986815079) (lf 918828892922937388)) (node (node (lf 7822122132367603810436) (lf 1130517865209397262) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11806208975238779568176) (lf 1044936275599491120) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 2007157) (lf 117657408552976)) (node (node (lf 1279055281468424212) (lf 13288824902) (lf 1279055281468424212) (lf 1279055281468424212)) (lf 7449862215) (lf 3391763) (lf 810734802801426462))) (node (node (node (lf 9739988966106397196292) (lf 12214845494) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7449485351) (lf 1130538758749208632) (lf 7449485351) (lf 7449485351)) (lf 6510338079) (lf 3514795)) (node (node (lf 1187857) (lf 1107970729612066824) (lf 1187857) (lf 1187857)) (node (lf 12416622761) (lf 972891877848776712) (lf 12416622761) (lf 12416622761)) (lf 15503777959) (lf 6715299469142098378768)) (node (node (lf 118207768879251) (lf 747682760227078164) (lf 118207768879251) (lf 118207768879251)) (lf 954875284410613892) (lf 16577781943) (lf 83571339952152)) (node (node (lf 303139) (lf 137999715532836) (lf 303139) (lf 303139)) (lf 5839167571) (lf 3473695) (lf 819754099502661684)))) (node (node (node (node (lf 7158066364012550996100) (lf 810742499382820908) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 891803996086911014) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9003002017000365523092) (lf 3408183)) (node (node (lf 7453250302387237781643) (lf 117661435084876) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339638464533) (lf 138003206422598) (lf 31339638464533) (lf 31339638464533)) (lf 1892581) (lf 3277175)) (node (node (lf 114358941237384) (lf 936833944040112140) (lf 114358941237384) (lf 114358941237384)) (node (lf 2056363) (lf 11006246948) (lf 2056363) (lf 2056363)) (lf 1639370194860933164) (lf 819747500822282256)) (node (node (lf 31337759301653) (lf 85222217875478) (lf 31337759301653) (lf 31337759301653)) (lf 57729259970569) (lf 1040507) (lf 810733699665920028))) (node (node (node (lf 11074117765) (lf 117659287601196) (lf 11074117765) (lf 11074117765)) (node (lf 101716168319113) (lf 138001057775664) (lf 101716168319113) (lf 101716168319113)) (lf 119311441764505) (lf 3195205)) (node (node (lf 95117487743109) (lf 114359612170320) (lf 95117487743109) (lf 95117487743109)) (node (lf 31339772796967) (lf 1098992668690514000) (lf 31339772796967) (lf 31339772796967)) (lf 6778560549) (lf 774708756708950046)) (node (node (lf 99516339626131) (lf 16845488142) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362592311) (lf 114362497499206) (lf 4362592311) (lf 4362592311)) (lf 1958121) (lf 7822239221555506102288)) (node (node (lf 972878684850667656) (lf 1130538756467507222) (lf 972878684850667656) (lf 972878684850667656)) (lf 130306155323533) (lf 3514795) (lf 963856090620674076))) (node (node (node (lf 9597689991) (lf 100060390490166) (lf 9597689991) (lf 9597689991)) (node (lf 59926403915789) (lf 135250333057072) (lf 59926403915789) (lf 59926403915789)) (lf 2056403) (lf 3424599)) (node (node (lf 2080514063) (lf 1130511267736879112) (lf 2080514063) (lf 2080514063)) (node (lf 35737953558581) (lf 1130537662861443182) (lf 35737953558581) (lf 35737953558581)) (lf 7986798663) (lf 12215148598)) (node (node (lf 7822230220957885309060) (lf 1130531059349127182) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1441187618913452080) (lf 1107986671322202160) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 16443662549) (lf 702645109585575960)) (node (node (lf 990895282651873428) (lf 1769627) (lf 990895282651873428) (lf 990895282651873428)) (lf 1712209) (lf 3375385) (lf 10603790366))) (node (node (node (lf 9740205143287027277828) (lf 13690830912) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 7449403407) (lf 1130517868833275972) (lf 7449403407) (lf 7449403407)) (lf 1040479) (lf 3178857)) (node (node (lf 26939175854089) (lf 1130484879725854732) (lf 26939175854089) (lf 26939175854089)) (node (lf 499763) (lf 90169349013516) (lf 499763) (lf 499763)) (lf 197919140266084) (lf 83572547584016)) (node (node (lf 100615582834823) (lf 1130511268542185492) (lf 100615582834823) (lf 100615582834823)) (lf 5839069255) (lf 16577896665) (lf 117657945423896)) (node (node (lf 1400995) (lf 891802896575283236) (lf 1400995) (lf 1400995)) (lf 16309215443) (lf 3195173) (lf 12215189558))))) (node (node (node (node (node (lf 1106053) (lf 1376328) (lf 1106053) (lf 1106053)) (node (lf 99517413531813) (lf 1062939682415673380) (lf 99517413531813) (lf 99517413531813)) (lf 1531287650685304900) (lf 3162407)) (node (node (lf 92918464454789) (lf 14362001472) (lf 92918464454789) (lf 92918464454789)) (node (lf 3288702993) (lf 1062957274601717828) (lf 3288702993) (lf 3288702993)) (lf 193520556818512) (lf 3342697)) (node (node (lf 44533509398541) (lf 738675560435449868) (lf 44533509398541) (lf 44533509398541)) (node (lf 1548467) (lf 81373390077966) (lf 1548467) (lf 1548467)) (lf 1908967) (lf 6715317483540607893520)) (node (node (lf 100615985488007) (lf 118757658886164) (lf 100615985488007) (lf 100615985488007)) (lf 126457193447558) (lf 2007273) (lf 711654511487467548))) (node (node (node (lf 4630585349) (lf 954857684640202796) (lf 4630585349) (lf 4630585349)) (node (lf 127004935774343) (lf 138003206160422) (lf 127004935774343) (lf 127004935774343)) (lf 12618104422856248672278) (lf 3391803)) (node (node (lf 42334217707533) (lf 14228111444) (lf 42334217707533) (lf 42334217707533)) (node (lf 101716973625493) (lf 1130534361642156102) (lf 101716973625493) (lf 101716973625493)) (lf 1892515) (lf 3416479)) (node (node (lf 12013707411) (lf 1071941932861472780) (lf 12013707411) (lf 12013707411)) (node (lf 4362575917) (lf 12348489776) (lf 4362575917) (lf 4362575917)) (lf 130307900154029) (lf 92368641441808)) (node (node (lf 84122774184073) (lf 891797948437413910) (lf 84122774184073) (lf 84122774184073)) (lf 614411) (lf 14093884496544902398014) (lf 819740902544556060))) (node (node (node (lf 7231862348606289805445) (lf 819754096684089396) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1044928033423917192) (lf 114359611818032) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 12765696389844098957338) (lf 3211591)) (node (node (lf 95118293049477) (lf 1130481580922486792) (lf 95118293049477) (lf 95118293049477)) (node (lf 65424633159703) (lf 138004682965102) (lf 65424633159703) (lf 65424633159703)) (lf 15906676933) (lf 100066833752118)) (node (node (lf 99516071190661) (lf 137998239137806) (lf 99516071190661) (lf 99516071190661)) (node (lf 4228309023) (lf 15571026024) (lf 4228309023) (lf 4228309023)) (lf 1941713) (lf 79173293441040)) (node (node (lf 221203) (lf 393243) (lf 221203) (lf 221203)) (lf 8707854109071898132620) (lf 3326217) (lf 92369580523550))) (node (node (node (lf 11208351879) (lf 112162400469046) (lf 11208351879) (lf 11208351879)) (node (lf 1062952877763674276) (lf 936849887965347896) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 14832804045) (lf 3539291)) (node (node (lf 87420906365063) (lf 118757658787848) (lf 87420906365063) (lf 87420906365063)) (node (lf 101717107974313) (lf 9127198728) (lf 101717107974313) (lf 101717107974313)) (lf 15638257863) (lf 1335392)) (node (node (lf 47830836387863) (lf 1107970730014720014) (lf 47830836387863) (lf 47830836387863)) (node (lf 1613893) (lf 1044953873959944260) (lf 1613893) (lf 1613893)) (lf 1103514964915290292) (lf 774702707247513624)) (node (node (lf 10551960982613777399830) (lf 16846258284) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 5436416017) (lf 3440925) (lf 86869875097630)))) (node (node (node (node (lf 1138823) (lf 117659019493462) (lf 1138823) (lf 1138823)) (node (lf 125906229469349) (lf 1098968479434702884) (lf 125906229469349) (lf 125906229469349)) (lf 119311307415701) (lf 3326247)) (node (node (lf 756683911430455428) (lf 954875276826345544) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3691421747) (lf 1098986071620747332) (lf 3691421747) (lf 3691421747)) (lf 23623114832) (lf 3482023)) (node (node (lf 79724190736521) (lf 137998104920076) (lf 79724190736521) (lf 79724190736521)) (node (lf 1564851) (lf 91269397528596) (lf 1564851) (lf 1564851)) (lf 15638241449) (lf 702640715162943504)) (node (node (lf 7895918115861830975622) (lf 1130534358286712852) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 57729259987013) (lf 16443580601) (lf 6641602571436743295004))) (node (node (node (lf 4630683653) (lf 11543314476) (lf 4630683653) (lf 4630683653)) (node (lf 8486322021408760414342) (lf 1130533259983028262) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 9076798002144061571270) (lf 3350935)) (node (node (lf 86321394720907) (lf 85221681618958) (lf 86321394720907) (lf 86321394720907)) (node (lf 6936804533563976614036) (lf 118761215713360) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 7852597349) (lf 3441023)) (node (node (lf 29139004497941) (lf 1107970729880502284) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094009373) (lf 107764488110136) (lf 4094009373) (lf 4094009373)) (lf 130307497500845) (lf 94567664025616)) (node (node (lf 119307280507017) (lf 138003206029334) (lf 119307280507017) (lf 119307280507017)) (lf 59928820162629) (lf 3187075) (lf 918820090991411228))) (node (node (node (lf 2617319431) (lf 918833285130944564) (lf 2617319431) (lf 2617319431)) (node (lf 11611234443) (lf 138004279394352) (lf 11611234443) (lf 11611234443)) (lf 2056413) (lf 3457357)) (node (node (lf 6346382602072256233604) (lf 16845438984) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 135801968320663) (lf 1071984265065775208) (lf 135801968320663) (lf 135801968320663)) (lf 15369543845) (lf 107213926957100)) (node (node (lf 117108525670533) (lf 891797947900542990) (lf 117108525670533) (lf 117108525670533)) (node (lf 8523341855) (lf 828752495148138532) (lf 8523341855) (lf 8523341855)) (lf 16577896691) (lf 918813497277120528)) (node (node (lf 1269907) (lf 16845832248) (lf 1269907) (lf 1269907)) (lf 5436399631) (lf 3457297) (lf 94568603549726))) (node (node (node (lf 13356032135) (lf 117659958689846) (lf 13356032135) (lf 13356032135)) (node (lf 1062952877763625100) (lf 1130533261190987832) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 6510338135) (lf 3440993)) (node (node (lf 86871083442314) (lf 1071941932593037320) (lf 86871083442314) (lf 86871083442314)) (node (lf 12416639145) (lf 127552476479496) (lf 12416639145) (lf 12416639145)) (lf 16040911015) (lf 5829855753602429288464)) (node (node (lf 84023517546404981246148614) (lf 16845537300) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 125908377247941) (lf 1108004269548552272) (lf 125908377247941) (lf 125908377247941)) (lf 16577880279) (lf 100065759117336)) (node (node (lf 999903581552459926) (lf 16846340214) (lf 999903581552459926) (lf 999903581552459926)) (lf 53331750363153) (lf 3359007) (lf 94569274802220)))) (node (node (node (node (lf 1204363) (lf 7527082324569524437036) (lf 1204363) (lf 1204363)) (node (lf 8412526040113757855906) (lf 1130504672680280102) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 8117540287063797563540) (lf 3457327)) (node (node (lf 1006739467) (lf 786504) (lf 1006739467) (lf 1006739467)) (node (lf 12282388627) (lf 936857584546742342) (lf 12282388627) (lf 12282388627)) (lf 942187) (lf 3342709)) (node (node (lf 79724123619464) (lf 1130511268005314572) (lf 79724123619464) (lf 79724123619464)) (node (lf 1466523) (lf 14496727060) (lf 1466523) (lf 1466523)) (lf 16040943819) (lf 711647910793822224)) (node (node (lf 7896026205551422750854) (lf 738675561106538518) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 57729259986953) (lf 15638143161) (lf 94568469331996))) (node (node (node (lf 11074084997) (lf 918828890439909420) (lf 11074084997) (lf 11074084997)) (node (lf 128104447402149) (lf 1130537658029604902) (lf 128104447402149) (lf 128104447402149)) (lf 9076798002144061472918) (lf 3506497)) (node (node (lf 112710479093899) (lf 137999849668635) (lf 112710479093899) (lf 112710479093899)) (node (lf 9002857884217955877012) (lf 1062963871671484496) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 7315693605) (lf 774698305241579536)) (node (node (lf 86321931657363) (lf 698140415144149006) (lf 86321931657363) (lf 86321931657363)) (node (lf 12684992669) (lf 114362363281476) (lf 12684992669) (lf 12684992669)) (lf 16040935654) (lf 7822230214356251344912)) (node (node (lf 972861642219094152) (lf 1071941933532561430) (lf 972861642219094152) (lf 972861642219094152)) (lf 12249124497688531386380) (lf 3350935) (lf 112160655638556))) (node (node (node (lf 2617434119) (lf 963869284760207412) (lf 2617434119) (lf 2617434119)) (node (lf 26941055082509) (lf 138004682096688) (lf 26941055082509) (lf 26941055082509)) (lf 2056415) (lf 3539279)) (node (node (lf 7527046286980775231620) (lf 85221278351368) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9076626847213796245654) (lf 1071986464089030764) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 7047274567) (lf 918841537910636588)) (node (node (lf 7822230220957885309074) (lf 118757658837006) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1441187619047702584) (lf 1062950674377408560) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 64329148440629) (lf 9664462864)) (node (node (lf 1279055281468424204) (lf 16845946950) (lf 1279055281468424204) (lf 1279055281468424204)) (lf 7449665551) (lf 3162391) (lf 86866250956830))) (node (node (node (lf 9740205138888510980100) (lf 112155286896704) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449485327) (lf 891820488761327684) (lf 7449485327) (lf 7449485327)) (lf 778327) (lf 3539297)) (node (node (lf 9346855575561) (lf 1130538755527983112) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416622745) (lf 1044953869933412360) (lf 12416622745) (lf 12416622745)) (lf 9076870068535266164902) (lf 684626312492679184)) (node (node (lf 87421443301511) (lf 1130494775867523092) (lf 87421443301511) (lf 87421443301511)) (lf 1026932878448541828) (lf 16577650871) (lf 918817891968155672)) (node (node (lf 319523) (lf 828752501791981604) (lf 319523) (lf 319523)) (lf 14430150867) (lf 3490079) (lf 98967321575476)))) (node (node (node (node (lf 1089541) (lf 819749694476828716) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 1130512369261789222) (lf 1368103) (lf 1368103)) (lf 9003002018649834291348) (lf 3424567)) (node (node (lf 1155085) (lf 13690994764) (lf 1155085) (lf 1155085)) (node (lf 64325255864357) (lf 1044943975603830854) (lf 64325255864357) (lf 64325255864357)) (lf 1925349) (lf 3342711)) (node (node (lf 114358941221000) (lf 118757658820620) (lf 114358941221000) (lf 114358941221000)) (node (lf 2056347) (lf 101166076067876) (lf 2056347) (lf 2056347)) (lf 13429720636300764741676) (lf 92368640933904)) (node (node (lf 31337759301641) (lf 137998776008726) (lf 31337759301641) (lf 31337759301641)) (lf 57729796874249) (lf 1007731) (lf 98966515908636))) (node (node (node (lf 13221601413) (lf 11543511084) (lf 13221601413) (lf 13221601413)) (node (lf 128105521160357) (lf 107762541953072) (lf 128105521160357) (lf 128105521160357)) (lf 14564384921) (lf 3227973)) (node (node (lf 112709673787525) (lf 130852286586990) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339772698647) (lf 1130537660848177232) (lf 31339772698647) (lf 31339772698647)) (lf 15906709733) (lf 878296495940796446)) (node (node (lf 117108525670547) (lf 738675560569667598) (lf 117108525670547) (lf 117108525670547)) (node (lf 532543) (lf 127556637229126) (lf 532543) (lf 532543)) (lf 16040927441) (lf 100065222246416)) (node (node (lf 972878684850651272) (lf 11007123492) (lf 972878684850651272) (lf 972878684850651272)) (lf 130305886822541) (lf 3547567) (lf 10469769244))) (node (node (node (lf 10134560903) (lf 918834384642506806) (lf 10134560903) (lf 10134560903)) (node (lf 90671650296583557193433100) (lf 882806692436803640) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 1728667) (lf 3359067)) (node (node (lf 2080514063) (lf 891797947497889800) (lf 2080514063) (lf 2080514063)) (node (lf 31339772813337) (lf 1130538762373087342) (lf 31339772813337) (lf 31339772813337)) (lf 7986798631) (lf 1335360)) (node (node (lf 1237015) (lf 1062934733740933134) (lf 1237015) (lf 1237015)) (node (lf 565315) (lf 7674728341350577111096) (lf 565315) (lf 565315)) (lf 16443662517) (lf 85772107743256)) (node (node (lf 990895282651873420) (lf 2056408) (lf 990895282651873420) (lf 990895282651873420)) (lf 5436448841) (lf 3424537) (lf 112160789856286))) (node (node (node (lf 84122371432583) (lf 112158642372672) (lf 84122371432583) (lf 84122371432583)) (node (lf 11142112670088564097038) (lf 118760410406980) (lf 11142112670088564097038) (lf 11142112670088564097038)) (lf 778271) (lf 3211625)) (node (node (lf 44531361898505) (lf 698140415009931276) (lf 44531361898505) (lf 44531361898505)) (node (lf 417835) (lf 9395634188) (lf 417835) (lf 417835)) (lf 1621353597059760200) (lf 684626316653428752)) (node (node (lf 118207768879239) (lf 891797948303196180) (lf 118207768879239) (lf 118207768879239)) (lf 98531217821732469624815622) (lf 2023657) (lf 10201333784)) (node (node (lf 1351717) (lf 1130512369127571492) (lf 1351717) (lf 1351717)) (lf 14430134419) (lf 3227941) (lf 11275075648))))))
set_option maxRecDepth 524288 in
private def p19035 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x262002c5ad000916d62da800497bb072c6134bd380b6308a15cc36505712f060fc8c04840712dc10140d9839a03625ddc47f17b90e1603683848d4b0d8c5e9469b80da2eea094c1cf0251154e2d1855284a707f4129422d83f608b2115c1fb045507660e581d883b7072c0ed41e18396078210ec1f90439086e0fc821a842f07e410b421983f20862114c1fb04510dd61b183748a33169428c421583f208520f6c1cd03d907ce0e681f283d707340f5437786c60dda1b9c36306e51a66037869a8b630d8c5e0456d87760dda137c171003909a6134830904dd126633f867d0d4a1a8c2d88699000a12642b64bd789da2eda16cc36508520b6233dc4c70cf5137e2a68425058e137a27dc4af09f5176e2398bd689bf05bc2b684df0bb51a762a6856d0d3a1a3434184fc870713c41c14407880e19b432cc6a70cb130fe5d08352987b01bc5d7436d86be0db2110c1f704412fde0fb84d917ed30ee07b8076987312c426984fe986f040c03b4c35895e301a619cba5180d300e2e38c0309fd30c660185c68bb3015c2ec438786ca018c1c346898d4a1a22617c01701e52fb60d8803501211a5e2608bec8c1f183c2ad862f0d2d2fb62078bec8c4b1aac3128302985b0afc6114bab83f62eaa615c57705ad107e0d380908837106c225841e985315dc21a437986c60de2613c46903b5175e35185d697ef0afc110467b86c619ea03dc1f700f5129e289851e894b1294253801c8d3f0d9425f867b807e0efc1bb44df8c5e1a7a24dc6a50cf6126a117c1fb045d01f60fb804f00f7137c5fb400180f6000403e4c2586be009c1b641a983522f2a5f6c363184918f65f6863c984b010c1bc4c2383ee13841104be180762f82343c6870c1d182e15f82a105ca182a5f4c4ad0a0112a62758579095214da21bc36517d110d621a8453086d308603786b0983f10f460ec3f70865306e2a784cb09552fae265840d17d52e3e1b18b8e98330b1c30546878c5e1a1c27e4b05804a008458244dd89ba10941bf4c17980e014434280790b8b19a42e24389835e017c04842d989e2018c1c442d785ae0c3c16c4c158066043c5ff402d83ea00b2305c1f70c15304e00580070319182e26c8057044117660fb8121033a0afc110816f0c161a342ec42b980d20e1a15ac2b9060e0ad25d5c06f175530460bd84830865303e0a2846908310e0e21483829037212c0cac325064e206a0c8c19500220642606c1f9007a0852605c34108ea2f62604c12502a5184e3478612980f135c2804c05899e08725c5c2830b3a2e2a601c62f0d0d080e0fa802904ba080a600c09b01d92ffe04d80d2846307ec27982308c571ad4181863b0c551a8616586af0c3f1a8430f41df8396077a5fec1d103960342349c6a50d252fee04d80ea97f307f4127801c97ef0b041104bf586c2016c1bf46958d1a1a525f9c30b063609925f8c1fb09de12aa5f7c0770bfb17f45f6c6a50b8523861cf839311c12646539829d1321196e350865a97d70d8c5f4c03906f1154625585a30aa211925f3c33f06a92f96194835686d70d7c1b546458d4619125f1c1f50405188e02f808c8c0f0d7c258839906d500b614e84b3005a0812172c2e50c0e1a8c3114be1824a055206cc17b090607ca06ac0d5001203625c8c35117212f665ec848a97bf07141a3816503cd2f760e2834b01c607a25edc48d17b30d640f7c6730cea18da0aec1cd03dd055e0ab800b02b902560fc8037099a0aa411e821a8127025400380928b6700142d985b0871701b41c54bd7891a16a45eac6a90cd5177e35085de87170d9421684f107152f4e2608372964b01440818b2516512f46259820297770d945dd4b258206013c02486b116492f3e2698502979b119c1e34bcb824a064a1c2c36507092f261b181f9008a00725e3cbc30a012f164b1896108c92f0e5df867e9783133c02283768c8319a43204bbf8d4a17f21c2c42b07092ef62738bb6977710ac1c44605824a010415681588b6f16dc302409d83a202725dcc36507092ede1b283868d630d945db45ef974625122dfc5f9091a16fc33b414f829e17ba32ac6b10ca92ede27a8386976b07ec1184bb3866e07720a7c6ab0cd504fe0a7813f0039052609d81490039077623481dc97630d941c54baf86ca13d41c5469b83f613d4118463f8c7e173634d85cc8d171a6c3454bad8d4a18f25d5c4f5045d19762f2866c8b7716ec32a45b98b7219725d4c6410cd2180a2f5c46b0bd52e9e2808ba58c7a1a9433f4ba3839a07440754ba18c66179635385e4973f081c1998264884f0fd42134b9d86521eca5cdc3351733050c1ad471781c61c5a5cbc1df03b60cd40ac4b9585da06f25c9c14b037d2e460e6817903dd2e3e265837881e31a8c30340ef81de003c07846798d6a0d5431cc5bf0c7118662df86188b5f16bc33c849a97172e2c2d446b18d1e1ac25c6c28317171ac430bc68f0c2d185635586149713049400e41f1839a07c25c3c3f708312e163188b838d5617ba5c0c6b30bef19d42fb46a98d561aa25bfc33304cd2df61ac8b7b8d521aac31845eb8396033419b81de8b7b0cfc19481c3050a0d64051863703ae16f42f5435d88e212320eec1cb028a07721adc1cb03b90bee1ae82fb06b52de60e1832903a92dde0e284750682079a5bac3a907812dce170833d06b52dc628c831b08c9) (ReplayFast.packedGroup 6 0x73c22881d103f600741b1836509420f2468b8923150e2a8c0158ab7140e086411a823711da2b34081839d1a3b014426b8c818962320255bc363150e095c36b83b1156e346c29f8acc9a330d8c54384bd04ae00ac1b28aa30d8608ec47683911a31346e1b28aa306c62a1c1c786d29a2f1144231836307920d940aa8259096e1b5c68b8915123200c468d892109ae0e3c6314d1b88a2118c1b183c904b21b5c68b8915075e14fc48e4d1786c600a41da83b314f6345c29f8a829a33014464f4d1784b20d941b18a77096e135c62c863a82ab12841b2836302aa096c36b83b513f629dc10c8235046e236c54183970da505560e781cb122a246448384b5043208cc11a82371222230c4908027073a014426b84ff0cfe1a145d685c506da01e420081990342055447d4d1584ea242a689c259120d03ae0e881cd0002328c07a80eb11f1344627a806f0459343e05481d68a53148c29484aa9a1b120c2bb818b0865145e2d2851708c906260c28189003933ae1568cea9a0709340708d029a170d44241818b02b934261a8817903d5341e241817b03d93416241817b02b9340e1438d01869a14d45c54cff86a2061c0f54cfd87d211c4051c0a30cba123267dc1e9029e123a2e8c5d10ced104e265841306f203240f04cf988b611542194cf783d233d60a7848a99cf10f467340a3865e028c0eb4cf388e611d43ed4cf1813e036c08d4cef87ea102a676c08b023d33ae266821c99d305145ee4619866a1862673c145082d339606181da971b14d45c685aa845713cc1154ce380ce08a2670c34f090216a230cc14303b10a0e141861907b1085e264821699bf13342cc452b81160be4288824a8a4b14ac29284aa99bb0d0c2d34cdb8c5e33661f0848699930cdc06081d9026e050403f808b17f23322058c0bd0162007266bc2070485335614982b299a70eac1e383c319a3131c1bc4ccf829610622f9c61f0be53336265837699971aa42d443fb87f604a2664c0c103b209ac13281410992086a663c207056133161fb8430998703040ec4cc182960aca65fc083049532f629680c504d532ee13982c88c5716742b5828f0c5532e623e83a1196532de29a85a8996b04bc0ea4cb38b5219541ec4cb1862a099a657c15106b518ae31585aa995b15ac2d346198c32195a1c3c4f1070d32ae06081de9953010c3514ca780da2ee2652c4bd18e1328e02580fd00e931be0d08c6f0bfa0002629c125035600ec6294b8980ca2e22650c1251791327e638810317dd30be0338c4c832f01946178196993b00940818bef191d326e241815c964b01e459280008c3b136430e4c9980ee17143428c068c4f01a45eb44b9880a12e22ddc0270ccd0e9e02781f7004e16cc1d383d90b76189a280c4cf0ad909ee033868c84f3136428042618966009426c804b0b8617045df80f10c7608141398221051e0cac13c827b0c4a18441304c97807a0862641c4cf1905325625d82a300ea17f41024c93823a0352648c03f06e9323e2598c70991b308c03b4c8b89ae0e5c0128c8989663202129c2530641321e0138078984717146114bc78966134c5e38c709807300c61dc021009630ea642c42b175d320e02283789903300c03b4c7f8b8a1a145e74c7d896218b2209c043082515b601f856c8c5b0db41b583f5076e18b43134c7b875a31e625e836a98ef139c15c45198752146263ac29305a931860358c6098e70e4c27f4623835e188a638c02904ae2f8a637c02f053a081202bc057057e0882636c42b182d31ae32d862898d311242194c67893a2eda632c1750251318e5e3863a98c313a41164c5f899e086a0b0c16100093176267821898b712cc5e34c59977e315e33f84fc98ab0b6c0dc47f985b60b5c15f87f898a710440ac4c5182860cd4235835a8c3b12cc28043cb8c3a0b2a1e2c3c5089a0f2a627c52d0a9531362778bb498970d4416a4c498cfe2eb41f18606974f12c45d34c478ba619b2622c4f3045918fe25a80970056096c056863f06d5310e20a8158988317945bc4c2d8612077a5d3cba70d4d2fde02b8bf6984f145432f4c238d0a1242353c02b0d4d12e625c836c983700e42608376971f0a540944505882e116c1e1450385e20b5a248c5050922140a209c413171d305e0318bb88cd3018c3344c05875602724ffc9fd13fe11925e8cb97096200bc33f8bad06d92e5e25884fe96e313b45d846ab8cfa13f2353c3b10c0d1a8e26383768d1f02bc00e468d89de08b233ac4b1180d19ce25684fc8cd3139c5d84667872e305a332c1cb172d198e26c85028cc316945b8456d86c615b232fc363183513761b084dc8c9f016c616463b83ea2f420eac1c303a907960e281e483d307140f4420183ea0802102c1f50409075e0e181d683a7070c0e941e7838a079a1bfc36106fd16ae2ce85aa8b4f16742d345a98b3a16a22fcc63b0bf117b631d85ec8ba318ec2e845ad8cea16b2317c6750ce5178633a85e08b8f18bc2e345b58cd216d2324c6690c9118b6347864e8b9f1a3c2e745d38d4e174a2e5c6a70b95172635385c88bab1aac2ea41238d56048a04cc6ab0131186e355861a86631a3419840058d460012223c667088d18a633184468c4f199422345d58cbe111a2e9c661088d0cc63168330860718a418145cb8c4e0c0a091c5d3024517262ea81228133172404c45ad8b96)) (q (ReplayFast.packedGroup 6 0x241c48c87f180a2322a396c0030a76073c0e88bc90e5a24544938919004e30e402888ec8e5b07440e78bc90fe22a2c55284d70e591fc60e881cf1792134c4e8872d80422e5c34285c50daf01dc02889d48947000c29d84a313911a9607e810311f1128e0e681d1176e13d4251463f91be23bc1e688e28a7f01441bf45218a2a2fc225bc1cf039a10ac0c744b5896212cc51f804513e51296263841d87720dda202c1cf03a212921dac94507ae29520aac15514850ece2a28002875f290c1e68a4682ab291c1e78944825b0a7416087f48007000c4e440ad820e0ec439640038006279203ac04d033601d2001c00313b9001604b80f90159000e185831b04d6055436b8003119a001401c89d108a2118c01c83c9006a096c1da812d076a114423183c917ae20b44bf838f150e262a096cbd7105a04b44ea838f13c1080e043872d020e2762096c039006e00d42c681cb0f220c2c228831708be0adc20e8817026a20ca002c01f118600e401b8035122a257c4838005124204b42c6891e825b23ec48389150616114418b845f12560adc20e8404800b12d431d8bbf0cfe2f5c48c838f180d000e48186d702aa007c185831b04d6040c00183af000a02ac35f895a8157014425683971931001602883610206096c00f8097076612dc5418045008628144c581f5040617ec2ff8603000a17342e280ab025a01d225bc103072218fa1d9c4ad072e135c60143af803e2f5c12d8a9f075e170c1d9804312fe1afc4a78273194628740cd81a109de2ed44d382cd14c50ece2318451079229dc1da839d10590ebe2568463039e1164228845f03a22eb45df820313fe2f2453b83b5073a0daa050cc231875000e081825b0dae055400f830b063609ac23181cb08a20c5c3f881ff03ea12dc63885fb0c061714352853f078e000c1b08051193e01d41c8839514f62af402182b713060a8c3c78817014204b4002400388c611441e384b718e2180c2e285ff0b9a1a2c2fd81f50206096c038801f06160c6c135800300ea0ebc08c8627152e0ecc29043af803e072c39687030d6e0ecc1d780a10086001409689828007000c02580ad0766206229fc53f0dad1a9625b8c710bfe1734081825b003e1a940568003193e14fc081825b00e20c2c18d826b08c611441e3872d0232189c2c68a0795360e5455746a5940e0ecc1d686a5081a14fc557481992a6189c54b47f18dae096c0aa830b063609ac0e781d110321fc45168bc9150f114423183c9140e20d2516c25b00e20c2c18d826b08a2117c121858f145a0eb41da89fb0b2e010c20c86a4945b14fc2318451078e20d231ec63d00ed1fc612d86d706160c6c135846308a228b429f83c716420ecc3f84a2d84b61b5c185831b04d6118c0e7845103a22f241e487f1140f14fc1d748198206096c03886d706160c6c135881904f61c6c29f8118903308dc35f86d70206096c038853f103118fe1da863e90330c2c18d826b08c611441e3811916420ecc3964405880a0a8c40c49f7859a304a4cbc1cf039a06640d0819b13ee265c166818c924711d467b48ed986201da36bc9e904ee07440e680f3127514ce0798bc4894703cc369415586160c6c1358463039e11440e88533094607e40ff8bc90bf21b5c00e83c9140e23b412d81551a2a249a476c36512462b5c5438aa311da09d451648ed89b600ac11a823711da2b34081839100a23202503c9e506160c6c135845108c607440e784a317920f2436b85331a3d128e299830b063609ac2518ab712be073c0e88d131a3e2b5c5038275145a07ec00e8d1b1a322b3268fc1d1039a03cc0e781d10da607ec00e83631a49344e0e881cd124e09dc07988f892bf257c6898922956f128c2998463039e11440e883c906c600740fd8a518d7e1b4a4afc25704b6281a369c6bd04ee09cc51846bd88c61164228845f128209d45e244a38a660c2c18d826b08c6073c22881d1039a29444868a5509460f241b1801d03f6285413e80f3128914ce185831b04d6118c0e7845103a207342998a51121a1b5c4f9825d09460f241b1801d0d7a03cc0718944894727cc12e81cf03a21b4c1da8a3f06c6007425183768daf2434528830b063609ac23181cf08a207440fc8bc90bf200741e48a3f06ca0ed452186e3071e0e44526824111ad1b5650c86cf84e6252a2fcc1cf03a217e2299c95f06160c6c1358ab70d9e14ca368c38d0dc51b3e12d86bf0d87348c48546bf83a2073407945f9843207e4250801c8a670c2c18d826b156e257c68f845108c60f2469086d3075e0f7406d8533039e07440e686d10d8607e400e86bf08fe0e841ec86cf0cae0d042fc81e88d87073c0e886d7003a1b5436146d78d821b5629f82468da7073c0e886d50dae00721d7c6d307660ebc48a46d3923a0ed453d46d1839e074468b86d1003a1b5c69386d28da31b543688d2787be2762690c1cf03a20734692801d0d7a348436a4d25839a1b5c35f8d2181c6252c1da88f89a3f0c2c18d826b03a2073c1b1801d09462f244af8ab708c611441bb83c71a421b0468f890b0a7e091c68b8d2384e623e2690c1d1039e2f244df4d1f83a2073c1b1801d0d82128c1bb83ad039a1af45e484b7040617fc5df868b0cfe14fc1238d1701c6147c4ad849309f9345e0898ba292bf0c2c18d826b156e28b40e881cd04e603cc4af4ab788c6) (ReplayFast.packedGroup 6 0xe3c33a40879642299c18581cb062e00d40438983055e080c14e878f014a1ca2015c46308a2014c00281fb0e5a0f0c4e4831b039e0c2c0e5831703a2240c08386b1047608e411a826500560d9400e8035010e022415786d1015a0e64299897b0e061bc40978728815b2a0c5028257015900ae36a8a83140a2a7c1d8802b04ae12f45f1838d17520daa36ac46308b2114422f86d50f121a9c5d3864309ae16dc64789fe8f1329dc4fd84d718b6323a36ac393073229da358c0050d1a17e6029800503f61cb44e481cf03961b542fc8239046a20b435889071242249c48a8911006212cc1cc8c390cfe2eb45df836d040a00b4200829b11f600d40ad46b19392014c00281fb0e5a1b542fc8235105a1ac43c488c500511e2623189c900a6001422881fb0e5a0f0c36a85f906160c6c11a8265105a1ac43c4482d923a29ec55c8ab31642329426984b118b117e64ec8053000a07ec0e781d10bf200dc00e83650b9917e64e48053000a1b542fc81fb0e5a0c6c18582650d62118c22883c30f13223c3c483b1105a0e341cc8a9e8f1320cc53b45f984aa17e43c488c28bf300dc2fc478983f61cb429987890732248412b8a048f1307ec3968533039e0744464802906ca007400f80350f12095c5028a0b09a62e9a3c4c1cb120e248449388fb097a134c5e88c390cfe2efc10281350f1123261bd888f118b095c1e68a0a9187247412b8b208a6714cc48a472b85e206042bb82d48dab001427480530d8708ec11645cd93b227541d9c3cd13d1001635f80048053118c22c845108be246412b89fe800b1cac1d989d900a6272400186c30da614e43a4802904ae206464785ff0c06173432080050d4e1b52002c4c700720ddc1d68005129e00e4202481992b609cc514474993e209cc49f472d839e07441b1803900391b0e36189c8880b10145db472b8d7e27641e7893a8e170f3c49f46d18e921c2c054872a8a67095c4fd43b393b207440e78bc908c611441e181f900a600dc00e83b3120607440e781f9006e00745e489d107621b421d9c36513a9014e0e881cd07661cb40298a97118a2ae407983d712a5014e1d980530e5a206400181d1039a14e42998aa507a2230a299c46308b2114422f81d1039a0f341e78532911f223c48c48c58006014c1d9872d0a722062461c0f3129d223e1e689268dc70f343714833879a2a2a40ccab3153e07440e683cf01e6256a396c053177a2782371c539124d1ade55c839b15150ece02983b313c114c601080271229126617582b284f72a6c1c88a7e82c300940108906812f010467540538006014c29d809681d72f5c075839d072e09ea075c8df071e236a04bc00300a6145407589c90636073c18581d10d4a131c5e48265012e230c46888e304ae00a464783930bfe237c2e68627118a00141d68530812f0c2c18d81d1039e03ac3528bc904ca014c4e481cd073e0e5c3968aaf123a2c145908a9703ea095c647862716e217ec301811912a610ac2e286b70e22025c02589ab02c2328a029c0eb039e0744029849917921a96352839d073e29ea352c8e30732236a24cc05301d627240e881cd093223bc13b88c5023e03a224cc1cf03a20e741cf83970e5a29ec557891d160a2ae45908a9706c6323c30185c504ea28840fd8c85003a26ac02180751305014e07589c90006014c24c839d072e1b8c48f8907122a246401284c7077232a41b986bf11f6103435288f91256012c64a8199033620ca371c38313d21afc371881904ee255a40cc6bf094a010c40c82771265206635f8819177e323c13b893e9033040c01085c300ea09dc49b8c850da50e0e231845908a2117c4ff83831549126602989c9118623bc468838389a612cc62c8c8e80a703ac0e781d11792206446188ef11b6134c1c788df11ce1afc46281d1039e07e41b2801d0082232404b8bc911b600ac258835f07060e145dc8bb711ea232c21084f500a6048446984fd058e126240cc1d1039e2f244e4839d102f2a2c35f86e384ee252a34dc3d7129505be4b0898d136e09cc090819b146205bc15d8bb48947012c02689570d3624da13dcbd714ed03ae4e488cd000607440e684a30e5a03ac40b86e304f61fc459083cf01e624fa13dc4f908c61164228845f13fe32745e3804f009601345528a1d129e269c13d8c4d059a092a402ca770fe227ea371c72d08c6073c22881d117920f0c3718a7714f60f3c35f894a8dc700843718d1d152d1b8e0fc8021039e072c0e886a707622e9c32186e3100a1ebc26b85c7003a08345928041109e04bc4bf4817919a000c4e484a301d6008423181cf0396114422f81d106ca205c5578819140207e45e4801d14fe0f0c02086a70762105c4c386430f5e223c09885c71649206664e804b0d7e255a40bc4a30006272446680eb0e5a308c0108b25187601dc0cc804d096e1afc49b40eb8e5a247c40b8819120e009461180eb00ee066402688329033205c1b281cf03a207e42648bc9003a245400f804111f620640758075033220ce25b88fe9033170c2e28bad0d0a12e461c8b971256249c26a84d90a2a24bc485854f17e1205e0e781d112321fd426b8051179224540138c808e5b0424081891c894723344e484a30e5a040c481472d800614ec4e4846308b2114422f872d0fea205c4ff8bc71549205e01080510fe201dc63f8a0a8feb))) (q (q (ReplayFast.packedGroup 6 0x18ea07cc0f509ae22e404f81c1039600fc01e84b5147e27cc07c80d504aa18ec2fd86030c8a19041bf836b074211dc1f18c7c81f300fc51f84d713ca0ef45238c49172d014e01489e500a603d407c8a4314aa01441c1801f03190e0e52a87f5075d063626b88b9013e27940e081cb007e00f451f89f3079a291c1de80d504aa18ec2fd86030c8a19041bf83d507a631f207cc0f513ca118c22c845108be03f408480f9031a2f1455c87f5000e2e8a0c6c4d713ca072c0c6842317fa035400f803f007a09544fd84b318c5063626b8051013e07040e68027187212c433f867d175a19141b5837f075a0f541e98bfd18fa001c5fd88ae81f327940e58aa5152e0ef43fa83bb01aa007c01e8a7704aa27f461c8bc30c75014e01481cf0396073402981fb074e0e0c55284d301f230e4258867f0d0a2eb42e2836d00ee00042008049009a06644d3818d059a298c0d08be112fd03e64f281cf03a229dc1b1803f003a03e40248c888707027c4f281c10396074402884d700ee170c2e085c5175a2efc322868506fe14cc45f870b0bf22a2c1c183bf0c76095406b45f988ee135c2588c730bf20daa385c8bf08ee135c04f81c1007e00f45458a0b096231e463985f9874218b2299c9e507ae0f3461c87f10a6600fc01e88048a67108c0e581d10472034406b81110977098c5904423877a0efc53d43a783f627940e781cb03a2007c0138025070603e41eb823900ce00741b1880504c6035c1de83cd14f503e623181cb08b2114422f81d113fe03e453b43838396074454580f9141508e60e581d1129603e449f416b803e05aa036c1111745014e0148053148629541eb806d128905ae0138025147e27cc07cc3bf0143098c06b406d839a0ebc08880ee80a7014c13a89e880a700a44f281cb03a2287451887f113e2098c01e80d7077a0f34510402993ca000c0028007009201b4014806700a6028407c890b143a28c401083cd00ee28842e28685094a206207cc0030052019c02989e500da028407c816b0042243413a892682d713640018049000e00144f280770b8a1a140b58275075e12945cb8a3e82d7000c02484d9000a01dc2e080f1044219142e1806501b6001c03889e50382073455289b7117e0d841bf8477084605ac077811f07ba12941d38a8a81f329345148275159d0286001800701f2028411c8a9e81430e5c1c140538052279429d8071039a17e2014c06d0052014c54f894f123227940508383873e2a5c1ce83b914ed014e02989e50706008447c83d7079e249c29d891c8707000c1cb8049000a32320b0c4b106d5014e4ad88c913c900a60368003009200144f2816101f201dc2e18bbf00a62a7c52180290c7627f2029c053000a0e0c25d87f1040512ee4f2853b0fe21c2c5904383800601c4123822700d60014024816113ca01b407c80770b8219142e18bbf00262934502892112b626c46528c9f07ae137454184bb159e2b546138ad281f3000c003853301f20e5c11cc833072a2aca07cca9f12320e7c54b853b0705014e5f9806d0006001c03889e5039a08e446583b501f220cc0148053129d20ce1cb8391094a2a0a07cc06d1196118c22c845108be20cc1da8bf30006012400281cd01f2327412b805312b50ed61da8a42919701c446544fb8a762792036c00300e201bc034806d048e08e4001806f00da01a4024800713ca14ec25284fb145227c450a890b11b6286227dc003009213ec52a8acf1416249c54588db873a327235eca4d073a28fa27dc2750cbd01b6001806900de2794036853b077213ec52a8a150cbf09f44a244fb89f61af432f85c50d0a09cc40cca29146230e450c44fb93ca0ee427d8819073a09cc50c44fb92b60e744a5406d800601bc034800509f601b446d895b073e254a46dc819073e2342036c06900de2064037806900da1b4a469c95311a309cc510406d8026279428a84c9002a13b4255806900da01bc02488d1128224dc47c84d9004201dc2e085c501e21a1460c84ff12ce12bc2a7896491a301bc353c2731385197e61d890289f7000c034806f00da004c4f28a15128a2934486899d148e13641cf827d187629542e185c10b8a14542768bad01e21a143538c19147e297432f84fb14b10ee61dc85b09197279429d8239823208e2464c3d7079e2b3c29d8ab2918b14ec523482d807a20b2461c3c311c5223e0c081b89067080c4ff482d8992098c10c429d84760a741eb8ab88feb0ef45fe47c39746043c001478f800e00cc001478980ba291c14e89448b2f165c15943bb807e0eec5fe472d822a00cc0474729839e07440fd806f00391c9625e803117de2f8a381c2a708311bc61cf84d919111b5624081e88da301a435f46b18d4a320453d468d948e2ae413a8a208ceb2e141ab45f9823e03ba299ca4d072e290a20ec0e30f8d0f0e14e823a876318cc1a9429d87a20f3c552423b88c61164228845f12a62f141e6894e8473001439240f98fea2482029c0e30f8500ae3358488800b000c4e4890301f2040c49d805d1199000e002800300a614ec4e489e91a2e00aa101ca0b07ae24fa043c4c700721072015c2771275001600185f90056001429c8ab2800b00142fc868d00a600140fd872d005629ec258891d08c611441e189c90636073c18581d1047208d413288c3164231c45df867f010e00741b28a97015b) (ReplayFast.packedGroup 6 0x8dc41640eb821205aa06ac0031392007c03889e50a7203a406a837b000a073408c8717047503a64f28545003d0356033807593d209d44e1406d86d62ea45f140538d362a2a014c9e5003e00a402685450b99013600f853913c90126024839107362a5a024ca77072a29ea016c02d0de604c4382402d826a04cc3764029800e2ef400fc07113ca00a400f867b0d7a27841cb839d0d4a29dc016800701d6205a016c36513ca1ca43fa8a1902221b3a00fc9e1005201c44f281cb03a2014c1b280d5005a007c013802500461ca421180e901ae05bc25d402d81aa014c01489e5009a012401680f913ca0d94394803f0a7629ea016c02900a60354026804906ca01b4394803f007600f451f802d01ea03f45d1894a80db00a402980d5009a01244f2806d02de1a32036c06d00e905be263856c80eb1b4c51f404993ca108c04f81c103960744003804900de01a406b8bfd02de098c07a84a513f601dc45d8a1904c2252a026c0d500a600a44f281cb03a2013403a8007009201a40b783bd0fea035c07a825504c61c943a489f282df234c5234075809a03544f2807501f314ec51080f909f61afc139895281f323144f24075809a0d9c06a802900ea285452a86bf0cbd01d6369806d80e2036c5d1806d01ea04442698a21009e1ac2026c0d500a60d94014806f0e5200ec02680f5139203f403a8ba3126501d60b780f506ca1ca401e84f500de12c407e806d01f2134c33f868517a22efc2e2807500f22e8c251416f80de2f5a0b5c0fd12a50136014805306ca1ca401e803b096203544f2804d02d6260c61c853b131905ae02983650e5200a401d803d0962013403780d500e227940e5816b0b8617045d68bbf0bae0ebc1b6816f0d7e13ec590863b04aa324a0b7c06f06ca1ca401e84b100ea00ec03881cb031a344434c824b05da0b340b789f3040a04d43ae416f89ea128c0378c3902de10845d7418d81b603e20b5c4f500de01dc35f84a281f330e4036c46308b2114422f8bc500da2ae206ac053005205ac07c8007031a1afc06a404d800e19fc3428bad177e17141b68077000201340cc807512d612dc4c340758706265a016c1cd13f625ec2598a8b09a613fc33f8685177e1714016800100ea297c0cc89f713450356003803f033600f401d836513ca03544fd897b129612cc02580770b8617145df8685040a13fc15184d509a62a3c54981f515150356003819b007a00ec1ee836500e227940e582cf0c0e0eb408e80d504aa0e9c2e185c5177e1a1431d8c39172e25c426a84b904710e9e03b804b12750b3e0e68643175a171c33f807700022e5c025804d0332135449b8967059e304a1c1c133040908e65058a13141e07d628a854f098a2fc20cdc1cd01ea042407f8bfb1289063607c8007031a03d408480ff0bdd063607c800702d6014c0c680770002013c0268199133212dc512418d805203e401e803b007e00340b580530b8a1a140c6819b009e1bc20cdc5c50d0a170c5d6836513ca286440c89750a2a13b425c8b97146a13542628a390a9e12aa0c6c9fb13e212c413c40f982d6014c1b2802913ca073c0e8872901f20eb41df81f5031a066c03b85c3175a0e9c30389fb143207e4139801d00d208e20cdc1cf03a20124027801d03f227c20c6c02902d603e40fa805306ca1ca40cd818c83eb27940e581d101ea0424067838317520e9a0cdc9e5077e0eb42e185c5175a1a14303861d143103e602983650e5205ac01481cb03a2035c5fe825501ea03e431d86030b8a063603b804f138503e65fe80f513ca07440e580d704c60d9439489f313e2013c26c80770b8a1a141398b9701f105ae0298365005201c44f281cb03a2007c0138025004605ac39480e9077e035c13189f104e603e6368823881d327ec4bd84c9105a098c10e82a70491014e01489e500a603e4074801f004e00940c6818f877e27420c6c1cb03a2035c131867b13f503a64f281cb03a203a40c7819b01ea03443fa80cf075e09541318643031a2c820cdc18f01d227940cd805100ee170c5d681f5075f0eb40b0842283eb014403b85c3177e27940e581d101ae0954131863b0a762c820cdc9e50396074454b83bd0fea044406b894f04aa098c02589fd00ee17f431d418f81d204240c785c30dad063e084809f13ca118c0e5845908a2117c0e88bad177e063c4e88607075a035c12a82630c7607d44ff418f8cf62792074c9e5000e00fc01d803d031e0ebc1d680bf01d22eb40b08a77084627ec08487f0831f00f401d800704aa02f40748bbf0c7626fa074c0e9039e07342e1864700ee01e407e819913aa135c1bf84211746063c499819b126d03a60e881cd00a2012c074894e875f00f401d803f013e072c0e680d501ea0ebc2e1807700020144027804d033229dc4bf89fd143a269c2588c6f13ee298a1d7c805175a12c40fa897f13fa31bc25c8a631552164454d41f589620d7c0e0805109ae01dc2e085c50c8a1a141bf85f90b3e168445a81f50b5d03e64f281cb03a2290c02880f902d601dc2e185c5175a2efc3428383074e035c25a8c06874f0eb41de83bf148e181c51f438393ca0954131863b13e505ae0e581d102d503e602889e50396074407a80f9003e009c06883bf147d03e607a89e50396074407c80d10fea033c1d683bf148e09541318a3f0c0e27cc321818d8b6e)) (q (ReplayFast.packedGroup 6 0xb2a202c293044a0984157855f029a04f42928bf904cd0e9e2408bde845708ac34c822900d610d20f0c3e7021905be19e82e106ad01b6144806d05ea2042036c06d115a0d0c3df832906b218c45c186a9080a1f9468588a908f232da036c0310efe0e9c4394031915a0d0c03683350286145441f83270516078417b803105260abc0ff824d096a184412f4031915a01b428a8873107e0a2c19383430b3a09340b787e5038a101406e803082df20fc126887305ee0cd40a181e105160c9c07a86191732112425c88a902de184412f81ff055e0c3c22f416f8d520d0c0b745158a2a01b225cc43f0971145637486e710220bdc0a18335040e1444157824b197e0c5414a8089003a02d45cf44b982f606e225acb830c2a10143f28075043e14d4140406d80da12d215ac56502960ad225ac5310f7d01b619982f70f7e0ca437486e7115a0d0c0368293096e12e43f284050be2179428c82af040e2042036c06d10e5111604f8437840e09a2036c28905ee1efc19488ad06860d64318863317061aa42f2840503ea146402487e5115212d444f817b087e14b40dd806d0aca15ec608843519f2112c21b8515079101b6036881083c3027c05381e108d6227a018c445006217d2298c5bd107d14a62968268888b2e0c06e81e583ca11140f44521888e012228cc12b03a9145604f81d689f711f465b44e980ba01940db43b5876a1ad226ec63117060efa26dc341077d13165c081e6897b112c22d83c8897718cc1ac44b9839a0d440bc82d5073609462d28251064112de19982130ac60ac20f2c1c5170618540f28624880b1204202426f82ee09ba20ec0cd083912d61098563056905c60b883fa894714441038244893310f41fb8c0e88ff0d2c0f444638c2617a2018c5f70c2e18c4018445f83e2026c1ea445980d608b2228c13d029a0072223cba106b1108e5c28358858b2e0c5dd427f827200720f2c27f058a079220ec46b03c1104e0828afe880b03740f4426d84da0ada1eac15d03e2019407643d3802e064a1e1c06104510efe06f847f03d10ef61088268831f11a40c743bb84a214621dac63906ad0ece1a88320839f0cd40e7416d82da11ec0f3406d8666081c03682b6875f052c20d43a785c22c9a136c31504d90e6e2b8857509550e561498c4a87070cd41ad436b8222332218bc59d0bb50b3e26c8be8859b08dc630418d8aca06320b5c4cb02d50af61fb8ce6853b11f4681427b865a32d2131c021164909861998cc68247071c091423b838e172211cc1c90b5902660e48098840b06743054203865e343a0fac34902dd00be01784b883a30cdc65541cf88d232ba02cc05909b900a626480288397011462e41c1808a2f020cdc3571742343a0c7c35b03be026c09f418d8526054424c416f88f232b20b5c37308d6104a0aac4730915044606086188203030c67440f988de122a075c47b02ce079a074c48b01ab2f542d340cf8742111a052c565199d02860f7848c80eb05e41a882d080db0c54183820704cd014e19982f5040e32c4663404d86220c14296826a809711ac0ef4049814a075a01ec061011900c619e8285049a0d4c18182bd04fd00a601e8263043900962628520803f017c09281a70325001603280f28007012400180630f1e1012001c01f119a000c00289d513b20f3c3e1893a800b000c030805d0052001450e8273129d001602e893b004a000c01480610f1e27940e581d1039a014c20e804d01020014080867b019e03440258a7b04aa0eb459084b10061014e1c988d0809b10740408716805301740aa40038f1e2794014800300a601344e4405380ba24ea026c0610d4d009601289e08097072c0e88263019d00c6018806c8093007c4664029822a1fd2012c50713ca14e42a2801f004a00a435f8a51076900a6361863e804b279429c8545003e0094030806711850096012878911ad009631f805d0da5007e4f2831708be007c01480250096014c02681fb09d2151402483630d463344294840d0b0a154a026c9e5003e14e4026405384f61294503404d93ca00a4012804b009a272407482750d1a0e5450e404d954a0e441ca8a8b094a2ae2025c9c90052007c4f283650e52012c03a80028097007c63b89e5003e14e401289e50cf603a435b89d907360f444a5402593ca007c2a2804d13aa028435f836500521ca4012804f00962502012c36500521ca44e481d1039e028400e81f900a6007c4f2869f0a720092050c01f13ca0d94014872900ea2722012c0eb0142072c0e88a0b15160094392807704aa170c06b8bad18f502860e581d10142095406b83ad04ea27c450c80250c7a31e2050c27513e21c9450c405380522724026800300a6005454b872900d2234a029c003002a272401489e5003e014c394807580d214e43694053800601344e4801f13ca14e45528275143a019c1e1404d8052007c4f2804d0042014c03a86e3123901d60268025137e2794014804d004e072c0e88263031e035a029c025004e072c0e884a50a6227ec1de80a0809b014401489e50396074406a804d00ea12941de87f50222035c07a825504c6080c392805280eb013406a837b139200a400f8075053a279407c81fb013e073c0e881cd00ce2fec00e80f506c60ecc02880770b8219142e18bad03822ae445e8a7b1642136c63c84bd06fe0e841ea862c81f3) (q (ReplayFast.packedGroup 6 0x9d456842d987161e2202bc5a500ae09d4268853715a1083e38d864501e208f411a85a506260c644e6820f05a210ac26c82d906fe26ba16cc273085a268449c82d9137a0b045e989a904ea189c4dc42d985b226a42708275084212a44dc442d89b216941bfc057183209d4538871714e9083e11a84910cfe2eb41bf84d109b2083c385437f8e36273407885a30e4a10ac11082bb0e920dfc278842d0af10dfe32280f104ea088415d85a306fe15e427589ea86ff1694210837f0f1d1d2611e89cf0e3603c403d89ee885708d44e2420f86320c4c11a823d07160b4c1b280370b4a168c227845d03f21c442558a1b099a083c51b802f12ee007c0d381250856310a392c72507161d223c7c717154d1d2611a89d700b62712392c235047a1c943a489c48f1308f46368365048216942d181f909da337c2554749939e0b044f7472989da14da392c235047a0c6418982d310c91c6e120867d0922278a38bc4eb0a6d1c462d285a303f20d8c26784aa8e17135c26c8a1e8de32b140438ab08dcf27144e6827312791b8e5138a4b04e6256236bc4b1095e2a4236ac4ad0d0d05560aa81ef0bad1b4e1a0847517b51b1e06f83e90d01107e02f8035083d0b961728bd28d8b1b1c36482dd0d891b460108c368d33013c03b44e189c22fd2100c2590401111e2238b788a371a6466e40d588e6035227dc46708290d1e0b2834703cd0d5616e83548947342c383431b85ea128a0b8c13b02e10c2e1a684fa831b0cd40c640038636000c28d830b04d518ae1a4862a8d7b057c3fc44df80b6137a0ebc32903ad1a8e23986bd0915131e35184c715e20e6457b46cf887e2ec215ac2f70569075e29c81d6852b04e414a40eb868203aa23fc34117c9037606e847e8d8713d42554375807e0dda136c26d06e91a9635186a48d8311cc5ed46bf86522f6a352caf10d4a2bda34cc6990d65035606a848c8d7b332c33546b783de0bea358c343062d069603981a4876707341d9419b865e066a353c32903ad1a8e3518b6707222daa352c38f15e51a8e1cb839d16c51a8664183c4852b0ffc14a458b99c6311463a4413970a0a72136c04504d903a623980e8820f041c20942b78b160ada121c1f9048502fe05f801c852b0a54632469f87da21da34dc2850d8109fe01d827e848707ec12144c796d22db41cb8af481af003406b4105898e0dca07fc03504fe024207dc329064e1e5a07bc10501f62c0407b8aec81f703ec07f8ae28cbf018c01b808e820b2c2457c810515c9079e23a8cf503cd09b6199803f008609b2083c1071602040c5764107820e042457144139656104c573450b8a16197a34cc62f0919197e32f87ee8d2b09dc1398b528a170a24285468d80ca01740dd404b8186012a345c28505121c42340c475068233ea055c021020602aa33ac67503d119e61a589228cc30cfc14e87ce8cbf0a1c38f4647889604a2321c475068233da2dec3270e5d0f4e00783d28a170a1438d424985e2022c28582488abb15742de464184062e8414e463f8116047231ec34306821f9a31dc441029206fa316c28f0bf109261128248857b11a415e461d8ff61fdc16e87fe87c70f8c42c4575818e05040ec4009801215d22fbc47d01c217da1e1c2f9037901ae11483c300d606d230bc0db1a11180623581410c01184e33c81f48c231594660460b82fe01740de441d866e1072303c4831839180e02082648c0303240ed45ff82f206e22fec5170cc116ae2b785730a4915462788550843f16ac2b4821e8bf7093414382828bf3093419585ca896b0a3c16f84b48bef14d41ec43218a1e0c822fac9cb0c49168617c85218a220922008c017002203b2023c371008d0e9e1a783a68a3f0d0c2d04519865214821f1c2dd10e50826171853904f50226104808904950bfe28c851e851b07e40fd8244843f0bfc146821e87b30e841f183d88be708240658268845b05a411645ef852e0b52273c43b18390a0627384aa843f0b4c10f8280845b0d242b586a103e901d66848179045a01d22f4c34f077d176e261821a83ab0cb409a81d48baf0cf41ab416d868e05b22e6c3f7182117262f281d48b87011462f45c180ba03b22dec561095516de15980410561034e007800701a516b61a786d48af715ec01b82ae874f0d5c5c283a68b530cf41a945a1876a16a22cfc5f3059115ee157855f0431061e0c381830039118e23384628aeb001c076429d864e0d62012c025107e0a7445645718aaa04ac677418b86a2062a0a8c56508d205422b1c55f192e0aba2afc2af099a0aca2a9c4d909f90a0e1a680e10a6a11f41f183a105050ece14983b282a30544231454f88fa2e32231c43b170d097e231825e845b08b416a453387c614ca29ccba106ad14ce070810a8a6311f465945198d161a0228ac32902620752284c2890ffd13160988cee892b0d3c24084c519c1124e21f8434880b0ccc0a680c703b10c8628484aa806700cc046422d89e6019c11642a5854a0c82118c12b037500960128888845f0184117406d84960914030823080630bd410f84a2804b01b4199825500620a6c3bf86e70dd20a24408820705ea1444251824b00c20094170840510e500965a78b55096608042ff8601177e1a2c34a867f09fa124c24a84d109aa134c28e8559176a2d745ac8b5716b615c4012418b8aee062c16a44b582ca) (ReplayFast.packedGroup 6 0x19fc33e8bad0c8a048c0b0853f07ea102c1d0847718d5048626685a30ace10040568ba50245042604c8a91021206640d0819f150225f44d284110c09042604c8a91072e135c02881090c9619242e3868500f2098c5f48023122e2a244be82ad0051042604c8a91072e014408489a51502048448b84910d0a171403c802312fa0ab46294121872e308c131410980b22a042be8a948133274c017823301320e5c26b805106c2009c0918161080630d433e86850c8a171429f820f00ee31244e789cd033e040c07e88b3074211dc257859b0c5217542e985b90c9a19ac3298427076e12241ec854d0a261b942d74099895e0e5c619402f938a015c467840f005e03c433e8099072e10ba04cc02f01e219f43048bad081e0904084812101320d9c5588235073e2f3a090c121013302642d182a9099a159c2008a81024712c41ce8c248243154c25683b91589042601780f10cfa18342e2840f09b209042c8810909fa013c25684af00ca296c56d839f0da219ec49641098482164401780f10cfa103c04cc4d9024100be2078241005e0e7c1ce839705ea0262083ca4904e609d408340998212290404c8a48821309cc13a8107013229e42168a8c813302640e0410795762a6431389548133011418e830d0839019625684af15b60ee455f402f881e0904017809900ca198a04cc027047d00be207810704f2019401789ec80cb013c120840f020e273434285c50da219f4322827504e6136411082bb151a253448b809b013230644d28065085a29e427080ed084203d40d48077004625f204cca8d0b4a1c5c54a402f809e09042078107139a09e434285c50da219fc5d686890d061b5c138827309b208841a281f705b6166c1af802702c230940178403041e1a640e3810905120a1c04c849b052215342ab851d02460e942d9816304760f2a091c239076e0c0c32883310bda074a04cc241081e041c4e682790d0a1714013867f175a013c10786d7184a100c017816106be1b44349827104e6136411081f705b6125c1d182390c42156414782a71832068c2ee8099024616ca153c40f0482273416d84d9009e08841a286850b8a083c0138699051e0a2418984b50596057c0b487d91936221a11cc5e10472068c0b185b284f31b5c13c423f8962168c15484cd0ace10041b68ba504f1041e4e6840f09b2090411f827509be041c55d8109059e0aa41538add131e12bc01184ff18621a62167c04f04ea09cc4b184cf06c6136411085a508c20c7c22b844f03f213dc56f8551154e308c3688001125200a456c82cf0cfa191427081691372019427544f7809e09d413989630e2215a460c84f7137201a4275892918461b42275c04f0052026c56c8bc9059e0494342898f0b8a008c03b4107881e1244207824109b2013c110827309be1c442758521184614ec60c82bb0cfa19142708421048215b408385950dc515b62ca89ae820f015c22b831300ca065c0d4856d01ea117c083456d80ee008c2ca89888a77013c36882bb12d22b04498810900ee0004011819913260a9c0148b4d059e19f432284e1084205a44de80651795148638884eb09da09cc4a88aad1532306408489a91846019402786d100ee246c011809b1942260226fc04f04ea10bc34285c50da2137c120831d061a14ec280826b05ea070226fc4cf0ada24a2217c491081d10b62d28728883b1404252826a881f090411f89e285031c442768ad104ea293a0e4c5a50b460d9414041c7838e072445b81f70b690b0e2d28461063e115c2278a9514f20d942a8407d8d0e01f2120c0570a4108f65118a1b077228ba11aca9d15022b1c2768710841f0e746434191885215e202dc4b10b75015e11a823d00ae083c0c8805b070e160418c831305a2168c22b845d0e1610c416c857909d629ac54e8393144e1bc436a864f133e081613a89b882431b5c27e405b8322083c02b823d046a0904385805b024208145328a1f135229e42168bf6840b0e3c4e9412188ae117421c8037061a0c642678c8306ee2fac200840f0566087420e812114ea28ec4de8993040a2b82090c30d06320acc385831305a20b0c50b89a114ca25e453982c7084a048426f8843025e1e92161c42f1336287c4bb8a37058610941508842885f0b0421789bb12da26a425782a10a9a183c5e9442f885e10945558205130110be160886e8483064422b845d048210cc60b42418322083c02b823d046a09044ed89cf13de26544e2839909aa2fdc4e980f117d619f44f684af09f909060c8823508ae0c4c120815d01de1b9a216c0f109621aaa120c23502261b9a0c8c191070a06441c58365047a08d412085a50b4607e42cc84cd095613b4215ca27149609d45634191846a08f402b820f032210b4388845708ba10ac2b9842e885700dc2168c830c46103c215442d93a60dfe1c789d6832300dc189831906fe0b4c00f805b035e188c0c8842b085a12a62548393073229e2254ca99071e29f2216c4570626044c0f8442b806e0c741868319099e0ddc5f582b3197a087202dc70b05b2275c1c98a2714d62b2c378805b0daa01ea1bfc58113bd0b6654e838f1501083e12089e280af090410782d900ae2a8216cc20f04821c6c07882351456293c322805b17a6138413a82bb0e9210842548ad080af090411a823d041e293c38d80f114da28ac02b89b305b2))))) (q (q (q (ReplayFast.packedGroup 6 0xbc55084a905b20114049811504d50116030805f1352287c02e895108ae0c4c18c807f03660194532402f800200542e180370bb6009c02e806113a60e3c527895d04e628aa00ac02700ba008c02280150b4a168c0fc8051095200bc54c89511542130c03584aa805f009c011804500a212a400a85a50b4607e401784c300af141c255405180020c3418c81cb0b62320c04380930296014452581b300b101460138061008a0d9c00081cb0e2216c4043809300ae01e4641805d00be016c0284079944e06cc03c4051812624e44aa839312b2278c0d98585087a138c028405b80ae0004013804503961c442d8808701260d9c189805d00c2115c02f8319079e26b41eb8abb09c6278c032805a80af00040118027008a072c38885b1010e024c02e8a9912a2015c550806b89c601aa043c31d061a32f2035c3d1154d01160118001063a0c340228093022a275c035838f13a6072c043826a80d7008c013805d00c200544eb85a50b4607e40358a2b1286130c25584e307ae28ca035c5a50b4607e4035895d128e130c25584e304ea258a035c9d70b4a168c0fc89e3098612ac27183d713d50116013805d00c2008c0228951143e09cc5224057804e017c01189a900c2287c02e895100fe000422b83130632019453281b300ad01960f982db057e0b4438e80df0f89011601381990536017c0308045071e016c16d807900ca0c3418c89af00d6269203cc30d0632289c50d806b83620162032c2bf05c9016e186831900ae06cc0d88a6100b32fac15940578046113c22e82d914d6320c04a8702808b009c02e845700be0184011800108ba01144f184e509c610e417b805714ae0f5c4a3405780a226e41eb893880a3015c4a1894900a225a202bc05704ee28ca02bc3d714e22b7c028c4250d790116013807f002a00042d285a303f212ac26182130a16293a013c0370046000418e830d0122009c1b184a10432086c022872d04d6014416c854515850146048830d063201642c689e306fe0d8c4e94045861a0c6402784a900b21634550802f950a0e3455a4027800200dc0478091063a11841868319004e015c0228051005e170a022c461063a000401b808f004e015c00b809100460c3418c81f9009e2fb40d980450162158c10a4045800200dc048802308c20c74047802700ae013c0d98bed071212a42d285a3061a0c4c18c81f9013a01142c5855f0956016c4e9838d13ad016e55a8a491446138c13a8aba80af1cb4089809c804f000401b8091011e008c2d2831d0b460c3418c845d03f2007401380510e5a044c02280ff025206b40b9857b0abe09ac255806b010e0b645618a4b12b2138c34a4051800200dc0488023089e117402785c3014a320a027ca81153a0e34558404580020c74186821504361324135402787122fb40944023808a274c01180510002197c18e830d004d00be5f58058804f072c65e85b0804701140178027150a00bc0fc84cf00460a045154027808a0e7c02b836500021694230831f08ae113c0fc80270396133c2e187110b62320c12a80230aa20a6c26884ed075a1004027805b158e2b7c2068add0a9a156c34880f118320e144dc405b8e22134427e85b1075a00040e582550cfe19f434480f1094e0dec083845706ca07e422785a508c20c7c267855107722d345628c19070a26d2027c23d1466144c17f8672804f0004540805b1522009c50d8bab00de30f415d8bd7084210a45468a9509a61a72013c4d9009e13f433e80f104420aec1c28027134a0b1c54a405b86ca0dec2d285a303f213342c8802309560b0c5308a1b09a201f202bc04500ae2a042c486d680af00042e18c830aca0192028c045005e000447588dd0b86320c02884af0aca23ca028c1f9008a2374267845706ca113c2d28461063e154447b802f11d6320c200871109a200042e1829b11d21034479854d0ab61a4c62b404586ca16942d181f9008a0e7402b8023095613b402d806900c6231c02888d480b701141ce81f900ae008c1cc805b0b4616941b284ab09da01de47888d504ea236202dc1f90b4616941b284ab09da13440118001063a118418c845d006e197c048821908560e245f681b302520074058809d0226305c51189ad130a29a421085d880b32fb40d982b280af01141ce849d0572319c037806311aa231c216805184fa23c2022c9e3005f07e426181c8804f168c2788190800300bc610800113ad008e2d285a306ca1b0a000c0570002233a010c4ef0b4a14da000c001005e08dc4f14001872e1244022802f004e1c442798227044a16942d184cf06c62fc44e6839709ae19f4322853f08421a142e28001079a27aa000c05100ee0084011805902be01e400081990326016c0928501130901e607a80fd013224144ef85010356261202cc079126201644804079815601642808ac080ef01e403b81990342067c07a810301fa016c04c80ab8a0226b204cc3d3032603b4092893480b723f45e58900808b00bc01385a50b46133c1b18bf1008a08cc51e8a71079a29a428084a5122602ac5374027872e014401782330132016c51e8a6114e604841068207015a009c33f8685175a17140b08077075a03d408180fd12262ffc4a4405b81320e5c26b859b0212009c0b188c100b6068409141638962009c09082ad0cce009c1cb84d70b3606844588123815a) (ReplayFast.packedGroup 6 0x8200ec00d003900660ec81db060a11240ae4013864a086a006c1fd003207e400680f10d96072436f400d8d9607ec006801303f20824288808c80370d345c540198d761b2c106800d0036080417a81530db6083c0fc86cb03f614441238b11161a2c3c58c84b309b213f433f8bbf191e09cc57d8b07021e006212cc3350095095e5ef8b8516e5012645080490f8105660f681eb08920562122c2690487170c1e2424186522f6211fc4ad094d08f62698672840b0bc410241a9890606a211dc527077508e623c862a820b04141364237869a153a052c441014908d617b8610815b02b42454233858a19aa117c0c50a5103c619b80f0845316b413b8ce0844f0ca4223421b86861b020f7c32d0091072610481c883a707bc0e98b028393072417a82008393086c0e486d90db6089c17786dd067e0a3c2eb8631050a09344e385f4844f07e45938b1f04b20a342a18b3283a7074c57e825915fd088619485390a29086e19283270d99086631b82158c5e068206ec47501b9084e356830a841f04bc35c420d8d96082617c8200831f0be40c7408d811a091a102c18118550806288828c83ef172c1d841f3865a082200cc013003203b20f7c1d31646095c59641d384ba096c58e41c98d721b6c17186de838f009439141bf867e0a1432041b186820a2421180dc835f11dc1f3837d07b506b61f7848e82cf059c0f341ab850a2f9a0a7c5e9029e0682086c5d1021906a61ff81850865069e17b81b8834714d418b40fd81fa18c20c7c08b037d06261a180e8830f15dc0c084928077026c01d813e82c307c40acc30503bd05260b9817d016504fe0b08b88825b058431d411582c209fa06bc16108a102c60b0855c80fb05840c3407b82c209ba03bc1610b5501860b0818e80bf0584292405782c20e6a02ac161031101460b08148806f058409f403382c202c2013c16106d5008e0b08bf880430584255401d82c2007200ac9df0b0200cc01181c7002a00844ef84f900020c34189831905a6091401b89c5004e01745f682af12de27044e7812d13dd009e26c8001004e189c03b839f14d22c8456084b300f900de01089c5038e0004010801509f2091418c831305a6000418e830d139e27344f782c10a82151c13381148067071c00a802113be16240d88581138a273c49e89ef09b20154343807a80470144010c01509f2071c00080210496008c22c84ef006e202429a89ea8047005427c81c700020084125803708ae0c4c18c805700ce07cc0d14021806e071c00a89df184213e4189831900c200cc02f802101ae3004011403380c200dc00a8c2109f2008406b803313ae27ac1e689da81af06ac4e6405f80c206bc0458056806f00040e389df0b1200dc00a805f1842035a02fc01513be16240d885810a82151c02f84fd0cfe2efc00089cd138208044f340d793ae0e4c4ed405f89aa134c56f4057988a0b541144037806e2702028c1c70002005427c8245100d013e31c803985ba175a01bc9cf053e27b200ac9e3002a164c2d181c7006e161c00085a5063a0c3401c804f097e099c525800114d6280c0d687eb053e2b22027c5a30b4a00e42bf803700020c7418683130632013c0fd82d30a86099c02b869b00a1015e3628a3c809f05842d185a500ad00e60b08243064100de000830d063200da00ac9e3038e00041868319002a00de2c382b0802b071c4f180150b26017c2c3830d089e117401b84c10072306c1bc8419034e02340258c08806f058418685a3006e00042d2831d08c2113c2a185490a1a144428382670782013c20f84ab03520d6c00c80d6802b071c2c9857f0029049617083a6806f164c14d8587039200d4186844f08ba15fc01b805f034e0494604808d02b2012c60d8414806f0a6c00ac16108ba115c219866906320c4c16a830d0002169418e85a30a7a150c2a4850d0a22141c133822f0956005401b8a44802b0c6418982d5002a1b1450b41c98002074c4fc8a11054225ca027c8150d9a072402741d393220a7c1518978835300040d489f5121e097452941c78b2a277a0d9c5f90c6506c600084b3095e28420d5c1ab13d6278c5e38904835b096456241a9800206b40d48a08835b096412b8924835700044e041a984b6242200ac115002a081208ac7ed04ea045201bc037149104560008a0d04b22b62019c1150065068e40481930f8d06861f4835c817f0c5418482ae8167058405980be833f058405d868e833304ac5bc419386162e045dd419185160a720b1c3e917b5058637486e10dd6052e1a18112824731043364121864a0b8c1ab41138a6a1a8a084c643181609dc351410788e6040e24380ff8cd603f6354830a81e30304132406b88e601aa011c02313ad037e04585a080f301e413d40cf867e0d62017c3f5005d02b60f783568157122432e827a81330d440bc8c74812b159422083ae811f11ac672408787222bba03cc65d091d01ae1f6848c80cb11cc66e405b88e2122a02cc5ed019d014612186c8808b110420d4037879a295a00ac2c713dd000600a8001100d00be1d08c46804727ac1eb893c802b00bc00a80010b86320c01b869713bd005600a802313ae233c1c889d2806f0c34227831908ba15942cb8418805f278c011801513ae0e5c467402791c223941cb8a98802b008c000831d061a00dc01380150bb608542e1821b0992)) (q (ReplayFast.packedGroup 6 0x19421d83f70906073400a807908ce082423283ab07aa0c14188808d0c0e01541b880cb0c06105a046c43b0ae60232086c4730a3500261f4806500120b0424786770c72342c21f831300270a2410d801300e30ca43cf400980120fcc29683ad04aa00ee5a485490a822d1c5a5823f0d1219fc11e400985820194004843f02ae342c58a85890b2a2d1459882a106ba342c18b400980ca00ec68381a507fe036c032817b0012056c24786770c720c840dd8071051204320d2c17b090608320aac37916e903260a480c881571f6c43f80a187da094a03cc3f70876343405580a10e6a1d0437b87430e120fac03c40a1867e0694239874b04160ca40aa81f30dea1be416e83eb01420d5a0aac6f30e660b840aa420b8e0a1bb438382e3064a05520d2c6ff0e1e07cc39d40ab87ee10ec686820b063e0b442398879069a1234335866f0d52177c2d385690c0e057c0d287730156212a0d2c79b0f461d6c16f81a485a31dd442680790f59082e19f834f08e6082c1f7848d0cee18e41c6832905a10e363af81210f3d082e5ce82d107da1ebc3bb884f0512082a1a7c33f069e0d741c6835706521f021c6c6370c5e123a190c2db05f70a2417d4245819617cc122403b82ae2c5c5a083ef0075021e190838d071e021a1c6cb3f073a2baa190cb3516760e5c57440c990f6224c06487b4826b214c3da8135112904be19080b9003900b6016870d0df604bc39b42bf96a20afc5b042c7963610d45b782c718422d421c4c0e30c850dee1f0874c86cf09ac134804100450c0e23a8cfa82d7081c5bf406580ca1d640b580650bd60dec1b38302870b1d343a583eb06dd0c0e239874d0e321ce43a583eb0606004c0fc866a830f061c102cc2104090d9e1bd834308e605ac03285eb0e9a1d2c1818677031218e42b481a906cd0dfe035826a86f701943a2436f87e62d020b5c0650eb201940b5836b83261c620b5c5eb02a205ac032836b07e60dba1b5c36b00ca17ac0a8818b02d60fcc1b6436f8ea21d343a5836907d62d921b6c43f0dfa1d443a6874b0e7e0da41f582e10b2a2d7a0c5c2eb03150dae03285eb03471d0c1a683e103450d9e37e81210e710d861b082bc86cb112c634436387c21a021b0cccd09310d7e297852700410c86190801c856f0d0c09042a58e4e1c7c390853507ca1ac2086c10d091d05ae19b816b0209000600082a484cb099418a82b7017d0d76198877105ba1db2189c33f0f020484189434f87de0fb4449433185c20b8c42342098a2e08ea046c3f7011a08241b784fa8643008c602431f87de1a7a167c44d013900e6192803882eb05fc0ba406b816a0b3a032c0650d8e223403286c700ca0d3c2f583bf170619ac035887c80cb019418f81490fd10c7e16081491a161e0443a81a105c20c7614486b6863311c417080ac862f1dac239848b0cee18e4189c28916e62112172c2e301590b46144821a858305244464215840e071a032c5eb05ca01943ec87df07da0a243f4821b064a1f4a032c2d103520b042b4881300ca0854359430d87ee119c052430387d6121a0bac17500390bfe1f0874e837305d409b81b885cb10140a182950c3202d400e817f034f10fc0d342d9869a0aea169c0b5013a113409941a9887e0b2c683817b092606a460880690896007404d8132858322342f582c110f90b4621f82cb1a0e05ec24182f9097206f43058137003a026c099844b08620e1c219425388ea16fc06e4127802e049c12942cf818e0072027c325009d022628882f901110b2e19b857483c30d0c19e887080e701cc0f042c5849e01f2161c2c311510336066852885871d540a488aa827f0a2c09f42c18bee195418542bb8a6a0f8465c42b386860c9c185828516f90ab61f082a98a6a1ac2153c341050a104c5dd429f8cba3362148c46701660dc4282428d840e14aa104c5730ade0082064c33f041102de05b80c900390a060ee83051a0909be0ee8ce9060e0c1405d80af04dd08a604780c308d6180409b8228803300646838141026e099a13fc3e5091909f629a851e84f30cdc661401982f634146838019061e0c14073835b0c8e0452138c17b087e050c0d3418587fe061409e8b8e82fb05cc0be811484df05c4133807b03d5056613381588453077c182826703d605840bb822900f5099e073826684db342412d826781ca007212ec14503ba180412e426385160d0426e829c84bb33a418380b702e201ec00e8305088213a40f541c984b60d4423481eb03e2060c22a81150392091a12dc0e719fd091e01b8bdc845311540e4420f80a200741b88416841b304421885730571082e19482e3187e09ea0c5c2930315082614485188403120c66241fd8416143c12541c7838e1c7c0a4880283f700943ab41f786861674126832703ed07e65c186a9045107be32e81ee80db081c03641c9822a30b404e419f80fa05720a9c1791a1206d407280e700a105261a683e9034504fe193821a82670cdc0ef403b807604cc3ae81350ef104ce09781330f6100ee3ce876902622142006c00d007504b60068148822b00340cf40b3801a02ca087c00d027d03c6006812c81af003408a40b1801a035a046c00d016101f6006807c80f7003403d4077801a01da030c00d00c1017e006805e80af003402b4055801a0152028c00d00a100de0068036806700340194021801a) (q (ReplayFast.packedGroup 6 0x73c409810f114d020607f820901020b8c42d408181fe017c1f6831d091d017e018820901fe00b4040805f115611bc24586770c720cfc09e82e1026504f607b8824826711bc0e380ac81d70c9c192881c80bf03ac3ac83370182017c00fc40503a20764224813d04ce007a075c33f066222ac23780ad064a216a040c031041203fc0168081115611bc24586770c7202fe07b8840816303dc3e84081866e02c4237848b0cd619b45c1865901d602fc04081cf0ea61c9c087c29305ce081c157857104c1020604087cd0047030419b84050266076412d844f027a008c1d940bf816211bc245866b170603ac33b8639017e043c39d40bf817e043e19f8120817f030419b87d502660764224810e81631d54238833f02d2215c407808181820b9c1038b9f017e093c05880810446335a0b4c205024100c610487c1041203fc0168031115611bc245866d0bca08240d2403182d606ac455846f091619ac30d833f041a0bf419487a70f1a0b840b480310591083624586770c720cfc1ab81e185c221d20d5c33103c211bc245866d0bca083419e81ab0f4d083624586770c72048405683290f4107860f0820c82d705ac455846f05260cfc3e0848b0cda1794199832916f202b409582db055e081c409416b82d61f04237848b0cda179413d885a82d7215c3de816b04f5083642b81f30f79082e162839484130ab407f420599b618da02fc05f0fd1007e0f6801f022d060e1a881f103d611240c141db87c2040a0c1c25b0392060c08a8665022e00d40ed410f86a2096c0f8815d01ca043c0c1803506ce151c08f40ff911a03fc016888681ff03fc07c41678696059a100c6311706136a091c32908ea0d0424580ad0246079a0e3c327108106ae13d8846834f036c16c41a5840621020d1c3e904a506761a6859d0c5906161a6811282ff0c2c3ac416b88e20a7a014c0290a95058618587e880bf1e041a3887480670b5416b8315052e0a64112822300be00ca0adc47119b1048e0ce812281730fa405c403d804600f2000c2ab0001033e00382c2805b033c01683e51121055619487b6829f0fa417f414d865202b2076c2e101d904be1f0887c819f0f8401640c985c60c9428f409d83262282016c0c90552032404e802d0fd10326064809d19e608cc24640c9813a33cc246866b0d520c2c3ed40a781ee1f3a004c34b001102760538471091a19ac354809c814f0364064814d019e0cfc05380ab025d033e053833f019d053606c80c9000e0cfc05580cf025f11c41568cd90cee18e4090885a8193032419f8471055a336433b86390f820484194835705c2041642d818b10e903261568780814f0cfc23882ad19b219c433b85cf0c72029c09080f70e622074144818b019103de19f80f6814f1bfc053876681ef0a1414e40ed8652175a06cc1071119029e05382870a65033e68584830156033a02ac05502b9033e3b7876b0f020b74192828f05760c2c06d86af0d6a07b430f863902be32ec5f340cb864e06aa055c483030a02ac05d80af04ce01540f640ab89060614065815900aa099c0554033806609aa065c335029a0762064c76716e6209205cc3e10e8502ae0f88311059e058204ec30b1141024e07d8021103501b62c18595086901ae58f81c1165d019618a81290045014e05f8b9e807b0074035809c8077093c1694021865a1eaa004c0e30605001e01d8009000e008410a82b4800f00ec0108009087e00f40038747032602e438a4007807a002401d843f05ee00840c38053000e0192029c57f00da071a01ec021019200840a480ab007605ec004818b00420fa421f82f701ee0fcc5b28b1b007a0afc163822b0afe01b201dc093001200ec01080530193068c3a34093801200ec010809300a714b42b28052812700ec1f4843b06dd00ee010803b0e89019607780e1161500ee032852d075a0024010825501260fbc01d858900a7014c0e34093829221ea032c3e900ca002407b83f301922d0459b859316860e741c78aed167a024c610831a807b218442f836910b9008606780d9004214b400480cf09060a9421b816b0622117a010c021019e002421d80f707e61d641b6818b06d5008600480cb007a033c05c82f7052a0084077812f02fe06f404182a4817314b417b8295066605ec68381a70c16051c00e80b906cd03661b58758807b002406780cb0a5a0a9417a8207063614442f9803d0495032e0678384800f05ec21a8365182200841fe852d052a001c24e838106f204bc07680b90979001e17b82b9000e036418784b680430ccc10880cb028e0992003c52d00422edc11d80070a82055207bc37309960412068c2190025033e06781a10cee18e41948012819f01940a487c080270a24067400980121d140048079002502361fb843b1a1901e61f2874a8027004c016c0e30d01004e03280090e72004c238848d0cda19dc2f2863916f209ec01c812b005a01e4377871305e2223a016c43b087e00b203cc0390bca075403c83f71a1a1cfa03cc02d0e7a05ec1028c2880271c143808471091a19dc31c8039094500261f480650012023421f807900261b1c3f4408d84aa0dbc1d6852d007700ec5a0407985a2053c3ec400f88760234303400980120fdc24181cd00ca10ec03c817b034a30441008573070e2edc007800702b60fcc06880f682b7119c104808c80f3) (ReplayFast.packedGroup 6 0x2e4423680d70092001c41d8885050a0cfc35f822707ca04d202fc04901ae070c00f808100fa017c442407d803e01f405382dd0209029e2398d050676053203ec1c3107621b414289cb00f9020600f81c30102221405388268103070c04088a310d2018441c4081810203ec082c2b3104103ee0fa8b7b0071020641d80f70c621aa404040d780921ee43c982b30f510126024801f03aa1794336805a80931eac02487c081a30a14067c2dd02d102fe3c880cf0f2902c60bc81ab037a01d4042829704d902a614b826680bf017c10940a791020624430405f904e067443040078536007c02f80a7000e11bc24586770c7203dc3ec40a780be0a6c00f87ce813b0f8441a409999fa1e8a040c86b03ea229a032c0f907ea101a018c29b006100de2e4866c806300dc1c48031003e1d8a01bc7730063001c00f8167017e00dc03281cf01f219b433b85e50c7200c429687cb01321e12032c0bf006e03e433686770bca18e401885eb0fc214543c24031814e02fa016c47517760f942df402b88e60f940814007803e019400382c3110e00b43f1803100560204146880c810303ec41e824d050a1eec05481ff0a562032015c031022220f401882f70222034419f824d064e0a14437847501c60f840aa802a806300c43be402d80ca2274003c065003e020404e80d7005a02c4003828d055a1f32058c0b1014d020604e80810fb1027604e87de81d30d2c0848c0b050a20da032c05f003e1f8c00f8065022604ac0a887d908e2122c33685e516f21e12032c01f00c902c631886a902c101963ec810501d20fc4238848b0cd619dc354863900ca02c2082c259020904a61f8806481630c2c05841058fb2001c34586610c6e18bc02d40e9867e001c345878508e2090206bc0e306c500ce06283f1034a0be4288808b01be01346278119185e15dc0c0872b060e00ca068c293066a050c30c817d0365033e0d38d0680cf019c67f40cd890e19ac35481f510c5007e00f81851119031e2b28000817709e40e882cb026e11340ac40418116010429580bb0b4233b42888c2f005102d61f880c519da0692057c0e701ca05c4028829104cd007e00f814b10b50196062852d0d4208ba029c35105263424174817900ea096c0b7404985661e5a00fc0b50092007c029828d1025014e03280af00a60ab43db405388e60c2c35686b30bca18bc5bc86a7091a04ac04f805301230f844054065818a0ccc2968064803f02d40248091018e033401b801f0ec103362f587c0818f024405a833f06521e0406388a70aca000418c8874818f145411085e505c219b408280f91155024605a8049012200dc156877a8123031429683f1086e04a408d811f01ce024205dc3f10c7d025617b8095056a11045c9808b039502d602480c7016a02be5cd8619017602bc06b40c7809202d419a804b006e031c01b82b30f0102d607d80b4818f1d941568766816b02d40a58840816b0a1419f847117b1026622286a6809301240e48738809302d4066804905ee033c19f875901d215a42b580990e7d02d6066804905ee02d406880ce816b050c30c8383018e02d4224807b03da17040da40d1851211bc19f814904821f02024c04901a20a1439740d1867e16f41ac86310d5205fa024c04910360342024c0cd0292071c144833f03a6012413882c308de2f62024c0fb002618cc2f2804883a7314407d80d08227159423140cd819a1bf40a48780819b033419f81130eb103360e48037034219dc31c801301ee0ca40a4884110261f0410380cc8393052442d41b781fa032a0d2c3f1018a14b4121822e824f022c0bc81b5026e0504136404185de0d440e6808b172205e42958457036a0104136821d093e049a0cfc3f1018633b204bc0970b3104b6233820e816704b409d80b282e730340d2415d82e617ba09cc351033d04a605e83bc80cb09a413582110622093c03d815d03d6114c073813900c9035e03d844b089205740f6830f01ce099c06b8128836706d4045857a83130cac126818882770a5c09d83fa831b02cc0c641ab81162e520d2c1c1042e0f220c6c3c5078e0dc41d5801c831314d411c417780a206da0b7c0e5011604e40da416b86a201d20a9c08b05da054a0acc0c104ce05640bb803c82d30d0c309414782f610fc0de41398272051c00e41559706079209ec15f0461014e10382f300a504ce12682851a010156241805482470d0c2f185e503f212ea02cc05903a9045608a81de821f32440e940a98152097c101401f8156007a03ec33f05ba0a3c0d980ca80c30a1416e828f03ed015e1da8cdc806f00c4450805700c200c40168037066a227407c81890cda19dc2b586590c72219c0c6889b1016043c0914037806200dc07c86770c720adc42a406180ae00c401687b7113a055407c86770c7205bc33685e504f61454030886710aa01f4091c0f7106901f600085651135018609187de80af00c443e4037805a00c444e402384b607240728061048e00dc18380bb022a01f41fd401f866e0304011801e80030ccc0e6835105d60a4c66a85b70562094425b800100ae082a07fc471040902fe0b387d8810311d41198cd880bf038c33c4031806203fc02f83ed091e19dc31c8209017d00c607f805f041200c41f6848f0cee18e40f082fa806300c419b805f005a03d416183ed091e19b432c82090102)))) (q (q (ReplayFast.packedGroup 6 0x2ddc5bc847f02be04ac16d81bb011600b4403402b800e00ac1998039197a0c5411a81288073001c14d801f051a012c3ec402b800e02d40158039025e036201cc03908e2017a01cc01f0072022c01f8471091a0f940ad88908073007c013804f00b619b433b85e50c72075401c886a809f001c00f8027088211c402783dd091a19b401f85e50332063a027c11d023e039407380bd00f605da01fc6770c7200e43fe402b807e00ac68480db009d00ae3eb802b0fb5012e3e682ad0f9100fe238805f004e0bc46848179091619b42f28b79025606d40458085015205aa007c00f027a079a013c007007e009c060811f022e0f7406d804b06960c0a027c88d05b221f2025c04b000e00fc05d87d88097001c01f80bb01820cdc0258027023e0f7408b80db0d021f7c16c87e8808b3084043403f800e1e2c045828d01be022417c81fd0a2202d46108377010e1eca01bc467031900be1928074801b33b4006863e80530b3404b400f88ea00dc2454007805e20a4003804f005e003c3ec80a10e89001e01780450052017401f88830052011402e803f087e013c017800710f20fac1b48b411672151c0e0810e80bb00a4017805d11060514220818f10010176027802f001e001c3ec884b110e03e43358b8302da218c178805d06d221e202ec0f90cda19641fa800700ca102415082a300d5013e017804510f900be03c805d005e011441a80a10e5d00be03e802f087e017403c882f08ea0fac246866b17062ddc0af80610fe500be03c883d005201e402e807d000e06541a08475005e0514220806c805f20bc1f58007032a00bc027883a805f11d4017884080fb01e4022883480f301e407f80f680f3011400787df064e03a201fc145057a2f7401f836080eb0cf41aa406d83ce02b40af8c54805f16740e2802f01f1017e3ef81db0fd1011602f81a1008a01b43a2405f808a01b4007866b17061f6406e8744808b01d40228007032a017c23a81b080eb0114036872e808b0114131804500da0a141a0829d0c6e18bc03c848e808b01b403e804480db00a4036819f100101b6014804b0612023c09b860101860404235800f00da0d0403a80db06060f7408f807f19a603ca03acc05003a01fc08b406d801e00a40cf87ca80c3022c1e1405d80ba017e00787ce80bb003c23887dd01ee18dc317827e8037006c6764045801e1c62014c029008a0146016887880530114014404f8d021b4c13b86b08093064c4494045808a064c01682a710610116007804508e2052c02887d0808b003c3c182b30f0d00a600787d8803714ac28880288033119c23283ab0259003e00c804500360b0c241817b183e0a04007805f07d215a42bb810d01aa0d2404c881e801f006c0078045058600640a78281009211c403687988093006c02282c300320a040498cfd0f81003e00c804500360b0c0bd81cd08ce0fdc241800f0a460ea42fe4045808a013c0308081003e00640a2801b0882012402e80fb10450116030804f008a0fa400c814508820124237813f0199011604080610032006c210844119d2034c0ee8305028a0fcc5dc807508a607c404d8c1517fe03c401f82f9008a163c263872080eb11040a28469181e105c2b08374809f020400c8061028a11bc00d8007013a207403a882b088212340248677009e209204ec06100320204049801b19d2077404f832308de053c446828b091a2f6c338833d0b9e042c06d8d0910e9024e00d87588103006412e806080eb1cc41f6883680db001c3988837103a07bc246406180be0fa402f8061000e024c237848d0cee18e4009882880c3017c1f4805f00c211bc051813f0f55018623780a30f81017e02f801b0e5d017e00d874500360acc3ac4051867e01b200dc0190882011c00d88230036017c00c8441008e0acc431401b803601d402880611052020400f82dd014e20f2040c01904de02fa030c07500a211cc00f83490032110404081c300c2067435685a70ad217344434081803209bc3d58051003e0b740db40519082223400c8051003e006c19e82dd0336228203ac01b00be01d4237809c80eb017c0fa86ad0b3a0064137801f051e0d1419585f901a2070c3d5405f9082006400d8051111a06fc450405184de1f02023c2f100bd006e00380190036119c5c88d0904b605e40a9845501ca02cc09d8173003a01440428046803708a400c8441003e0fc40408075111a221c00d886280eb0cfc03a88ab0f7621bc41e806183860182040cd051a0e0c3c057407580ea03ec159882280eb11bc3e0884100db0a14120401b90521eac0e181888033006403a801b02920dec083405d88e602e4066404985e217fa00dc019009211ac00d8d071a0a004418281df016e0174034817b00da051a00dc07500320b0c0a4874508e6001c1a181950102001c0ca801f08e61cbc142824d0a6a033c00d86170e7d01d600c888d08e20cfc3ac800701d6020200cc0d70092006444380d7009201d42388229016211c4114888d03ea1acc317812f090d035e02480d708e208a4420809d813a040a06bc04900ea007c00c80d710de0b7406580fd1155035e03a801f08e208a406b80b190ce0f8405840d7850a0c9416e80cf0196081445040b1820621d203acb9104b60d441788449024e01d4183829702290206144816280fb086407b405f86a202c2024c18500be) (ReplayFast.packedGroup 5 0xc424403b80061dfa01bc003111500ae240834105c205940928bdf05fa167a00bc329187e145200ac0031159003600680188013002406f400d8006003400a88590f7e22b444f88a5064a005c3f2812303a9005e00180b50672204405a83f100810056001800d10b21efc4568003115222941fa859d038611e402c400d80060054220889f07e200344084015875a000c22088110006225c04580610a5614446538014801b063c00680608023000c4448005058610fc01b8d071a0a0044182801708d6077c05b802b0c15005e00b80330006227c2fd88ac806f005c00187e5000618f400180368073000c3f2403789b62e0c3188191107d00ce001883e802f005c015c2f9003b000c4084017800a0b0c015801700ee34141888d0700220cdc21f860b06fd005e00282c3005615dc165843f01de00ec2c18003000a0b0c0ba81b9037a0074041861d002d00ae00282c3035203bc0018005058606a4165803b02ea124c21f836519f20cdc1ad802b00c606f417c82db030e005e00f85090032000c00b40318006225a016c00307c5005e00b87e48057050409b803c802f000c42c88730402005a012c00300490016002801b004f000c0fd401b80062162002c003003e006c00c8289115a00ac41f824d005a11ac07082370ad215ac439835102f20bc400282d502ba019c013402d8006007c00c8289115a00ac41f85fb113d00ae00184790b3a17ac5d9889f114a0fd42fb82830742194c18085d2803f000c3ab401b8006006419287570fca11ec0d8401980062222009c3f1018a14b4026811b048a039402a40078aaa1312001c185000500160bc85028007000c002801f08e2223419f801a80071e04002801f000622341928759002618dc31781ad1131001600c80030062001c3e98005005611cc00387d90a6a0322002c007000a0062015c7e9000f064c003401b864a0b92003c019069611d40018031111a1e0442d832505c6001a00cc01b02921fa40d18018804f0c1c05b81de80371c6400cc02d0e95005e19285a8802b16c4352400f9772329c03481ea801318fc617801a800f038c33a40058ec6000e01580510056000c0028129000d001601f80088007001c001800f061a00ca001c02b03c612140078007018a000c01c83dd009211041a08475004e0054025808b0232036c0f485f10bca2de409581bb0d1a00140cb80170492006401b83f906bd012e1ee800f000e119c062852d034a2f3422d80a480930d04013832908ea0b6c33a8cf103ad003e01584410682009c194804901160be40074049812200e201fc3e507c2012201cc44108ea009c246866b0cda19dc5c185e50c72)) (q (ReplayFast.packedGroup 4 0x64008803b05c6000c00f801d05de004a008c0270082006c01b8027003e00440258009005e07542f2863306b20062005c3511a1604e4005803500860d9c08f85450886003c0104005800a0b0a017c289003100b63548615043e1892015cd090305004607a8010805306bc018402586fa00c2010c6a500610026004807100790026192802080070024001803b003a009417c8019005a004e1448b268013007c001803b003a0024295828d0a22037c17c808b012a004c03784f50d9e063c0de838b0051004e0188c83010d002600f800300760074295851101be022c00483f10b62011401840038006006400f802700360c9402482e1067a0a2407083530c6a173c0398030800700ac01c8015009200641708003007e11e42b5822d05fa013a001c04900320b8419e805500ae0164055801b051e14d418586af0d6a18e401780cb0066004c001803107be187c1d082c904e614c202cc47d00920064170804b065209f202bc56909060b8419e815f00ae012c11084e70081015e23e80ab00360c9413e405588fa0cf466e86b50c7203b402580ab0242006a015c0190092059400a84810056125413a8256806f0cfc1a6803680a3167400a404f8686015a026c47d0265000e001889e8097000c3df4049800621ca020c003114900fe00188a8807b) (q (ReplayFast.packedGroup 3 0x6a003c0f50032000404682c306a2003c0128289165100160008441008e009c04680050012007c01782c3006e005400c853501c200a432b863906b10006008801f002e0004685805301760032000c011003e00640208017001600ec02585150bce196c009818b0002001c01f40138022007c00b800b009600ec00c80410262006c0ab82e300260072008c0f50021005e00f80330042012c1978041049a00540288019050a006402581c3069a0d44685847d0a6a00ac01d8515002e178c16d802c8057014c0064021802a00ac00c80db0099002e01580e504b6030419b81d104f21124005401385de2c4a008c0270036) (ReplayFast.packedGroup 1 0x803903260052000c0030032000401982b3002900060028001000e007c01d8023009600dc063801903e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19035 : (runProg 6 (evenMask 217) (s19035,get4 s19035 0) p19035).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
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
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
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
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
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
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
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
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  intro h16 h20 h23 h39 h44 h46 h62 h80 h87 h88 h100 h103 h120 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have u96 := (R u128 (R u124 (R u120 Z3308 120) 124) 128)
  have good : Claims4 f s19035 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R (R Z5371 u20 20) u62 62) u96 96) u126 126),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z905 u20 20),(R Z6374 u44 44),(R Z905 u20 20),(R Z905 u20 20)⟩,Z2136,Z3493⟩,⟨⟨Z173,(R Z5732 u96 96),Z173,Z173⟩,⟨(R u23 Z1170 23),(R Z6544 u44 44),(R u23 Z1170 23),(R u23 Z1170 23)⟩,(R u45 Z2398 45),Z3795⟩,⟨⟨Z363,Z6040,Z363,Z363⟩,⟨(R u29 Z1480 29),(R (R Z6938 u16 16) u80 80),(R u29 Z1480 29),(R u29 Z1480 29)⟩,(R (R Z2652 u20 20) u60 60),Z4751⟩,⟨⟨Z548,Z6200,Z548,Z548⟩,Z1811,(R u128 (R u124 Z3084 124) 128),(R (R (R Z5056 u62 62) u126 126) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5447,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z960 u20 20),Z6418,(R Z960 u20 20),(R Z960 u20 20)⟩,Z2189,Z3578⟩,⟨⟨Z256,(R (R (R Z5816 u62 62) u126 126) u127 127),Z256,Z256⟩,⟨Z1323,Z6580,Z1323,Z1323⟩,(R u113 Z2509 113),Z3861⟩,⟨⟨(R u1 Z408 1),Z6078,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1499 93),(R (R Z7403 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R (R Z2760 u56 56) u62 62),(R (R Z4789 u20 20) u100 100)⟩,⟨⟨Z579,Z6252,Z579,Z579⟩,(R u45 (R u39 Z1873 39) 45),(R u45 (R u29 Z3125 29) 45),(R Z5126 u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5508 u62 62) u126 126) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1031,(R Z6456 u88 88),Z1031,Z1031⟩,(R u124 Z2284 124),Z3639⟩,⟨⟨Z287,Z5942,Z287,Z287⟩,⟨Z1369,Z6624,Z1369,Z1369⟩,(R u113 Z2551 113),(R Z4254 u20 20)⟩,⟨⟨Z496,Z6118,Z496,Z496⟩,⟨(R u29 Z1556 29),(R (R (R Z7461 u16 16) u44 44) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u128 (R u120 Z2874 120) 128),(R (R Z4849 u96 96) u100 100)⟩,⟨⟨Z618,(R (R Z6296 u16 16) u80 80),Z618,Z618⟩,Z1971,Z3351,(R (R (R Z5192 u62 62) u126 126) u127 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5656 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1119,Z6496,Z1119,Z1119⟩,(R u109 Z2325 109),Z3735⟩,⟨⟨(R u39 (R u23 Z310 23) 39),Z5996,(R u39 (R u23 Z310 23) 39),(R u39 (R u23 Z310 23) 39)⟩,⟨Z1419,Z6704,Z1419,Z1419⟩,(R u49 Z2591 49),(R (R (R Z4548 u62 62) u96 96) u126 126)⟩,⟨⟨Z513,Z6154,Z513,Z513⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7705 u44 44),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u124 Z2986 124),(R Z4920 u127 127)⟩,⟨⟨Z722,(R (R Z6326 u16 16) u80 80),Z722,Z722⟩,(R u39 Z2032 39),Z3437,(R (R Z5296 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5381 u20 20) u100 100) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z921,Z6384,Z921,Z921⟩,(R (R Z2158 u44 44) u46 46),Z3500⟩,⟨⟨Z181,(R (R (R (R Z5745 u62 62) u96 96) u112 112) u126 126),Z181,Z181⟩,⟨(R u23 Z1209 23),Z6552,(R u23 Z1209 23),(R u23 Z1209 23)⟩,(R (R (R Z2457 u16 16) u44 44) u46 46),Z3811⟩,⟨⟨Z372,Z6048,Z372,Z372⟩,⟨(R u93 Z1486 93),(R (R Z7074 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u120 Z2661 120),(R Z4757 u96 96)⟩,⟨⟨Z556,(R Z6208 u44 44),Z556,Z556⟩,(R Z1815 u100 100),(R u128 (R u124 Z3090 124) 128),(R (R Z5078 u20 20) u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5462 u62 62) u96 96) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z983 u87 87),Z6426,(R Z983 u87 87),(R Z983 u87 87)⟩,Z2223,Z3595⟩,⟨⟨Z267,(R (R (R Z5855 u62 62) u112 112) u126 126),Z267,Z267⟩,⟨Z1348,Z6590,Z1348,Z1348⟩,(R u113 Z2515 113),Z3880⟩,⟨⟨Z455,Z6088,Z455,Z455⟩,⟨(R u29 Z1503 29),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u120 Z2772 120),Z4800⟩,⟨⟨Z594,Z6260,Z594,Z594⟩,(R u109 Z1905 109),(R Z3235 u64 64),(R Z5141 u96 96)⟩⟩,⟨⟨⟨Z88,(R (R Z5603 u96 96) u112 112),Z88,Z88⟩,⟨(R Z1040 u88 88),(R Z6464 u88 88),(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u109 Z2313 109),Z3649⟩,⟨⟨Z291,Z5962,Z291,Z291⟩,⟨Z1381,(R Z6644 u44 44),Z1381,Z1381⟩,(R u113 Z2555 113),(R (R Z4270 u20 20) u96 96)⟩,⟨⟨Z500,Z6128,Z500,Z500⟩,⟨(R u29 Z1566 29),(R (R (R Z7469 u16 16) u44 44) u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u128 (R u120 Z2883 120) 128),(R Z4859 u100 100)⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,Z1975,Z3361,(R Z5199 u20 20)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5687,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1144 u88 88),Z6504,(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u109 Z2362 109),Z3756⟩,⟨⟨(R Z347 u87 87),(R Z6004 u44 44),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1442,(R (R Z6783 u16 16) u80 80),Z1442,Z1442⟩,(R u113 Z2605 113),(R (R (R Z4704 u62 62) u112 112) u126 126)⟩,⟨⟨Z522,Z6164,Z522,Z522⟩,⟨Z1723,(R Z7769 u44 44),Z1723,Z1723⟩,Z2999,(R Z4981 u100 100)⟩,⟨⟨(R Z748 u16 16),(R (R Z6334 u16 16) u80 80),(R Z748 u16 16),(R Z748 u16 16)⟩,(R u39 Z2039 39),Z3455,(R (R (R Z5312 u62 62) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z5410 u20 20) u62 62) u112 112) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z926,Z6392,Z926,Z926⟩,Z2178,Z3527⟩,⟨⟨(R Z191 u100 100),(R (R (R Z5759 u62 62) u100 100) u126 126),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u29 Z1267 29),Z6560,(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R u49 Z2490 49),Z3842⟩,⟨⟨Z383,Z6058,Z383,Z383⟩,⟨(R u93 Z1490 93),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u124 (R u120 Z2672 120) 124),Z4769⟩,⟨⟨Z561,Z6224,Z561,Z561⟩,Z1822,(R u124 Z3094 124),Z5093⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5472 u100 100) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z988 u87 87),Z6434,(R Z988 u87 87),(R Z988 u87 87)⟩,Z2237,Z3614⟩,⟨⟨Z276,Z5886,Z276,Z276⟩,⟨Z1355,(R Z6604 u44 44),Z1355,Z1355⟩,(R u49 Z2525 49),Z3884⟩,⟨⟨Z472,Z6096,Z472,Z472⟩,⟨(R Z1526 u62 62),(R (R Z7436 u16 16) u80 80),(R Z1526 u62 62),(R Z1526 u62 62)⟩,(R Z2785 u126 126),(R Z4812 u127 127)⟩,⟨⟨Z606,Z6270,Z606,Z606⟩,Z1937,Z3319,(R Z5150 u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5610 u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1077 93),(R Z6474 u88 88),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u109 Z2317 109),Z3679⟩,⟨⟨Z295,Z5974,Z295,Z295⟩,⟨Z1407,Z6660,Z1407,Z1407⟩,Z2575,(R Z4330 u100 100)⟩,⟨⟨Z504,Z6136,Z504,Z504⟩,⟨(R u93 Z1591 93),(R Z7605 u44 44),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2933 113),(R (R Z4887 u62 62) u126 126)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z6310 u16 16) u80 80),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u39 Z1987 39),Z3399,(R Z5221 u127 127)⟩⟩,⟨⟨⟨Z141,(R Z5697 u127 127),Z141,Z141⟩,⟨(R u23 Z1149 23),Z6520,(R u23 Z1149 23),(R u23 Z1149 23)⟩,(R u45 (R u39 Z2384 39) 45),Z3761⟩,⟨⟨(R (R Z351 u87 87) u103 103),Z6016,(R (R Z351 u87 87) u103 103),(R (R Z351 u87 87) u103 103)⟩,⟨(R u124 Z1449 124),(R Z6841 u44 44),(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u113 Z2615 113),Z4736⟩,⟨⟨Z539,Z6178,Z539,Z539⟩,Z1756,(R u124 Z3029 124),(R Z5001 u127 127)⟩,⟨⟨(R Z774 u80 80),Z6350,(R Z774 u80 80),(R Z774 u80 80)⟩,(R u120 Z2072 120),Z3462,(R Z5318 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5436,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z932,Z6410,Z932,Z932⟩,Z2185,Z3543⟩,⟨⟨Z218,(R (R (R (R Z5788 u62 62) u100 100) u126 126) u127 127),Z218,Z218⟩,⟨(R u93 Z1293 93),Z6572,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u49 Z2503 49),Z3850⟩,⟨⟨(R Z402 u88 88),Z6066,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u93 Z1495 93),(R (R Z7196 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,Z2731,(R (R Z4782 u62 62) u126 126)⟩,⟨⟨Z565,Z6242,Z565,Z565⟩,Z1830,(R u124 Z3102 124),(R Z5101 u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5488,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,Z6442,Z1023,Z1023⟩,Z2241,Z3619⟩,⟨⟨Z283,(R Z5907 u88 88),Z283,Z283⟩,⟨Z1359,Z6614,Z1359,Z1359⟩,(R u49 Z2530 49),(R (R Z4114 u62 62) u126 126)⟩,⟨⟨Z488,Z6108,Z488,Z488⟩,⟨(R (R Z1552 u96 96) u126 126),(R (R (R Z7446 u16 16) u44 44) u80 80),(R (R Z1552 u96 96) u126 126),(R (R Z1552 u96 96) u126 126)⟩,(R u120 Z2867 120),(R (R Z4836 u62 62) u126 126)⟩,⟨⟨(R Z614 u80 80),Z6280,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1962,Z3333,(R Z5177 u127 127)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z5645 u62 62) u112 112) u126 126),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1108,(R Z6482 u88 88),Z1108,Z1108⟩,(R u109 Z2321 109),Z3708⟩,⟨⟨Z299,(R Z5984 u88 88),Z299,Z299⟩,⟨Z1411,Z6676,Z1411,Z1411⟩,(R u49 Z2579 49),(R (R Z4362 u62 62) u126 126)⟩,⟨⟨Z509,(R Z6144 u44 44),Z509,Z509⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z7639 u88 88),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R (R Z2968 u60 60) u62 62),(R (R (R Z4903 u62 62) u126 126) u127 127)⟩,⟨⟨(R Z718 u80 80),(R (R Z6318 u16 16) u80 80),(R Z718 u80 80),(R Z718 u80 80)⟩,(R u39 Z2001 39),Z3427,(R (R (R Z5266 u62 62) u96 96) u126 126)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (R (R Z5715 u62 62) u96 96) u100 100) u126 126),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u23 Z1160 23),Z6536,(R u23 Z1160 23),(R u23 Z1160 23)⟩,(R u45 Z2394 45),Z3765⟩,⟨⟨Z356,Z6030,Z356,Z356⟩,⟨(R u124 Z1459 124),(R (R Z6886 u16 16) u80 80),(R u124 Z1459 124),(R u124 Z1459 124)⟩,Z2628,Z4742⟩,⟨⟨Z544,Z6192,Z544,Z544⟩,(R Z1762 u100 100),(R Z3051 u127 127),(R Z5014 u100 100)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6360,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u109 Z2115 109),Z3467,(R Z5357 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z5372 u20 20) u96 96) u127 127),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z906 u20 20),(R Z6376 u44 44),(R Z906 u20 20),(R Z906 u20 20)⟩,Z2144,Z3495⟩,⟨⟨Z175,(R (R (R Z5736 u62 62) u96 96) u126 126),Z175,Z175⟩,⟨(R u23 Z1172 23),Z6546,(R u23 Z1172 23),(R u23 Z1172 23)⟩,(R u109 Z2421 109),Z3797⟩,⟨⟨Z365,(R (R Z6042 u16 16) u80 80),Z365,Z365⟩,⟨(R u29 Z1483 29),(R (R Z6941 u16 16) u80 80),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R (R (R Z2653 u20 20) u56 56) u60 60),Z4753⟩,⟨⟨Z550,Z6202,Z550,Z550⟩,(R (R Z1812 u100 100) u103 103),(R u128 (R u124 Z3085 124) 128),Z5058⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5452 u62 62) u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z970,Z6420,Z970,Z970⟩,Z2204,Z3581⟩,⟨⟨Z261,(R Z5842 u127 127),Z261,Z261⟩,⟨Z1327,Z6582,Z1327,Z1327⟩,(R u113 Z2510 113),Z3866⟩,⟨⟨Z429,Z6082,Z429,Z429⟩,⟨Z1500,(R (R Z7406 u16 16) u80 80),Z1500,Z1500⟩,(R u120 Z2763 120),(R (R Z4794 u20 20) u112 112)⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z6254,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,(R u45 Z1879 45),(R u109 (R u93 Z3150 93) 109),(R Z5127 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5592,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1036 u88 88),(R Z6458 u88 88),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R (R Z2290 u100 100) u112 112),Z3641⟩,⟨⟨Z288,Z5954,Z288,Z288⟩,⟨Z1370,(R Z6632 u44 44),Z1370,Z1370⟩,(R u113 Z2552 113),(R Z4256 u20 20)⟩,⟨⟨Z497,Z6120,Z497,Z497⟩,⟨(R u29 Z1557 29),(R (R Z7462 u16 16) u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u128 (R u120 Z2877 120) 128),(R Z4850 u96 96)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z6298 u16 16) u80 80),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,Z1972,Z3352,(R Z5193 u20 20)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5661 u62 62) u96 96) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1140,Z6498,Z1140,Z1140⟩,(R u109 Z2326 109),Z3737⟩,⟨⟨(R u39 (R u23 Z320 23) 39),Z5998,(R u39 (R u23 Z320 23) 39),(R u39 (R u23 Z320 23) 39)⟩,⟨Z1425,(R (R Z6716 u16 16) u80 80),Z1425,Z1425⟩,(R u113 Z2602 113),(R Z4556 u100 100)⟩,⟨⟨Z515,Z6156,Z515,Z515⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7734 u44 44),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u124 Z2987 124),(R (R Z4935 u62 62) u126 126)⟩,⟨⟨Z724,(R (R Z6328 u16 16) u80 80),Z724,Z724⟩,(R u39 Z2034 39),Z3451,(R (R Z5301 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5388 u20 20) u62 62) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z922,Z6386,Z922,Z922⟩,(R (R Z2159 u44 44) u46 46),Z3503⟩,⟨⟨Z184,(R (R (R Z5746 u96 96) u112 112) u127 127),Z184,Z184⟩,⟨Z1215,Z6554,Z1215,Z1215⟩,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3813⟩,⟨⟨(R Z377 u16 16),Z6050,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u93 Z1487 93),(R (R (R Z7075 u16 16) u44 44) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u124 Z2663 124),(R Z4758 u100 100)⟩,⟨⟨Z557,Z6210,Z557,Z557⟩,(R Z1817 u103 103),(R u128 (R u124 Z3091 124) 128),(R (R (R Z5086 u20 20) u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5463 u96 96) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z984 u87 87),Z6428,(R Z984 u87 87),(R Z984 u87 87)⟩,Z2224,Z3596⟩,⟨⟨Z268,(R (R (R Z5862 u62 62) u126 126) u127 127),Z268,Z268⟩,⟨Z1350,Z6592,Z1350,Z1350⟩,(R u113 Z2521 113),Z3881⟩,⟨⟨Z459,Z6090,Z459,Z459⟩,⟨(R u29 Z1505 29),(R (R (R Z7426 u16 16) u80 80) u88 88),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u120 Z2773 120),(R Z4803 u100 100)⟩,⟨⟨Z595,Z6262,Z595,Z595⟩,(R u109 Z1906 109),Z3237,(R (R (R Z5146 u62 62) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z5606 u62 62) u96 96) u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1041 u88 88),(R (R Z6468 u44 44) u88 88),(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u109 Z2314 109),Z3651⟩,⟨⟨Z292,Z5966,Z292,Z292⟩,⟨Z1383,(R Z6648 u44 44),Z1383,Z1383⟩,(R u113 Z2556 113),(R (R (R Z4306 u20 20) u62 62) u126 126)⟩,⟨⟨Z501,Z6130,Z501,Z501⟩,⟨(R u29 (R u23 Z1567 23) 29),(R (R (R Z7470 u16 16) u44 44) u80 80),(R u29 (R u23 Z1567 23) 29),(R u29 (R u23 Z1567 23) 29)⟩,(R u120 (R Z2889 u88 88) 120),(R (R (R Z4866 u62 62) u100 100) u126 126)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z6303 u16 16) u80 80) u88 88),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,Z1976,Z3368,(R (R (R Z5206 u20 20) u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5691 u62 62) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1145 u88 88),(R Z6508 u44 44),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u109 Z2364 109),Z3758⟩,⟨⟨(R Z348 u103 103),Z6008,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u124 Z1443 124),(R (R Z6784 u16 16) u80 80),(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u113 Z2612 113),(R (R (R Z4732 u62 62) u126 126) u127 127)⟩,⟨⟨Z528,Z6170,Z528,Z528⟩,⟨Z1735,(R Z7776 u44 44),Z1735,Z1735⟩,Z3018,(R (R Z4989 u62 62) u126 126)⟩,⟨⟨(R Z771 u80 80),(R (R Z6336 u16 16) u80 80),(R Z771 u80 80),(R Z771 u80 80)⟩,Z2041,Z3456,(R Z5314 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R (R Z5417 u20 20) u62 62) u126 126) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z927,Z6394,Z927,Z927⟩,Z2182,Z3531⟩,⟨⟨(R Z192 u100 100),(R (R Z5760 u100 100) u127 127),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u93 Z1281 93),Z6562,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u49 Z2495 49),Z3843⟩,⟨⟨Z386,Z6060,Z386,Z386⟩,⟨(R u93 Z1492 93),(R (R Z7191 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2682 49),Z4772⟩,⟨⟨Z562,Z6228,Z562,Z562⟩,Z1824,(R u128 (R u124 Z3095 124) 128),Z5095⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5474,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1017,Z6436,Z1017,Z1017⟩,Z2238,Z3615⟩,⟨⟨Z277,(R (R Z5894 u16 16) u80 80),Z277,Z277⟩,⟨Z1356,Z6606,Z1356,Z1356⟩,(R u49 Z2526 49),Z3885⟩,⟨⟨Z475,Z6102,Z475,Z475⟩,⟨(R u93 Z1531 93),(R (R Z7439 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2787,Z4826⟩,⟨⟨Z611,Z6272,Z611,Z611⟩,Z1940,Z3320,(R (R (R Z5155 u62 62) u100 100) u126 126)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5616 u100 100) u127 127),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1091 u87 87),(R Z6476 u88 88),(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R u109 Z2318 109),Z3682⟩,⟨⟨Z296,Z5978,Z296,Z296⟩,⟨Z1408,Z6662,Z1408,Z1408⟩,(R u49 Z2576 49),(R Z4332 u100 100)⟩,⟨⟨Z506,Z6138,Z506,Z506⟩,⟨(R Z1627 u16 16),(R Z7614 u44 44),(R Z1627 u16 16),(R Z1627 u16 16)⟩,Z2942,(R Z4888 u127 127)⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R (R Z6312 u16 16) u80 80),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,(R u39 Z1989 39),Z3401,(R (R Z5245 u62 62) u126 126)⟩⟩,⟨⟨⟨Z159,(R (R (R Z5700 u62 62) u112 112) u126 126),Z159,Z159⟩,⟨(R u23 Z1154 23),Z6524,(R u23 Z1154 23),(R u23 Z1154 23)⟩,(R u45 Z2385 45),Z3762⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z6020,(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨Z1453,(R Z6849 u44 44),Z1453,Z1453⟩,(R u113 Z2616 113),Z4738⟩,⟨⟨Z541,Z6180,Z541,Z541⟩,(R Z1759 u100 100),(R u124 Z3033 124),(R (R (R Z5010 u62 62) u96 96) u126 126)⟩,⟨⟨Z776,(R Z6354 u88 88),Z776,Z776⟩,(R (R (R Z2078 u100 100) u103 103) u112 112),Z3463,(R (R (R Z5325 u20 20) u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5441 u62 62) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z933,Z6412,Z933,Z933⟩,Z2186,Z3572⟩,⟨⟨(R u65 Z221 65),(R (R Z5800 u62 62) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1307,(R Z6574 u44 44),Z1307,Z1307⟩,(R u49 Z2505 49),Z3854⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z6068,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u93 Z1496 93),(R Z7370 u44 44),(R u93 Z1496 93),(R u93 Z1496 93)⟩,Z2734,(R Z4784 u20 20)⟩,⟨⟨Z567,Z6244,Z567,Z567⟩,Z1831,Z3105,(R Z5116 u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5493 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1025,Z6444,Z1025,Z1025⟩,(R u124 Z2271 124),Z3620⟩,⟨⟨Z284,Z5915,Z284,Z284⟩,⟨Z1360,Z6616,Z1360,Z1360⟩,(R u49 Z2531 49),(R (R Z4182 u62 62) u126 126)⟩,⟨⟨Z489,(R (R Z6110 u16 16) u80 80),Z489,Z489⟩,⟨Z1553,(R (R Z7447 u16 16) u80 80),Z1553,Z1553⟩,(R u120 Z2869 120),(R Z4837 u127 127)⟩,⟨⟨Z615,Z6284,Z615,Z615⟩,Z1963,Z3335,(R (R Z5181 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5652 u62 62) u126 126) u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1111,(R Z6484 u88 88),Z1111,Z1111⟩,(R u109 Z2322 109),Z3710⟩,⟨⟨Z300,Z5990,Z300,Z300⟩,⟨Z1413,Z6680,Z1413,Z1413⟩,(R u49 Z2587 49),(R (R Z4462 u62 62) u126 126)⟩,⟨⟨Z510,Z6146,Z510,Z510⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z7640 u88 88),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,(R Z2970 u60 60),(R Z4910 u96 96)⟩,⟨⟨(R Z719 u80 80),(R (R Z6320 u16 16) u80 80),(R Z719 u80 80),(R Z719 u80 80)⟩,(R u39 Z2002 39),Z3430,(R (R Z5267 u96 96) u127 127)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R Z5716 u96 96) u100 100) u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u23 Z1165 23),Z6538,(R u23 Z1165 23),(R u23 Z1165 23)⟩,(R u45 Z2395 45),Z3767⟩,⟨⟨Z357,Z6034,Z357,Z357⟩,⟨(R u29 Z1468 29),(R (R Z6902 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R (R Z2649 u56 56) u60 60),Z4744⟩,⟨⟨Z545,Z6194,Z545,Z545⟩,Z1765,(R u128 (R u124 Z3079 124) 128),(R (R Z5027 u62 62) u126 126)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6362,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u109 Z2116 109),Z3488,(R (R Z5358 u20 20) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5373 u20 20) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z907 u20 20),Z6378,(R Z907 u20 20),(R Z907 u20 20)⟩,Z2156,Z3496⟩,⟨⟨Z178,(R (R Z5737 u96 96) u127 127),Z178,Z178⟩,⟨(R u23 Z1203 23),Z6548,(R u23 Z1203 23),(R u23 Z1203 23)⟩,(R (R (R Z2433 u103 103) u112 112) u127 127),Z3799⟩,⟨⟨Z366,(R (R Z6044 u16 16) u80 80),Z366,Z366⟩,⟨(R u93 Z1484 93),Z6951,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R (R (R Z2654 u20 20) u56 56) u60 60),Z4755⟩,⟨⟨Z551,Z6204,Z551,Z551⟩,(R (R Z1813 u100 100) u103 103),(R u124 Z3086 124),(R (R Z5071 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5453 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z971,(R Z6422 u44 44),Z971,Z971⟩,Z2209,Z3589⟩,⟨⟨Z262,(R (R (R Z5845 u62 62) u112 112) u126 126),Z262,Z262⟩,⟨Z1341,Z6586,Z1341,Z1341⟩,(R u113 Z2513 113),Z3868⟩,⟨⟨(R u65 Z434 65),Z6084,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1501 29),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u120 Z2764 120),(R (R (R Z4797 u20 20) u62 62) u126 126)⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z6256,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,(R u45 Z1880 45),(R u109 (R u93 Z3151 93) 109),Z5132⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5596 u62 62) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1037 u88 88),(R Z6460 u88 88),(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R u45 Z2304 45),Z3642⟩,⟨⟨Z289,Z5958,Z289,Z289⟩,⟨Z1374,(R Z6636 u44 44),Z1374,Z1374⟩,(R u113 Z2553 113),(R Z4262 u20 20)⟩,⟨⟨Z498,(R Z6122 u88 88),Z498,Z498⟩,⟨(R u29 (R u23 Z1564 23) 29),(R (R Z7465 u16 16) u80 80),(R u29 (R u23 Z1564 23) 29),(R u29 (R u23 Z1564 23) 29)⟩,(R u120 Z2878 120),(R (R (R Z4857 u62 62) u96 96) u126 126)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z6300 u16 16) u80 80),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z1973,Z3357,(R Z5196 u20 20)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z5670 u62 62) u100 100) u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1142 u88 88),Z6500,(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u109 Z2328 109),Z3738⟩,⟨⟨Z328,Z6000,Z328,Z328⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z6733 u16 16) u80 80),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,(R u113 Z2603 113),(R (R (R Z4701 u62 62) u112 112) u126 126)⟩,⟨⟨Z518,Z6158,Z518,Z518⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7741 u44 44),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u124 Z2988 124),Z4957⟩,⟨⟨(R Z745 u16 16),(R (R Z6330 u16 16) u80 80),(R Z745 u16 16),(R Z745 u16 16)⟩,(R u39 Z2035 39),Z3452,(R (R (R Z5305 u62 62) u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5406 u20 20) u62 62) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z923,Z6388,Z923,Z923⟩,Z2176,Z3505⟩,⟨⟨(R Z189 u100 100),(R (R (R (R Z5752 u62 62) u96 96) u126 126) u127 127),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1254,Z6556,Z1254,Z1254⟩,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3823⟩,⟨⟨(R Z378 u16 16),(R Z6054 u88 88),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u93 Z1488 93),(R (R Z7188 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u124 (R u120 Z2665 120) 124),Z4761⟩,⟨⟨Z559,Z6218,Z559,Z559⟩,Z1819,(R u124 Z3092 124),(R (R Z5087 u20 20) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5464 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z985 u87 87),Z6430,(R Z985 u87 87),(R Z985 u87 87)⟩,Z2235,Z3602⟩,⟨⟨Z270,(R (R (R (R Z5868 u62 62) u112 112) u126 126) u127 127),Z270,Z270⟩,⟨Z1353,Z6596,Z1353,Z1353⟩,(R u49 Z2523 49),Z3882⟩,⟨⟨Z460,Z6092,Z460,Z460⟩,⟨(R u29 Z1506 29),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u120 Z2776 120),Z4804⟩,⟨⟨Z599,Z6264,Z599,Z599⟩,Z1924,Z3317,(R (R Z5147 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5607 u96 96) u127 127),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 (R u23 Z1044 23) 29),(R Z6470 u88 88),(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,(R u109 Z2315 109),Z3671⟩,⟨⟨Z293,(R (R Z5970 u16 16) u80 80),Z293,Z293⟩,⟨Z1394,Z6654,Z1394,Z1394⟩,(R u113 Z2557 113),Z4318⟩,⟨⟨Z502,Z6132,Z502,Z502⟩,⟨(R u29 (R u23 Z1568 23) 29),(R (R Z7481 u16 16) u80 80),(R u29 (R u23 Z1568 23) 29),(R u29 (R u23 Z1568 23) 29)⟩,(R u49 Z2895 49),(R (R Z4874 u62 62) u126 126)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u39 Z1983 39),Z3375,(R (R Z5207 u20 20) u127 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5692 u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1146,Z6512,Z1146,Z1146⟩,Z2382,Z3759⟩,⟨⟨(R (R Z349 u87 87) u103 103),Z6010,(R (R Z349 u87 87) u103 103),(R (R Z349 u87 87) u103 103)⟩,⟨Z1447,(R (R Z6785 u16 16) u80 80),Z1447,Z1447⟩,(R u113 Z2613 113),Z4733⟩,⟨⟨Z531,Z6172,Z531,Z531⟩,⟨Z1736,(R Z7797 u44 44),Z1736,Z1736⟩,(R Z3023 u60 60),(R Z4990 u127 127)⟩,⟨⟨(R Z772 u80 80),(R (R Z6340 u16 16) u80 80),(R Z772 u80 80),(R Z772 u80 80)⟩,Z2045,Z3458,(R Z5315 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5433 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z930,(R Z6402 u88 88),Z930,Z930⟩,Z2183,Z3536⟩,⟨⟨(R Z193 u100 100),(R (R Z5773 u100 100) u127 127),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R u93 Z1286 93),Z6564,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u49 Z2496 49),Z3847⟩,⟨⟨Z392,Z6062,Z392,Z392⟩,⟨(R u93 Z1493 93),(R (R Z7194 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2708 113),(R Z4773 u96 96)⟩,⟨⟨Z563,(R (R Z6236 u16 16) u80 80),Z563,Z563⟩,Z1825,(R u128 (R u124 Z3097 124) 128),Z5096⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5479 u62 62) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1018,Z6438,Z1018,Z1018⟩,Z2239,Z3617⟩,⟨⟨Z281,Z5899,Z281,Z281⟩,⟨Z1357,Z6608,Z1357,Z1357⟩,(R u49 Z2528 49),Z3886⟩,⟨⟨Z478,Z6104,Z478,Z478⟩,⟨(R u93 Z1532 93),(R (R Z7444 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u39 (R u23 Z2807 23) 39),(R Z4827 u96 96)⟩,⟨⟨(R Z612 u80 80),Z6276,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1943,Z3325,(R (R Z5156 u100 100) u127 127)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5623 u62 62) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1095,(R Z6478 u88 88),Z1095,Z1095⟩,(R u109 Z2319 109),Z3684⟩,⟨⟨Z297,Z5980,Z297,Z297⟩,⟨Z1409,Z6666,Z1409,Z1409⟩,(R u49 Z2577 49),Z4334⟩,⟨⟨Z507,Z6140,Z507,Z507⟩,⟨(R Z1628 u64 64),(R Z7637 u88 88),(R Z1628 u64 64),(R Z1628 u64 64)⟩,Z2946,(R (R Z4892 u62 62) u126 126)⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R (R Z6314 u16 16) u80 80),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,(R u39 Z1994 39),Z3403,(R Z5246 u127 127)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z5707 u62 62) u126 126) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u23 Z1155 23),Z6528,(R u23 Z1155 23),(R u23 Z1155 23)⟩,(R u45 Z2386 45),Z3763⟩,⟨⟨Z353,Z6022,Z353,Z353⟩,⟨(R u124 Z1454 124),(R Z6856 u44 44),(R u124 Z1454 124),(R u124 Z1454 124)⟩,(R u113 Z2617 113),Z4739⟩,⟨⟨Z542,Z6182,Z542,Z542⟩,(R Z1760 u100 100),(R u124 Z3034 124),(R (R Z5011 u96 96) u127 127)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6356 u88 88),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u45 Z2084 45),Z3464,(R Z5340 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5442 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z934,Z6414,Z934,Z934⟩,Z2187,Z3574⟩,⟨⟨Z244,(R (R Z5805 u62 62) u126 126),Z244,Z244⟩,⟨Z1321,(R Z6576 u44 44),Z1321,Z1321⟩,(R u113 Z2506 113),Z3855⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z6070,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u93 Z1497 93),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R (R Z2756 u56 56) u62 62),(R Z4787 u20 20)⟩,⟨⟨Z568,(R Z6246 u88 88),Z568,Z568⟩,Z1834,(R u45 (R u29 Z3121 29) 45),(R Z5117 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5497 u62 62) u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1029,(R Z6452 u88 88),Z1029,Z1029⟩,Z2272,Z3633⟩,⟨⟨Z285,Z5923,Z285,Z285⟩,⟨Z1362,Z6618,Z1362,Z1362⟩,(R u49 Z2532 49),Z4194⟩,⟨⟨Z491,(R (R Z6112 u16 16) u80 80),Z491,Z491⟩,⟨(R u29 Z1554 29),(R (R Z7453 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u128 (R u120 Z2871 120) 128),Z4842⟩,⟨⟨(R Z616 u80 80),Z6288,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1966,Z3337,(R Z5182 u127 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5653 u96 96) u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1114,(R Z6486 u88 88),Z1114,Z1114⟩,(R u109 Z2323 109),Z3719⟩,⟨⟨(R u23 Z308 23),Z5992,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1414,Z6692,Z1414,Z1414⟩,(R u49 Z2589 49),(R (R Z4506 u62 62) u126 126)⟩,⟨⟨Z511,Z6148,Z511,Z511⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z7641 u88 88),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,(R u124 Z2975 124),(R Z4911 u100 100)⟩,⟨⟨(R Z720 u80 80),(R (R (R Z6322 u16 16) u44 44) u80 80),(R Z720 u80 80),(R Z720 u80 80)⟩,Z2030,Z3432,(R (R (R Z5275 u62 62) u100 100) u126 126)⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R (R Z5723 u62 62) u96 96) u126 126),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u23 Z1167 23),Z6540,(R u23 Z1167 23),(R u23 Z1167 23)⟩,(R u45 (R u39 Z2396 39) 45),Z3793⟩,⟨⟨Z359,Z6036,Z359,Z359⟩,⟨(R u29 Z1469 29),(R (R Z6932 u16 16) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R Z4749 u62 62) u126 126)⟩,⟨⟨Z546,Z6196,Z546,Z546⟩,(R u39 Z1770 39),(R u124 Z3081 124),(R (R Z5045 u62 62) u126 126)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6366,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u109 Z2121 109),Z3489,(R (R (R Z5361 u20 20) u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z5380 u20 20) u62 62) u100 100) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z920,Z6382,Z920,Z920⟩,(R (R Z2157 u44 44) u46 46),Z3498⟩,⟨⟨Z179,(R (R (R Z5741 u62 62) u96 96) u126 126),Z179,Z179⟩,⟨(R u23 Z1204 23),Z6550,(R u23 Z1204 23),(R u23 Z1204 23)⟩,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3800⟩,⟨⟨Z369,Z6046,Z369,Z369⟩,⟨(R u93 Z1485 93),(R (R Z7038 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u124 (R u120 Z2659 120) 124),Z4756⟩,⟨⟨Z555,(R Z6206 u44 44),Z555,Z555⟩,(R (R Z1814 u100 100) u103 103),(R u128 (R u124 Z3089 124) 128),(R Z5072 u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5457 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z972,(R Z6424 u44 44),Z972,Z972⟩,(R Z2212 u44 44),Z3591⟩,⟨⟨Z263,(R (R (R Z5852 u62 62) u126 126) u127 127),Z263,Z263⟩,⟨Z1347,Z6588,Z1347,Z1347⟩,(R u113 Z2514 113),Z3875⟩,⟨⟨(R u65 Z440 65),Z6086,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1502 29),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2770,(R (R Z4798 u20 20) u127 127)⟩,⟨⟨Z593,Z6258,Z593,Z593⟩,(R u45 (R u39 Z1886 39) 45),(R Z3234 u64 64),(R Z5137 u127 127)⟩⟩,⟨⟨⟨Z87,(R Z5597 u127 127),Z87,Z87⟩,⟨(R Z1038 u88 88),(R Z6462 u88 88),(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R (R u45 Z2312 45) u46 46),Z3644⟩,⟨⟨Z290,Z5960,Z290,Z290⟩,⟨Z1380,(R Z6640 u44 44),Z1380,Z1380⟩,(R u113 Z2554 113),(R Z4266 u20 20)⟩,⟨⟨Z499,(R Z6124 u88 88),Z499,Z499⟩,⟨(R u29 Z1565 29),(R (R (R Z7468 u16 16) u44 44) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u128 (R u120 Z2880 120) 128),(R (R Z4858 u96 96) u127 127)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R (R Z6301 u16 16) u80 80) u88 88),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,Z1974,Z3359,(R (R Z5198 u20 20) u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5678 u62 62) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1143 u88 88),Z6502,(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u109 Z2360 109),Z3741⟩,⟨⟨Z331,(R Z6002 u44 44),Z331,Z331⟩,⟨Z1441,(R (R (R Z6781 u16 16) u80 80) u88 88),Z1441,Z1441⟩,(R u113 Z2604 113),(R (R (R Z4702 u62 62) u112 112) u126 126)⟩,⟨⟨Z519,Z6162,Z519,Z519⟩,⟨Z1712,(R Z7748 u44 44),Z1712,Z1712⟩,(R Z2997 u126 126),(R Z4965 u127 127)⟩,⟨⟨(R Z747 u16 16),(R (R Z6332 u16 16) u80 80),(R Z747 u16 16),(R Z747 u16 16)⟩,(R u39 Z2037 39),Z3454,(R (R Z5306 u112 112) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5407 u20 20) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z924,Z6390,Z924,Z924⟩,Z2177,Z3506⟩,⟨⟨(R Z190 u100 100),(R Z5754 u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u29 Z1255 29),Z6558,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3830⟩,⟨⟨Z380,(R Z6056 u88 88),Z380,Z380⟩,⟨(R u93 Z1489 93),(R (R Z7189 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u120 Z2667 120),(R Z4767 u127 127)⟩,⟨⟨Z560,Z6220,Z560,Z560⟩,Z1821,(R u124 Z3093 124),Z5089⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5471 u62 62) u100 100) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z986,Z6432,Z986,Z986⟩,Z2236,Z3613⟩,⟨⟨Z275,Z5883,Z275,Z275⟩,⟨Z1354,(R Z6602 u44 44),Z1354,Z1354⟩,(R u49 Z2524 49),Z3883⟩,⟨⟨Z471,Z6094,Z471,Z471⟩,⟨(R u29 Z1508 29),(R (R Z7434 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,Z2779,(R (R Z4811 u62 62) u126 126)⟩,⟨⟨Z600,(R Z6268 u44 44),Z600,Z600⟩,Z1936,Z3318,(R Z5148 u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5608 u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1076 93),(R Z6472 u88 88),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u109 Z2316 109),Z3675⟩,⟨⟨Z294,(R (R Z5972 u16 16) u80 80),Z294,Z294⟩,⟨Z1406,Z6658,Z1406,Z1406⟩,(R u113 Z2558 113),(R Z4328 u96 96)⟩,⟨⟨Z503,Z6134,Z503,Z503⟩,⟨(R u29 Z1569 29),(R Z7501 u88 88),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2921 113),(R Z4875 u127 127)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z6308 u16 16) u80 80),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u39 Z1984 39),Z3395,(R (R Z5220 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5696 u62 62) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1147 u88 88),Z6516,(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u45 Z2383 45),Z3760⟩,⟨⟨(R (R Z350 u87 87) u103 103),Z6014,(R (R Z350 u87 87) u103 103),(R (R Z350 u87 87) u103 103)⟩,⟨(R u124 Z1448 124),(R (R Z6787 u16 16) u80 80),(R u124 Z1448 124),(R u124 Z1448 124)⟩,(R u113 Z2614 113),Z4734⟩,⟨⟨Z536,(R (R Z6176 u16 16) u80 80),Z536,Z536⟩,⟨Z1755,(R Z7801 u44 44),Z1755,Z1755⟩,(R u124 Z3028 124),(R (R Z5000 u62 62) u126 126)⟩,⟨⟨(R Z773 u80 80),(R (R Z6344 u16 16) u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,Z2048,Z3460,(R (R Z5316 u20 20) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5434,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z931,Z6408,Z931,Z931⟩,Z2184,Z3540⟩,⟨⟨(R u1 Z195 1),(R (R (R (R Z5781 u62 62) u100 100) u112 112) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1292 93),Z6570,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u49 Z2499 49),Z3849⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z6064,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1494 93),(R (R (R Z7195 u16 16) u44 44) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2719 113),(R Z4774 u100 100)⟩,⟨⟨Z564,Z6238,Z564,Z564⟩,Z1828,(R u124 Z3098 124),(R (R Z5100 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5480 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1019,Z6440,Z1019,Z1019⟩,Z2240,Z3618⟩,⟨⟨Z282,Z5902,Z282,Z282⟩,⟨Z1358,Z6610,Z1358,Z1358⟩,(R u49 Z2529 49),Z3991⟩,⟨⟨Z486,Z6106,Z486,Z486⟩,⟨(R u93 Z1534 93),(R (R Z7445 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R (R (R Z2839 u87 87) u103 103) u127 127),Z4831⟩,⟨⟨(R Z613 u80 80),Z6278,(R Z613 u80 80),(R Z613 u80 80)⟩,(R Z1948 u46 46),Z3328,(R (R Z5163 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5642 u127 127),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1107,(R Z6480 u88 88),Z1107,Z1107⟩,(R u109 Z2320 109),Z3688⟩,⟨⟨Z298,(R Z5982 u88 88),Z298,Z298⟩,⟨Z1410,Z6674,Z1410,Z1410⟩,(R u49 Z2578 49),Z4336⟩,⟨⟨Z508,(R Z6142 u44 44),Z508,Z508⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z7638 u88 88),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z2956,(R (R (R Z4896 u62 62) u112 112) u126 126)⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R (R Z6316 u16 16) u80 80),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,(R u39 Z1996 39),Z3422,(R (R Z5258 u96 96) u100 100)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5708 u96 96) u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u23 Z1158 23),Z6534,(R u23 Z1158 23),(R u23 Z1158 23)⟩,(R u45 (R u39 Z2393 39) 45),Z3764⟩,⟨⟨Z354,Z6024,Z354,Z354⟩,⟨(R u124 Z1455 124),(R Z6863 u44 44),(R u124 Z1455 124),(R u124 Z1455 124)⟩,Z2626,(R Z4740 u96 96)⟩,⟨⟨Z543,Z6184,Z543,Z543⟩,(R Z1761 u100 100),(R u124 Z3035 124),(R Z5012 u100 100)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6358,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u109 Z2110 109),Z3465,(R (R Z5347 u20 20) u112 112)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5443 u96 96),Z35,Z35⟩,⟨Z936,Z6416,Z936,Z936⟩,Z2188,Z3575⟩,⟨⟨Z247,(R (R (R Z5809 u62 62) u112 112) u126 126),Z247,Z247⟩,⟨Z1322,Z6578,Z1322,Z1322⟩,(R u113 Z2507 113),Z3857⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z6074 u44 44),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u93 Z1498 93),(R (R Z7400 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R Z2757 u56 56),(R (R Z4788 u20 20) u96 96)⟩,⟨⟨Z573,(R Z6248 u88 88),Z573,Z573⟩,Z1837,(R u45 (R u29 Z3124 29) 45),(R (R Z5125 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5501 u62 62) u112 112) u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1030,(R Z6454 u88 88),Z1030,Z1030⟩,(R u124 Z2278 124),Z3635⟩,⟨⟨Z286,Z5939,Z286,Z286⟩,⟨Z1368,Z6620,Z1368,Z1368⟩,(R u113 Z2549 113),Z4196⟩,⟨⟨Z492,Z6114,Z492,Z492⟩,⟨(R u29 (R u23 Z1555 23) 29),(R (R Z7455 u16 16) u80 80),(R u29 (R u23 Z1555 23) 29),(R u29 (R u23 Z1555 23) 29)⟩,(R u120 Z2872 120),(R (R Z4847 u62 62) u126 126)⟩,⟨⟨(R Z617 u80 80),(R (R Z6294 u16 16) u80 80),(R Z617 u80 80),(R Z617 u80 80)⟩,Z1969,Z3339,(R (R (R Z5185 u62 62) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5654 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1116,Z6494,Z1116,Z1116⟩,(R u109 Z2324 109),Z3733⟩,⟨⟨(R u39 Z309 39),Z5994,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1416,Z6696,Z1416,Z1416⟩,(R u49 Z2590 49),(R (R (R Z4546 u62 62) u96 96) u126 126)⟩,⟨⟨Z512,Z6150,Z512,Z512⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7689,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u124 Z2976 124),(R (R Z4919 u62 62) u126 126)⟩,⟨⟨(R Z721 u80 80),(R (R (R Z6324 u16 16) u44 44) u80 80),(R Z721 u80 80),(R Z721 u80 80)⟩,(R u39 Z2031 39),Z3434,(R (R Z5283 u62 62) u126 126)⟩⟩,⟨⟨⟨Z172,(R (R Z5724 u96 96) u127 127),Z172,Z172⟩,⟨(R u23 Z1169 23),(R Z6542 u44 44),(R u23 Z1169 23),(R u23 Z1169 23)⟩,(R u45 (R u39 Z2397 39) 45),Z3794⟩,⟨⟨Z360,Z6038,Z360,Z360⟩,⟨(R u29 Z1477 29),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R (R Z2651 u20 20) u56 56),(R Z4750 u127 127)⟩,⟨⟨Z547,Z6198,Z547,Z547⟩,Z1789,(R u128 (R u124 Z3083 124) 128),(R (R (R Z5049 u62 62) u112 112) u126 126)⟩,⟨⟨Z883,Z6368,Z883,Z883⟩,(R u109 Z2122 109),Z3491,(R (R (R Z5368 u20 20) u96 96) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19035 ok19035)
