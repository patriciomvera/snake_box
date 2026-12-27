import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s36999 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16980385985) (lf 1107986675215024176) (lf 57349)) (node (lf 12416508041) (lf 1335374) (lf 12416508041) (lf 12416508041)) (node (lf 46734412161093) (lf 8265105225299742343240) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241820701) (lf 1044953871208480856) (lf 6241820701) (lf 6241820701))) (node (node (lf 4899020807) (lf 3506477) (lf 9076861042636729712710) (lf 4899020807)) (node (lf 91277957880799342247591950) (lf 1135017065582231580) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 128107668971721) (lf 1062934733338279944) (lf 128107668971721) (lf 128107668971721)) (node (lf 7852564517) (lf 8560262102494514708488) (lf 7852564517) (lf 7852564517))) (node (node (lf 10134659219) (lf 3211625) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 8855220876281263800364) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728595) (lf 1130500273425743892) (lf 1728595) (lf 1728595)) (node (lf 110016382146554406048989228) (lf 6494001589552452780046) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10478164980977407000588) (lf 963864889196724268) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1466539) (lf 116559910174766) (lf 1466539) (lf 1466539)) (node (lf 122609976533143) (lf 1130522265537675312) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443662547) (lf 114361558548502) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 1597587) (lf 3416479) (lf 8707836077074692112432) (lf 1597587)) (node (lf 1044936279761125512) (lf 15033172035) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 8412634141899923931268) (lf 14227767374) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6376054815) (lf 1130537662861443182) (lf 6376054815) (lf 6376054815))) (node (node (lf 1155085) (lf 3408193) (lf 9076843038133824847960) (lf 1155085)) (node (lf 8781505959233624260750) (lf 1080987063388209180) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15772246155) (lf 1130494775330652172) (lf 15772246155) (lf 15772246155)) (node (lf 7047274567) (lf 9076464693983683182604) (lf 7047274567) (lf 7047274567))) (node (node (lf 117110136283283) (lf 3539321) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424633159703) (lf 7527172396562072010796) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327403610133) (lf 1130512368188047382) (lf 64327403610133) (lf 64327403610133)) (node (lf 9298240007368016167084) (lf 1062963870799069198) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1573022) (lf 1080971124630487086) (lf 1573022) (lf 1573022)) (node (lf 8389107757) (lf 109963242962996) (lf 8389107757) (lf 8389107757)) (node (lf 729175) (lf 13960151195) (lf 729175) (lf 729175)) (node (lf 139104664461525) (lf 936839992964333604) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 13221568645) (lf 3277079) (lf 1044953873154637912) (lf 13221568645)) (node (lf 24741897609229) (lf 864785690750451740) (lf 24741897609229) (lf 24741897609229)) (node (lf 8486466154191170060422) (lf 123159664394326) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15101305049) (lf 7305586267904576503816) (lf 15101305049) (lf 15101305049))) (node (node (lf 112161729912970) (lf 3391821) (lf 112161729912970) (lf 112161729912970)) (node (lf 12953460911) (lf 7822230222052832739358) (lf 12953460911) (lf 12953460911)) (node (lf 121510062301381) (lf 1071941932861472780) (lf 121510062301381) (lf 121510062301381)) (node (lf 15503777959) (lf 8560081960708442816524) (lf 15503777959) (lf 15503777959))) (node (node (lf 47832447049751) (lf 98966985670684) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968320663) (lf 8265105209906579554348) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311307415701) (lf 138002669273124) (lf 119311307415701) (lf 119311307415701)) (node (lf 131957436268718) (lf 8560081965106489327636) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 88255274414894044026257412) (lf 12214362166) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575607) (lf 105565330604086) (lf 12953575607) (lf 12953575607)) (node (lf 123159866687688) (lf 1130522266879852612) (lf 123159866687688) (lf 123159866687688)) (node (lf 135805189939383) (lf 1044949473765949476) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 2617434119) (lf 3522847) (lf 1098992671441977412) (lf 2617434119)) (node (lf 103915728511117) (lf 11677319196) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912455614661) (lf 747682759421771784) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892515) (lf 1062950676256882696) (lf 1892515) (lf 1892515))) (node (node (lf 95667109314694) (lf 3440987) (lf 95667109314694) (lf 95667109314694)) (node (lf 16308920467) (lf 7896161313535881281566) (lf 16308920467) (lf 16308920467)) (node (lf 43435743043599) (lf 891797947900542990) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040960235) (lf 1098992667683880972) (lf 16040960235) (lf 16040960235))) (node (node (lf 5972877333) (lf 774708756708950046) (lf 5972877333) (lf 5972877333)) (node (lf 1007677) (lf 7527136368864564609070) (lf 1007677) (lf 1007677)) (node (lf 103367511432038939215151126) (lf 1062940781927301158) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192074449) (lf 8707908119275567382548) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 88859811120685952352403462) (lf 13422362691) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953559225) (lf 109964048269376) (lf 12953559225) (lf 12953559225)) (node (lf 1827027) (lf 1071965573368102982) (lf 1827027) (lf 1827027)) (node (lf 2072827) (lf 936857585284857894) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1138821) (lf 16913268928) (lf 8560172052492199690288) (lf 1138821)) (node (lf 11879620745) (lf 1080980471888609364) (lf 11879620745) (lf 11879620745)) (node (lf 97926681115941660810297348) (lf 138551887888456) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101305045) (lf 1130534362850115672) (lf 15101305045) (lf 15101305045))) (node (node (lf 13490004101) (lf 3211569) (lf 1098997070293794904) (lf 13490004101)) (node (lf 131403519221903) (lf 1008918473160097820) (lf 131403519221903) (lf 131403519221903)) (node (lf 8560262142083443769540) (lf 1098963530357309448) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241477) (lf 9003074032256896827400) (lf 15638241477) (lf 15638241477))) (node (node (lf 14161207443) (lf 3309933) (lf 14161207443) (lf 14161207443)) (node (lf 134702322458773) (lf 7527082324569524437036) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430150867) (lf 1130512368053829652) (lf 14430150867) (lf 14430150867)) (node (lf 139104127639725) (lf 936845489046159374) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1302559) (lf 1080971124496269356) (lf 1302559) (lf 1302559)) (node (lf 2056363) (lf 123156980039726) (lf 2056363) (lf 2056363)) (node (lf 9076798002144061571222) (lf 1130533260654116912) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16309182643) (lf 936856484699471894) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 9003074054247129382960) (lf 1409359877)) (node (lf 3154485291) (lf 16107462768) (lf 3154485291) (lf 3154485291)) (node (lf 47834058006599) (lf 16912449614) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967038111) (lf 936825697433911304) (lf 14967038111) (lf 14967038111))) (node (node (lf 24740957888523) (lf 3522881) (lf 9003074085033454960744) (lf 24740957888523)) (node (lf 62125695688749) (lf 16912449564) (lf 62125695688749) (lf 62125695688749)) (node (lf 59928551661581) (lf 138001058463756) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986798663) (lf 7969669056758351577100) (lf 7986798663) (lf 7986798663))) (node (node (lf 116560313360530) (lf 3391869) (lf 116560313360530) (lf 116560313360530)) (node (lf 101717107957911) (lf 109962706092076) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762089264516544363790356) (lf 1062934734277804054) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9298240007367613317292) (lf 8707836058382994440206) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1835200) (lf 864790095440904244) (lf 1835200) (lf 1835200)) (node (lf 16980123837) (lf 963869282075787316) (lf 16980123837) (lf 16980123837)) (node (lf 5973385289) (lf 138004280049768) (lf 5973385289) (lf 5973385289)) (node (lf 1135041812513980628) (lf 936845490522554404) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 11074183301) (lf 3522841) (lf 1108004267937939544) (lf 11074183301)) (node (lf 33538124849165) (lf 954857684640038940) (lf 33538124849165) (lf 33538124849165)) (node (lf 57729259987013) (lf 138553498501216) (lf 57729259987013) (lf 57729259987013)) (node (lf 15101272273) (lf 6493992579054663139336) (lf 15101272273) (lf 15101272273))) (node (node (lf 3154239499) (lf 3359055) (lf 3154239499) (lf 3154239499)) (node (lf 16174686381) (lf 100066161770526) (lf 16174686381) (lf 16174686381)) (node (lf 130306155323533) (lf 698139315632504846) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584161893) (lf 114361558466572) (lf 7584161893) (lf 7584161893))) (node (node (lf 118209782145171) (lf 112161125400604) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076626847213796245654) (lf 9298167914032467279916) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470204565) (lf 1130534359360454692) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856946281) (lf 9076590799171296296980) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12148056197) (lf 1080969474624847936) (lf 12148056197) (lf 12148056197)) (node (lf 12819292319) (lf 109963377180726) (lf 12819292319) (lf 12819292319)) (node (lf 761931) (lf 1130533261996294212) (lf 761931) (lf 761931)) (node (lf 1112522164304265398) (lf 1107999868549251108) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 10134560903) (lf 3260709) (lf 8707908145663846449220) (lf 10134560903)) (node (lf 130303739076749) (lf 1008905279020367900) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311039013063) (lf 101165472743432) (lf 119311039013063) (lf 119311039013063)) (node (lf 1990851) (lf 7969876220142187741192) (lf 1990851) (lf 1990851))) (node (node (lf 1006739465) (lf 3375457) (lf 1006739465) (lf 1006739465)) (node (lf 64324987297813) (lf 117658348077086) (lf 64324987297813) (lf 64324987297813)) (node (lf 12322920488879339945998) (lf 972862741193359374) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040943787) (lf 9076770938758344933388) (lf 16040943787) (lf 16040943787))) (node (node (lf 153937533648916) (lf 13087522846) (lf 153937533648916) (lf 153937533648916)) (node (lf 1007679) (lf 105564793733166) (lf 1007679) (lf 1007679)) (node (lf 135804250415315) (lf 1130537658029604902) (lf 135804250415315) (lf 135804250415315)) (node (lf 16175177961) (lf 6493992586751244533782) (lf 16175177961) (lf 16175177961))) (node (node (lf 12282290311) (lf 963882481382768716) (lf 12282290311) (lf 12282290311)) (node (lf 1581241) (lf 116561118134336) (lf 1581241) (lf 1581241)) (node (lf 1728715) (lf 118761215164443) (lf 1728715) (lf 1728715)) (node (lf 14020088513050675347548) (lf 1098992669428711462) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 1138823) (lf 3162371) (lf 8707755012281399296048) (lf 1138823)) (node (lf 15637717129) (lf 14227767363) (lf 15637717129) (lf 15637717129)) (node (lf 112713432342661) (lf 116561923440716) (lf 112713432342661) (lf 112713432342661)) (node (lf 16980353237) (lf 1071986464089030764) (lf 16980353237) (lf 16980353237))) (node (node (lf 80396297311661228071944203) (lf 3359031) (lf 1099005866386817128) (lf 80396297311661228071944203)) (node (lf 105015105872015) (lf 138546787237916) (lf 105015105872015) (lf 105015105872015)) (node (lf 8560262142083443769480) (lf 698136016963354636) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906676901) (lf 5534689831825006821388) (lf 15906676901) (lf 15906676901))) (node (node (lf 1946329107) (lf 3408241) (lf 1946329107) (lf 1946329107)) (node (lf 9002839869819446395028) (lf 7084369473998944649260) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134419) (lf 1062934734143586324) (lf 14430134419) (lf 14430134419)) (node (lf 139104396091597) (lf 972878684111962126) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10551960982613777399822) (lf 13087637548) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575925) (lf 7379517383576880857140) (lf 4362575925) (lf 4362575925)) (node (lf 1777753) (lf 1130537658700693552) (lf 1777753) (lf 1777753)) (node (lf 8389566549) (lf 1044949472826425366) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 2483134469) (lf 3178765) (lf 972886383511928902) (lf 2483134469)) (node (lf 11745468587) (lf 16913031292) (lf 11745468587) (lf 11745468587)) (node (lf 98531217785703672605851654) (lf 8855446078252865290324) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1585320401457348696) (lf 7969633025762309292040) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 5167751181) (lf 3293509) (lf 5167751181) (lf 5167751181)) (node (lf 4362477613) (lf 8855211861385427648542) (lf 4362477613) (lf 4362477613)) (node (lf 12249124504285601153036) (lf 114359612309516) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16577798375) (lf 7969732107153134878732) (lf 16577798375) (lf 16577798375))) (node (node (lf 2080563219) (lf 3506557) (lf 2080563219) (lf 2080563219)) (node (lf 101717107859607) (lf 9298077842039919706156) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311307530437) (lf 792723704772952100) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129856700463) (lf 828744804740546580) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1368227) (lf 1008913530995081268) (lf 1368227) (lf 1368227)) (node (lf 1135012671898681516) (lf 9298113875234985246772) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 794713) (lf 138005085356148) (lf 794713) (lf 794713)) (node (lf 9298262528114529304756) (lf 9002803831672416895012) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1105927) (lf 3473693) (lf 1108019661100728436) (lf 1105927)) (node (lf 90673421184014633310388236) (lf 11543085084) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57729259986953) (lf 16845832219) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892581) (lf 7305658325498614562824) (lf 1892581) (lf 1892581))) (node (node (lf 3154370575) (lf 3342675) (lf 3154370575) (lf 3154370575)) (node (lf 1466419) (lf 8855337962174994251806) (lf 1466419) (lf 1466419)) (node (lf 130306960629901) (lf 747682759824424974) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175145191) (lf 1098979473544347660) (lf 16175145191) (lf 16175145191))) (node (node (lf 118209782145159) (lf 117653515821084) (lf 118209782145159) (lf 118209782145159)) (node (lf 12416639157) (lf 138550008840236) (lf 12416639157) (lf 12416639157)) (node (lf 9002984002601856041108) (lf 1130500274633703462) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1657386792662171696) (lf 1071957876316946452) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 125906229502117) (lf 918844288233209928) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047702576) (lf 116560447045686) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 778315) (lf 1130538759554515012) (lf 778315) (lf 778315)) (node (lf 7986913369) (lf 9076861023945032040484) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 11208351879) (lf 3211559) (lf 1062963874557165638) (lf 11208351879)) (node (lf 8707709976289488486540) (lf 963870381587218460) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119310502125705) (lf 891797947497889800) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315726437) (lf 7969885227341442498568) (lf 7315726437) (lf 7315726437))) (node (node (lf 1225005487863463944) (lf 3490145) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 11363716799950764670996) (lf 138549069316126) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 132505178579145) (lf 1062934733740933134) (lf 132505178579145) (lf 132505178579145)) (node (lf 68727060930667) (lf 828743704826249230) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 237595) (lf 864785697394393132) (lf 237595) (lf 237595)) (node (lf 1548467) (lf 7896125293534955274286) (lf 1548467) (lf 1548467)) (node (lf 122610110881943) (lf 138001058758704) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507057660081) (lf 9076536757075279380502) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 8486322024707295297670) (lf 1135019264605519939) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 581699) (lf 138551351017536) (lf 581699) (lf 581699)) (node (lf 1663131) (lf 127557308735592) (lf 1663131) (lf 1663131)) (node (lf 114852565098911132447113276) (lf 9076861025044543668262) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1204363) (lf 3227907) (lf 1071971072335527984) (lf 1204363)) (node (lf 15637880969) (lf 14362894422) (lf 15637880969) (lf 15637880969)) (node (lf 125908377247941) (lf 123158993305676) (lf 125908377247941) (lf 125908377247941)) (node (lf 6510338135) (lf 1108015258624950299) (lf 6510338135) (lf 6510338135))) (node (node (lf 11476787339) (lf 3391803) (lf 1099009164921700462) (lf 11476787339)) (node (lf 8781505959783715651750) (lf 14227767324) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7181279307) (lf 698140415009931276) (lf 7181279307) (lf 7181279307)) (node (lf 9003074085041038983332) (lf 936830095748923404) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5704491029) (lf 3277173) (lf 5704491029) (lf 5704491029)) (node (lf 30239992635415) (lf 7822284272944942678060) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327135158341) (lf 792718756635082774) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104127590573) (lf 936857583674245134) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12819095695) (lf 918841538044854318) (lf 12819095695) (lf 12819095695)) (node (lf 4094074925) (lf 7822284277342989189172) (lf 4094074925) (lf 4094074925)) (node (lf 6510288983) (lf 107764488560708) (lf 6510288983) (lf 6510288983)) (node (lf 112434676543674628493180980) (lf 9076770944255903072278) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 4630814725) (lf 3457297) (lf 129756332228716) (lf 4630814725)) (node (lf 15772016811) (lf 1080950779503951900) (lf 15772016811) (lf 15772016811)) (node (lf 118210990497927) (lf 131955623329876) (lf 118210990497927) (lf 118210990497927)) (node (lf 15101321433) (lf 8707529810309797806088) (lf 15101321433) (lf 15101321433))) (node (node (lf 112711552835717) (lf 3293511) (lf 112711552835717) (lf 112711552835717)) (node (lf 11216124835161333678124) (lf 7822203200455068467230) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 114912724082829) (lf 1044920335097200652) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911047) (lf 828759097855049740) (lf 16040911047) (lf 16040911047))) (node (node (lf 5838725143) (lf 94568939094044) (lf 5838725143) (lf 5838725143)) (node (lf 135801968418983) (lf 11543363628) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704470319253) (lf 1130511269615927332) (lf 134704470319253) (lf 134704470319253)) (node (lf 132507192058031) (lf 9002749779680795328532) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10773132750418740527108) (lf 12080144436) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4362592287) (lf 9298167918430513791028) (lf 4362592287) (lf 4362592287)) (node (lf 123709622509769) (lf 1130512371275055172) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986896951) (lf 936857585150640164) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 4764803079) (lf 3408159) (lf 972891881875374148) (lf 4764803079)) (node (lf 95119232770189) (lf 954858784151683100) (lf 95119232770189) (lf 95119232770189)) (node (lf 57730333745161) (lf 698136016694919176) (lf 57730333745161) (lf 57730333745161)) (node (lf 1876131) (lf 936845488643506184) (lf 1876131) (lf 1876131))) (node (node (lf 96217938911371) (lf 3359063) (lf 96217938911371) (lf 96217938911371)) (node (lf 12148170899) (lf 9298077834343338311710) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898132620) (lf 101165472792590) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15638241481) (lf 972891878117277708) (lf 15638241481) (lf 15638241481))) (node (node (lf 963870385950048390) (lf 286748) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516157) (lf 7822239238048180518958) (lf 516157) (lf 516157)) (node (lf 65426915254343) (lf 1130512369261789222) (lf 65426915254343) (lf 65426915254343)) (node (lf 16175194349) (lf 9002893894868871446548) (lf 16175194349) (lf 16175194349))) (node (node (lf 10846928735012479320070) (lf 963880284506996808) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 175926223011888) (lf 123157516910646) (lf 175926223011888) (lf 175926223011888)) (node (lf 1810643) (lf 1130522267014070342) (lf 1810643) (lf 1810643)) (node (lf 206716105719896) (lf 7969786164642314584102) (lf 206716105719896) (lf 206716105719896)))) (node (node (node (lf 13356032135) (lf 3326247) (lf 8560262136579375169606) (lf 13356032135)) (node (lf 26941189316623) (lf 1080969471201902620) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912455598217) (lf 972862740790706184) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852630117) (lf 1062963870396416008) (lf 7852630117) (lf 7852630117))) (node (node (lf 149536802701320) (lf 3195235) (lf 149536802701320) (lf 149536802701320)) (node (lf 134702322573477) (lf 783720898397323308) (lf 134702322573477) (lf 134702322573477)) (node (lf 131955422757064) (lf 1130538755930636302) (lf 131955422757064) (lf 131955422757064)) (node (lf 68727060930637) (lf 936831195394785294) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1302683) (lf 94568939372588) (lf 1302683) (lf 1302683)) (node (lf 1564851) (lf 1008901980485697582) (lf 1564851) (lf 1564851)) (node (lf 135804116164807) (lf 1130512369932877872) (lf 135804116164807) (lf 135804116164807)) (node (lf 8892402629997261095088) (lf 936845489583030294) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 15637733541) (lf 13691805772) (lf 15637733541) (lf 15637733541)) (node (lf 1630403) (lf 13422411848) (lf 1630403) (lf 1630403)) (node (lf 8389402717) (lf 130855843618926) (lf 8389402717) (lf 8389402717)) (node (lf 16980484285) (lf 972878686393663536) (lf 16980484285) (lf 16980484285)))))) (node (node (node (node (node (lf 90119) (lf 16175079617) (lf 7305793455477668479024) (lf 90119)) (node (lf 15637880999) (lf 639043) (lf 15637880999) (lf 15637880999)) (node (lf 97926681115943860034904130) (lf 117661166649416) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 8389369933) (lf 1130531064315183192) (lf 8389369933) (lf 8389369933))) (node (node (lf 73733) (lf 3359023) (lf 1044953874765250648) (lf 73733)) (node (lf 91277957943850287122169870) (lf 13422362652) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119311039013001) (lf 1130533257969762312) (lf 119311039013001) (lf 119311039013001)) (node (lf 6778560549) (lf 8707836055084459556872) (lf 6778560549) (lf 6778560549))) (node (node (lf 12013707411) (lf 3309929) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025317) (lf 9297942734051098345516) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839167571) (lf 138001058529300) (lf 5839167571) (lf 5839167571)) (node (lf 132507057873101) (lf 936839991487938574) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10478164998020038606868) (lf 1008900885470511148) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1466523) (lf 8265105211006091182126) (lf 1466523) (lf 1466523)) (node (lf 135804116066455) (lf 1044931880975925296) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443662515) (lf 972878684648833046) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 8781623053369664536624) (lf 7158066364012550996100)) (node (lf 1044936280432230536) (lf 15033983072) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 8412670170696942895236) (lf 14362001486) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6375989279) (lf 1130538762373087342) (lf 6375989279) (lf 6375989279))) (node (node (lf 1946263563) (lf 3440961) (lf 8781713147352444665944) (lf 1946263563)) (node (lf 1450033) (lf 1135030259721961500) (lf 1450033) (lf 1450033)) (node (lf 1053954476615417994) (lf 792718755963994124) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7047274535) (lf 6493929530858903093260) (lf 7047274535) (lf 7047274535))) (node (node (lf 117110136283269) (lf 3187075) (lf 117110136283269) (lf 117110136283269)) (node (lf 11437512784544503578646) (lf 7822320301741961707564) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 51132995510293) (lf 114359612391446) (lf 51132995510293) (lf 51132995510293)) (node (lf 8855504637150434525356) (lf 1071971070053826574) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1835166) (lf 1135002774548742190) (lf 1835166) (lf 1835166)) (node (lf 8389107741) (lf 7822338320538517733428) (lf 8389107741) (lf 8389107741)) (node (lf 53332287332425) (lf 16846028984) (lf 53332287332425) (lf 53332287332425)) (node (lf 139104664461493) (lf 828759099465662500) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 10000375941) (lf 3375385) (lf 1062968271664152664) (lf 10000375941)) (node (lf 26941055082509) (lf 900814488306286620) (lf 26941055082509) (lf 26941055082509)) (node (lf 1035945575395639430) (lf 131955757547606) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15101305041) (lf 936831194992132104) (lf 15101305041) (lf 15101305041))) (node (node (lf 918828891447050372) (lf 3457357) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16174686383) (lf 9297969747952281223198) (lf 16174686383) (lf 16174686383)) (node (lf 130306155323589) (lf 1130534357749841932) (lf 130306155323589) (lf 130306155323589)) (node (lf 9076870068535266164902) (lf 8707655913298387664908) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 84023517546408279781031942) (lf 100066497314844) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7010591510958326464662) (lf 8855401020266358947884) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704738771093) (lf 1062939682415673380) (lf 134704738771093) (lf 134704738771093)) (node (lf 131957436235950) (lf 8707655917696434176020) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 12148121765) (lf 13087719478) (lf 12148121765) (lf 12148121765)) (node (lf 12953575599) (lf 7527172402059630149686) (lf 12953575599) (lf 12953575599)) (node (lf 123159866671304) (lf 1044942876092203076) (lf 123159866671304) (lf 123159866671304)) (node (lf 135805928259798) (lf 1062963872275464228) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 4764917767) (lf 3178789) (lf 1107999870696734788) (lf 4764917767)) (node (lf 130304007577741) (lf 864790088797028380) (lf 130304007577741) (lf 130304007577741)) (node (lf 119310502125765) (lf 1130494775062216712) (lf 119310502125765) (lf 119310502125765)) (node (lf 1990891) (lf 1071957875511640072) (lf 1990891) (lf 1990891))) (node (node (lf 95668115988618) (lf 3473755) (lf 95668115988618) (lf 95668115988618)) (node (lf 8929043885775664726162) (lf 9298113863140357341214) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 61029271330887) (lf 1130512367651176462) (lf 61029271330887) (lf 61029271330887)) (node (lf 15906726091) (lf 1107999866938638348) (lf 15906726091) (lf 15906726091))) (node (node (lf 5972877321) (lf 878296495940796446) (lf 5972877321) (lf 5972877321)) (node (lf 516147) (lf 864786791201767470) (lf 516147) (lf 516147)) (node (lf 103367511405016791359471638) (lf 1130533259983028262) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16175194321) (lf 9003056024455457079316) (lf 16175194321) (lf 16175194321))) (node (node (lf 12282355879) (lf 13423370312) (lf 12282355879) (lf 12282355879)) (node (lf 1581245) (lf 112163071557696) (lf 1581245) (lf 1581245)) (node (lf 1827019) (lf 1130534361642156102) (lf 1827019) (lf 1827019)) (node (lf 2056435) (lf 7969885243834116915238) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1204357) (lf 138554573062336) (lf 936857585955946544) (lf 1204357)) (node (lf 15637815461) (lf 1135023665269669972) (lf 15637815461) (lf 15637815461)) (node (lf 97926681115943859833552900) (lf 13690847308) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101305037) (lf 1130538760896692312) (lf 15101305037) (lf 15101305037))) (node (node (lf 109960357789828) (lf 3244337) (lf 1108004269548552280) (lf 109960357789828)) (node (lf 96218744414351) (lf 1135019264605519900) (lf 96218744414351) (lf 96218744414351)) (node (lf 7969930299079227113608) (lf 1130537656016338952) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638241445) (lf 9076861008551869251592) (lf 15638241445) (lf 15638241445))) (node (node (lf 14161436819) (lf 3244399) (lf 14161436819) (lf 14161436819)) (node (lf 6936804533563976614036) (lf 7822230229749414133804) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309199059) (lf 114359612375060) (lf 16309199059) (lf 16309199059)) (node (lf 130307900154029) (lf 7969786151448175050766) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10551816850382935736334) (lf 1135001675037114412) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 2056347) (lf 9298239972726016966702) (lf 2056347) (lf 2056347)) (node (lf 9076770979996205891734) (lf 1071953478740197424) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9224480056519836713138) (lf 7969876227838769135638) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 2483101701) (lf 3383707) (lf 9076861030542101807152) (lf 2483101701)) (node (lf 7181017131) (lf 16107044931) (lf 7181017131) (lf 7181017131)) (node (lf 43435608825863) (lf 8265105231896812109908) (lf 43435608825863) (lf 43435608825863)) (node (lf 1843297) (lf 7969624018563054534664) (lf 1843297) (lf 1843297))) (node (node (lf 1946263557) (lf 3547567) (lf 9076861061328427384936) (lf 1946263557)) (node (lf 4362477615) (lf 6420241643651337650206) (lf 4362477615) (lf 4362477615)) (node (lf 12249124504285601153092) (lf 882790748511567884) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7986798631) (lf 6493992581253686394892) (lf 7986798631) (lf 7986798631))) (node (node (lf 954862087049461892) (lf 3416479) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802102669491) (lf 7822338316140471222316) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974726248130400632852) (lf 1130534358420930582) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1957999) (lf 8781623034677966864398) (lf 1957999) (lf 1957999))) (node (node (lf 303139) (lf 918841538447507508) (lf 303139) (lf 303139)) (node (lf 12685058221) (lf 12080234548) (lf 12685058221) (lf 12685058221)) (node (lf 729173) (lf 129754721378412) (lf 729173) (lf 729173)) (node (lf 1135041812513980596) (lf 7969786163542802956324) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 13221666949) (lf 3375389) (lf 1099005864776204392) (lf 13221666949)) (node (lf 59926403915789) (lf 1008900880973791260) (lf 59926403915789) (lf 59926403915789)) (node (lf 40136939708425) (lf 138554572243056) (lf 40136939708425) (lf 40136939708425)) (node (lf 1843417) (lf 936838891573641224) (lf 1843417) (lf 1843417))) (node (node (lf 5301723147) (lf 3408207) (lf 5301723147) (lf 5301723147)) (node (lf 132504104607917) (lf 7379562407478526738462) (lf 132504104607917) (lf 132504104607917)) (node (lf 130306960629957) (lf 698140415144149006) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584161865) (lf 972878683977744396) (lf 7584161865) (lf 7584161865))) (node (node (lf 100615985488007) (lf 112163272884252) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653869361651826838) (lf 123156845821996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002018649834406084) (lf 1130537657895387172) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856946225) (lf 114361558532116) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 15369412773) (lf 1135012670153392192) (lf 15369412773) (lf 15369412773)) (node (lf 12819226783) (lf 112162400469046) (lf 12819226783) (lf 12819226783)) (node (lf 1007709) (lf 1071964473856475204) (lf 1007709) (lf 1007709)) (node (lf 135805122822326) (lf 8707836070477622345764) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 11208302727) (lf 3309861) (lf 9076861041537218084932) (lf 11208302727)) (node (lf 6936768500368374268044) (lf 1135006070465789980) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107132035271) (lf 138001058430984) (lf 128107132035271) (lf 128107132035271)) (node (lf 1990819) (lf 8560172030501967134728) (lf 1990819) (lf 1990819))) (node (node (lf 3288457229) (lf 3408225) (lf 3288457229) (lf 3288457229)) (node (lf 11363464594523139899412) (lf 123155906297886) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 12322920488879339913230) (lf 1130522263255973902) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 15772246187) (lf 8707908114877520871436) (lf 15772246187) (lf 15772246187))) (node (node (lf 153937533648904) (lf 783720904101576748) (lf 153937533648904) (lf 153937533648904)) (node (lf 1007667) (lf 900815588220796974) (lf 1007667) (lf 1007667)) (node (lf 119311441748119) (lf 1130538757541249062) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507057856721) (lf 7305649325995941199894) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 15503646887) (lf 963882483530252364) (lf 15503646887) (lf 15503646887)) (node (lf 1581233) (lf 117660629778496) (lf 1581233) (lf 1581233)) (node (lf 2056403) (lf 118761215713368) (lf 2056403) (lf 2056403)) (node (lf 14020088513050675347516) (lf 8781623047872106397734) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 972891880533196848) (lf 1204359)) (node (lf 12416589961) (lf 14228676692) (lf 12416589961) (lf 12416589961)) (node (lf 125908377215173) (lf 8265105227498765598796) (lf 125908377215173) (lf 125908377215173)) (node (lf 16980353229) (lf 1130534364192292972) (lf 16980353229) (lf 16980353229))) (node (node (lf 9597722763) (lf 3424567) (lf 1108013065641574504) (lf 9597722763)) (node (lf 131403384938639) (lf 639004) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560262142083443753096) (lf 1130481581190922252) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443547845) (lf 6493920523659648335884) (lf 16443547845) (lf 16443547845))) (node (node (lf 3556941843) (lf 3457393) (lf 3556941843) (lf 3556941843)) (node (lf 9002857884217955877012) (lf 7379517379178834346028) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309182611) (lf 1071941933398343700) (lf 16309182611) (lf 16309182611)) (node (lf 139104396091565) (lf 1071957875914293262) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 86441664369572064459407374) (lf 864786796906020910) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362575917) (lf 7896026217641687826484) (lf 4362575917) (lf 4362575917)) (node (lf 48934106603593) (lf 1107982275759226928) (lf 48934106603593) (lf 48934106603593)) (node (lf 8389566517) (lf 1062963871335940118) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 4630618117) (lf 3244301) (lf 1107994372333289542) (lf 4630618117)) (node (lf 11611234443) (lf 774706000279355420) (lf 11611234443) (lf 11611234443)) (node (lf 98531217821732469624815622) (lf 9298167936022699835476) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 193520556818524) (lf 6493920521460625080328) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 42334217805837) (lf 3342661) (lf 42334217805837) (lf 42334217805837)) (node (lf 62126769446957) (lf 9297933719155262193694) (lf 62126769446957) (lf 62126769446957)) (node (lf 12249124504285601103884) (lf 138002669076492) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 15638257863) (lf 9002749775282748817420) (lf 15638257863) (lf 15638257863))) (node (node (lf 5838659603) (lf 3539325) (lf 5838659603) (lf 5838659603)) (node (lf 135802102669479) (lf 112161729380396) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307530389) (lf 1130500274499485732) (lf 119311307530389) (lf 119311307530389)) (node (lf 13503521126143666995246) (lf 936831195797438484) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1400995) (lf 1135006073083625524) (lf 1400995) (lf 1400995)) (node (lf 1564735) (lf 116560312827956) (lf 1564735) (lf 1564735)) (node (lf 729161) (lf 135252279517302) (lf 729161) (lf 729161)) (node (lf 1135041811574325428) (lf 9076590807967389319204) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 1006706695) (lf 3490077) (lf 936857587298123844) (lf 1006706695)) (node (lf 90673421238059478307651596) (lf 819750793317302300) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57730333745221) (lf 129752774959212) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925349) (lf 936839991085285384) (lf 1925349) (lf 1925349))) (node (node (lf 5301854223) (lf 3391829) (lf 5301854223) (lf 5301854223)) (node (lf 3691421747) (lf 9298059819944828796958) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132676) (lf 1130494775464869902) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638257865) (lf 1107986672799105036) (lf 15638257865) (lf 15638257865))) (node (node (lf 819742003734659206) (lf 123158389325852) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953526455) (lf 6715425586424339398702) (lf 12953526455) (lf 12953526455)) (node (lf 9003002017000365523092) (lf 138001058676774) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1657386792662138928) (lf 1098979474081218580) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 125906229436549) (lf 109964249645128) (lf 125906229436549) (lf 125906229436549)) (node (lf 175926223028284) (lf 8265105215404137693238) (lf 175926223028284) (lf 175926223028284)) (node (lf 680011) (lf 114362498113606) (lf 680011) (lf 680011)) (node (lf 7986815065) (lf 828759099599880230) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 13355835527) (lf 3227943) (lf 1071971073811923014) (lf 13355835527)) (node (lf 8707709974640019669132) (lf 12214255644) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595147913) (lf 1130512367248523272) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852597349) (lf 8560181037701221892104) (lf 7852597349) (lf 7852597349))) (node (node (lf 149534520999944) (lf 3514795) (lf 149534520999944) (lf 149534520999944)) (node (lf 101716973740181) (lf 6641611587432091074604) (lf 101716973740181) (lf 101716973740181)) (node (lf 132506252353741) (lf 1071941932995690510) (lf 132506252353741) (lf 132506252353741)) (node (lf 68726792478765) (lf 936830095883141134) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 253979) (lf 900814494413422636) (lf 253979) (lf 253979)) (node (lf 1548459) (lf 8265060175009817395246) (lf 1548459) (lf 1548459)) (node (lf 135804250415303) (lf 882802294390292528) (lf 135804250415303) (lf 135804250415303)) (node (lf 16175145169) (lf 7305658333195195957270) (lf 16175145169) (lf 16175145169))) (node (node (lf 11879637157) (lf 13690830883) (lf 11879637157) (lf 11879637157)) (node (lf 614467) (lf 7822338331533634011208) (lf 614467) (lf 614467)) (node (lf 9224371956932425629850) (lf 138004280246376) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16980549869) (lf 882806693846089776) (lf 16980549869) (lf 16980549869))))) (node (node (node (node (lf 1335435) (lf 3293443) (lf 1098992670099800112) (lf 1335435)) (node (lf 828759099600830600) (lf 1080987066810892384) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 117111747289221) (lf 131955086458956) (lf 117111747289221) (lf 117111747289221)) (node (lf 6510338127) (lf 1108015261108060268) (lf 6510338127) (lf 6510338127))) (node (node (lf 13624270987) (lf 3473723) (lf 1108019662711341172) (lf 13624270987)) (node (lf 8781442908838841073806) (lf 1008923970718318620) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5167996939) (lf 738675560435449868) (lf 5167996939) (lf 5167996939)) (node (lf 1892455) (lf 7969660049559096819724) (lf 1892455) (lf 1892455))) (node (node (lf 3556941829) (lf 3252619) (lf 3556941829) (lf 3556941829)) (node (lf 65424633258023) (lf 8855301941074556616748) (lf 65424633258023) (lf 65424633258023)) (node (lf 46734814781461) (lf 1130500273559961622) (lf 46734814781461) (lf 46734814781461)) (node (lf 130307497500845) (lf 7969885230639977381902) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14966579343) (lf 95668451000366) (lf 14966579343) (lf 14966579343)) (node (lf 4094074909) (lf 9298023803242437673012) (lf 4094074909) (lf 4094074909)) (node (lf 6510288983) (lf 138001864130628) (lf 6510288983) (lf 6510288983)) (node (lf 139104664576213) (lf 8707908120375079010326) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 9463472261) (lf 3490065) (lf 130855843856494) (lf 9463472261)) (node (lf 15771984011) (lf 10603446300) (lf 15771984011) (lf 15771984011)) (node (lf 1035945575462789314) (lf 138552693194836) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15101321425) (lf 6124994647185017716744) (lf 15101321425) (lf 15101321425))) (node (node (lf 94567463469188) (lf 3342663) (lf 94567463469188) (lf 94567463469188)) (node (lf 11879702701) (lf 7895990176750040891422) (lf 11879702701) (lf 11879702701)) (node (lf 130305886871749) (lf 1130531059214909452) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040911015) (lf 7305703363693911605260) (lf 16040911015) (lf 16040911015))) (node (node (lf 5838659591) (lf 107213926793244) (lf 5838659591) (lf 5838659591)) (node (lf 135801968418967) (lf 8855392013067104190508) (lf 135801968418967) (lf 135801968418967)) (node (lf 134705007239381) (lf 891802896575283236) (lf 134705007239381) (lf 134705007239381)) (node (lf 131957436268774) (lf 828759098391920660) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 10773348927599370608674) (lf 13087703092) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4228309039) (lf 123157382692916) (lf 4228309039) (lf 4228309039)) (node (lf 123709622493385) (lf 114362363895876) (lf 123709622493385) (lf 123709622493385)) (node (lf 7986798679) (lf 7969885242734605287460) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1543626759) (lf 3440927) (lf 1044949475913433156) (lf 1543626759)) (node (lf 130303739125925) (lf 963865983540641820) (lf 130303739125925) (lf 130303739125925)) (node (lf 12101460469257547055112) (lf 698139315229851656) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1925351) (lf 7969786148149640167432) (lf 1925351) (lf 1925351))) (node (node (lf 96217938911367) (lf 3424599) (lf 96217938911367) (lf 96217938911367)) (node (lf 16308936883) (lf 112160789856286) (lf 16308936883) (lf 16308936883)) (node (lf 8707854107422429315212) (lf 138001058480142) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175145161) (lf 1044949472155336716) (lf 16175145161) (lf 16175145161))) (node (node (lf 963870386419851398) (lf 1335324) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 499763) (lf 7896026214343152943150) (lf 499763) (lf 499763)) (node (lf 48934106488855) (lf 114360350629926) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192107217) (lf 972891878654148628) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10847144912193109418018) (lf 1008916280780783688) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12953575609) (lf 131953610063926) (lf 12953575609) (lf 12953575609)) (node (lf 1810635) (lf 1044943975603830854) (lf 1810635) (lf 1810635)) (node (lf 206715971502168) (lf 114361558679590) (lf 206715971502168) (lf 206715971502168)))) (node (node (node (lf 7305658333200028598407) (lf 3375405) (lf 8707836089169320017990) (lf 7305658333200028598407)) (node (lf 61026184060967) (lf 1135012667535654940) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107668906181) (lf 1130522262853320712) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315693637) (lf 1071971069651173384) (lf 7315693637) (lf 7315693637))) (node (node (lf 1204243) (lf 3309923) (lf 1204243) (lf 1204243)) (node (lf 134702322573461) (lf 7822203208151649861676) (lf 134702322573461) (lf 134702322573461)) (node (lf 131956429430988) (lf 747682760227078164) (lf 131956429430988) (lf 131956429430988)) (node (lf 68727060930605) (lf 6493992582353198022670) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1269907) (lf 107213927071788) (lf 1269907) (lf 1269907)) (node (lf 1564843) (lf 1135002771931119662) (lf 1564843) (lf 1564843)) (node (lf 118211661586583) (lf 114361021718576) (lf 118211661586583) (lf 118211661586583)) (node (lf 1990771) (lf 7969786155846221561878) (lf 1990771) (lf 1990771))) (node (node (lf 12416589991) (lf 116561319460942) (lf 12416589991) (lf 12416589991)) (node (lf 1663171) (lf 7896161336625625464904) (lf 1663171) (lf 1663171)) (node (lf 6510321693) (lf 138004682899566) (lf 6510321693) (lf 6510321693)) (node (lf 9335178535360133824700) (lf 1044936280431722544) (lf 9335178535360133824700) (lf 9335178535360133824700)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 16913400032) (lf 936856486444302384) (lf 77978150488493595035746308)) (node (lf 15637733513) (lf 1597518) (lf 15637733513) (lf 15637733513)) (node (lf 97926090784102505085681668) (lf 123158724870216) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6241755165) (lf 1062968269717995608) (lf 6241755165) (lf 6241755165))) (node (node (lf 598025) (lf 3457327) (lf 1062968273274765400) (lf 598025)) (node (lf 91277957943850287122137102) (lf 954875276826345500) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128107132035209) (lf 1071941932593037320) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906709733) (lf 9076770936559321677832) (lf 15906709733) (lf 15906709733))) (node (node (lf 14161191059) (lf 3342697) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025301) (lf 95669054717996) (lf 134702591025301) (lf 134702591025301)) (node (lf 5839151123) (lf 882790749048438804) (lf 5839151123) (lf 5839151123)) (node (lf 132507057873069) (lf 7969741115451901263886) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10478164998020038606860) (lf 1008913530458210348) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2056371) (lf 8855401021365870575662) (lf 2056371) (lf 2056371)) (node (lf 9076798002144061571270) (lf 1130531061630828592) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880275) (lf 1062950677196406806) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1089541) (lf 3482023) (lf 9002983982254581809200) (lf 1089541)) (node (lf 1044936280432214152) (lf 1135039058432458864) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 8412670172895966150788) (lf 15033172046) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15101321431) (lf 5460866824533992112136) (lf 15101321431) (lf 15101321431))) (node (node (lf 3020005387) (lf 3473729) (lf 9076861052532334362712) (lf 3020005387)) (node (lf 35737416622125) (lf 15033171996) (lf 35737416622125) (lf 35737416622125)) (node (lf 1679437) (lf 1130500272888872972) (lf 1679437) (lf 1679437)) (node (lf 7449927751) (lf 828744804203675660) (lf 7449927751) (lf 7449927751))) (node (node (lf 98966046916740) (lf 3219847) (lf 98966046916740) (lf 98966046916740)) (node (lf 11437512780695877238806) (lf 7896107278036934131756) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 64327135043605) (lf 1130522263792844822) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298240007368015970476) (lf 1098992667818098702) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 15033958558) (lf 11678277678) (lf 15033958558) (lf 15033958558)) (node (lf 12953559221) (lf 7896125296833490157620) (lf 12953559221) (lf 12953559221)) (node (lf 6510288981) (lf 118759605100632) (lf 6510288981) (lf 6510288981)) (node (lf 139104664330421) (lf 7231916400593078714404) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 11074117765) (lf 3408153) (lf 1071975470918910040) (lf 11074117765)) (node (lf 59926672416805) (lf 918828887084204060) (lf 59926672416805) (lf 59926672416805)) (node (lf 1646665) (lf 138552827412566) (lf 1646665) (lf 1646665)) (node (lf 1843421) (lf 7969669054559328321544) (lf 1843421) (lf 1843421))) (node (node (lf 112161729912964) (lf 3490125) (lf 112161729912964) (lf 112161729912964)) (node (lf 132504104607919) (lf 98966650126366) (lf 132504104607919) (lf 132504104607919)) (node (lf 114912724033677) (lf 1130537656284774412) (lf 114912724033677) (lf 114912724033677)) (node (lf 1908841) (lf 9002803818478277361676) (lf 1908841) (lf 1908841))) (node (node (lf 100615985488019) (lf 105564055535644) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651925158) (lf 117659287601196) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134705007206597) (lf 1130533259848810532) (lf 134705007206597) (lf 134705007206597)) (node (lf 131407344877742) (lf 8781442893991406600212) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 11611185285) (lf 954868679756505152) (lf 11611185285) (lf 11611185285)) (node (lf 12953575583) (lf 7822320307239519846454) (lf 12953575583) (lf 12953575583)) (node (lf 778333) (lf 1130531062973005892) (lf 778333) (lf 778333)) (node (lf 135805928259766) (lf 1071971071530221604) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 4765048839) (lf 3195173) (lf 8560262135479863541828) (lf 4765048839)) (node (lf 103915460010125) (lf 900818886352863260) (lf 103915460010125) (lf 103915460010125)) (node (lf 128106595147973) (lf 792718755695558664) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925315) (lf 7305793433487435923464) (lf 1925315) (lf 1925315))) (node (node (lf 95668115988614) (lf 3539291) (lf 95668115988614) (lf 95668115988614)) (node (lf 1482805) (lf 116558836432926) (lf 1482805) (lf 1482805)) (node (lf 61028197523471) (lf 114359612325902) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906726059) (lf 8560262104693537964044) (lf 15906726059) (lf 15906726059))) (node (node (lf 5972860937) (lf 10940039198) (lf 5972860937) (lf 5972860937)) (node (lf 516139) (lf 7822284274044454305838) (lf 516139) (lf 516139)) (node (lf 103367511432038939215052822) (lf 1071947981182058534) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16175194289) (lf 9076861015148939018260) (lf 16175194289) (lf 16175194289))) (node (node (lf 11745419399) (lf 112163272900684) (lf 11745419399) (lf 11745419399)) (node (lf 12953526449) (lf 12885540928) (lf 12953526449) (lf 12953526449)) (node (lf 2056415) (lf 1130537660177088582) (lf 2056415) (lf 2056415)) (node (lf 2056427) (lf 972891879862108198) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1335429) (lf 16107962560) (lf 7969885249331675054128) (lf 1335429)) (node (lf 12416491657) (lf 1135023662652096579) (lf 12416491657) (lf 12416491657)) (node (lf 117111747322053) (lf 8855392030659290234956) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980386013) (lf 1062977065811017832) (lf 16980386013) (lf 16980386013))) (node (node (lf 1138699) (lf 3391797) (lf 1062977069367787624) (lf 1138699)) (node (lf 131403384971431) (lf 13690830876) (lf 131403384971431) (lf 131403384971431)) (node (lf 8560226109437932765320) (lf 1107970729612066824) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443613413) (lf 936826797213990924) (lf 16443613413) (lf 16443613413))) (node (node (lf 7748434236364146507923) (lf 3285391) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759972) (lf 9297969755648862617644) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916691) (lf 972862741596012564) (lf 14295916691) (lf 14295916691)) (node (lf 132507057823949) (lf 9076590795872761413646) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10551960965571011592206) (lf 11543085091) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 9224227824150015983770) (lf 131953073193006) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 9076798002144061472918) (lf 1130534360165761072) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007157) (lf 936857584211116054) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4630585349) (lf 3391755) (lf 114362364133444) (lf 4630585349)) (node (lf 3154468875) (lf 16912769148) (lf 3154468875) (lf 3154468875)) (node (lf 56630687948871) (lf 8855401042256591503444) (lf 56630687948871) (lf 56630687948871)) (node (lf 1585320401457348696) (lf 8707493781512778776584) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 3020136461) (lf 3178821) (lf 9076870070726705397868) (lf 3020136461)) (node (lf 62126769446959) (lf 7379472335485979164702) (lf 62126769446959) (lf 62126769446959)) (node (lf 12249052438445024641036) (lf 891797947766325260) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 6912794663) (lf 828752500785184780) (lf 6912794663) (lf 6912794663))) (node (node (lf 116560313360516) (lf 3441021) (lf 116560313360516) (lf 116560313360516)) (node (lf 105015777091735) (lf 7896125292435443646508) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762974708232082422267924) (lf 1130537656955863062) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129856929871) (lf 9076861011850404134926) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 319523) (lf 954862087988478004) (lf 319523) (lf 319523)) (node (lf 16980091061) (lf 7896161325630509187124) (lf 16980091061) (lf 16980091061)) (node (lf 6510288969) (lf 138004548485228) (lf 6510288969) (lf 6510288969)) (node (lf 1135041812513849524) (lf 8560081973902582349860) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 13221798021) (lf 3391773) (lf 1108013064030961768) (lf 13221798021)) (node (lf 90671650296583557193433100) (lf 1080958476085461020) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57730333745223) (lf 85221681618958) (lf 57730333745223) (lf 57730333745223)) (node (lf 1843409) (lf 8707601867903835865096) (lf 1843409) (lf 1843409))) (node (node (lf 3154239495) (lf 3457359) (lf 3154239495) (lf 3154239495)) (node (lf 16174817457) (lf 105563719991326) (lf 16174817457) (lf 16174817457)) (node (lf 121509793800333) (lf 738675560569667598) (lf 121509793800333) (lf 121509793800333)) (node (lf 13282160193960349040712) (lf 1044936278015803404) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 118208171532423) (lf 116559171977244) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653868811560468630) (lf 9298239971626505338924) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8117540287063797563540) (lf 1130538757407031332) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129856913457) (lf 972878684514615316) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 15369281669) (lf 12886237248) (lf 15369281669) (lf 15369281669)) (node (lf 1581121) (lf 12214452278) (lf 1581121) (lf 1581121)) (node (lf 761883) (lf 1130534361507938372) (lf 761883) (lf 761883)) (node (lf 1112522164304265398) (lf 9076770951952484466724) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 13355786375) (lf 3326245) (lf 972891882009591878) (lf 13355786375)) (node (lf 8707709976289488486564) (lf 12080021532) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912455614601) (lf 882790748243132424) (lf 114912455614601) (lf 114912455614601)) (node (lf 8929278100447367282850) (lf 8707745983091911983112) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 3288457225) (lf 3440993) (lf 3288457225) (lf 3288457225)) (node (lf 11363716799950764785700) (lf 9298239963929923944478) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 100949364644899552838074382) (lf 1044920335231418382) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9224444023324234301610) (lf 9076842996352382992396) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 153937533632520) (lf 878297596391964716) (lf 153937533632520) (lf 153937533632520)) (node (lf 94905178124558540946620442) (lf 7896107279136445759534) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 122610110881991) (lf 101166882185264) (lf 122610110881991) (lf 122610110881991)) (node (lf 16175177937) (lf 936838892513165334) (lf 16175177937) (lf 16175177937))) (node (node (lf 100617059360903) (lf 1008918477656555596) (lf 100617059360903) (lf 100617059360903)) (node (lf 1597507) (lf 123158187999296) (lf 1597507) (lf 1597507)) (node (lf 1728667) (lf 118761215451224) (lf 1728667) (lf 1728667)) (node (lf 14020088513050675216444) (lf 9076770953051996094502) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 1335431) (lf 3195139) (lf 1044949474571255856) (lf 1335431)) (node (lf 15637881009) (lf 1135024764781297750) (lf 15637881009) (lf 15637881009)) (node (lf 117111478853765) (lf 8855401037858544992332) (lf 117111478853765) (lf 117111478853765)) (node (lf 1135030266232471756) (lf 1099008061853302892) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 11476770955) (lf 3506487) (lf 1071986467645800556) (lf 11476770955)) (node (lf 131404458745999) (lf 1008922871206674460) (lf 131404458745999) (lf 131404458745999)) (node (lf 1663051) (lf 698139315498287116) (lf 1663051) (lf 1663051)) (node (lf 16443547813) (lf 828743704692031500) (lf 16443547813) (lf 16443547813))) (node (node (lf 1946329093) (lf 3482023) (lf 1946329093) (lf 1946329093)) (node (lf 9002857885867424645268) (lf 7822239236948668891180) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8929188018558074372242) (lf 1098963531162615828) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507057627309) (lf 936856484162600974) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10671546511) (lf 900827139535339566) (lf 10671546511) (lf 10671546511)) (node (lf 4362575901) (lf 100067638165556) (lf 4362575901) (lf 4362575901)) (node (lf 5973401685) (lf 1130538758212337712) (lf 5973401685) (lf 5973401685)) (node (lf 7852433461) (lf 1071971070590697494) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 2483200005) (lf 3375377) (lf 118761215950936) (lf 2483200005)) (node (lf 15772000427) (lf 810734797835190300) (lf 15772000427) (lf 15772000427)) (node (lf 98531217821735768159698950) (lf 123159530176596) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 193520556818520) (lf 828743704423596040) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 81000834017453136196747268) (lf 3162439) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 7583703085) (lf 94568603549726) (lf 7583703085) (lf 7583703085)) (node (lf 114912724082885) (lf 972862741059141644) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638257831) (lf 6494001588452941152268) (lf 15638257831) (lf 15638257831))) (node (node (lf 2080563207) (lf 3383707) (lf 2080563207) (lf 2080563207)) (node (lf 135802102669463) (lf 1080958476085739564) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704470319301) (lf 138001058660388) (lf 134704470319301) (lf 134704470319301)) (node (lf 110620845065368920025317422) (lf 6493992585651732906004) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1466531) (lf 12080021539) (lf 1466531) (lf 1466531)) (node (lf 4362592311) (lf 8265105214304626065460) (lf 4362592311) (lf 4362592311)) (node (lf 123709622509781) (lf 138005219573878) (lf 123709622509781) (lf 123709622509781)) (node (lf 2023543) (lf 114361558663204) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1543577607) (lf 3522845) (lf 7969885260326791331908) (lf 1543577607)) (node (lf 90673421238059478307602444) (lf 864786790262095900) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 48933166948361) (lf 138004682096667) (lf 48933166948361) (lf 48933166948361)) (node (lf 1990885) (lf 8707610875103090622472) (lf 1990885) (lf 1990885))) (node (node (lf 5301985295) (lf 3424597) (lf 5301985295) (lf 5301985295)) (node (lf 3557187603) (lf 109961766567966) (lf 3557187603) (lf 3557187603)) (node (lf 8117504253868195217548) (lf 792718756098211854) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789388489) (lf 936856484028383244) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 963857191810515078) (lf 131952334995484) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953526453) (lf 7896017207143898185774) (lf 12953526453) (lf 12953526453)) (node (lf 9003002018649834291348) (lf 1130511269750145062) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1657386792527921200) (lf 1107986673335975956) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 8412526040113556504708) (lf 954873085252239432) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1441187619047702576) (lf 117659958689846) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 104576584825608356753915930) (lf 138002669551686) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 7852597337) (lf 7305703377987562766374) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 11208417415) (lf 3260711) (lf 1098992671576195142) (lf 11208417415)) (node (lf 8707709976289488437388) (lf 918839882200645660) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119311039013061) (lf 114359612276744) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047258181) (lf 972891877848842248) (lf 7047258181) (lf 7047258181))) (node (node (lf 149536802717708) (lf 3539297) (lf 149536802717708) (lf 149536802717708)) (node (lf 134702591025331) (lf 7084333445201925619756) (lf 134702591025331) (lf 134702591025331)) (node (lf 132506252353737) (lf 1130534357884059662) (lf 132506252353737) (lf 132506252353737)) (node (lf 68727060930661) (lf 6493929531958414721038) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 221203) (lf 918828892922937388) (lf 221203) (lf 221203)) (node (lf 1548443) (lf 112161863598126) (lf 1548443) (lf 1548443)) (node (lf 119311441649815) (lf 1130511270421233712) (lf 119311441649815) (lf 119311441649815)) (node (lf 16175145137) (lf 7969741119849947774998) (lf 16175145137) (lf 16175145137))) (node (node (lf 12416508069) (lf 13691543628) (lf 12416508069) (lf 12416508069)) (node (lf 680003) (lf 9298077857433082495048) (lf 680003) (lf 680003)) (node (lf 6510321749) (lf 129756331991148) (lf 6510321749) (lf 6510321749)) (node (lf 16980549821) (lf 891813893100847152) (lf 16980549821) (lf 16980549821))))) (node (node (node (node (lf 1597579) (lf 3326211) (lf 1107999869354557488) (lf 1597579)) (node (lf 1044936280432230564) (lf 1080987068958376032) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 8412670172896167502018) (lf 138552156323916) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6510338079) (lf 1108015258960576620) (lf 6510338079) (lf 6510338079))) (node (node (lf 13624500363) (lf 3350935) (lf 8707908156658962727000) (lf 13624500363)) (node (lf 8781505959783715651726) (lf 1080981565829988380) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15772262603) (lf 1130493675819008012) (lf 15772262603) (lf 15772262603)) (node (lf 7449944167) (lf 8559955859918876213260) (lf 7449944167) (lf 7449944167))) (node (node (lf 5704687637) (lf 3424633) (lf 5704687637) (lf 5704687637)) (node (lf 34638307581975) (lf 9298023798844391161900) (lf 34638307581975) (lf 34638307581975)) (node (lf 64327403610181) (lf 138001058545686) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104127393965) (lf 972891878251495438) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 8191210140077751713934) (lf 107214061289518) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389107765) (lf 105565196386356) (lf 8389107765) (lf 8389107765)) (node (lf 5973401673) (lf 108864000450630) (lf 5973401673) (lf 5973401673)) (node (lf 139104664576181) (lf 9076861016248450646038) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 10000343173) (lf 3522833) (lf 134154378739828) (lf 10000343173)) (node (lf 8633859947400709554314) (lf 783720896249823260) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 963880284776317062) (lf 8855446079352376918102) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15101321425) (lf 6493929528659879837704) (lf 15101321425) (lf 15101321425))) (node (node (lf 112159649513604) (lf 3457353) (lf 112159649513604) (lf 112159649513604)) (node (lf 106114751783085) (lf 9297942726354516951070) (lf 106114751783085) (lf 106114751783085)) (node (lf 112713566560397) (lf 1062934733606715404) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577781959) (lf 936845488911941644) (lf 16577781959) (lf 16577781959))) (node (node (lf 5838921751) (lf 95668450738204) (lf 5838921751) (lf 5838921751)) (node (lf 105015642742935) (lf 9298113870836938735660) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510599237781) (lf 1130512369127571492) (lf 121510599237781) (lf 121510599237781)) (node (lf 1080995317913796782) (lf 936845489448812564) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10773348923200854310916) (lf 1008913531129298998) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4228309023) (lf 131953475846196) (lf 4228309023) (lf 4228309023)) (node (lf 1008925627905638600) (lf 138002669535300) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 7986667575) (lf 9076689887159191650340) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 2617368583) (lf 3473695) (lf 1062963874422947908) (lf 2617368583)) (node (lf 97318390243469) (lf 1080959575597105180) (lf 97318390243469) (lf 97318390243469)) (node (lf 12101532535098123534344) (lf 1130485978969063432) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1990887) (lf 114361558433800) (lf 1990887) (lf 1990887))) (node (node (lf 783713206178758790) (lf 3359067) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12282388627) (lf 963857187447881758) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898083468) (lf 882790748645785614) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1080992019110461640) (lf 1062963870664851468) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7896026205551422750854) (lf 548892) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 499755) (lf 9297978763947629002798) (lf 499755) (lf 499755)) (node (lf 65426915254295) (lf 138002669289510) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507192107185) (lf 1044949472692207636) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10847144907794593103878) (lf 1135017065582231619) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12953575601) (lf 138550679928886) (lf 12953575601) (lf 12953575601)) (node (lf 2056413) (lf 1062958374113345606) (lf 2056413) (lf 2056413)) (node (lf 2056315) (lf 1107986674543935526) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1122313) (lf 3391789) (lf 8781623065464292442182) (lf 1122313)) (node (lf 61026184060943) (lf 12885426204) (lf 61026184060943) (lf 61026184060943)) (node (lf 119310502109321) (lf 1044920334828765192) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315693605) (lf 1098992667415445512) (lf 7315693605) (lf 7315693605))) (node (node (lf 1543675923) (lf 3342691) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447573) (lf 7895990184446622285868) (lf 103916265447573) (lf 103916265447573)) (node (lf 131956429430984) (lf 1130494775867523092) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129722466349) (lf 936838891976294414) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1269899) (lf 954857689941966892) (lf 1269899) (lf 1269899)) (node (lf 1564827) (lf 11677581358) (lf 1564827) (lf 1564827)) (node (lf 135804116164759) (lf 138002669371440) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986913395) (lf 8781442895090918227990) (lf 7986913395) (lf 7986913395))) (node (node (lf 11879637129) (lf 138549404860494) (lf 11879637129) (lf 11879637129)) (node (lf 1728707) (lf 9298113886230101524552) (lf 1728707) (lf 1728707)) (node (lf 6241820749) (lf 138005085552756) (lf 6241820749) (lf 6241820749)) (node (lf 16980517089) (lf 1062950678941237296) (lf 16980517089) (lf 16980517089)))))) (node (node (node (node (node (lf 1106053) (lf 16913400000) (lf 7969876242132420296752) (lf 1106053)) (node (lf 12416589989) (lf 1008922877850550356) (lf 12416589989) (lf 12416589989)) (node (lf 97926681079912863791333380) (lf 131954818023496) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8389369885) (lf 1130533263338471512) (lf 8389369885) (lf 8389369885))) (node (node (lf 13490004103) (lf 3522863) (lf 1071975472529522776) (lf 13490004103)) (node (lf 97318524510351) (lf 963882476215304220) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107668906121) (lf 1130534357481406472) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443580645) (lf 8707908112678497615880) (lf 16443580645) (lf 16443580645))) (node (node (lf 12013723795) (lf 3244397) (lf 12013723795) (lf 12013723795)) (node (lf 103915996881045) (lf 7379508371979579588652) (lf 103915996881045) (lf 103915996881045)) (node (lf 102158438002440724053245970) (lf 891797948303196180) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104127639757) (lf 7231916388498450808846) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 85837127663780156267462668) (lf 1080958479508570156) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1400987) (lf 117659421818926) (lf 1400987) (lf 1400987)) (node (lf 8191327264458147414166) (lf 1062946279485440048) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880243) (lf 1107986673470193686) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 872488965) (lf 3514795) (lf 9076770958549554233392) (lf 872488965)) (node (lf 1400875) (lf 16107044899) (lf 1400875) (lf 1400875)) (node (lf 1630279) (lf 16107044942) (lf 1630279) (lf 1630279)) (node (lf 15101321375) (lf 5534653800828964536328) (lf 15101321375) (lf 15101321375))) (node (node (lf 5167489035) (lf 3506497) (lf 9076870059731589120088) (lf 5167489035)) (node (lf 3288719405) (lf 16107044892) (lf 3288719405) (lf 3288719405)) (node (lf 42336231399437) (lf 101165472776204) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449927719) (lf 936831195260567564) (lf 7449927719) (lf 7449927719))) (node (node (lf 116558232961156) (lf 3375485) (lf 116558232961156) (lf 116558232961156)) (node (lf 11437512784544503480342) (lf 9298059827641410191404) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 102762974726248130400632900) (lf 1130531059885998102) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9298226494919463764140) (lf 1107999867072856078) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 15033958558) (lf 13087653934) (lf 15033958558) (lf 15033958558)) (node (lf 12953559213) (lf 112162266251316) (lf 12953559213) (lf 12953559213)) (node (lf 6510288981) (lf 138003206307928) (lf 6510288981) (lf 6510288981)) (node (lf 134705544077493) (lf 7305703376888051138596) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 13221601413) (lf 3424537) (lf 1098997068683182168) (lf 13221601413)) (node (lf 59926672416781) (lf 94563234840604) (lf 59926672416781) (lf 59926672416781)) (node (lf 48933166964805) (lf 131956428636256) (lf 48933166964805) (lf 48933166964805)) (node (lf 15101272273) (lf 8707538817509052563464) (lf 15101272273) (lf 15101272273))) (node (node (lf 1171471) (lf 3539277) (lf 1171471) (lf 1171471)) (node (lf 12953460909) (lf 8855256897381701435422) (lf 12953460909) (lf 12953460909)) (node (lf 121510062301325) (lf 1130538755796418572) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584161895) (lf 9076590794773249785868) (lf 7584161895) (lf 7584161895))) (node (node (lf 118208171532435) (lf 109962102112284) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651925142) (lf 8855446056262632734764) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510330671253) (lf 1071946881670430756) (lf 121510330671253) (lf 121510330671253)) (node (lf 1974385) (lf 9002803822876323872788) (lf 1974385) (lf 1974385))) (node (node (lf 15369347237) (lf 963875879145463872) (lf 15369347237) (lf 15369347237)) (node (lf 12819292335) (lf 9298059833138968330294) (lf 12819292335) (lf 12819292335)) (node (lf 761939) (lf 1062957274601717828) (lf 761939) (lf 761939)) (node (lf 135805928128694) (lf 1098992669294493732) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 9597689991) (lf 3227941) (lf 9076770969544670511172) (lf 9597689991)) (node (lf 130304812884133) (lf 918833285130780700) (lf 130304812884133) (lf 130304812884133)) (node (lf 110514274869385) (lf 1130500272620437512) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925283) (lf 936856483759947784) (lf 1925283) (lf 1925283))) (node (node (lf 783713206178758790) (lf 3318163) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 29140480991253) (lf 8855401012569777553438) (lf 29140480991253) (lf 29140480991253)) (node (lf 12322848423038629232654) (lf 138002669092878) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16040943819) (lf 8707836057283482812428) (lf 16040943819) (lf 16040943819))) (node (node (lf 153933104447496) (lf 10603749406) (lf 153933104447496) (lf 153933104447496)) (node (lf 516123) (lf 8855301942174068244526) (lf 516123) (lf 516123)) (node (lf 119311441748167) (lf 1130534359494672422) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507191877809) (lf 9076897043945958047764) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 15503581351) (lf 954875284275494988) (lf 15503581351) (lf 15503581351)) (node (lf 12953526449) (lf 9298113881832055013440) (lf 12953526449) (lf 12953526449)) (node (lf 1826971) (lf 1130538759688732742) (lf 1826971) (lf 1826971)) (node (lf 2072701) (lf 1071971071664439334) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1597573) (lf 138554573062336) (lf 8560181059691454447664) (lf 1597573)) (node (lf 15637880997) (lf 14228414548) (lf 15637880997) (lf 15637880997)) (node (lf 125907840344261) (lf 9298113888429124780108) (lf 125907840344261) (lf 125907840344261)) (node (lf 14832804045) (lf 1130533264412213352) (lf 14832804045) (lf 14832804045))) (node (node (lf 1006739467) (lf 3424565) (lf 1071984268622545000) (lf 1006739467)) (node (lf 131403384971407) (lf 117653516173340) (lf 131403384971407) (lf 131403384971407)) (node (lf 8560262138234951729288) (lf 1130538755527983112) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676933) (lf 7969633027961332547596) (lf 15906676933) (lf 15906676933))) (node (node (lf 1220629) (lf 3375473) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759956) (lf 98967589650476) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309215443) (lf 1044920335634071572) (lf 16309215443) (lf 16309215443)) (node (lf 132507057823917) (lf 114361558482958) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10551960982613777399830) (lf 11544059948) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548349) (lf 138550143057966) (lf 1548349) (lf 1548349)) (node (lf 9076798001593970114710) (lf 1098975076504469552) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566579) (lf 972891878788366358) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 1409392645) (lf 3522827) (lf 114362498351174) (lf 1409392645)) (node (lf 7181033515) (lf 16912449603) (lf 7181033515) (lf 7181033515)) (node (lf 47834057990151) (lf 117661971955796) (lf 47834057990151) (lf 47834057990151)) (node (lf 1585320401457348696) (lf 936826796945555464) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 5167620109) (lf 3195205) (lf 9076897092324469669996) (lf 5167620109)) (node (lf 7583703087) (lf 7527046288075924013086) (lf 7583703087) (lf 7583703087)) (node (lf 12249124496039062568972) (lf 1130512367516958732) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040927463) (lf 936838891842076684) (lf 16040927463) (lf 16040927463))) (node (node (lf 1237015) (lf 3473789) (lf 1237015) (lf 1237015)) (node (lf 135802505339063) (lf 8265060173910305767468) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974726248130400518164) (lf 1130538756467507222) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129856929839) (lf 6493929535256949604372) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1351843) (lf 954870335466537012) (lf 1351843) (lf 1351843)) (node (lf 16980091053) (lf 8265096207105371308084) (lf 16980091053) (lf 16980091053)) (node (lf 6510288969) (lf 138004682702958) (lf 6510288969) (lf 6510288969)) (node (lf 1103514964915290292) (lf 8707655926492527198244) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 7231862348606289805445) (lf 3440925) (lf 1108015263054217324) (lf 7231862348606289805445)) (node (lf 90673421238059478307651620) (lf 1135001672419213340) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48933166964745) (lf 96767426125872) (lf 48933166964745) (lf 48933166964745)) (node (lf 106994141370981130044981282) (lf 6494001586253917896712) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5301723143) (lf 3539279) (lf 5301723143) (lf 5301723143)) (node (lf 1080969475564880044) (lf 7896107270340352737310) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 130305886822541) (lf 1130493675953225742) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506789404873) (lf 1062950676525318156) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 118209782210711) (lf 116553870237724) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115288719541) (lf 131952938975276) (lf 106115288719541) (lf 106115288719541)) (node (lf 9003002018649834406036) (lf 792724804284579878) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129722695729) (lf 1062950677062189076) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 99517413499013) (lf 12885450816) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047702576) (lf 8265096208204882935862) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 778323) (lf 1130537660042870852) (lf 778323) (lf 778323)) (node (lf 7986913385) (lf 8707908128071660404772) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 10134610055) (lf 3162407) (lf 1044949476047650886) (lf 10134610055)) (node (lf 8707655931444491223180) (lf 900819985864507420) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107668906183) (lf 1130511267736879112) (lf 128107668906183) (lf 128107668906183)) (node (lf 1876069) (lf 936857583271591944) (lf 1876069) (lf 1876069))) (node (node (lf 3288440841) (lf 3473761) (lf 3288440841) (lf 3288440841)) (node (lf 11363716799950764785684) (lf 131951999451166) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 123709085556937) (lf 1130531059349127182) (lf 123709085556937) (lf 123709085556937)) (node (lf 1941613) (lf 9076861010750892507148) (lf 1941613) (lf 1941613))) (node (node (lf 1269787) (lf 819749701120606252) (lf 1269787) (lf 1269787)) (node (lf 1564861) (lf 109962840309806) (lf 1564861) (lf 1564861)) (node (lf 135804653084887) (lf 101166881923120) (lf 135804653084887) (lf 135804653084887)) (node (lf 16175177905) (lf 7969732112650693017622) (lf 16175177905) (lf 16175177905))) (node (node (lf 127005875364007) (lf 1008918479804039244) (lf 127005875364007) (lf 127005875364007)) (node (lf 565315) (lf 131954281152576) (lf 565315) (lf 565315)) (node (lf 2056395) (lf 138003206504536) (lf 2056395) (lf 2056395)) (node (lf 14020088513050138345532) (lf 8707908129171172032550) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1062963873080770608) (lf 1597575)) (node (lf 15637815433) (lf 14362001475) (lf 15637815433) (lf 15637815433)) (node (lf 125907571875973) (lf 117661435084876) (lf 125907571875973) (lf 125907571875973)) (node (lf 1826911) (lf 1130537662727225452) (lf 1826911) (lf 1826911))) (node (node (lf 13624254603) (lf 3359035) (lf 1108015264664830060) (lf 13624254603)) (node (lf 7010555477762724118670) (lf 1135023662652096540) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5302231115) (lf 1130484879725854732) (lf 5302231115) (lf 5302231115)) (node (lf 15369543845) (lf 7231790286609372577804) (lf 15369543845) (lf 15369543845))) (node (node (lf 3557007381) (lf 3539313) (lf 3557007381) (lf 3557007381)) (node (lf 1499191) (lf 100067101294636) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 1130538756333289492) (lf 1744981) (lf 1744981)) (node (lf 139104127590605) (lf 7969876223440722624526) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12819095703) (lf 918829992434565166) (lf 12819095703) (lf 12819095703)) (node (lf 8389140541) (lf 7527136372163099492404) (lf 8389140541) (lf 8389140541)) (node (lf 5973401685) (lf 107764488822852) (lf 5973401685) (lf 5973401685)) (node (lf 68727329169461) (lf 1107999867609726998) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 4630683653) (lf 3408145) (lf 127557308973160) (lf 4630683653)) (node (lf 11745452171) (lf 918821190502694940) (lf 11745452171) (lf 11745452171)) (node (lf 127008023060679) (lf 9298239993616737894484) (lf 127008023060679) (lf 127008023060679)) (node (lf 193520556802136) (lf 936830095480487944) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 112711552835723) (lf 3211591) (lf 112711552835723) (lf 112711552835723)) (node (lf 7583834161) (lf 6641611579735509680158) (lf 7583834161) (lf 7583834161)) (node (lf 130306155323595) (lf 1130522263121756172) (lf 130306155323595) (lf 130306155323595)) (node (lf 16577847527) (lf 828753600296828940) (lf 16577847527) (lf 16577847527))) (node (node (lf 3691241495) (lf 112163272884259) (lf 3691241495) (lf 3691241495)) (node (lf 100617327796375) (lf 1135001672419491884) (lf 100617327796375) (lf 100617327796375)) (node (lf 117112149942421) (lf 882795697320525860) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192090799) (lf 936838892378947604) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1351717) (lf 12080930868) (lf 1351717) (lf 1351717)) (node (lf 4362592303) (lf 117659824472116) (lf 4362592303) (lf 4362592303)) (node (lf 119311441764553) (lf 891820488761327684) (lf 119311441764553) (lf 119311441764553)) (node (lf 7986896983) (lf 936856485638996004) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 2617319431) (lf 3359007) (lf 8560181070686570725444) (lf 2617319431)) (node (lf 97318390292621) (lf 918829986595848220) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729259970569) (lf 698134917183275016) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876163) (lf 828759097586614280) (lf 1876163) (lf 1876163))) (node (node (lf 43433863667727) (lf 3539285) (lf 43433863667727) (lf 43433863667727)) (node (lf 12282405043) (lf 8855355976573503766558) (lf 12282405043) (lf 12282405043)) (node (lf 8707800064226900869260) (lf 1130500273023090702) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175145189) (lf 936857583540027404) (lf 16175145189) (lf 16175145189))) (node (node (lf 963870386419851410) (lf 138549404860444) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 105565532897460) (lf 98967723868206) (lf 105565532897460) (lf 105565532897460)) (node (lf 1761367) (lf 891803996086911014) (lf 1761367) (lf 1761367)) (node (lf 132507192107241) (lf 936856484565254164) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1368103) (lf 963880282359513160) (lf 1368103) (lf 1368103)) (node (lf 175926223028272) (lf 9298167919530025418806) (lf 175926223028272) (lf 175926223028272)) (node (lf 1827037) (lf 972886381565771846) (lf 1827037) (lf 1827037)) (node (lf 206716105818200) (lf 936845490656772134) (lf 206716105818200) (lf 206716105818200)))) (node (node (node (lf 13355901063) (lf 3309863) (lf 1107999870830952518) (lf 13355901063)) (node (lf 1433647) (lf 954868679756480540) (lf 1433647) (lf 1433647)) (node (lf 128107132035269) (lf 138002669043720) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047258149) (lf 1044949471886901256) (lf 7047258149) (lf 7047258149))) (node (node (lf 149536802717704) (lf 3162467) (lf 149536802717704) (lf 149536802717704)) (node (lf 99517816152213) (lf 7527055302971760164908) (lf 99517816152213) (lf 99517816152213)) (node (lf 123159329734856) (lf 1130537656418992142) (lf 123159329734856) (lf 123159329734856)) (node (lf 62129722662989) (lf 828744804337893390) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 221195) (lf 918841537910636588) (lf 221195) (lf 221195)) (node (lf 2056381) (lf 963865983540903982) (lf 2056381) (lf 2056381)) (node (lf 135804250415255) (lf 891809493645049904) (lf 135804250415255) (lf 135804250415255)) (node (lf 16174948529) (lf 828759098526138390) (lf 16174948529) (lf 16174948529))) (node (node (lf 11208532105) (lf 13690830915) (lf 11208532105) (lf 11208532105)) (node (lf 1614019) (lf 112163608428616) (lf 1614019) (lf 1614019)) (node (lf 6510321741) (lf 138004548681836) (lf 6510321741) (lf 6510321741)) (node (lf 16980484317) (lf 114361558761520) (lf 16980484317) (lf 16980484317))))) (node (node (node (node (lf 1335443) (lf 3350935) (lf 8560262124484747264048) (lf 1335443)) (node (lf 1044931881714614408) (lf 15033720928) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 7822338331541218279556) (lf 963886874261880910) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6376054863) (lf 1130538762238869612) (lf 6376054863) (lf 6376054863))) (node (node (lf 7453250302387237781643) (lf 3375425) (lf 8781695132953935151192) (lf 7453250302387237781643)) (node (lf 8781505959783715618958) (lf 14362001436) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13758980235) (lf 747682759690207244) (lf 13758980235) (lf 13758980235)) (node (lf 7986815079) (lf 9002677717688710758412) (lf 7986815079) (lf 7986815079))) (node (node (lf 46732801187861) (lf 3449251) (lf 46732801187861) (lf 46732801187861)) (node (lf 65425170161703) (lf 105564659515436) (lf 65425170161703) (lf 65425170161703)) (node (lf 48933972254741) (lf 882790749182656534) (lf 48933972254741) (lf 48933972254741)) (node (lf 9298240007368016167116) (lf 1044949472289554446) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 15101075615) (lf 1080959579020197934) (lf 15101075615) (lf 15101075615)) (node (lf 4094009373) (lf 9298059832039456702516) (lf 4094009373) (lf 4094009373)) (node (lf 5973401673) (lf 138001998348358) (lf 5973401673) (lf 5973401673)) (node (lf 134706483601589) (lf 6494001601647080685604) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 11074084997) (lf 3391763) (lf 135253890367606) (lf 11074084997)) (node (lf 1417261) (lf 810742494416699420) (lf 1417261) (lf 1417261)) (node (lf 1035937878814244998) (lf 9298167937122211463254) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1843423) (lf 828744803935240200) (lf 1843423) (lf 1843423))) (node (node (lf 918828891447050372) (lf 3375437) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 132503030849709) (lf 7379508364282998194206) (lf 132503030849709) (lf 132503030849709)) (node (lf 130305886871693) (lf 1130533258238197772) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577781927) (lf 7969786150348663422988) (lf 16577781927) (lf 16577781927))) (node (node (lf 47832446984211) (lf 107214061027356) (lf 47832446984211) (lf 47832446984211)) (node (lf 135802505322663) (lf 116559775957036) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704738771141) (lf 114360216412196) (lf 134704738771141) (lf 134704738771141)) (node (lf 1080995317913796782) (lf 7969786154746709934100) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10773348927598900822020) (lf 12215148598) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4228243487) (lf 138550545711156) (lf 4228243487) (lf 4228243487)) (node (lf 123159866687700) (lf 972885282054144068) (lf 123159866687700) (lf 123159866687700)) (node (lf 135805995245751) (lf 972891879727890468) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 4764852231) (lf 3490079) (lf 1071971073677705284) (lf 4764852231)) (node (lf 130304007577765) (lf 1135002771930857500) (lf 130304007577765) (lf 130304007577765)) (node (lf 12101532535098123517960) (lf 738675560167014408) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1892547) (lf 972878683709308936) (lf 1892547) (lf 1892547))) (node (node (lf 86871016292486) (lf 3391835) (lf 86871016292486) (lf 86871016292486)) (node (lf 16308953267) (lf 10603839518) (lf 16308953267) (lf 16308953267)) (node (lf 61028197556295) (lf 1130511268139532302) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449976939) (lf 1071971069919608844) (lf 7449976939) (lf 7449976939))) (node (node (lf 1543675913) (lf 1597468) (lf 1543675913) (lf 1543675913)) (node (lf 499739) (lf 100067235512366) (lf 499739) (lf 499739)) (node (lf 65426780905495) (lf 1130522264866586662) (lf 65426780905495) (lf 65426780905495)) (node (lf 16175194345) (lf 9002983966861419020308) (lf 16175194345) (lf 16175194345))) (node (node (lf 10847144912192639614982) (lf 13423108168) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1581247) (lf 7896107289032050409536) (lf 1581247) (lf 1581247)) (node (lf 1810587) (lf 1130533262130511942) (lf 1810587) (lf 1810587)) (node (lf 1024123) (lf 936856485773213734) (lf 1024123) (lf 1024123)))) (node (node (node (lf 73735) (lf 3457325) (lf 9076770970644182138950) (lf 73735)) (node (lf 61026049777679) (lf 954873077803057180) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595131529) (lf 1130531058946473992) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852564549) (lf 1107999866670202888) (lf 7852564549) (lf 7852564549))) (node (node (lf 82814444134824463330082835) (lf 3178857) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702859493557) (lf 8264925065921484406828) (lf 134702859493557) (lf 134702859493557)) (node (lf 1080987069898653896) (lf 792718756500865044) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 68726792233005) (lf 7969732108252646506510) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10478020865789331144716) (lf 954870334929666092) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2056383) (lf 7896161322331974303790) (lf 2056383) (lf 2056383)) (node (lf 135804653068487) (lf 972874286937866288) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577896691) (lf 891813891356016662) (lf 16577896691) (lf 16577896691))) (node (node (lf 15637815463) (lf 138546787237955) (lf 15637815463) (lf 15637815463)) (node (lf 1613893) (lf 116561655005256) (lf 1613893) (lf 1613893)) (node (lf 8389369941) (lf 138005219770486) (lf 8389369941) (lf 8389369941)) (node (lf 16980517057) (lf 1071957878195994672) (lf 16980517057) (lf 16980517057)))))))
set_option maxRecDepth 524288 in
private def p36999 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15cc21d415b88ee1a2436e415782b6004c0ab47ad82020492394c7b30caa1eb2392c7290ca61c92911c4ef0c161372910c7df0c0602c48d186ff04a624bc43fc91510fd487e3c9879517cd48761148282a4371a5c0ea45378a6e17ca415c2b51055486604980baa42f1dfc3d552158efe1a4c3d5521386260d5a0f8c3c9079607c2908c3c70685483e3358022a41b04040aa520b9d963b343ea8ed0a4131944329873ca3ff47fc81b520781aa1cc47915205a10e480e841874921092a260588a88a4030bec09241bd835600c412581bca3ff40d43ea903ca3fb024c06e51fb812602fa3e5c7e110111f1e3e3865d0f9547e680b90190e9240528fbc1b123eb1afc0f844b3878612ca8f9d01b202a1f5480951f181c208cc04982729127247c44951ef84da09d411980bca3db1f143e183410b0d47ae04980bca3d305f405e51e78a161e2a8f2c09301bd473e8e79014a3c70bcc0925001a0023fea8f0c1b30466008a8efc0150cd94146356891987e210c2434d0510faa41223ccc3f100ca10ca340c68103821e64434890d1231477616b838ca0831f4482051db8096049a8ecc1b10d7619b2445c91b1115475e36681dd23ab1d0447f51978026465a8e9c7cf1bfd474611882968a4f149c49688d5923e2352867c7df219d473e80d87cf203947361fb847d0082108a8e5c66d0fc61e142f9486f87e206b443788b503be1ef421951c988f61b728e3c1ab225207028e2c3b707a124a64948821904223ac318491d925a1f5c411c8231239470e1cb87eaa38317e43f451bf87de101a74bc03100723a5a8dec923116946ee0d581bc8fd71f7c3f551b980d2022a8dbc21d044a079404551b5852e1cfa8d9c6af0db946c63f187810be546be118809901b946b60808126818b125c2fb84ac8183030400480c4a357183c20684d4a35305cc1de8137031d469e0b983bf01ae06428c6c3b7231946963d0879b0cd9468e1d086ff0fdd44ae47888f3114d12ce11882bd053912be25785c9096504b63108173027206342b0912b10b504a6094800b02594686025841e902f0064009862901bd205600288171029110e03b8442908f247c42351958c9215d48ca444387f2160c35e8442a0033fe43e99000a33f1a2420e519d8cee06f28b4c3f922d11d9e3b380e48a8b15cc22045358a6a15142f9519b81320a2c06e5199832a05548cbc01901bd465623485c0a3270b7c1c651918c1e13628c7c2d7068946260ca918901b946361cb83d4a31740d481b87d3207d462600c8154a30f192c0d35185820205628c1c3eb230319340d3517f87ee06bc0268022a2fb14242f9517b8c86130427b4cf399ea33cc2f9517990ca24028bbc697009a1082458c8e7116145d60ca815300320372432c92510c945ce0ca80e2a2e31dfc3e4516f85ca0d5a8b6c46b22d71acc8b151698aea11a4220516782060e328acc10100920c24095486d832a456240fc81f10d9027e0be809ea2cb0fe421e516387f210fa8b0c7f3101d457e35c86c1053145561fc9154a29707140114857a296215a8aec82510b9456e34887228fd31f7c3f4515981be00640a951578dc21cea8aac6c1087d454e0d881f0a2a3041c0a9514f8202054a8a6c23105760a728a5c93511d14526118829ca28f183c2a651458d7a450e1fc8442a28344b4319513f87f21b04221513d83621b040f8513b8c1613bc26a51398e3a2ca289bc5090aa520ce48d8832919324d446449079236241a89ac77f0f5144ce30584d4a2631db43b78769202944be49288ae91b324d446c48cd909a23aa412c825119921f6495887ca25b4334475512b9046236a894c8b111ce21aa893c61309b544961d390faa247223c48f884ea24322bc4928900a23f05e40be80dea23b1e4c1ce87eca2371b843905119911e247c49651178d6e1cea88ac2310531444e35886dca22308c438d81c704d9443e34387ab0cba1b72886c6510f89442e32e86630e75442632886530e75441e4298930a20b028437790faa2071adc3e251018246106c2aa4913904a244a86dc39f21b543c61cd90f0a1ff0e0415050fd836606d41c650fb846209c287cc86f124622b287bc49f0be543d63f083af0e3a1fea86ac7df21a943ce03780dea1e31f7c30387930fd943be48783d2a1db209441c80f4a1d72284426c92b109920ee48783d0904f209c41d50e98386439e1d5826a911b24ac44650e587f60ff42f944b9897217ca871c5950a0614aa870c2b707a9437e087878d0a9d437603b843ea1b7181c37d87eea1b30b5c86050c981a6188c86450c184620eac1c6491182e2181c0c1490fa19a2282415c7df07421bec3a8890f122220ac41088c912521fbc2e290c0a1af20ac46c8560a1ab181c3f648f78d26108a3a1c8630e83248c43740e58e82196c3a140e381c6004407248a987a220a641488a8910f20a44434813902623dc3274885922a2212441c9351105434e284854ea1a3072411050cf8ea21fbc48890cd925624a2865c06701bd43260b982b707720f540c890c7913e431649a885690bf23cc42f50c3814209c2860c5c909d142fe1d5826c90a7209c42950bd82e202b40c290bb81ea42e6426892b106d0f6630d863287af0f641ac83d6a16f05c42fd8395030542d60b9861d0772063a859c2ad0e621d4a31bc49d09a518d631b85c50c6942c637683870be5) (ReplayFast.packedGroup 6 0x1b7c8848fc48a6714cc2f9525f9f8218e43448fb700f611549718fbe8c733f0448d86b307f201ec22286391f7e058c86ed0dd1ed918e696781ad00ae4b9c7e486ab03be21c449288f900f611147e0891b0d661b747da92e100ee3db40af8f3724be49fc7e38fb70efa19fc1f78638a5cf01ec2228fc112361acc9728f6d254b4b8c95252e587f201dc2c18440a5c73f0448d86b307f24b8c03d52cf9f82246c35983f900f611149678fa0887f01b421f52e3888a1eca970c91b00f611148b58fc0a59f01e421f491b9f82246c9678e4aa5730f340d04bdf8ebe1b7231cc64f0ebe1da431c491b9f7201ec2258fb7089e3efc95c8fc124fe3cdc7da891b1f52057c5ef8f6ca5733ee403d8fc11f6a4ae47df844f0432392a95cd2b9123708547e0490b9236242a95ccfc104324ae296fc2470cf612a438052b99c963ea495c8fc100f6112c7db927f25bb3cdc0af8f6ca5b71114045527f8d1249fa96cc237052d4b260ca8154a5634b4479b52a18082022a93fc54124fd225e32585c28a8b24d444b836c80f73f042a2807b1f6a01cc77e806d1c9603b496452858d664a8203dcfc11f6a086403d5281894a02f2938d2b1239a3eda03dcfc10a8a392c7da807b17be4b22930c3ab06252f7e03780ed1df918e67e286df1f8501ee7258f6d02c63efc940815f1e6e4a1403d8fb91f421ab40d68fb500a2001c009821525823ea47e486b101de3abc31c9271024a049c7db835106aa49840d4928703ba16d42dd813d05562f7a96bc77f0f854b5634286e10eae1c8a941d2b125054b4e35284e512314b4601e808a8a8b15147258fc1259f08647da52cd8fe61c7a2aac3f90d6611cc21f45518aa217642aa52cb874e09aa95ec3f708454ab62f485e30b094a261b982968d5300ec04545459f823ed42a28eaf01de4b222a2c6a91f6a15149448f6d245a3efc0b28f3700864af49568fc6a57b19e433f8fc3257a3eda944d2890d514abe1fb8047255d1aa67dc8fb50d524b2610a8fa8a56315042a192b11f6d18e63378d411a7e18e2354c0ef1d5e03b477e86a91f7e05940b18fb51e6e3db402181950f5a4b1e1aa81a08d5303bc75780ed1dfa15143378d411a7e3ed41018fa10d523f2431cc6391f6e19fc7e3877f258e3cdc0af8f6d032a15dc19a8156a58f0c142a187ae85e70bf4179838ca57303bc75780ed257e3bf2380c6df0e0115162a28eaf01de4ae22a2c5451dfa03b495c522d8d660fe491646418c8214f42e1522d88de48b22a2d2bf0a894b160ca80de8a8b3db42a28fb925131acc1fc816325123efa961c65f0cc2008a2a2d2850a8a3e82960c3f1064248cc9439259a4b222e22a2c5451f924ae4354c1ad0d52016407680ef1dfa3abc96088b911ce21dc94381dd062e0c8413b91751ed94b061f892331eda4afe0ca91e4a57b0fe4342804708ca4abe26784208a8b4abc2a252bb899a12f42f952a18d124a8291fc5790be515167d480ed1dfa48fc7dc85451f7e3ed40b18f6d0b060cd42c64817902e17ca91fd285247e4ae69578fa8a47f3e8402b807d054603b4077821b1dfa3abc91f8fbf25721ab41f88057035a4a9c13b81dd10f2227445d84330ab621b47b652b98d5a0fc418b8335250e3db443c855b113a22ec219523f81de3abc0768efd01261ab402b81ad0d62350469f92810c723edc91f926103ba4ade13b80e0a4c303bc75783f110e221e4492889d115e22ec2038409086612942ab92b522e2498291fc3f100ae0c5c19a92871eda21c449288af247e057c0218f368c730fdc344847b008e108421184cd097a14c42f9856f0c7217022a2c3f90d6211bc2a252b5808603b48f58efca567010c05e52b18cfe3f1a19fc05924ed0ce619c833f07194abe10a8fb4a55b0c143d652ab924a23e432752a98a920c143d752a78126038212bc043012a095c05d52a582c63efa951c6e10e454a8623286dca53f0fbc0168408a53b1b8439f529b8d5e1cfa94cc31702b149fe1fb927ea52f492c38f52958aee4612949c84d10b14a4611c838ca51f00b4924528d835a1aac19081dea5171acc1fc928988de10fa93fc04b24fd4a1e0d686ad03bd20b64168090a50b080c7da52838a2e15042048fb6a503009401680291e6e3edc2a083f70d1249fe23d8422a4fb09dc073527b917249640ee5279808646b293bc3f10d52156421952138792484a93ac007002e1a4c29f8422901f0b2440752738c962022938c007002649be2a08126a4db192c2df526b84c2095c1c652698aee499e32585c0a4cb059479b5263a25e22da930cfc70a4a3cda92fc007002649762a1925b860a04aa92cc8e710ed495e0d681df2476077418b8fc904ee1adc88192558cc61cf2929c6630e8949462b8856b0be5493e13d81dca49b1c84925c6630f5149261f7867f0a3a10222c6c19502ad162e2c585e10b19455603c9154a48f14242c452458efe1a4c33652438a3e1022920c6930a7e473247bc3f711ed48fe0168407094a03b40778efd23d63aba91ec04323d548ee190922ea4730f940d052378faa3ed41828fc6a46b00ac0138eaea4671aa42af8432a3c7010c00c809523c60e321a5c6bd00da11021a4c34906f20d2a918c03b23f548be0d69228a45b15d4220522b8016001c0a952298d4601840ef522787f210ea912c073087d0c560e4812306230c541b883108f67)) (q (ReplayFast.packedGroup 6 0x1bb63f286ec88830fe422042e3836a0b8a28ac3fd0a2906760bc819c8ff71f843fd490d87464352210c3f7084110761fb841c920b1af4972487980f244f2420c3f722ed108e30990f4880f1314210414387020dec1a2407b80f63ee420380651f42017c77e8423028601a4420886d029e078c0714841884601ec7dc840700be3bf47258142899b14242c2407b8846050c03d8fbf08e24b3203dc14300f61f4c3ea8fb51f923f1c2c186bd066a45c213ac10124b5050e0a18fb484df09bc1b982748287108c1008142887b119c8b141439eda108c03d8fa1035a0184203806d1f6a050c7df82131f5224349148879113a2414420807b080e1a8c211844508ce3edc33a86cd087a1332486c061080e050c7df831706423f2435e926c90eb114c9214841a2c610f603d86bd249d050e2118061080e01b403d847108763f24190922f10ea2434420843d256203f40a1818912370fa48c3443d884611c403683f90aae10f244bc06d22c521be01b92428c73049400c80ba887f1ae48b1443b88e20fe42b9834a880f108c03d8fb90876101c222844d08923efc7db92411f8e1f3c48d440788763ee4211807b1f6a101c7df87d30faa3f247e38201066a1dfc7e08fa0880f3ed42038fa90426108a203c43b1f6a497479b929500f63ee435083f10846225c7e487cf1f8e49047db803725c63e84291886f1f8a248c45688ff080e10fc36684a51f861d1c31c49038dc21c7a44bcfb5087615dc93d443b80f63ee42118d3f1eda225c79b81611f6a3efc21d844508923edc02092411f8e1f3c7e4864b07d217042b7808b034e019c0ce837906de484a21dcfb5084646647b688971e6e05847df92951f6a10ec96e8fa0912f225c7d4842304263ed244bcfb900f6240c222844d0892225c7df49039eda3ee403d92e31f424b047e4843b0cde19cc33a91d51f8e3edc7df85490efe48dc3d7443b9f7201ec9608fc90d420fc42918fc50d6e10ec44e8879250e04f421988b911ce240c92b52e3a5ba3ed2970c19702a54abe34792aea1b30f1c86c52dd8402108a967c19501b94a56211807b0ce619d47e392411f6d225e7db8541112d495e03d86a10a461b347e287470d6e495c21d9283913a21e292ec423007a01ec034810124ba3f1c3e78fc9066a4a52938c03d2371475e24f84d8a3ab108c03d866f0cea49c27e0c42300f6440c7e28fc12333084c7d44fc1835a1a841f8827b03ba21e444e88bb0866155c3e3492587d2069a46dc067011522d600480e0915f1adc3e1443b80f61a84482843a8a4706b413d874d23ad10c68ea86cc881300dc1f8890111fe249449188af116a101c20484330862148c28d861f092e175446d85609c9701a48cc443b899a1b32211ce4b00f60f8422b8fb707ee11647df84511f72111494185410096108c32886931f8e10ec2b98fc0a507392c03d83e108b23efc2288fb9088a4a0c966c57524cd4a0e96e8e4a8f671af43d9526591d6234e49588d287c34b3493283e11f7e4a0c725524387de19d492152cd9f6a49942ab83e11f7e392c03d8fb907e21a8402c8433116e249445787d51f8e059479b807b0fa63f246a08fb70cea00b42d58408a56b43ac1e752659f6a0f847df8e4b00f61f4c3ea8fc91f8e1dfc95a8fa10d46015c0b18f6d066a45c488186bd1f8a3ee48fa8efd00de4614932523f87e248fa95ac6bf066645c22a3c3eb035114de2a3853687c33ed41f08fa925530f9c32581a8a54b0fbc20441df835a077a93dc3350f8d47d60d692d304fe49ea757c6b725390d0603a81b1068247d21f0ce4b1d5e0f82941c07b02c63db42c1924ea4db01ec3ea8fc724d31dfc3e24eaf80f6058c0b28fb51eda3cdc08087d51f8e0c140778eaf24bf010c092524f8fa63f2291fc55b086548d60d6924e91b7236c48f88e0a2c3025c2f9513f80e6450a86ec6750d3a1d3436643e187c23efa410c82111a53f063e78fc89a831dfc34992a8899b01ec3a3874f0e9a3f0c8ab8fc487c30a8c03d86c5044a13347b6821f1c960cc403a8d411a7e03b477e819522ea45448cd8291071a0f840d0491ba4d23f22266c2a300f61b14112821f1c96057c79b84cd00f21b048b1844508c63edc33a88170b7215cc7e4869f12361b343e787470e9e3f1c7e183e922c1246e016807b0cea0fbc4808925115e101c25280ef256a3aba40bc079227d1336725815f1e6e015409782a300f61b1410f891b091a1504936804b07ee06c46a08d3f01da03bc77e8eaf00e2024c95a8023099a12f40828816923701ec7dc84510d420fc432092670aae10cc45c88e71206246c7e08025005a48d47db83f70a82468421184cf0cde10fc7e14fc180f63ee435083f108a2155c21988b7124a22bc0d88d411a7e4a0c2e180ed01de189477e8eaf21ca163c038809300861444011491ba4ce19046a08d3f0ade15a487285f3123600b491a8fb70a8212f48d0491b80f61a841f8845124ce155c21988b7124a22bc94188968c731a3437092cc887f1d3c366407b9f82246c35983f900f6111431c843f1c9518e67e0891b0d660fe403d844521ba18e49678321254a3f222bfc57f247d48b643c864f113a23f247cc077245918e67e08fb5042a3ea431c86891f6e0fbc3428fc30d0e3f1c36b866f259e015c0d6891b25c201cc77e827903b221c449288f924be3f24355877d0c9e) (q (ReplayFast.packedGroup 6 0x8fc7b2803511cd4c1602d84dd20564b8c0358ff100ce3cb48ba9097090621dc45c80510866155c98152e3811a00ec045805b0906425a046d04f00b613748158eef25c63e74106821904023f448558ff1048600c4351806111ce218c3a092131e5a019c982844508e202348405305a09e08047f884dd20564b8c7ce8061043242ac351820d1fa23bbc018824311ce218c3a092131e5a019c0ee8277116b22d404552e39dde413c26e902b041a08641008fd121563fc433b86a325ee218c3a091751e5a425c02d848325c6465484053038c921702980d1bf22421b3297bc031048646ea971c06500d21374815808b0012009401f803b1fa23bbc12191bb25c6218a97ac64709f9226e46a889aa5e719448b152f1875643ea86ac86512021b3213ac8b3103e06fa02dd0a500b6435484092f704ea4bc485552b780ca1ab491a50af8a3e4a9213acfd1215e09d482750af89ba40ac0128041007a00ec8358f651dde147c12192b684eb1134350806909ba40ac04582011fe201943ea90af04ea41ac23c909684eb4bcc28b851f04ea3d92979c0390cee4adc95288ad225e1d0448081dd05521b32977c8ff237a04fc2ab8432a5cf080c82750d580b601a485284dd205643540128041007e00f401d906b1fa23d94777851f0486440412192b722d642aa95bc45325f9440622292fca1ab016c97391b880b7016c840806d25de3bbc01d92e70115016e7ce92b71e5a4bbc77790a525e64bd42ad805b0076137481582790d5a435485591010ab610cc22392f9a12e41ac3448406a1ab1ab422690d508654bce7ce855b1e5a016c26e902b088a4be485586a1086622ec94192f324263fc297cc485212d4ade9778eef1f3a429498092f5088a4be4030809300ce156c356843311764a0c95b5301a5de3bbc97dc0670d512f7e3578bdea5ef083482752ef9f3a429497b8f2d25f64bba97fc03f01154bbe03392eea5fb1a0c8dd912925494bee97b8f2d088a019c7ce84dd20564bcc7f8904f041a08647e890ab0062090c4738863011a4be69739080a5ef1374075902aa5eb3fc4979c201209d4bc610c904ea5df022c01e81611ec915560368554a5db0f9c82752eb80da45aa974c64d09f94b9e2369096a5330a2495344dd8426413a26bc4d70bb6137209fc74125ca3efc00c9298811b1ab403281ad07e21d048de92e51f7e10cc046813f10214b96356806525c71d0495bd2b703b94b7e38a8778a5bb0a4c7b8c6bb22a53dbe7b7855b1ee14b4e1e48346a583144c3c3810c8a6714f429952b187d6069291fc063247d4a56318882f11d54a1e16b830aa4f708e4336526d8cb61c7a7dec09504793dae7de8f6aa4bb152c095525b8c56068a906c0692419496635c9142a4af0c142a5524f8c121532926c6090be549161f481a8a487182c269523782420432919c67f254948a609e8432a44b150495e52219f5615747d9521b8cea148a909c27903b948061b7834ca3eb01048f6c6890841479e020806d01153dc62af8fcc9edf3dbc2ac8f70a3c7025c05e51d58a3e45da8e4c6b125ad469e9318432a347183c8d0c54d0bd213527dec55b0aba3ef28cfc421083e1a4c2a7519d81fa00bc0478814a337152447b519980da4592858c06d2161462624f809ea30f206c43b5177a2d219d401b8901225e4a928bac05d04f245c635181dca2d319d4366513da4b23efa88ec77f115d3ea686a8fa8a2231a3c210510184f2435287ad1092365436e88588aea1ab22ec85ed28303b911063608440a1631acc220505182fa478a820c6bf23d91a060d586809f930e7c85e4639808618e2291c6a30a453f1e35291f49f8b0e84910493580de45d2495c06f231121b6037886c92471f94858440787ee101a48fc74b25bd24561fb924491fb019496048fb87e248ca479c103240123c63e7904091cf06ac8ce48e58fbe468a471c689239123863079100830705c40c1418b82e6062a0c8c17303211fc63ef87f0837706ac0dd41c1835607020dcc1ab037106fe0d581be830b05c40c2418782e2061a0bfc17102fd06060b8818088070fbc201440587de1012205c3ef0815064e0b98192831f05cc0c7418d82e606320f0c1ad03c107660d681d888670fc421941dd835a07720edc1ad03b5237e15d911091bb1f7c86d48ab8fbe44723f6c7df0fd910d61f884348fdf1f7c3f7486f88a621ba048c8ab01212186455886090ab22ac42a48499156212241ec8ab1079231647988f0913b23cc462481d913a207240dc8e7103522e647388b89187245446148bd922a22f241cc9151071223e48f888e905f24ac41748199256206207fc92b01fd20b6495882c918324ac460483f926a20fa448c9351121204649188108c9f23f432748d191f6193a2eac8e50ba9226e47085d49133238c2ea483f91ba1752417c8df0ba9141e468850686db226c1b6481991320db207fc83f01fd02464178090800b206400248119022001240dc81b0009207640e80049f871fcc346924c9f83017c9694fbf80ca4a1a1a5c3f906950cfe227833e9f730fe491241f1836207c27dbc1af24353ed63f191e6837b19f40de4fa980ca414274bc0351d2d3e8631191a69edb0fdc8d04f3787ee467a77ec07722d134fe038919a821b05ec086478b8fc61e2a11ec1b30479128e1fd84a283ab06bc0ea441f87ee107a212c3f70849) (ReplayFast.packedGroup 6 0x11cc858405b811a0924120805b1d1638647ce81631109386670e8e192055387698582409c333cb4037805b1d1603bc95f8eee910b429484b876125e90db635681dc84930904124930b20550926796824900de0db2124c24906db3e74120805b1d16058c8528481212d092602d8e8b01de0db47774241848209247e843dd80e24b72183c06f25910926796805b1d164b9c81580ef1dde425c0228249002601bc7ce92e302be04947b242499e5a024c0228e1f1c364b1406f8f9d07ba4b8c7b28307020a0492120cf2d00b606dc12080710442087c796806f1f3a016c745816325524292120c05b1d1642ac124908108a21a8402c8f2d110a3bbc0778e191fe209044318741237a3efc2198557027a04fc7ce4e1980b63a2c0779322910b016c0db8f2d110a0232124c1b71e5a023402d807304923bbc442c0932532087c14980e086db4afc796424980b63a2c077808d1e5a48cc02d8e8b20560a240719097032a413a120d0ab00b63a2c01588e70482092411f8677037e0234796902b051206dc063872b1c3238740eb86a304420db43a088ff0d9a1d1c1f282ce86db1a8c02b917103be0b4c1dd8283110a0db2919c073087d05760ca815ca44b149491951838d2e11d42034f2da12e193402d8e8b1e5a03b481592ed035145ee32e9254a2df00a422a90aea15b45bc0df506b8c9206a212bc69704ad41461c686e98f060b8a2b6c4632449131e33b92f689731a5c0268424847b1ba411e4441820a1452204c6770d3a1d3486a92f6880b1d1c27d40a58aea118c220408d814a3e7402d8e8b011a3bbc07480ef212e3cb481581952305029602d8e8b011a3bbc0528fd101de4c6a12bc04d2579029620290ab215a102433b869d00b63a2c0468eef212e095c84080a50d9a1d34815874702c6429432483eb101902961f881ab00aa009c48088ff10ca46f447384330266029440a425780b63a2c25c8405215619dc204805b1d1602347778027215a1a74234825720d6192427e84f70e8e12949804409898e10247ce44c7880a42ac02d8e8b212e11448408459098d102622284052156016c745909708a2420422c90a508ae41ac70f8e1b02be3d942a086491eda16f425a84c105fb15b42b385f284af016c7458e1f1c3603a479680730c9245948bd84f70ada159c25a85f2811b1014855805b1d16095c222845108b2115c84b9081214a41ac02384c522ee107c32885411dfa023212bc25700b63a2c028805500a63e7495f8f2c84af101485582571fa219dc2049081215a016c74582fd205603b42918f2d212e3fc404980730d824b148b1904f9f3a11a425cc16321490bf684b84052156095c7e8867725021024840805b1d1612e47ce82fd22ee41ac13a8f6502ca131e8ca90a484eb010c93c87ad0a2e0b9413a92a48973016c7458163214a413c32483e503510bf6328865907f2016c7458e1f00ee3bf485281651eca413c021810107ca049401181a105fa065c828425780b63a2c12b8f2d01da4c6a12bc2571eca1024840807323ca0f7602d8e8b02be4c2212bc4092102095c796804507f206bc03980930046041470f8e1b212e4794183c093017a066c26384b884af0c1c12b902a860f016c0768e8a84af387c70d825d04ae18e418382f725c60e347ce83dd032e0682992c27f22e14a06204908100b63a2c015802d1fa241ac34b909722ef1184203440980b63a2c02c90ad080a42ac34e8e191c3a4a040128047008a010c8358fd11eca19d499286cd22ee147c0af8408a64b1014855805b1d16016433a90970e8e4c944588165237e4294252864909f54c9620290ab215a1d34815874710ee21ac473904f047e0f9c16781fb04ee45c47f8528180b63a2c02c90ad25023cb47e38ff101da4c8e81581fb209d226633a8898a64315047b652818126016c7459281005a4c82940c09325024c868359097098a02f298dd02b25cf081c8275281812642b420290ab0d3a19d497390a5250244bc48086cd0e9a425c81586490a8d4a060498405215619d494052e7880a42ac33a90ad0d3a016c74592e725034a048df52e780b222b48de85a10865101602d8e8b261640ac98d80ef212e3bbc0498405090242940b18f9d09bb01bc962440580b63a2c985902b212e03bc777931d20d600b498d92f921021374202804500863f447b2868325ce42bc8df90a5094a4c7e32484f6a5cf001c04988ad25ca4b9c7f8440580b63a2c985902b212e03bc777931d20d600b498d92f92102137485686a500b2024c9738ff104f607744388877225e22e42198557017a129420285170b2e429432485bca63b1a2423b8406a337012c8cd4407808e101a44cd2a5237e17f428184b11186226291ac6a724694c6e985902b00b63a2c0768f2ca6331a1c36e531780ee45aa98ac683237d4be635992f8a6271274376531185ae0d1a987c06f25c94c3628f92fc89bb016c74584dd0896011c835530b842a413a967c06f259d4c260ca8f9ca60f0654982c06f23c902360468f9ca5f311ac7dc52e380b63a2c0af904f06023d9226ec05b1d16111422592f8811b057c7b2405b80b6023426e908100da11c435444dda09e137435092e289bb413c26e92e3843242aa26ec08d0076016c82784dd20564b8c008806b00ce3fc4796917510e2219484b8483041a3f44982844920d6131420f80bf0a82)))) (q (q (ReplayFast.packedGroup 6 0x384413e80dd19e1258e9ca817d02f2039c0bd817d1aca06c401183f712c54e4e9d29393197925ee62984a706ea0e1c13885f102f60df42ef817d09b60fdc01181b105324e746b29395274a25ec65e53a58486091c6a14d65a74a09f413c8d64a74b17c42f385df0bda334413d8cf2a73b05f40bc80e698a7129c1ba838704e217c40bd837d0bbe05f40bc8d871946362c6988c530496136c1fb802303620a646a7939504fe25860738cd4894f0dd41c382710be205ec2ef817d02f2129c6c38ca3129634c41258c5309b60fdc01181b10cc225846a793a5037a35dc43186ad00ca1d040ee827701ce25e406b8cd498a734c4125817b02fa4ebc2548d7b1ae60fdc01181b10cb24eac210494b9946361c1ba838704e217c40bd85df02fa06bc8bf802309b635cc2548977015a252a4bdcc9f1922326c13c82452729129e2538375070e09c49ce817b02fa25ec1228247193606bc0118cb1223e199432f838706fa0a5c629497b86ea0e1c138939d094e4ea42ef85f109b6447c4bd53b187720f4a9d7c17b02fa25d44bb8022a75b32c42548dba92f70e1c0bd837d02fa05e414b939512c6008c4bc8961275a25d24b1c17912f625dc4b193ad81ae33742548c90a7530dd41c38271273a17c40bd85df02fa0fdc8bf802312724ea49d584d912ea02bc65853a982fa05ec1fb80230cb217c42ef842109b205f40bd83f70046199c330837d223e4dfc629c7630e7d25b688f8296894f0dd41c38271273a17c40bd85df02fa32f46b084a7004606bc32c86611a86090c6298dc7274a37749d4842109b225b44388865098e38343b086dca75306bc65e8375070e09c42f885df275225d426c93ab88ee11e410f53a9815e24e29d2d163273f119c232821e98a70dd41c38271035e350c65e8243127217c42ef83ff09b602bc4ba496d82fa05e4356806512d9129e1ba838704e24e746b08cbd0e5605f40bc83f707f2371c6ee80330d5a01942538d4304861a0c8dd8c5310c5129e2538e0d042249f60778c8098a71d044b6d21324f9129e6b083f91bba019435683f71b8e00cc629838702de0df42248675273e22c445c92a5237e246421985fd094e140c30f882f119613a40638279052e24fc059896ca73f0194356817d02f221dc8ba927d83ba49f4678539d8be205ec2ef817d0362008c1fb84db273e32f49ce8d4303ea36aa9cec24327394e7e2ef85f107ee136c1fc9399048a19f44bb939f195632b401c93a519721d3c3508449274f435447353a58bbe17c41fb84db048a25dc9cf93a38406329a9cfc3f7095236ec9cf8dc3040a4e860778c6ca73f09143a7876313114e669cc8247273b25dc9cdc0af12754e669c88c9aa71f32f4660938f272f330465e867106ea0e1c1388ca302f60df40be8c9f053209ec9ca8245193606bc8bf802319560fe465680650892148a9cac17b02fa25b44b58022a71f1a74338874702f605f40d8802307ee0fe46558cad08921b3447f91bd271d4e4e1228c9aa72307d4653538f87f232b42248fc1223e32429c6c0b303094e2e381870d0cd94e261fe83f90b0d4e1e2fb80b3030a3a2c9b653858d1e1a342a55383a1de1fba9c0c7e50dce17ca9bfc1b303620a5a9bec5fb21014dee278841109254de60a3814d00454dde2c5858f0a12170a9bac5090b6e15329b9c1eb043d0a7e184829ea6e308dc14e536f87ee0fec269536d8bee4caa9b5c79d0f4619b29b4c65d0ca21eba9b3c49309161acc8a153658bf64d429b1c5fb26a24d864668630a6bf186c2fd9351119a18ca42bc0d30322215c31a535d8c6a03d49adc83d11e94d663679357886e12229aac5e90bc616229a9c19104ab215c318425184aa0d74128534d85864d329a8c39f015a06129a7d05b1cee112c83752a38eb64a8a9a6c1e305354d2e0f48348a693194432d87270ef14d1e37184a2a68b0e4c1529344853f1a540ea429b853e0dec14d48e58bee24a447253458452094a9a1c503107d4d060f18348a67f050c14c533d853a07ec1504bfd8f261e545fe533b8bf222aa99cc229054e3f12994c511021924b6994892c910f0a0c44384e8a163043c8584187873e061c3cb885512664cba99bc6030fdd4cd63c28514a66712c42e8862ca663078c14c42ed85a60bb2154c2290552094a997c6ff0c061fc2996c60311c94cae24b84b0a653235429548d190362342993c70f0e0a19b2991c9331f394c6e1ce87970fd94c2e0e1830aa6131ad436e52f785ae0c3a97ac5e309b14bb634792bc907720ec3f652e783d20d0a777c5ff0fae3bbc3f652e387a2243c3f752dd8bd21362827c39d209e1fb20c9c3bd0c4205043de819306464b16449885aa57f1a4c21048d790aa235a490c82912414aa61d186070dde1fba94cc1c324aa4a063f9826ca4ab070c18651198a12161a532c8ab14c942c63c6830ea157125c27450a580e2008a84bc6bd244d420608b8182a09f4464177502b870209b27f8c37b04d93f462ff87910fd93e763c8890c9ee70f0c14e4f65827a0c8a796ce8b0959061e1cc85fd0166047c0c34887910e233a777c82312593a2e46188509ca31af444b4e41913a24c271dc4a30be524be49788c30961387e42688449c3b012c8884e1983c60a5a442c07722c9092641c885c84830904124806500c638ea124c2411ca20184720424180aa015c02c8f72811b) (ReplayFast.packedGroup 6 0x34640528d8312c21f4c6c9816119fe35043ea8d8e9613258468c8b09007a2c860b08cfe961334640b18c64948b05ec0bc857502a9265633a86771ae60134698496382f232ac6bd49619af632e46bf492382f605f4334920e91c71a3c23a881b898610820e0c6850381129e0bd817d258506ae32d8726814b35ec05284a718ca328c0d58d7f02f6179c2f6817901d233540b192f91ada3464964914f066a16120d5c0a51afe129c632816519fd0296651838706fa029435786b5053206ac2538c64814b02946bd877b8d0a1dac24086dc894f08646b641c18ed21b720d5c17d02f203a44b040a586ea0e1c13884a7014a361c65181c11ae6258c026804b19fe0104012877b1af6360c69881bd10d6092c0d58c6508ea238c4918d7707e201642288a430222028c40d49239dfa2652471cc6502f605e40af937302a634623bdc04d1a62361c65181bd10c61d040258cff00823194006800f02f235ec522877b1aee1ad46a78fbf02be0c5c9158d188ef71a246988d87037a218c33e81ab19fe29146bb88e307e2361c2f885e70bbe17b44918d8b0cda1b7c352877a948b23e44cac15f1a31258e0208c650096262467f41c1814a328c6c384a70cf612a40e0824b1a6200fc0248c6519fe258c4c4c1651afd258e01f8c65004a258c8df88ad0e82012467f803f18ca05ec0bc815f1a3235b4915815503ea0c5c2ba8d4f1f7e35da4b1c44508ae112c5908d828383177c2f883ff09b602946518d870952129c1ba838704e207040248d6d12c633fc18189891611258e67f83ff0bbe17b46c7855312c507062ef85f107fe136c0528ca31b0e12a433d84a7004a0dd41c382711a6207040278d6d148a048c1828b2b0ff626546c74b21a2d635da522c4a90cf604a428b840b1166207c0de41c19a622914012803d19fe045c0e0886b11622c842054c9599723812052c0a5197a03ac88f8cf0934332e46fa497b81d233c249fc469087d1d860b28e04814b129c1ba838704e217c42ef85ed014a268464a897b193e010401e84db0a9a1d8467d893f1b7e36ec242846d1b8633046db4cfb848e12a45958b2101d6447c66447618bda177c020803d0a9a17c426d8c95048e1d842548b2b1642343467d843f1a0d2c8608c8a448ec317b42ef8041007a1534123893f1b7e1d849d68b210b522caa3b0c43f1b6e33046e1876109f1330633e874f0d4211346604cfb8be2177c1ff844709b62c82660d0d50379327e25380a51342327a4bdc375070e09c425380a5134225ec64fcc95223e03ac62c497b992a25ec64f8cb982f232aa64fc0411b7525ee2ef85f10082136c01e803f048e12a464f8d0b0952177c2f884db06ea0e0c241843f1642341c2248d0f0d5e1d8498c8313043225ea655c6490345327e522803d007e0dd41c18179022e2c24963830a992b009462b8041007e00f465593931936325464f8cb90432329a64fc67b0e9e239c43588651162240443a8cb1196a120c21f8cad08921a843664c5381de32c24d0c0ef223e03b464848e38ec2238a4ccc4a908ae46fa073cce101ce355a4cac7911661262608b8a4492f7177c2f884db06ea17b43fd855312f62c245228b3116561e5c08f8d1492f712a46cb49638a4a2caa4a5c17d02f2039e14980e69213242445891be8ef71dec409493f927e01340208c5e927f31b401f8d36814b0e1c1be80a5223e0a72439cd1f1b2e0cc491547358c3a4d4a052c0a510e605f40bc80eb0e6a037462c473581de0292353c179230102964398375070e09c425386a70e6a4e4c0128c9b18ae19f48dd88630e82029464f893b80ae48d2052c74b193619f401291bb10ca240405293a31971029634e86cd08ae114422c8cab195a32d402580a5192a057c64c487386ea0e1c13884a70d4e1cd49c98873193619f43a5802502f246ec433888b273a324413e92b9057121ce2ef85f1094e010426d8375070e09c43538735272605f40bc8873037a219c483891f01d6037466e4873808205f40bc8d3709522bdc13e80dd19991cd69c98d470cfa33040de886b11621cd402080ef19091cd666080250be2177c26d8dcb0952291420580ef190a00f408c8d128d4f129c1ba838704e217c40bd85df02fa45fc02484db0d4e372c6608d130952091c52281c9022e2c22353c5df0be205f40bd917f09b6129c1ba838704e2012401f817d02f645fc01281c90d4e4e8412384a90cf6247c57b8a451612242413d88b1237e102c08f8cfb18b607e422b8d0e8d4f1d2c36f8049007e05f40bd917f1956315c64a867b0d4e4e4464f46a782fa05e413d86a700ae07744388873225e242c8b78735196a039c64884e5195a057c65891951931129e1ba838704e217c40bd837d0bbe05f4253897b035e06dc8bf894b0046136c1fc893b127e091c9cc8cc1195632b464f939705321d2c13d8cb91342084436d8c570896265249fc5df0be2136c1c3837d197a38444b182991ac209ec4cc80b3127d258e0fb927c92770dd41c3827112f605f40bd81af0046177c2f8917f09b64ebc49d93a506ea0e1c13885df0be205f40bd897b22fe136c0d78023129606dc253837d27320a644b1497b894e0dd41c3827102f60df40be8c5312f64e4c9d79395053206c401183f727524eb49cd8cc10e9626249c7877319714ea69c9893b274b02bc65e5395a72605f40bc939512c6)) (q (ReplayFast.packedGroup 6 0x3efa53fc675237d21d6230887493431b8435c875b0e7d25ee8a087ee90eb130c42047618fe60f961f3880684eb13248f441a5834a37d413a8c8108da37742428e0d0d42120c702844502f605e41f288ad237a48fc3e98d291c3601a464f8daa87cb06946fa82751902120c70283e51b8e1d846a18683007211140bd92a5215e145c68886a7807a049a13ac17904ea38140d186491be909d66df827519e201bc88f427581d232f41f28dc70ec2350c3418039034a111413a86a68ec31d8401f8c81000e01144bd47618ec238341078daa8ec31d84640820d1b551d860d781a51bea05ec0be87611bba0fe423480231c0a01dc6df4761834a01f436283e5084e268424746a782ca34421f2c3e51a22012c6fa81a508ee383423a8e050d4e1f5470a46a787ca34440bd8549024d0f966fa81a508f2320423a8760834b06941f28dc70d4e29fc678807300ce01bc43a4a7f94fe358435383e51b8e06940038df5070e0dd41be8383018e2c8c694806900ee32046ee8451089e3834702931d24fe49d46888e1516da350c13983131b560ba410a8d87052e09e49c98af296db49fc98e838706ea0e0c105820f04e20c3c7db4b238d4e06946fa8b2300da32e46ee8e05089a383410c8daa964732041f28dc7034a001c0af81631a2232647024a7f8d4e0f946e381a500f201ac03a88759bba32046948451089e38346ed8e048d4f29fc64081a5164633c40378d2902c621d43538e04964729fc64083e51b8e37d49c88caa94ff05e40d280511bea179c2f6806700d601b40348cb919e235846ee8d291c0a161c356855b247e2b3c45d80d121790f960d283e500d6320491c8d8700e24b1a1f2d239034a0f9443acdf51b0e320464a81631a5201bc96343e59ac248e46c383e5034a37d41c385e706fa17b4033806d00d232e467882971bba34a4702858704f2156c5b646a79bea05e432492b087cb0f946408457089638346ee92f9034a01cc9b98cf087cb06940368ddd088e21d20d2cdf5258638341f28dc7034a114c64a41a5834a32f488f8cf10d4e03a464046a78d4e0f946e385df0be2069426d8cbd1bea0e1c1ba85ed197200f401f8e050a9a3444139851f14fe2fcc0598b228d4f447c67881a5197a03a40458c8087cb0f9464086a7011532ae0748cbc90eb268470246a7808232041f2c97b034b4b0c7068df502f24e446e386751956377421f8e111b1e009401d80431902344422b83e5237e21d42528e0501824e3c32484ff059606921f2cdf52722371c897890121ba36ac6c383e50d4d363e9618e0d1bea32ac6ee843f1c221a741fc93911b8e19d40bd817d094e02ec95180231f7208fc6b081af19e2350c02e827f0072363a964c743237532ae9618e0d1bea4e446e3867502fa4b249ca931f094a32ac05d823f04ba350c9cbc039262a22cc40f91ba995737d40bc803b0086320468881651956381298fcdf502fa02f401d8043190234440b2931f1c094e460239390a72b37d422884491902371c01d9391898a47a2964cd8725921aa4640538f870e0dd40be80bd0182011413652c3a586320488f8cf125f24dce0768d8692f732f488f897aa6a7112c48c52f9842a36aa964d11f258f03b467852c3870e0dd40be8211042e0294136803b01754a8e0bd817d036201e4011526f807602f291cc179247236aa48dc1791235363e6c791ba9c0317c42ef817d018202ec02384d29bb749fc0af8d109b7f058c6944d658ce21b326a3cd7b1bf248d46ad4d198c0e0e8c3f74d13a18e0f4a656c45708b236fa651c6070fdd32660bd926e992305e40d04c5790aa24cc3f74c5386422d6a4b0c6b9253910d635d8d46811f023c21a896101d603b462b4961886a023c052896118ae3244629806f193205e40b18cab1969258621a808f02f203bc4b08c74886b023c052806900da019c6518d13197210d465680eb19c1344e67280eb1961328e64c80eb199510d604780a500ce10d403485e70bda01b42c38179034606841be838700d60a5c1c1855b12c60d0c40180e51aca2aec09b8b5a92c705e493e44359a2632d2047c0a500a20e1c2f3837d0bda05e4651896319aa03a46328d7b00d201ac0368cb91a32353c14b8d771afe161c0d686ad0ab6023c55d80d515b9023e1f8808f01a6034421a8a5b116e04c4055881492c7019c0378c651a32258c0b18d7e9baf071404540a5814a05e44b04dc39b86376c22484531bad370e6db8dc3089a36fa6edce011bb5206e347804108f2206a700c4471c0149f61f481a0a25344a48df525788ce48ca6e5c38706fa372a052ccb1014a03ac88f8ce4a41f1fcc64451b38d0a46563ab91b2a303447c679516f9bd611546dd50d584d61c9277ec4a70db9372e14c939c9b2f05e40d14d938d0a1c8c32d86dc98d3080c6344d8f8e8607726abcd57089e112c6df4d579b6e11546eb4c9b8056009c64d429f80920a7a6a3c75b2539347e222843f1a3e116422b84511a1d347e638844918d9345663a84571b75344e0758ce89a1f36fc49f8db699831a3c6604d0da23e3332522cd05148a057c68f4d078cc61c9a67dc7590d6e455a660c4c32545327e19a8152964301642194b098dc24762052c0a51ad9258632681a2814b25840528d8302f605e45848153066a1f4c6c94b0992c234645848c9f0b222c840bd85df0bda049c92b8124993f) (q (ReplayFast.packedGroup 6 0x31d2061c0c301ce32e46e98cb900ce339406184e3197235ec035806900a232040d2817d1912023c95780bb017a1cfc6dd823f094a2db2644c3f1034a11246dd8d5b1a461a3c8e692af035a45d42a08cb110e2467468544e39972138c6f840e78d520292061c4e3018611f42418c8101ce37c2640c00700760292073cc81034a05f4073808e9903023c222817d017a129405d823f1b762db633a939700f5268603289a0931301947e340c39312138c0d2808f16da030c2464b6d8052023c22284750be331b40d284c904ea03040128043008a08fc62d8c5f11324bf443585251162322434687f30be1262622284e3005206944c48b6d011e31946388c7d18c2019464093910eb631b490d8c8499032db4271808f034a123402384de96db023c5b681a4931306944c4806b014a2db601d84de93131d1c22284e3005206940478c7118fa1a8463a93910992137c63680c1008a45a411f8c5f1202219444c44e38052138c243848118e917c601c8683262a4a942528517252d138e0d2868509c64c240d291b3011e17c4003817d131208fc05d4989834a17c4003805104ea4abc48dc1a502fa02ec134807b1b76226443187411a8d226601c8683237517c601481a5014a17c401d889918e917c60d284e30d0a3bf2271c7690349137e0be80bb00a71c5405e4029811e00a422281a5255e014c8b7891b1b41014e0d285f104e900a62f8802916da023a014c02900a6374a1f0c38706fa46d2029c08f00a6138c4c484de80a7137c0398988805300a41f0802700a6326c1078ca680a706942f883e1005600b464080531a6d32060d285f10e7f05f407343e18be20694047827507c2023c26f873f131205e45f9c07123c91cfe1c3837d02f20a64071898887c3023c26f81a500521a14370875719021c7c39084c904d20f840d284c90d5e1d5c370873f04ee2fcc149898897e7069426484a500b2356c5f9836d21f24c521f0c07d07c132060d2808f0be205f405e8c4f8e3a02ea626c01723bd252e0f2829689bf137c6bd477b84ea023a26fc1a509be132404744df89be17c601481a5000e029402385f11ae6252c22584551aee35ec6bf86b30ef5252e2f8894b1aee00a40d2816f1af5252e00385f1034a00a402c8d6d040631346a78d8b1b963f1c66a45f1805217c44a5820301da33624a5c00710e7138c05245f18be206940148c4d000e372c0768cd08be3001c01481a503ae313c439894b1b96001c052804301da17c40b28ce892971dac5224873800e02940238873189e0694014868500fa252c2459194989f06940148899129631363ab8a458d5e455a4d0c6ad1f51252e0eb80071b96262244cc007014a12043b584c909f121ce00380a5005206940b7928b0086342c0b28dea82df1acc342876b08d61b72014c07d034a023c0148445255e05bc22884571a2a32b46db8b6d000e010c52245df835e01140114029805205be0478d8302f205bc00380ed23ca33b20b7c1a504ea37c2061c04700a7133c8f44029811e01f40d2817d00a60fe42ef8025005a00ac01492a317e605bc061899504d20f822efc053011e177c44c8873134222641fc84272546011c0218dbb1a0a05946874873811e014c2ef83f912964a8c023804310e5252e04780530bbe22640d2817b02fa31348bf899500f637e46bd8d5b0cee252a626d11f1ae603b466e49958d1e45da44cc1a517e6001c8f445df80a6023c0d285df000e01cc13a89948bbf226402985df13432684626911f131131360d2896d870e0df44b649a1834a0e1c1be8d7b12db25b44d045df913219d4047807d0bbe35ec5b68045043d2db613a81a48bbf447c0768cd10bbe252e02b85229133014c1fc808f2546011444c807900fa0e1c1be8179223e0a7443c822506a6068244cc3f9254601140218079129617c444c89959af626260768ce491330694264893f018208fc44c80ed13112266666930d19d117c667f80ed1991177e2f885e70bbe17b48c0487382f234140af887289c705e48f244dfa3d2023a0b7cd371a0a1a4413481d50602088a029c08f09be05bc0298025005a32040d2405380fa06940be8053017a09d405d84e3047e09a4459889907c1138e25284e281cf09a405d4053834a001c02180e701821294029912f09c729fc5f940e7808a010c003823f00a6219447380ed1a19014e029817b02f222dc07680e70d4210cc2ab911f02aa33240af8cca81cf447c670405382fa05e402c805700a6039a0b7cd7700b206940be8b6d034a05bc2714899903e239a0b7c6a1189e02840b78047008a26546b98d31189a030411f88e710c621ac8de88b1123210cc8df84970c3e2262626c1a5099235ea26fc08f034a31346bb8d8b00b2138c01284de89c709d46bd44df8d42313c05081a502de011c0228d731a6235ec26480c1047e239c431886b237a22c448c843309c6137c44c4c4d834a17c42f385df0bda03b464a8c4d19e637e45918274989b1a840d2874d189a2fcc8f480c1004a011c022823f1a6e19dc9d34c4d8d420164050816f02f200b486e8675120223fc89791bd237e246421984a509c6137c8f48899000e47946264c95834a37846e984c904ea4e440608025008a36dc11f8d3b21ba45e44734c81a3d22fce26484cf1b752db6012802d005635cc69884cf04d2030a591c007223d2bce3a091bd2452) (ReplayFast.packedGroup 6 0x408c80f874920414a76112821d00d647da7b8c06b1ee14a5e0a592e6a52713ec7fb528f87964302674c70f19d14a2e04285b302d91d5e1e382310756070c1a881e304da44543ab821ca4f70ed41e9527787020c4a92ac3970fd948e60f38298a453070c164826ea23f4d141c9887d223d43b66bb80d321d9350e42c8d42a44b4ad44b0521ba5262582909c1c90615483e3f98272a3eb1fcc18851f18fc231228efc71504d947561ca8960a39b10e42c551b58bb217a426d51b3909a0ac488f519d836e0c428cac1b51bf14616254902ca30302848b8c7ef220e26528b7c5d725e945063f282350719209e41380f6a23f22841ea50eda1da217287cc451206d431e0509190a17b05ec16c90c0a163181c1d190af0305287606d8a1c9ddf1e442d58eee9c834cb47208d649a8703441df8d42a15f441c48650a590fe2142840c4f125bd40ae20693749f8f1bfc0588ec29f8b09cc3b7826a9f6f1ea41874fa98c4646a2689c381053131661dc8d1318b13bf620684d69d5f431c0c84d658c061bfc6b24e1b8dc209b217bc3ab07020bdc1354e19827a05a270ac40f1af538461c08373070e371a706c38106e60c3250ec0d90045261616d878a9307260c4c2866c9437286c50e866c9c0b136c23a84d89bf30b640114df58756430487e82db0cd93786307840d1a2a152a62bc3a10c0e315c6864ddd908e05aa6edc2370045374e0f280db0535209e41388a6854308dc1504dcb808e124a6e3d0fd24f60e326e1c045243136fe45090cd133936de1da90ef133936ae87583d69a6f0ac469b4da18386087a6c7c2db071933fe67f83129b170e3487e82350cd9361e8f88d8700e612426c3c06723e1360e02384249aff00640ac47438e8606fa6bdc493091201b48a14d7781a6188c0c84d73855646326b6c5a102d53596058932a8a17142c2a54cf38dfe33ca6b0c2352625356e1da90ee9a9f20a41e94d47921a043c3c685509a8718840c84d3b909a258269bc397265a3f144998365115134a61e4838c9a470b240e18c010615347e1d581c3059230041894d158bd2134a688c6f9266d343e0e582249a1b181c9a84d0b881e1a62682c8dd0c0e441c9a84cff870209ca679c0b104a533c616b92d299db070c1124ce987560afc0e88ce5846209b2670c7370e7219b2193c449064d1d863b7876099bb1a8c6b248578c36215a66cc39f270d318615f8c6099ab01649a94cd187364202666c3ab24a9332e02b93248a0f00e497e417780ba484a0bac3f50a0d03fe0ba80fe812305dc048482d82ee20b2664c39f193126561d18994997b00e498a436d80ca0db265cc5ff263532d622a928e995b00dc91248fb87424cba2b6c04b0ad91ece1fc87b280c7018c47d486990d21f3c3e9904692371a4448d476b85f61daa655c3f92545329e23f91f4993f01347db4c9b8bee18ca64cc605271932562fd839b0b6218c4466937c83d307a4033821e991b0e8c303884d219a060c858890c991317fc08c83a3030532160f19210879f0e4c15883ce990318049a849618c0a258263ecf9502c6421a634d01302c63de2632cc610cda1f8c16d90c098c3079c39c911498bf18642fd863098b732dc65a85f28493064412480f698b3188409c818e8bfb0f1c70c45d5892e17f42ea4c0187020dc40e1826c96db0a6414e809321492dae1d5902b061926761cb8fd0932b181c0c2496d80e247da4b0c0af0309246e022826903a921ce25d84cb0be51dee3468b08864f1a8401686750b5616848d392a4864b0c9c1b183248e671b7c399476b82061ba23aec05722e117c603491848bbf16cc2d885a11801138e0bd817d0bbd137e3ae8960894f15cc3e344358dc210c635c873a86fb1a3494b42758c8e20120b7c00722c5030e206849280a310c40ee40298052014463a84a7018600a40288c79011e06941c3837d0992137c0b78297053a10d463e827518e20fe49518995004a010c0228c6d1a3e316c62f80c10a3e08fc97e42758052014421a8c7d034a129c1c3837d02de0a743ad80c318f2023c2268275008e17c221ac1a5094e0e1c1be816f053a1d6c370829709be00a4028808f0992030c63c868503f24c748b692d50e3e317c6368c71047e00e422392fd0a3a483a0b7c02900a205bc634816f0362137c0148051094e31640618c7918ca023c0d28c7d086a321413e874d0d3a138c63883f9254626540218c6d18b61cfe22991d489c705ec0be8427089a13944ce8b6b0046011c247443582de10d40d2416f89be00a402884a718b2030c63c8c65034a318413c805d02de31c41b688771172138c63e844d1f8e49dc6428c8d0eb63aba271c02900a206940618c7909be129c62c8c6100ba05bc638808f0ed64c7463684471f8e3214357929c82df31840478c65132a25b46368c8509c605bc63e44e38cea114c29144df811e06940038274894f023c0d28873000e09d4014805118e9039e6e98dbb088e37aa028c051088a32040d2808f0ef647a439f84cf09be01ea028c08f1902030c0d2817d04ea02ec39f92af047e039c253805100da01ac03d84df1b861abc48d44df82fa02ec11f91e9094a0f846dd40e7834a320495780e701150f86341939681cf32048f481a502fa02ec385823f09be09d4028806b00ce0f8448d40c389c6030c036847101cd138e0148cb918e9030e65c80c30052))))) (q (q (q (ReplayFast.packedGroup 6 0x1c9a0a5c80907d2052a752c299053608dc865485b908e216a700c5b70a12376e20691469b8f1a3439041d383a60c4262bc1b303620a625f9c29d17e60a625e7c06723c92d2634887209497079c14d414b829606a24dec7e52521052e4028a4b0295254e14592108297052c4024319a426315a0a5cc49074a21ec1e181a302f24ebc407814b0ebe2d244de8319154a02b44a990ae86330e948c09213179d052e9d781a306324eec552887b101e371c0a592132431371e0bc8dc696931e345a44d0b8a1216dc307840d0a95315e1e183a52432460414e4bcf87860e943ac87630182486405d8e0126fe00746c78d0a829702b475c41458296051401143198352201418c8a4b874a21ec1e182d71b2e068c62b830f061a01245e78739252e078c6428345032a053c8d685fd0f860e243348a4a979f0b5c5e74c5783c632145e78345029e44725e7cc85032a4d3218cc3191009292e1e183a521fa0c3c1c681211bb50c76434904a8633292c04783a510f60f0c9dd831d06321d7c0d18ed112a626f63e391030c5219a416d8d8f061e0c3411b80490cd60a3c9d549539da61f3c766431d901e4e9218cd3af277621ec525808f03463b446e38195189221ec0478dc7074a315c113838103663834145830f03921e444de831912a63ab454a431987421f7c0b88d0d10963adc7528319063a15124dec9bd179e3ab60908a1c98af21ec1e1829927722a943e78c571d9a09140fc8eac9b8f0f0c1d2937f053a0a6c9b883810712383418780491ba6079c0e58a230046371c0808105033a4c343c553b9811e0e9443d83c31b1e0a640f387c51da546de36c84fc9497203c06083a510f60f0c5259213243202ec9bf801d02fa08dc9b88d8f1a162d2c15a8c469a171d7c3ac8ce10396342c8db4d8f8fc6363a909c043008a0c42525c0a1101e1e345a48a4aa3030e0411b80bb22fb010c9094b49a7722a92525cb492302292a894d129037d2cbe307917c95132a2452580af165d08f604c823ca7af396478480e91d7930ae2d58c2a951302b45445245909a4d4243dd24510f54f56552811918693d963de8f64a7a714242a9854f0b6e4aba9e8c5110be54f3e087816ca79b0e4c1ea53cb908e05a24f6c9ed13de008a9e4c30b0d2a0c3a9dac07702b14a5e1e492969a530b5c69453aba6f20672127c30d071a06dc113824ea7530e847e850bb843a0894035915290f721ec5524aa38c262a8a43dc87b03512a8e38887fa90f705c455183ad2176203c9e48b8927564ebc1cf80ad045221ec9d482d105ae4ed42a285cb188e4d44428887f05521bbc37e87fb0c2630629e4c7ff15454676852825295472a9455181a89adf0fac79d4bd780de054a551cb89074a05c485d880f27922d24551839f054e08a49d482d110f62f5c5a48229054e0eec2a283eb1add21ee1cf884b10f605fc8ce824ca7530e7c186830f036e043c9d453c997120e940b890bb0fbe0e8c9d780ad054e08a4686884b10a221fc12681b7061a0b4416b93b50a894ea69d4817ea33b043c8ce53c7808e48629e2c6290339243e487890ca7671bf476e50bb954a4eec3d2880f17124f145a593b3015a0a9c85d53c581aa30929e1c60f09a52f5e16b8bd6a7831b2c3aa53bf82324bf29ddd3bb15494ef6314814f03394eee9d7878d277342bc62453b78d7a1f129dac3bb17b14ece6408c34a75f203c5a553ad8d7e1f129d5c2af054e2d1a857d0af1a194ea6852824c8fe321543f84aa3969202b455153a5954a02b45a553a3907203e29d0c0d501e9203e40781a8a73b43ac1e9539b808647ba9cac231057609b29c8c6af043942e685c80f89c3f387c0b64c318c0230c2367c6cf0ef13ff63008395186304640c14b6b80ce01ac14b4aa187020be4136480f901e0eac163835503862a841e18231253243a413682db0e321c743f98311247a4acc14e8297003a2c22550c3ab101e0b1c1aa81c3272a2a8416b8ccd06164a643d2879d0f461fcc0d9823504de49e499b81eb144619b2550c80f07560b1c1aa939503861ffc3f08d9721fa2a8438c87090e3a1fcc6668e0d06220b6c87480432566004400e866d272e47dc35a8225011608946238b89055e40042418ff69543203c3f083ab272a0b1c1aa8d9721fa070c3ff8c0116d609bc18591410f4a1e743d180a1021e010c0938021002619b49cb93910d6a089403e8aa117120abc7ff8ffd0e923fea550cc31154216ac9ccc60102da387c0c05397843a086c369808aa72b0f140d153938232438a48bc65f0cca1cea0e7c3ab039e245a9c8c6bb0e794e360578180a70f0e8c4b04911874624429b9cf811cba057c7a55353889239ba9a2c75f10094cde16b8342a65f0fa44045325810a16cc0b5480f90120fa440752c781424b1a991c48f09ed45c61d1860722e1460685789948fe324cc3f8405380a609aa407cc49101e2a940e183ab07464604666830b0f1a043c48691071221460630383a30702300487486ef23014c7e0348152a63b1b44336531b8ed220128fed1af23fa09c298ac38104d54c3631487c6a6131ac43e252fd8746244442a9322a5f3002406e52f58d961d4a973c5150be54b7e46b90e2a5ab1cc461252d39262214c64452c790a62652961c06902b1203e163880e922f00ec135483d81ee1d4c41e891683a307445b552b19d7e396c0748f0aa547) (ReplayFast.packedGroup 6 0x2c7aa67c2ab05622c12a66c635225744ac1eb54cb8032002c05f54c9820a049aa5ec1af2979531e25c848c963b0e8c58e54c590f2088a91bc50d246d530e042816aa9270b6ca4954c188ae4162694c1791a513f262fd8fc8a97f0ff4334865f0f8a1612a5bc047257941e61ca8184a0cb52dc832844b20f152f60d9826ca97752dc73494b9889239c2a5bc45108ae4152a5ac6ef005144868b4912114fd2906a5a8a41055628f2a5ac2b1054e295276ec24504863b72a59ccb701de31eaa58c6d122a5492e346924b0e4d52be343868b061952b634492bca9570d5440454a994fa02bc5f154a78b4e2a62a52c5fb0bee17d45424aa187562a82a51c3ad26d61feaa50c2d92941341e32a8d06a9430e1416d92e6a93f0d042c2548b835e522a519c0af1465527615882ab12d548de16c9236a93719643338726835719440d5549190825242a4cd17d0179525e3d3830ca92b17e42fd85f71515524e3cf8fb4a9231534184854aa70b4e14393548f8d1e1de26c5c3ab1b1552362fc85fb0bea2a5a8c2d1852071522e0d8821aa91341b484184511ce9521e347841c9b071a3c6c1548586f20dbc1895483807a0c4a12ac61d04aa063a51bc0b1015a28da757c3b91d5d520634987a8a8ff0e041b98312a8fb18ac0d4547b80de01c499b547987260e5c4c54df9a1fa37e41c6547781da39d27f5c27d04f23faaa3ac27f204551ce32e86510f5120ee1cb883aa8e326741cb90eea8df3afc1258faaa8db02c49ae4c0f8bf217dc2fa8c0ea7930c3c3bf8fb7a7923edaa35cf7b1cb6057c79f4c6998d23962a34cff91cae059479d45af8b5e021422d4827904e0f5a6bfc0111afd518666490eb2799326605986fd193150be0bc94610339328e1d1884d219a265465180a1285d4eee3ca93baa8b7181466854498f1a5122619c6950f552ee6a2d8c331771516e3c9945a9a7f34fc19c543986a60d5417140dda872037433652f980ce4be404554678d220752a30c38d06765182a32ce291db2059474c5463807647aa9dec00927793136004800701bd0376626801d01b95186083945f8f0e0b8a0a0c3bd0281216e0b3885b031542e605790b912c109260688248952b045c54a545d8c52491aa2dc791175d51661c882eea45b06b491681daa8af0e5c3f754558a1e17ca8e5c6bd2395514e01f91b8a8a3047487154118ca25042a27c3bd17b1206611483991031513624192d0a89719749295449821e0bba2e6c5cd0fdd446e88d86e12815511e8848902a88b36ac668542b838a50aa90dd21b1aed510e1d7838ca883026ca19543f838e09baa19c60f09b650cc26c543d8d261eba98ec6d7263950ee13586e10d221c7a9ddc39b27764f7aa1cc01b002a0372a1bc09b094550d600c801301c150ce20684fca863194c3d54c338f2a30caa17c6ef04dd38662d08e18a85b1e0c3d54323871a06dc168839b022e0c8c66852c587464b12a15c0b904d550a63c4851105c5509e15d81e3078e4452a12c7e305c20e32a11c6610cce1ceaa10c019001602f2a0fc00b23d5507615780f4a837071c3d75419855648961ca9224952b047454a5417a7be441c65c5415a73a3342a09c1af03620872a08c6530e894b5696a8b889fff0fa47ff53bb823e4eeaa07c1c5017209baa06c0e10339502e328873ca8130b741a3518787e2461a9fcd0c527f1501e875817ea7e30fa49f8540587d23ae2a01c6052655448e891817ea8030b0414d53ff8f2a0bba9fec6b30cd94b5696a8c46a77b001c07050a587924ef264cc2a9214a32629fdc77f26d21f12078c07d01e10b9e173824ca30f01948c3836ca7f3227c1e753f78bfa0e0464253cba796213a9fac2b107ad0a2614482cea7e70ed41e7423d851e08f29f8c11707d64f9a9f4c2c102850a169f493e08287078c0a19341032a17f2140c28506ca0a029f7c68b04dd4fb6278840d27d71bbc26b4efd89e23bf29f4c855126643c29f3ceb90c723cea9f2c4190d314f8e27e807aa7c3181c66853df8736180408f8182a7bb228493d46218746181c42690cd0c414f6e01e8124a58b4e1c8838d10a20b19443d54621932a44143f74323909e223c17541418282188419192c5031d4f6634387aaa7ab028426b53bba2460bba3f8c60707461fc44ca53b988da161a9d7c01b001a02f29d5c3fd07ee152a9bfcbd9269b1ef462052139d9239740748f0ea303422c3e79082a28f1b8435d873aa2531a0c8944d6f8726094a0a5c1a907d2052a544c007024d21ee78e8ed901d239d2407c3ad001e4dac18cc30f00920c320a5c3eb0296365c8a3887b0786203c0d18d6f23020e0416d82d9269a1fdc18c8a89075a1f8487e87170e0e4dfc0cd921321ca0724336831103ce4e9601e821aa6ff0a5c14e891723b1484e0cd90e514390c661d680c124261c5c18c534d875a1fec30980c1151146060a5887b07860eb43f0918095132a2427d8ec89adf052c43d83c3101e1e949a682fb188e2d2c15a93d51add4d360a583ad0fc221ec8c0c80f071a46046238b4b056a4e9475c530d8022001c05f431985821bbc01483c30632460498692191b1e2c2414b530d803a003c05d5291875a1e9430887faa28f1ffc0a5504b8836048c8a34ed18c1e136c2f485528e871d7433b802b0e853b3632f86b70542008a0a5c14b10113ade21b849082970fac0a54ead8d1a)) (q (ReplayFast.packedGroup 6 0x1f8c8b487471386440ca918dac95e71a8c02b8af2aa4f0004635820b1b52549435180570fca17bc1c585e50bba06bc1fb86972396367ca938af395e623faa93d5110d6e36bc026800118d6082c6d495250fc61f84a948db12a4e070c61955298d4619cc3ea86cd1b4e368c3a488e31b59549e64f83770fc20e1414f81631b4e14fc9e4552588ae11446cd8d9f0d7a544212ec00118d63474495820b1b5209743e78db1053e057c68153098fc61f843e78c331b610976495820b1b52354c68e923b10e244bc0008c6b0592097c12e8dad195226646cd93092a1f111422c82571b4e14fca8753098ce2354c68e923b0e8223fc3da86a314e21b3498495238e9236ba4ccc0270ce22662a90c4a9237d546e29f87a893871f943f089c2a6131f942184b5b9bb2370470486b92a21270e12f8b4892570e141bf8343000217942f5822300be24ac35786b30b1e36d41c4837f05320e141a18d711aa634746cf8daf0642157c5ad492b835e0e141bf83430002088c345805f0fca1f8ca88866d044624ac1fc838506fe0d0c98489e32a36270c6478de7089637424e1c9c32a3b0c8468e551b98c635642258d54a6131b6c8acc7e10c962012538cd531a3a367c47e8db4925731ac68e81631b4d07560ea8c7b1bb2112c6e041d583aa31bc2278db883ab111c22a8c7280bf1f8c984400183ee08241068001088a017c4958a711ca207525c9d51b1bdd07560ea838506fe0d0c2f285eb1037161c3e341d5888a00fc1bb838508762e4c34b82572482150418781d508762e4c222838906ee206c6d186ef22b149266a98daf2a4a48d26b1c5430f5129c6495805f0002111410681f71ac649245388b939b3e11246cd4a718bca17ac2c78257248215046da8377070a0c3c1bf83431aa634746cf8d030642157c5c9811714e1492692495131bb1546e2298dbc96b709ec5ad550d8fc2201aa29c4f30f9549766ea84491b7949262268da6a2b3101c1384d63800201b422292fe9a131f94a90492b80021114a2940018002017e108820d1b510006a8e8741041a08243f28d71000224ac3518d1d00c248ec0ee92351b5e36d413b951a800307dc104820d1ae25434480912f00021a6c351805f2a2d0006104820d2a3a35c43a08001125645d40ee81df04ee0c5c1068cdf926a336a495c1f7041a354a02fc38506fe07dc106805f068a0fe401f87e50fc617742f581af2a2219b46aa8695039635a46568cfd0be204042ba925c80bf24142368d5c800307dc104820d2a3a35c4a868901225e1d043f285ef0fc60e2c2f285dd035e0004a91805f07f21af421d8583239654443e68695062e24ac6af8d55249235a2495d17503b609dc4958ceb19be492467b405faa4600040fb8209041a54746b8950d120244bc3a087e500be0194a938d091ac609eca8d8de29ac7076c18b89349a130e243f1837f04ee0a640ed86b7062e54443e68db90aee19d49528dd90a2e21bc9248d0922b2379202fc1f7041a548c00082091ae25434480912f07120dfca9482990d6e54446aa8a7f0d6e54446aa8d5900be334c03487e50fc606bc0ca91e501be1cec650801d19c212a43488d62aa53356402f917319a5549e8ba806519c554966cf80651aa5548ea91838506fe07dc106834510d9548e0fb8209041a54746b887411aa645d466d55218d721d12a8fc7d31b4d547610682091ae223fc10681f7042254346d4551b8d6e1d12a88c7e50fc606bc1fb86970cd954363f285ef071617942ee81af2a1a0fe4a8d869723965442a8dc7e51aa6366c35190dd22d236bc3a38430aa2b384c86e8dc8aa1b5434a8a95170fc2366c8b487471b4654663268804aa2f1a843518d58aa2b1f943f181af07ee1a5c33686b72a235444a89c7d31b6954466d38db52482543e3e78db0aa1b367c6d786a10e9a437436686711b36206e6d6881b1b45542e33a86731b9d54260328050aa0f09148dd55058022128a758c2451d61540e34990d2aa031abc35d821e80a31a8c02851c782324f2c618491f8d06471a3ccc6ad0f31242625480331212247a606c6090a95176e2f485db0a952cee59d86ff181953fe3129118a9fb183c2a551c7a38e102a544c01315114d869b08180904317d430c882121c5434e30485b521a553ee1d581c319fd18b6303862d225a24329f5c8eb109a43344ca8d1901424faa9e6c2b3279949566a788f4923b247492a54f98ea2244c47754f78b6218d2a7ac3cd28f953ce3599226a9e31c1c98947a18e2e1e843fd492d87220f4a2ccc6190b3218c23cbccb90f2e24b29f4c35327d14e36302938c8eaf0afc3ab432780b20c9a58ec39516394df61cd937c86eb0e1c01486ef06ea09c2a73c02b00f504fe037813e96db315c5b6529987564a624bdc5f912f551d61ca94e6a84b05eca1241d18d0e07427f5c3b7076a2d7a785cfd91e0a3cac13d8f0a9fb33faca3a8fd8a9df0e843f654ed8032049aa75c39f030953a61b78346963b0e7c58e54e7a73a0612a5bc689296d53964268c88a9c71a4c21254e1a20e4cb2a6fc84d132a02841d5827107023232861cc8d132a0e0486154dda7ae03b40758e28a9b7004400380baa9af1b0433652b1a8ee404a718d2b129ae38c40778e8e9b07133c6c15477a8ee3c72a6cd065297339a4a5c8e80a9af03ac0768e2aa9ab17a42ed854ea9a70eb43fd54d1854e) (q (ReplayFast.packedGroup 6 0x17bc2f285dd0bd620542618e071236316a40ad511084e270c09f820f06a2070c63f87c70f9e1b0c02d8cc11bfd130e47184c28d23246c70b44c39bee246c659443582ba1d0447f8871225e270c09f82070fc61f843488875086a130c34b83f7035e205243ac875086b163421a8d751b0232d46c84435aa161a8c66f802d08ae4a948b490dd197616ac3a38e091bb210d47034cdf9b9e1f546e04cdd8cea115c94f48758fc61f84261887519ba337c2308d7890eb21d46f287d51bb1337e66e844508c232ec6ef4cdd8d2e0e241bb85dd0bd6095c203854f04e241aa348c9c3027e081c0d7858d0d220fdc34b881511c611d41aa8cdc902b1f942f7838b0bca17746ea8dfd2396474a348c13f0b1a05743a088ff1386081ca858691102a335e22b8dbc902b1a8c366874700ae35f46ea8523197637ec21a8df68d2304fc2c6815d0e8223fc438912f1386081c3f287e1102a11142348d791b7203bc65d802d14fe32bc6ef84a50d2209a43934815aa16205422b929f0a2e2d6e32485c2902b1f846dc8dcf0f9e374432384a706a620220aec057138604fc103815d088a116422b8451102a335c1aa8cdf1aea36e491a8b5a99bf015c66e8d7d22ea48d45794cdd9082514ca864cd799ae35d44718d7c99af45d491a8af311c636e45adcdad1b99238e4718c9e95e737ec6ea923319cd238e026838906ee337a40acd81246a2d6a0aec13f0fc61f842618057027e081c4e1815d102a48d48ba86a303be0c5c3ae827719ba238c7108cf71a12379449a8af31a59238e09f82071386057440a805719ba2404897950b0eba48d435181df062e1f843e78cd7253e1e543c882ab11c53376a8586a30d9a0abc3ae4cd78fc637448818dcc91c72fc41aa8bbe902b1a8c02b875d035a35d42c68d91199619d401683ef120244bc53f929f195a129428b8d0100920c0409580fb102a03240538cd7247a32922c6c7e30fc2130a0aec9c3027e081c0ae858d0d46332c4718d9099971f8433987d50d9a36043a388050c8e35f2471c6970fc61f8418187b10a9214fc68081651b011636a8886a300ae077c18b88ff237a238c6c686b90d6e35e46ca923b067e346c6c0858d19ae03a46be91831949238e6658cd711fe46f434b83f70d46015c0ef83170eba09dc3f285ef071617942ee81af126a346c91d813d1b2a2c848e58d7882bb015c91a815d1bf605744e19511027e1f8c3f086b701de37fc4718cbb0f9e31fc66e891b1866331266ec7e30fc230cc70b4c7f8d2e1f943f083030386385c66284cf0e4d238e4e1813f0d46015c0ef815d2a221adc4718dff11fe46f43de879891c7544435b86b90fc61f846f387cf1bca130e1818c3282bb015c91a89c322ea54443ae82770d46130c47f80ef11c61ae435b815d19c6379c657923b01264b3c690415daa22270c351917500ae48d426188ff01de238c35b91bd03be0c5c000879902ba31fc8c187bd198d31fe8ba8e0b296633ac91d8093261e34920aec7990aae1a8c91f8165067e34bc68b815d19f1238e8de869719ea330c8c19177012638246f192e5247e01bc69544c380ae48d4a888697009a270c09f820f040e00043f287e30fc232ec63f86b71c26238c2618e090e4e1f546d08c331c4131fe65d8057246a544466e86b918fd3376a8886c310ea384a65dc74f19b931fea88875d04ee1b0c3b180e4938704fc107800118fe081c6c289c301da33ba4e1c13f041e000463f82071b0a270c07793071975270e09f820f227a000463f83e91386349a89ec13f041e37ca835c301193d380e1f487ca9b5b1f941c4837f0d7248cc14b874499bf460c47182709387058c8358e028b1b46f43cc85570b190576037810102b9269e3f187c30f8a155c18b87cc860f465c18349178fc24564402864d1bdd1f3689e879884bf1f943f183f927f909760b28cfc827f0974000837f070a31ac6a989171b36544409f8d9f0f9a1acc35c83451b6a088c6d48daf2a46544435c8daf0d6636a434d805719be097a495c7e10f9e547c6d8853f28e5097ea8886b31b52543c12f413f922e366ca88800118d6109c09f8da904161b4435886af1ae236d4924887711720cfc3b3d1591b4d04fe48b8d9b2a221a6c0008c6b1aa609743628223125604fc6d1425f99ba36b43b789c2827f11443f287e1027e33746d6825f0ee22d2209fc45100ae23fc3a091bd03ba10cc13b85570ece36bc4c4813f19b524ae3a389c31b5a1d246d78da30d6e36d43f082752a3d245e6a9800118d609744958d9f0d5a112c48b82231b52269c6d7898919b65494037844b0d5a015c97749a78cea0004635844b00ae269c02882770ece368a4d3c00118d60c9c6d387e10e8e368c323880b0582039248bc00118d624ac6cf844b1aa60e241bf81af04161a2c6b889170da61abc14c8daf04f62dba48bcd711aa61f941c487e306fe19b448b82991b5e09ec4d349178ebe245a495c7e50fc606bc1fc892b1b521a2c9fe492b9aa609740008c6b0f9a36d4355838506fe0d141fc86c508ae088c49586b91b5e4c24a92d1692a471d1c3a489c31b594c2602b8cdf91fe1d040ee8ccb04ee337a495c7e50fc606bc33681cb26111f363f185830d7a1f0a12ec0010fc60dfc1c283431256082c6358d531b523474351825d1b6a5494a938d9b2a462bcc6cf86bd02c61f342b98da6aa47) (ReplayFast.packedGroup 6 0x2bc05489e523561ea464589fa8153323c503853b014202bc1fc83f720a627441d1860707da186c31988eb109a4334488890d1a323f44455810f005e1e3433c878f0dde135c49b89e71356274c2db89eb022210b421794fb12ee02a437988d099530fa4a6f453b8a76323c5038ca1932a169642688eb29ed14ee0508c8f0b4a02bc056853a8b4b1f9c3b688048a77323c50387e70cae19a4650853b0c1e1ea429ec6070a7a18d431985a50c3627ea29ec3a30c0e23ac42690cd12223f44455810f12fe53ec4d7453b991e281c65089d10fce0fdc30a897729ee23ac4e985b70a7a27ac30c853b192a53ec4d54ca187f60fdc26d8ca1021e4bf448889e7109a215447589330c6a24342c8878d275532861fb83fd194224c446286350b2216942a689e699430e8c1fb83fd121a3f443c6855313cd323e32683f71b7a36ec4ed4a07991e214e30387e70cae19a41fb89b10296505c45587ab140e24c42a88853021e2442647c7e70cae19a432589b102961e4c3d58021001e0fdc08b81251eb1322e3c8906098d713bc6354c7f8c0e22ac4d848d5909e23542944c67a77e281a4f7ca0713de183c6334c6b8c16319a4d8c14b1361276e31f864521c925a69c483f9297e053c4b449d3909a43346a3891093a327444ed94f713a60e8c1fb88eb109a4334488890d021e1e342a88c6a98f7441c68c49d9909a43344888525121927561fb83fd0c122764637854c93a327544e8860b0c9a319a637c78d021e42c24eac9d30746258442a8933121a1e344ec8fd113a927661fb83fd1819274e1d1859118de27444e98961109a23ac62f864b13b5274e2c88c6f13a2274c1d1860713b231fc4ed86311a7623aa4e9c9d313b231fc63d49d38c3e274a63fc5b5277e2752637cc6f18fe192463d4c7f98ce182c63dc9db0c36274a637cc6f0c0e0fdc633860b13b64fac3184c6f98de191c4ed4c6f87460fdc31a862d11d61e3442690cd1222265468c810f01421bbc7688c6b98622752633c3fb07ee4dbc26a86ef0a3f02848b8451d8a3a147c8584c6387f20fdc227905298bb14942054c518076372a619d0270abe3dea5a4c6e10dca0a72590c6770d9929fe34687f3242d270e02088f68bab19ec2ea49a78a9a4afc2a7493f8dc2502c38f492b80724a9248dc6bd122924663bb9518922f10dc2c248e3aa3e544c70548b9874643bc68c489b9bc6388c2ac8e0890ef35e46ca85591b0121d63258e02909318ac402464f8fc2193a40ac7e11009202e3e7805a8ecf37f4203c7cf0faa37fc2038dee8d2f1f941c4837f0e76039435d82968d231aec3a2464f87d6201a2eac0332a411636281889b21c5148e2ac8d6a8a331f8c35f83330f89130e3f083e90c9a202a253cbf90e62301a12ec7e10c921dcc40241e198ee113c6f741cd98ee11446ea413f835a461a03ccdbd1bde111c6ea4063835a1df4190864f25060782000c13f000211148aa85188003018c09f81f51b3e04fc0fa81f31ae206bc09f8327039a071c34a84c3000207d46d18079027e07e412e407980f236c425390dd0faa36bc49f8da68987130c09f81f51b35130e031813f03ea06bc261451980c604fc0fa8d9e89871a5c6cf83278fca1f8c1fc94d6800304fc0fa800118d5018e09f81f5000231ac09f81f900c609760fa8da880c704fc03195110d7e07d44958db480c71144350813f03ea07cc0318d711b3636c4193825d0392070c25391690e8e245a253c02d120244bc53f84a501de03b465491fb19b509d62bb838a84bb1f8c3f08c3280c704fc0fa8d9b027e07d412e8451005a0c9c66e8a7f195a146413a88ff08a21a8402c91bd12322c8430f855707161f746288db50baa018c424816887171f8c0ae42758d4245a43a3876684bb114435087e3115a46f459087cf0aae36d40aec6bf0f8504fe000813f13860574631825d1aaa115c1c595171ab20c9c6af8275120244bc25342758fc245a46ae874704e9129e0ae89c30002318c12e8d5508ae04fc2c68d6919ba145c253438b8716357c2c68d69080e1f3c6b544078fc6148a1c5c3f90fca17bc1c585e50bba06bc3e98d6b23961a5420344a7995a33f4180812884bb057412e8d5c880f1f546b4425d82ba04fc1038d510002318c2038d5f01de03b46508cd3098a48f412e44078d2e357423a840701de328221ac7e3276d057621a88ff0e82000409f820702ba319c4e1858d19161f3c3ea8c8f18f6129c18b8335245e3172253c7e3094e440c63992b7190d10d6000813f040e05744e187e1086a31bc2c68c8b0faa31ec63b86472956238a21ac001027e081c0ae8c6713861a8c21a8c8b0faa31ec3f187cf191e130c2248c730a471af42b987c289871f8c3f0916921ba1d1c643880706a6440a21ac58d027d057609f858d138605743a088ff086a114409f820709861a4465d80ef0d461f943f0950b0d9a1d1c29187cf198a21d470b4523938605743a088ff086a114435186cd0e8e015c09f820709861a442918cbb10ee03bc45c87990aae20544d387c70d6e0d44a8a891b1985269e3f287e100b6331c43ac269169120563f2873b134e388a348c4510d46163434844c3938610d4228815d0e8223fc351813f040e1634261869199963642261c13f1386057443b874111fe10d4228858d11721e642ab80ef1976130c3ea8cc518fe1a42261c13f040e)))) (q (q (ReplayFast.packedGroup 6 0x322c6ac8de70d56000469e87e50fc2086410a8c731af200ac02b8cad1bbe19f412291bb10c61d040ee923504ee378c3af929a995b1da4650c3e9100d322e2f285eb00be28c419a88750b0d28c63f186b10f85288e03686a8942701048dc4a0580021f8c1bb87e1070a1a1c65093d893f314242da854a937704640c0495f801e09c413680932295138e1c0837306150fee00784e301490fde8428ed9095241621f6c39524f5003e0078cac805f0adc3aa4021856e5332007c62b03520084502800f1446337c0078a2319160fb41fd83f70c6623ac42688c112be16c44dd89f90e3a184c26d9291014200bc50949f9946227e465892910dde4db2010c00f00422012675c3c119d533be1a7918e932316c463f461787860af488a40218ffe00821f6c95f001e288c2fd83ed11d621349a8899087db003c51186330c6a185c2c883ec99d70d3c9884ce587d60fa41124ce3a48a23aa66fc5fb12bd33660f1940099a7092c1219016999700041124cc7800201ec1228d7c989f0e246274cc39bf613946734cc186ee0e2465dc00104d532c64fc80af12bd32b6511800f8c96003a650cd630615326681b902d089240ba647d3a311dd322e30d8a0498ff0fe49be49bb940a257c4dd861b13c931ee0578c798b4e00ba638c24507c131b633a8039260131ae30d862e98cf02ec26d4c63858e33b262ed4f90c69313e000826c9867043c0508180946327e44af8a13143704649c643ed801e288c30e861907d928661cf8c98804328c4010895e941300041c48377057a09b2503d08b20da3f9447e8f8e93f71bf466c4665857a19924f7c3971a2127b62288e6693d730c408c8e1e93cf230c47742558b3604e412a48cd8b4e18bc4668c3093cb18bc466937c93c704f48e349db822e05a2124c3bf049126c69ef88d70a5526ae3c983971156413c49983631a9d260e3898ce492ff0e5c62c4853874a214a4bbc3ad061d050616987bd028124de6008ccc923f43ac0c1485385ae0d3c187465f85ae0d3c1e083428caf33241fcc8cd0c6900de85588c9109500be08c9360803b04bc0af819d018e03ca00bc0d51d1d003e42989370c9a0fdc017860d07f6005c26a801d001e313c01b40178cbe00bc3f0891f0cae0fe41fb86dd0916085c4ed8017001e47a40524969a06215747bf40a9857a4492017c02f146202a44af4409800235147078e13197e10246c4491f87ee0fe4429864d091122ce312858490a700bc4f1481f9866403233fc6250b0d19a68088fa704963aea332c3c323a1190e252840a8c7b19f4a8345ada01e114c801402f92fe00ba28dc449200d039e1218ee6805f0fdc1fc80e703aa00bc3b983f707f2039c28d81d5a0ca113c22c845520ad039e01780e70ee607541fc83f70c7a14ee223844d1cd500be01785ac87fb00e448f41d587f20fdca5c40e787ee0fe4222865f0cae039ca5d86dd1d01039e32b865f088a0fe4073844708a61b7473940e7888a0fdc734802f09fa0fdc1fc81d501ce00bc29d8447089e31b41fe463d9cca17562298e728a77039c01783f707f2075429d8c7107f914ee073802f07ee0fe40ea8d5707f9039e1fb83f903aa039c2d683fd87f60ff429d45ad9cea0fe41fb90590a7b112c83640e787f20fdc6ab8c78806f182c9b74021806e008432583f907ee14f44ed864d01cd14f61fc83f70c9a01e229dc6430c7a17ca010c021006e16442d688528a37111432f86570db900be29e83f907ee2792010c5d50a3600bc01080a1132a21544998c7e837b115c9a940218a3600dc0108017001e0fdc00e81bd080227b426b86ef12d106f628d80370746199432f865707f219a44f781bd10aa24cc68c932d1a221bbc254898314363b5c164844b089209bc71482111db506f628d938713dd00be1fb863511d62134866853b122226544868d19005e028433f86ef09ae3174459881f037a01ec9f089ab038634344bb45d58a3600dc222865f0cae0fe41fb90530baa399c228905b0dba1dd480289b10c6a23ac42680ef132926c63f386570cd20fdc4d8814b0f261eac83049e59cce111c737453d88aa318a28dc51b0a7927661d581c324ee43a24e9cc7b122126be16b83ab261525fe22285d48c775384664451b8a360fdc31d89d311d621348668911132a243468c810f01421e343778ed11a1a25fca7d937d135d275615b83d693a700dc4e8c5ad0c6918ee01b844509ed175600b800f0115168e47586348a3700dc28d85a3085a18d228ec2bf25e10ab6156918c806f00dc05485d518cd146ea0b89b089eb146c41f40a98c961914007801d13a231ac05e80a909ea147431d89f9015212a44b4d2d31a3113d6007801d13a231ac05e85d513ce25a405784f5196232cc31f90e48c770fec1fe8c5b0c763b624b4d2c5141124de1fc83f709ea1b6c24445d593a217542dd89d491a304942a845d5806e14f614289b0806f53dc2ea8037015227441fb88eb109a43344ec8911132a243468c810f01421e343778ed109ae13c45048d050f1a14f22eac0a929ee23ac29dc84d219a26542548d1887db25a450c4037a9ee02a44e883f711d623b442690cd13b2211c48889951a32279c01b85d513a622b42c885b713d624440888995126e0fb4051881100fe04ec0b5442f815e3cb2216d4e511d502a66478a071942028429d89d10fce195c1fd866907ee) (q (ReplayFast.packedGroup 6 0x17ac18d86890d0a152c13686d7100a19342698129018208bc03c8b0d16164efc51f431b801e00043f287e306350c7e00780010fca1f8c1bb8385295e0c6ea45866d04bb1ad410d422f800234d46d882e91a05023634283d080f300042618d33194a092c6c4405f835a0814001808d04ba0e241bb8001045e09ac3f285ef0fc60dfc2ee87e1070a17ac02f8345120a0c6c32683e717be196434494af063e01e46048a83277e2ffa1f3c31b0c9a0234001825d00be0e141bf83451462052448286b100d20e241bb8001045e09ac3f285ef0bba1f8414c917307ce19641e884d9194e01e44ef43e7801e0e242f7809f06ee000413580030fca1f8c3f08385004619b40208685295e01e46be84c3160e2c9c1428a428637003c046800304ba017c1c2837f068a2414358822f0fca17bc3f185dd0fc220143b4877309b2329c03c89df0dae19b202fc0690bca17ac02f93170b0a0564005808a84bb08bc00085ef06ee17741c285eb04ba192c8ac8a050b861da418684d9194e154c01e87ac811b000c2f2837f070a17ac0469267040a0d0c02f92eb0b1d023600185e506fe0e142f5808d00be28c41a191550b0d023610285eb0bca162404680030fc20c6c033808b00820f9c3b9951887cf01e45384187972229bc5898bc3178a061c5e3431b8bca17ac2c4800306350f9626c83d18ed21c8218fc00f27b2152c3448ca70cda1b4439088050c9a1362117c5e506fe0e142f5803b040a022c036806900ce0d0c117858700be0c6e1bf8385068634741c4837f052e36d466d8da71ae2354c2ae827918a508be2f292670c96017c9bb41ad9b52000e0d6800283c3186c64a41ad87d219343e540038002000c33d81ad0cee19c43218d330ec235120d6c8330006101c28c867b10ea357418b8001035a078448088ff10ca46f41f4831b045e353218dc001086a1f1c2ab87991a7a08be01590ac83c31a8c3f083e50d9906b633d840703c214646ae86a30a4600043f081ad12021b343a3880704570f9c10f41ad863608bc33d84071aba1a8c0d6822b25550c6e28c89e0845f1ee443a422b8006101c0f0875d0a3221d46ae831b063e148c00087dd0fc2302410f83e717c20e5c1e8889f114243341158b2905760b245b78c07045e1cbc62a8544845708ac37985cd0a8921d6419867b0a32000c203875d00021f8443a8d8d1a92359c1f386a300ae077c3a0880711fe1d1c5904875906619ec28c80030002226c02b887500f5226e2038d5c90eb1a740ef874111fe1f8459083e58e8e0f946be483398ee148e00185228ecf09fc02e80508a47084c6be451983c2000c28c8d8510ea148a28cc0030ece14646be47679afa084c3b3883319ae31da3b3c767039920ce3f187e10d26546a3aecd7d0fc20f9c3b288068c87000433b86731a95148e6f98519842631dc22c8dee880f000c0fd8d7c83b749746f9400383c21f943f082a3080e146429180410c861bbc34792af22221c8425287470eb2080465982a307120dfc14c80011bf601ec6f987e11aba131c433888b1066218c3a0869d048600c413d92351606076c15c8003076a22e405a4643880e148c1518519071217941bf875d00d601a40338d5d033a0a5c67382790c862be40698aaa8ebb101c95085228e7b17742f5919e8a470a8c203851903c2148c39e8df3039a2ca239ec0010e7a4abc03d824319651cf615186428e4f1f9434bc6bb05261d12291c1e10a45190e6638df68a470a8c0009155043d130e000852309863512291c245048632fa28cc00107120ddc13592af189d101e0f08df30a460a8c00087e50fc201ec6de80390d0614646fd869d0e9a1a5c20390dd18da2404252912f10ca1c9c49581bf0d1a145c5fe8dfc880f0a8c000807b0a3237ec34b8dbd24ba115c63b806d080e131c3548cb2880f000403d868300721f943f187e110d622c42038dfd0d1a1ea439385170c851a5e000807b1b7a00e4151838906ee08fc13588e710ca240486e925d08ae288c63b45199b7a000403d87e50fc21d6434b8c7708ae1cf411f87252236371c25282771bfa32f445687410eba146239ec4570eb2000403d80390fca1f841f088e7094a218c49f871f0e8209dc346875d1bfa14663e785188d2f1a5c00083890bde0ddc2ee87e109aa435234bc6a900ce1a5a291c2a303c200041c4837704da148c69c8dc9048a2ca46e288751725148e6fb867b0a461a7c35185199bfe14646ae467b83c237ca291c67b0bba17bc269800107120a8c1bb826d0e9e148c224845700f6331c63b803911ce218c4338741120e1cf42548cb32462339c0bb82011ab91cf61518cc70e02080457981771ab9148e000807b0e9e19ec01c8245274d078610181e08987091c64e41e18fca0e241bf87e103c21cf426185228e7b1acc919875f0e7a201c16082968a4700041c4837706fe1f8410a8cad053209b444d8dfb000201ec6ae8df7048a09ec3a58b0112d6148a44dc2151af9148e36b825e83c321d43f081e10ebe3282261c773098507866458c73043208543f085e5071232b444d837f053217ac2c281e119be148c43b489b80020e241bb826d0bd617942c28d8d190e382444d8cb1089e2c9243bcc23170e1cc4621452390ee10a45be827b0a46357a66fc4a716dd078600787e50fc61dcc36886d703c2277c3364cb1800235241228e1298e7) (ReplayFast.packedGroup 6 0x26ce5e389b30f2a282a5e3c7930f2226b2052c00d002a006c05d80a4978b06cc0da83a7297a52d41c64bc38e3a0ebca5e4b93878a0ea487e4053874e00340d981af00360b2c02994bc9723045c4a6498785620adc4c34b6d81a603d25b5c18903412d261dc8964964b022c10f49e38b2e278a4a0c119023a2502590d3f91aed2c267b78f6b1f75281e1cd941493070afc4c149098cc200548b1858a8fe318743118c248cdb3abc1eb46438d6644fa29ed059140e14f473a454583c6463a204d3d729ba38bc0778e8c85ef02c40578a50825b04b41d2838305ee4c2a0e7c5e70bda16143258d96825b10241e190c1180224241e18409074a43f417b826906221a3409687050b9904b617b890904d20c443f988490259064e14e8545052d04b648482f7025a064c13491f483270f0c2048c01218104b61e184092182300448483c304620e9420482f7217a09a4188868d025a02dc05c870b0d22190c3368b6b2a0104b617b890904d20c44346878d0dde2c2405083c30812430416890d904620e946c790bd0e3e196c3708b490c86031c0e7804719da4c643d4814b033e191432593750a9a04b43f88a3b14e6064c54f412d8a022bc45ee8c450b421ef40964b099006052a484c23121d1150e38e880485ef08c420483a50786150c17b83750719150e1188543038642fa2a4c53b1cc9150e2a183c30462010c20490bd0c861d64884454387861024377802904620e946c78043217a190c13486e10cda08bc9c84409874a0e143f087e300020c342048c4f0d1a1ea41d2838500020c2c1e18389081209ac8be830d189e1a34087878d00061f943f187e10a8615240908643160e2014326890912b642c45164909839a1e5c3578488881310243268da28a4742c45a84409874a0e14000830b061a1f941c485ef0fc617743f083c30812017c060829d052e08bc291869309a61d8c40244098fc220141d2838500020c2c18687e30fc2102401e81230f5252bc112440987860e941c280010616000c222830d0fc617943f08909024204040d187a9033a19bc34994af0d1a0874149840892130f0c1c4890903462c24589c29d18ae19ea484c3a5070a0004185830d0f4e049a204c7790812343c2418909161b16c40a549099b0232dc6e089091c112c2600087e50fc608bc3af821c960f00041c48c4f04d61d643214af996a22cfc9df8a5095e7004400380bc94e34f2c4884a6f8c12103489d85bb0bd21532518c605015e51d201bc03712c1287611c94f0940b14042a949e7a25653da4d8c2ab274125ae3439134927f4d6c07b452b8f2a14aa48ec511028e162248cc59b18bd116e214845a92034b0c00591b891cf0e5c97148e3872a02b48d994ea913716ac8e3445d8abe1172255c9e7095521d642690cd1222437c3f64833872a4e74618481b8f26247208fc601023e26c20efc02b00ae4b240ef425b84b6099c1c647dd8d621e1c0e647cb8f4a4f4c94847b9856236ac9a847b1822e36ac0bf479980e645923cbc6e10d7207323bdd1b10a6a1ec23b3c5f50c611d861cb8db6899b1894266475d808e360c21286930ff51cf637180970945003e0078d8a8e5f003ca5146f3801e4652348c00f1bf1051600781448cf7003c50e466d801e37d2327c00f1c21190e0078b6c8b9b003c6324545801e2c22291c00f0ef51466007932689b7003c67044c7801e4de2261c00f271510f6007936a84eb003c8f0422f801e47620edc00f23490736007866c8047003c0114187a2c6196c251406b80da10f202fc0432431000e001805f00d61b1400081db043901ae0ed805f0d8a000c000822500d6076c0e684c30006017c0c385e506fe08bc325808b03460024a06422f8a4609d40359155045e101e0ca92f8845f08bc6b88daf00021d3426d8901080e219469e84c70d5232ba26dc001164234d2203c001120223fc43291bd1f82333c26386a91925076e2038186839b017c8aa87e103b607f448c81cc83b7017c0c385ef0bba1464035915903b6191c3b686a90116010426d84f68a471f9434845198006017c3628cca8987000c02f81870d8a0004203822500be061c8aa84070986076c035864b0d52170c007838906ee0004135806b03621f943f185dd0bd64b4404581e7008219b42a9868d00f22ca2261d15907121f8c2f2837f0bd6191c3b1829d0b82079c0f187c5034606542c741db80d6455436292a103b5101e32583eb0f950f9e2ff8796863f010420f422f8d3e1a747114187830e017c001822f0fc617942f5904111c508be8aa818780be1b140018001044200041f3831f0eee01ec1f3831f0986000c02f840700ce4b4497d8d530d461d1c33b8b21120221942ee85ef0eee1dbc26c8001070a0ddc18582c9030e00940df831b045d061e2ee85eb00020e141bb830b06fe1f8439e91b90a9a3a5c1a18187037e547411781ad1b69130e001805f07ce0c7c20387650ede1d1c6a98001098635246a28ccf0ce21d9a261ccdb0cee1d9c6d744078eee2e4c02091b906fe0e14203431f8006000418f805e87cf017c001864f07cd101e1a188e30bca17ac21a881a87cf000418fc6c504390c6e3f185dd0fc217ac3d587290d2615320d6c729242a153202fc1ad00be1dd4327405f835a000c3f287e300be0c6c8ac800f29164c7218dc7e10fc6000c18f93d900020e242f783770bba))) (q (ReplayFast.packedGroup 6 0x265e4db80a10556256c4d1897d8c0e265442a893311551c4e4848975139a1c4c155897d133d260e3f094428e271bbc389871513060aac4cb4993815e45c24c1c9570556268c1cb8603270526060509171128924264c18975036606bc1518993121226044e589a510aa24cc68c86ef217e26b614289a8934b181c0d981af132a334405090e7135126060d8861700a6508a484c7e1130224224c9c9750cce19840d889930c2e014c39d4993928a260e4c18974921306bc4844983879a06bc4c98909875e260c4844993879a23ec0d4498f978a0f424c3c3af130526061e182bd178925f615b82af132525e64528839140226c44d24975854602924a4c2a701aa3f22341c9750d0625240d149758d0606a24b9c30506ad25be1d68d2892af0edc4d24909801a006c1518957130e2f0c05e46838c9a20043fe87e1001a06cc0da801b034205e4a11868301760ebc1c683cb03322804514920713491a0e40089cd0ffa2004326895712b625bc325800d003e27d448483d713be22844268683235629bc20681250f4a176a4b7c9cd12cb36ac8ea4771872a1ec23adc75b0ee20a6a4abc1b3035e0a8c4ab8987075e09aa4abc1b3035e0ea413583d0929305e43f08b92928f0e543028182928706d40d783ab061524e642688eb123123ee325895b145a23ec490898e91f728b447d895b0cb2003400f866b128e28b44a1893912b5250e51688fb12b61964006801f0cd6251c4ad88fb145a255c4a48625128614242c483b51692053c4df494392b61964006801f0cd6049c3d4894312422be24abc39507a61d9c450878d109a244408790d3072a0f4c450884d0d0519a63c68668928f1eac09290d3128d25361e688069293198433587c506a223ec4ad8659001a007c33587ab024a434c4a38a2c92730eac49c4947978e25048584943836a06bc930454586a2151249cc1b5035e24ae1868c6f0615243e09e8f8691f7256c487866b0cc21f0c5168607036606bc490898f1256213486689951a3222ac05086ef11f626da495c395036206d445083d307660d141428351136d248630387b8921f256c1ca81b5035e28b44df83b507da1d9c450878d0f2621344db8911021e0c4c1d58d0d131d24260068015088a16cc042808b1ce923ee1d58272914f0e5c6ad87ec8f9344b42cc4767921e0f4a390c5a10f7a1f5a341cffd141d19a608790d284fb09fc13e8fd6814b314c63680a5021e263c1c982b10cd2250c1eb80ad280d19a61c9810f27e62284426895b08b702b40bf43e5914e2314a7b40bf8b4e1d9a052cc53137e02941f287e118ca0eb487e81b5035e0c4c3c680bf18da314c1e881b10cd2116c3da868303320f2c0cb8bfd134a03545004683802a007c0d3815312ca04dc3258f7a8cd352744c383cb0ffa069a22dc7d712420f5a1f2ca2d18a626fc6368c5307ca31b41cb927b1146211c45288bd1142433442683b5017e0f440d8800d002a06bc00d81a90176116c158932d1a1a2524537808b128e087c04294c30d8a24ac727445b801a006c05d8939117228c448686ef12ea1e345378ed121a625cc4bc83ff1302021422d43e587ca25bc4c5876112f90f961588dab0cd102fe6368c6518a602fc58683e50d060ac41eb88a1109a1ff4334c6691902250c3b089568d07319405f83e507a202946368b0d036a06bc4c383d71142213439087e1075a0c4c87e864d0fe6199c330873b07a2261c341800d003602ec0d08199081228a410c91f88e430f444c386670cb2003433581af00361ea439080bb172226b42908669929a343450543e58b5625f21e7c48b0432122217fc6610cb206c40068015035e022c36e821e817f3194586859118da319400681b5035e006c30480bf062653542a890d3075a31dc17f80bb05620f3c206949b1f8e16844f443cf8cce198432c81b1001a00540d7808b0842087c36e84f307c902fe304859118a6029433086590362003400a801f0cd606bc05f808b043e1b741e786250a12153421084f300061f1495d8909081206540a943cf8b4216cc4eb42ff8b42285205fcc650f4a1a0c17f878d0c1216446368c53014a003400d8c7318ee0ac405f85eb21fa0ecc1e788a1219a02ec53789f528c223ec4ab40bf98da0ac4629801f18ca00540ac86610cd61f2422287a5036200340d7801b0a9a376c9cf80bf293619a44fa80b11d6a3a8c47e8ec698ef16844c04c738c1219840d8866b035e4dd49cf87c5099931b61e889cc98cb314c34183d106ad314e1e88c6513992e466299028935b3cd4749824b1e8525064a08b9113593196341835118ca263c4db8c6d12b531ae2d885f918d531b61c980ad0f613196158898e98ab259406889a492570c8462a468398ca522ca0983d10362003400a81af01161b6c243847f08e6261c7f98ff51f463f4c7fc86830d5a01942d585a1234e24aa632d48b001a005496d4c5587a624843ec4987930e272415a897097fb3c0478683211de90f461ef8c5507a22ff43c989b697fb263c1e886590cd62ff43f087ab0cce06bc6a58d91048a0fa470b808d282531565fe87e114590f466328bfd06ee1f843338659036a06bc1aa830d06160f443c6810f18aa01e44c590b1127131961aa941298af11e4241855097fb0f8c5fe4c5398a6092c1238fb098ab003400d80ba98a73acc1228ec497fb06cc0da80a50719) (q (ReplayFast.packedGroup 6 0x108a4cdc42f144114b608e852c92f31274029422b84560882296c7950a5919a6866884d122219a4486442f92f210bc4f049798b66192c21780850c9a25e24c7c6251721262e3d2842292f30fbc1f889789303000c2f949799cea41b48f3905892ef489c8b28651000e10824bac421136d20be35e8fb88cd7107c20e800725e5149e15b9224885f2574417852709de10ba293c95d0cd620bc293860d0ffa255c2178a2b072a0adc2d083d7142e22844268971881a40ac685810f0fe64f540bf49578b562842293c527145d253e10a8213092519ae4a785270cd628bc41783ef0ffa28ac15b83d7114221348ea89f7081a41624a7c5910b7619ac4ae411f8f2a047a335c82f14220fbc1fa8601023223547fe45278cd616442dd8527105e255c4a745278b7616442938a1092b730044ef466b92ba20bc33593bf142119ae28f842f885e27da28fc40d0cd61e346f085db0dde147c8d549458556471246bc8d71861149e30383ef07ea3e743c88526905f20bc4e7819f12cd20be417895b128910be1f783f323aa1814217495b94060ee431183f107e6034c6bb885d104a139a417ca2f12b620bc4ae4927872e4ec2417c7df02e60fd41f98607074620fc417884b113e249c42c8911186233443f691a9021e1e344b8897502724ec44e290d3138d25d60c783b9139d25c608789b912bf214c4e0495b8c46280a4abc3ef07ea1e442ff8527133925563c68d0a928b20044e749438c524462297c3a523b914b629685c70a5d250635e806a86430c840ef49318592071c36b8224923742943e1491585fe067247dc35125ed2346118837105ba09b4507804500451e5e16b89768eef0b240e1929c8e5f0fcc1fa882e8e2747fc88e918a8d074e740bf467b874625ea335c60f216224340878931258e4682333c70700a50f9e2d38cb907ce24c42e788c5017d198630687fa8cb33b744aa45cd8d620cd49344519857617f226dcc890b4e0fe2263c3210abe3f8a261c37921fd017613c805d03b110f634686e300a50036006879687cb00344af43db801a246a12fc00d04bd0f46006872e828b00340a24313801a25d217fc00d0cf5076e00685cc839b003428c41b5801a136a0d9c00d098d06c600684c2835f003421e40dd801a2452052c00d03b5014e00681cc80470034011401f80c24a3200dc1611eed00560b081651c7900360068015014a06c40d981b5035e006c1d394bd0dde00a41ef83e913064c6c10e401b835200363418015014a037402986590cd6006c3d5871311f6272c4d48945002a003400f895b024a045c7a3401b81ba1c4c00a80a5036606d40d790bf07561bbc38a82ff00360c4c3c683d107ae228486691c314590f461aa89cc8037005405280dd035e06cc85f871521d2006c95942ff8366005405290e900364acc4a140dd802a029411f86610cb206c4006801f0cd606bc1e880dd0436087c36e844505fe1eac1ed42ff836206bc00a80dd043623ec1f240dd91f6037417f83e586aa1dda17fc6590cd61eac00a83d105fe111406e80a5047e003400f83db803602f447d8125094a182c3bb83a707b652f44c784cf0bd6154c4a043d1802a02940d983d081bb005405286610cb206c40d981af043a1b74243847f01ba0f461e890e907c903763308659002a06c40d7821d0dba111406e93af0cb219ac3d58015014a08fc006801f094a23444a040dd8cc2196400a81b1035e087436e84450e26029411f8667036619ac85f871f094a23ec3bb819f025a037462a8efb07c23c1a4a2c79313511dde341894512ae1a0c4e58015036606bc3bb90e9217e1bbc4c04957935a272a4a0c6590cd61eac006801f024a06bc4a089b31e720f847ac43d1802a06cc0d792cb07a1005600a82c307d61a0c403477791f625144b889c91a0a272a00ac3eb0d06005440343e591f6272c4d4828512890056164801507d6273200ac0150d0623ec50f401587d60b3c3bb876f0d060a8c00a81af003603844ab83e51346262c4fe80d51d1a3c84125807a87cb0a8c4bc899b07ca46324bcc2a3225631aa4abd4790142255c4bc83d497270e5c6df83d4972314242da858896930f2c4c14b0d838e4e5257ccc1d12c22aa2537c6130ff50cf6111803f04390cde19e8337071928a63508cd4944b1db41bec7f306f9285616e9328941f0afc87d4a0b89de4f0a298c4c1096a14c42f94a018016001c0ac46478c8e12042e0493992724df24fcc395113e2284862884d216a05840c149f59e9a057c72f495599a63af2152c2a512a9096e000825a8f9718443e549e9872231624ddc6011375277e0bc928e8a77113c29d49d7818e53723eec1b50fb913362da84cc923b18a448e49bf878233ba4dbc60913f126c602187ac8f43184c3d049a58d0e485a327c37b0c9d1cf625f873c933f0ddc627432783620c9a4cbc70b1ac125f60008d328b9b33a42e649758d7e3b324aac3b7223d0e0e1c194a0901f0034407493d874233ca0e8c68503a1193e1c4864e8f170b7c3c548a98a1a1532443c3b70b8a17242748887119e0d744544909a4aa18c2389c975036606d415189090e260e9ca5e86ef005224f41ef8982927b24f44d18053055e289249ec2a3036606bc1d3826b014252f43779171127a014c15789548e2724244ba81b3035e0a8c38994bd04de42fc1d780a1136e265c4e5897d1289) (ReplayFast.packedGroup 6 0x213443e883912261bbc0bf8d6f04a203d43a8810f044e06dc063872b267a0c424abc4230f4a1c7415b8bb707ae228c4238395022e1ec494580a112ae300a4afc2b7153e30bc2e5cdab1ff90a96277840d0b76122a114c0ad072a05c415b895f170e238c9e682a50b962284377884d252205fc1148bb692af1034911492b9256310a4a8c363277524ae5f58c17056e259454f4819816224aa3c1c6cb0b664f0404289b90952117a083c107052d0e4621189870d2a08c40bc83cb130631843c181b5132e014a173c0a1245108a643e8391076e08a41738818929b2134475896692571bf425848e78e6248723c2c7850212145243bc5fb0bee2a1a41ec7190e12014a37bc6c90dee1d52418c61b01aa1cc485546f5878e4cc2378c39b030918ce61190c915d10ab662891ea82e717e4319912d2659034642690c2816b311405a80d1168a4fd4450884d02e502d625580d1016a0ab41e686f103422a7c37a82b7188614741428bb68deb05e43039445277e30bc4d1800321b22eda378c0d1079a068405a82ad01a21bd4378851d153e181c5038bb68deb0ed45ea46f1929a03421fac7e323250ab605a80d113ee2a7c15683b517aa0a143ab8bb6855b28c460b40b581a202d41568afd1242296a156cd73114221345a281739a1a2a7a05ac17301a212ac05a8b8705561c546b988a1114a213441c8a9f0c0e41e47fe80a1185e268c15680d501ee300a156d22912ad08b6408886281ef021407b40b582e603442558b87047e02d430382ab076e35cc473883b11421bbc3c6884d20f22444050810f045a268ca7d8876845b08fc05a8d7311422134488810f0c0e41e40508ffd05560edc41d878d11ce1bbc305864d09b208b432594d4845b28346168bfb01aa1cc441e40b585560edc2528397151e254454e80d50e620ab444390cf113e229441d86f10dea220c41c891305020a0c07b80f50ea608b404186a3016a20c43c7881282e703444f883f5153e24ac428884d118622840b989c716ee359457e41739ae62dc2031c17300c527060b9922c800b05cc002481d82e62072408c1731021204e0b9881287eb2a7c60b8607072e4754057885110aa230c49989c716ee4cac7e886ef121a0fd45bf878d138127c606889f1140628445968d05150e284615b86030df234dc47383b715f9280e60a8d37168527c65088a030c0e0adc4f892c51ae651141db88a1174a20ec473884d0f1a1bbca3a8a179222028408794fa94232a745088397056e0f5445090cd1a222a1a508c3b714b5280e60a89c7170903462558beb100603424ffc1e3190a17f472582228c43536c35440d189562a7c31080d093c31b2c3ec46219886067c50183a7057a188442c8ae913fe0a144f08bb6941b4efc60f4a039a0a2d1243bc60719a232245d640d194062a7c255819f01c6039443b8a11134603445064a1190ee039450880d181a20fa47894a1195762b9c5678add055e035441e4a0da77e2b82501c4ab100627da4ffcbd51f52308a01bc62301a600da4fbca9f18864b1460b49f1970a4b145b849dd84520a9c12949cf8796067249ec2a7045224f228ec3cb02f21c541d58231057e33a428e8d8f133e02e40da90bd162527061d582c91a3e070c09191ee9373021407c49a389de268a41ec0850d9620f24d1c5bb0a3d034606880d316ed266e16e82fe92cf0f64611495f876e2e1a4aec2b113cd255e5bb8ba9076e281a255c4ab187e2a6c0a58285176924ae6869387165924a624a80a128651f2624a84e88e6b0284087878d0dde3b44a19872f881a1704a6a452986aa318a255cc45100a17e454f84ab18d6308a255c285176e0e8c475884d219a34344ca87ef168a02843779228885f188447543bf81a20efc2d8873487eb22ac5aa43ef8b6217e41f743f3839a234206bc6230e62035c7d0915d21550da61d581c305ae24aa083c10706d10fc62d8890887df24a4455436b9fa244b405f436980ea05621afc41126cd05ce2178a03133625742fd83f507e605cc1af87df02e21f2494a4173940625744cd81731422046429488d30b4505ce0b9896713360da431485090f9218440b9896702f21f844ae899b0bf605c41fa83f30c624a5464a88eb06c226e4426818325221e9408784ab0aa621cc4fb436992ba266c2fd817107ea0fcc4ff8a170c624a5464a88e911d60da41b0836b1372224442681830f4a3d94087895e86bf266c2d8899b134625744cd85fb0c6223ac42683f507e605c494a83611862283447788bd07de0fc44b085af13e2277420683e91b3105ce0b9899b0c3a25742fd8171145e1f7c39788eb0c6505ce4cd861d12ba17ec4ab8a0302e618c41b088e911d643144268183021e33448d489b913820d7c3d28853139d12ae4cd86ef0955255e4ae899b0bf6287c1b0895702e5287e4ab895d133617ec30e863111d621344ae8c311421283e349841c940716c44cd49ff9336186450b49fd846e05124f0c34f0259273618c81449397143c4c249c985a64eea4e3c3b7283127161dc8b20936718a40d9819c935b08d41198e3a89570fbc1f985f70956326a4d4c5db09a914a61f783f50bea14a24d1c61b13fd239630d88e48f93186c501417387ea0fcc0b9861d252910be21781a886cf17e43e488aa86bf18c447a882907ea0fcc4d1929506ce0d7c1e949a386d20d841e9499d8f1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22461f83bf245249e45d243bf981e2f4c2d883be97a718a45e94b5388da01b443c8b52995f51f460087ff04b21dcc62782c70c5633941118ced097221e499186338b2218ca600c62b09f609625e9c14704ea32fa540cce504361b4c8a94259a8fa18ac6598a8104b12d5616388050846184c38e88f709a618dc2f485e30de2163c3df87c100a64c640e38ce4968321e46574a81858e170c617840908fa135c38a82c7081211f42a184d688e311bc2384989931221345404a6586920d1c35a81f907020b7c41e826c93134334426899514c91bc68aa8cae8ae30d241a381f716810966315947d04b230fa238c47129890966659862b0b86096436d947d0ffe164462783a70ae215ac2ba8ca101121bc493c8ab7070a000418586328de332cc31585c328fa096436d8575194202243ff8591058e30b411990e90c6718d4475884d219a2f4c99d8b5484b318ac65c862b28fa30fc31980a1196651f416391590c56170c2228d970b220f7c1d385710ad615d40d18af3028e096401d926f156e09d404b838d0be61fdc8f78c0103ee1bc212cc62b28fa313c6598d970c66068c0a38af30aea028416391590b8611142c883df074e32843699153043609641c681c30de318d4475884d01ca52943748bd30de22a643ca8f2520ea42644c48fe89943531c67246338c5651f461f8cb30c56170ca3e82c70812022423e8487189e0e9c2bb8c2d235a08cc138837d239e328431980eb1e1d32fea178abd0b0932f61ef82c7074e30b40d18233013e18a487485ef285e4ab265cd0a5034532de0a48a149967313c2d890349963454c5a44caf96921acc111478b8f7e1e2a5a4c2231692086a656c22304361a2c5ef4ca584ea0f92650cc39055e2e020d6c1ad0a9d327636980a4993711542834ac58b16143c8814ab78c2a02f48f49160877f2adc1df8ac4965b02a4596826c992b39d476c80ef2025324e3f1870b133d322e2448c8b0921323e2908e3699170104a714c87a62e161263dc07100ce088a63bc629033a053404589b3012e1022639c009038a128c32d90ba98df00046724c6d91be08c411182250526079c0e28b13132e50940294c65921a1fa454686f9154d318e328926c98ab17b455e4c53832a068a627c3e928f9310e62191f8988b0e0411994989887310c846874d2129310e3a5874f211d30fe0d183df278930f60bd9166985f02e405b8c2d83460f7c4d94c2b838638348744c2383460654a2e4b5d90f247dc2c54b5995e61aa255cc629033a053455c822316a7375c10e4ab98c520d048aa8584916b019c45a4ab78c6a23a48628ab70c3a46a45a98b5907ce2d7255bcab71571307e0b28f3d01da3bca60acf5b1cea057c7c74c13a2a2450255ec5eb28520e3255bcabd07ce2ada5fec50f28522fee8a0805285df0b4c08b82ee97eb11642298e6697a752945d38bab17662f4c53648cd8bf623325eac78d28b12f4e30d8c7a978f051c1714bc58eda4d640e6442d885a02fa5e1c12726e52ede244804109212ed62ec8d14975b0eac0e182c906a248a49cd8ba49753363c0294ba58756348a5cfc7590eca10fc5798270973704846ed4a038f4e280a5c8c3b716f92e1e1558b7c970b04646084a5d855629725c1c61307a113d630d849709cd03162fd81710c3625840578497271a0d8427a80c496ff342c6378e0096ef106c05c84d696e32fa45ce93df14f92d565df8c3b27be2aa25a4c68b0db92d0e1188b4896830e047e24b2d808a47aa590c397072a2aa2540cbf51502516c5cf4ac595ca2b141f38af095fb10542474ae780824442570c17b27a127de4fb80b7004528869de8a2109152b76138826f009209d2567c06f229d2aee7718e7f01d23c9a550ce771cf61d2473c42e185c24ca254ec6e7286d2a6e0a8814900452a3e0e182c9217d2a1e90f8b9b0f222e62385c71b0e16014a4fbc9f70045296e11882bb04d528be5f280d516d128b63e086c2927f24fc31a4a2b84ea01cc2c54a21884a12e4344868f1b0d287e21b86d3091127b613a8982837b4d3c0de89ed20a524561e5891487cf04741f34a11991e18d2506c1870be5281e9c0899694071064a7e49f784ea46224f8d155246644524dcc6c300a5261e31480d9130e0bfa4d1c2dd0685261e2888e3a92cf0b744c1496584620afc135495f84ea0e32457c0730045040e11480b510021ffc4578c3d02062d0415a8a9b015a052c9f88bb4915f040c54f8b4510ef17ec2d29350820708a41f583e910ee04b411883df016a20041d487e10346365c1c68965115e2ed454d81170f8e2f4c9a68f550ed6040c21181251826010c0578ed2915f0fd40a188af284d21de11483e907d60f7c05a88010752365c43b895f12ca310243bc229016a20041f483eb0ffe21dc4b28c3d17060abc9494965953e26445db495f88461c743f0814b25222a843d8838d12ae028412c8965021e2a7c2fd83f9030121de05a822912be0fa41f583a9153e21dc4a6c1c312c921de11480b51002052c43b810f129a06024b2c4e325020c424afca9f015e305a4abc1c321d209bc3f98e0c8257004c003812a92573b6480980eb1e391ec62d88c2a8c673b8476a85251d3108a605a81a90ffa310c5f58229153e0e54319422997d624ac0d480b512be2a7c4ab8b4504520f2c11480ad072a0adc3d883d7176e228445287a52522) (ReplayFast.packedGroup 6 0x4949b9425d80e621e48b5822284b309c40718d970a120b1c1d38629032a09642db8d0b1846161c3bf86bd286a4ef4039870b1949096612c825d0de24dda138c0e31b2e14241ef82c7074e18a40ca83370b6e161c6118073286a4ef4652827523d609ac874825b024a29fca2f855108ca09c219bc1950c52365c1ef82c7074e0964138825d14ca201212ec00304ba2012138c19507be0b1c1d38ce5044607140e381eb23d609c212ccb4104b24dda0e8c1cf28fa313c31581d1058e0e9c6cb86150e2a267ca0783dd066e068c49a86db18f633b46528129142924d61d382c70c2a1c544cf8d9707ba0cdca078931286a32940388c7b252e32b41a489970fb90f7630a82c7126a170c36d908107ba088a49ac935058e185438a940f074e038c3149435194a01cc63d896d8b16161c368871b8a1e1f12319c1292581185607186330c2a0b1c1d3814f286a4ef440280e50e3a265c652807118f64a5c1a486d90fb918ce30a81a3058e053c402871d281e13f45aa461581c60b1c30a8cb3126a365c1ef83a70c5250d4093863308e22014211894d0dd24da493489830b1e09d45fe86d918f518ce4028423129a4fec5158cae8c2b170c38d41d183a2073ca3e83df189e0b1c1d3862b1b2e185449886db18f6339411180010c660cdc0f58c0107ea0e340e682dd07c918cea3e81d10c2a1b6c62782c719da088c0e78c7b0ffe24d43198b5c8c2b18ac0e881cf28fa313c4b680e31b2e0f7c16383a70c52053c27d93bd23d628848ac86150da61b64138cc0107ea2a041384615a77a50d41ef82c7074e31ec65080e104ea159c21b809b07ca0fd42f9883d0c2928869de943509f62884039843704ea0f941fa8a81907a20124b6d47d189e074465981cf126a18ac27d896c83a3000c0e78c4f28fa18ac6cb81d1150224c41d382c7066e4ef41ef91eb286a2ae655c8c7b044609d40f583e507ea073255cc7690da23004138433780de06548d791fd066e1da41114a81a8fa074431581cf189e24d41df84f712db50d45e144ff8386138c87441d18c56170c0e78c4f28fa0b1c1d384ff0e3645cc0e881a323d618a440289570de2162c2c387bf0f82176441e87fb283647ba0e8c2c7038a339410d86b50dba074409493728e372d0449a858b04b325b411186b11691073ea3e862b039e2a0412c8087011227dc00c8c2c84b351f41638a8104b21c54a0781cf0c5631da12cc62b19722a040e78259189e51f431580030c1e142416383a71b2e30bc27e8ab90be6127c61f8c2d24e207145bb942b0836154c38e871b09c6443c3d5865d21751536284854d17a6022a55cc54322dd28b621b8a2c95032a04a3e862b157230fa3bbd269242e1b443bb4ab984b218aca3e8c4f039e2b7455c859100fa04bc658c6351bba23b2639cc1d28b62efa609c6bd24d12ae66098c3f058e142455c86db196202246cb83df074e068c616814704661eb46578c729963070c3bb821d10f21612657c31b20a131ce36d85090a9e15442ee8467197e1ddc2c24ab987be0b1c63b8509038a00ec0d1826f0ed22ae256ec1cf04b2313ca3e862b10922b7460985b71b2e18443f08509058e17cc6398c77a37230fa639c009008200f463984a30aa6196c98c4adda8fa21243158259039e2b74609c6290345303e119809e95bb1424308854d17a6022c56e858922321af423392690a952b766cb86110a121f842f98bd30a9a0f7c1d38add012e26cc60984a295bb1424308854d01160b1c1d38add08ce32f256ec6110a124dd42a581010fe62b722a6c041007a15325e9c06900da44620e7c62b1972073ca3e862b185e073c315947d189e09645e982c70e2a0efc1ef83a704e208cc4d981a297a714241ef82c7074e30bc204808f09fa16dc685840d1bb61dac8a0880516a7029421b86d3091d073e3158cb9039d2a063158cb88683184441e87fb0dda029212ec6110f7e1f0441e8b490ff60ce411a80a4839f0964284947d07be313c16383a70c5609742db8cb315021ffc49886db19ca088c676800110f2073c88c858b16ba175c90b80110a9e4acc60741cf90f214241a08075039e16148a98bd30bae19748a787ab0a9d2a0665983df058e0e9c27d840923d220143f0861101ca2d4c9598af31502006411981c304d20e3437487fa96a718442db85090a9e15343f98b5309221b4c0529269046a4ab43764b5390f24a14111425d8c5613dca3e862b187e51f41638409189e09741df91e9126210843ff800304b20f7c1d380bd04660e345a98ced0ed22a3a5a9d495025e02844d8942d0aa2164431a88eb11da211ca618988877f0b1c00381c519ca52c410d425d84b251f41ef8c4f058e18ac12e8d9709fe000c28488050c22068c3148c770be509761638007038a32c412e8ce484b318ac65c83bf04b251f43158caf16a6120c2368089185e32f25a9ccaf077e0964a3e8c4f0c560b1c61785c309fa1c543b9940f16a632f2659c2c7000e07145404caf877e096465784f128fa18ac6178cb308ea120467281c5100a1c74893849f185932ce315947d077e30bc1638c0e995f0efca3e82c728fa18ac61785c3181f16c471843bf8c5632e41df4c01870208d41a387bf00a51e2e287878a877f09643158caf077e120c2e143bfa8fa0b1c627825918021dcc6578b530eda267c3ff862b1b2e0f7c1d384f7010e)) (q (ReplayFast.packedGroup 6 0x5c13e8783016217445c586fd29ee23ac460936d16f517462fb85d08f0709f400b81bd13f22c0458192c5147909f64f389f9002e09f42d893390bee18d4475884d26a22aa213ec1bd0e4a09f45a682af29ee16c447588ef109a20e445e89130f062c9c15780c1149e02bc4dd941d01f22cf4063807d0b6e0fac718427d8b6218d447588ef109a433413e8913270e293415786f927824704521879114920d542db9042802f27e40de8017171e2c147208b7c84fb43344269387267628fa13dc0b114650316578932d1569005e13d925b037a03044fc89e70b6206f431a88e91192005c0639173127a13d406284271285005e31a8629078a06f485293c5002e09f44fd85090fed005e17b801693f724f44fd8ed907d61d8c7ec427b8b2218d492d8629037a27e44f3827b0b6e09f4062c8ef107223ac460884d11d22adc52880c5167d24f6477883911d621344fd80f5054e2cdc9c38a4684fb23ac43e884d184227ec4dd8a47127a2a4213dc0c10c5613dc13e83eb04f509f631a88ef107223ac42683c522e609f417b8ea7003a2adc9c68a5084fb27ec1f48ec884f709ec17b80d51d1909ee4fd8ebd054e2ce213cc27904fa3c2413d8f028dd71bac25141d38f4e048c0e94b558df21bf45594b5394e6332458b4b498242048c0114b41835e26122d3c5a71841195e2d8865694cb02bc0588a3c93f702bc0588a4693f318ac4f387ff09f606f406080e513f227ec5c649f987d6286480c8ebd13f202c45a74a19854e0abc5a749fb96fa29844fd8b0493f31cc45498a1916711bae375838c84f340647f382791e45131e2ae84c680c717ec4fc406180c2018a503ca0714c90bbe1cd82ee8a5b16ac296452f878214ba505c40d14152cb60de81029637119c8f34519846214622a2c3c70a8904b615e812c96270d54394477b8d261dea583c37f160d1d9e1ca876680c71aac03148218b3620820edc2c303b52b8e1e58b1295bb0e5c1ca8a8a925f0edc5ba45d182e64cb437f85d1125d2af631a88eb109a2f8c6648b1e95730eac0684ab781620a9c9d04a8182322e6253fcb4f0df22d42532ca6516ce0ad457a4a65855e0a9c58d49e7837a279c515d4cf29a22da24f3c9e70b6228bc58f946d17c5288669b8b0e940f0adc15582b1160127c610e92ff0445073e11881ce933716dc923498985e61f2a49ac029126a0dd20f6c1ed0e89034686680d093071acc2c2495f80821092068d2a901a1237ea2f895e8fef21e4a4f43218d560c8238dd21526e91bc63df87c10de1168e38d858a87e709d413543278dae014a138cf5702be3e2211ad1030d6e494a0f6c2351c35073e0f683f307f60e320ded47d039e18ac0de85430152282413880b9078608c41d38d97185e068c4cd838c84e306f4a3e81cf0c56150c05482bd04620e9c13683c307d230bc0d1827103ee07e46364271837a51f40e782bd046218ac2a183c3074e09b405480b907d2365c617812d0346036c0ca8629157a282417f8c3d284a09c430b88df036909c640284230c261a543d78a071c02014c4f8808b26ee444c0f38222837b18aca3e81cf037a0af450a8231074e0f0c1fa81a307d242940a786bb04d20734540426983de09c20dec62b034651f41d381cf057a285411883c307d204b455e862b0c5206f4259861701b2065419383850d76168c402870f0e0a1da43fb926f04d233923fbc3c304620e9c4b281c505fe509463080528d770af411883a71659168e3fb87091c750c9e1e18231074e260c1c688050fc6282438793ad064e163a0ded47d0c520e9c0e782bd142a08c41e183e9025a2af431581bd153a168c1c285f30d761d6459646bb900a442c3fb8a208b470f0c118898314561ce440241bda8fa18a41d381cf057a285411883c307d204b455e862b0cca067435d814714560e1417186e90caa442c3ff87590ec61d7c054826d008a2adc0de85b723fd06f6a3e81cf0cca0af41d382310eb209b40fb80a9008a02843ff94950ebe1d8c3148a1507862e7c2108cbf037a16444c485a294570f0c11883a7137a0e3439d875914112886171941f0151150e38a8542942b00a404789358dde4e3a1f9c2df03de0fca498c1ed0cc91dde3ca8ae28de30cac5fd46158bf631e22b8c68527dd11c621b86b10b15119678780eb1d910f762878872877f026c9a3425d8caa443212ccf0f1fee03b472e41d18b6e2d4a0e7c1cf01c618ac6cb81cf03a2019ca3e83df189e0b1c1d3819504ba096445a8089286a038413a8ca501260fd40e687c10ae10cde31a935b01e509760e7819528fa18ac6cb81d100ce0f7c62782c7074e096412e943501c209d4652809304d60fd440281f7107a09c63e0834884bb071401d826b04de0e041a1880503d61c646004259839e0654314862b1b2e0744033947d07be313c16383a7116a0224a1a80e104ea3294049826b21d22af412d945f0b1211c42c741d1839e038c315947d189e073c0e882591b2e0b1c1d3819504ba16dc36d8c2318f633941119435277a09d4000833916b909760e7819528fa313c31581d104b20b1c1d3825d0e2a503ca1a8ca500e231ec10d8773038609c212ec1cf032a51f4627862b03a209644988d9707be0b1c1d3825d286a4ef48f58ab884bb51f43158c4f039e074412c87ff032a18a449882c7077e47ac27b943504ba4ddc3bb8c2b04e3) (q (ReplayFast.packedGroup 6 0x4d624986b30915020e1d5808281970b34668407f8b8e435a031c06314ce04745424063822e04645d1401d80fe001460b801d17c6018c09a8c1a803b01fc546800500fe305c00e8bcb0b3618642fd891911d623b4426882319a22e9c9b18b3306aa0b1c2a7861c803b01fc546807f000a018c0b5801d15b605e41d487e10782305c2fd891911d621344698cd1174e0d3c16b8d29019630445c28c8121c62394599401d982e2a342fd891904aa23ac1ac884d186233440c18c11003a2e9a0b5c00500fe305c0318c1d0bf21664475884d219a2a34632891119a21e340878853174d04d62cd802081974a443d286e5061a096c8ad406380fe1e0c03f8a8d000a01fc09a8063072a305c2cc88eb11ea213441490b719a249ec0878ba7170a2f2c3d283510f2d018e5468add00c6305c30c859911d623d442690cd105241e46688c1d15b62e9ca2b927b17960b5c05083f107ae24bc151824701962cca09ac07f026a17eca4a87ff14e904d603f882d026a1ffc5f14135826a2f8c546859911da208c42388eb219a213447488910b363074488890d021e1e344298bcb027a1ef40b583250fb201f40eb86c504f904d61ad859911d621343ff813514e90d6e2cc88eb109a0d6c6688ba686b72a2c1b38a66859b045c9e542a98dfe0e84166425186a24cda0b9c34f250d046e1f4812c822b0fa47c040cd86b22582065c3ab046232ec4ef40c9892a4a52053c38106e60c3a048c9fd1a51020e0e18a5a80ff51f400280a701820bdc2fb80cb01220b940648aa7153e256452882b50c32166c2cc86fd1422317447488eb11de020c03f88d910fa23044898251265612c425786f70eaa06fc24c849b0d3a218c8de8813102233543db81330ac9032632b8b45169e186448c92c50c2a23a44758b51167e224442687a512c24e341ac835b021e3d944298b52812303245538a9f14da294415a859b01220e6437e82a914c20d4c1608eb881970bdc0668a9f14a218640b980ca819b16943ff87f681971ffc55440c98bee169444040a78bee2cb42cd86190c5e23b442388eb109a0e9c4ab80c90122032c53980a71c31032e1d3938d014f0b1c1aa810f129902462fb859b0c3218bc476884711d6213447488d9112223d40668a6d14e60b4c09e87bd1c320c947b294c30ac21594089811b06ca0eec4d085d3027e029c0658090819b2584a2d835906b63d945ca40c992ae1fa41d3800501920d3c16b82c71212311494c40c98bee2cb42cd86190c5e23bc41c88eb109a23a4464862b058e0d4c0d180cd019229845538831055e3fe47fb85c10b7e11a423a84830c8e145c7fa8ff31cae242c7fd40c9815e4e34a2d8111022a2ef44da80c916ad03360a190db284d03263158831055e507407c8ff91fee033406485c108d211d4323881d1fea3fcc7fd88bb1451255e42487e98ffe17dc596859b0c3218bc476884711d621344748891000a255c3f487c713ce29cc3de8e19021e0d5481f876d1749279e4b0938706b20d6c7b28bdc8fd32cb42fb859b0c3218bc475884d12ae43341d3834f05ae2eb40e18ccd0dde0c2c3c6810f0fd24e34554495792ae2aa41b38a6c92af4e1c639490b9452498c66e4909858e255a472c78d199920b600281028c3b070c6158c330621153e3c6872085671ef456441a7827a04e45644063872a17ec30e83b900c6242209accd1172d007608787a510a500160de8005166616c43c1801c8163338c31a401d8c6a23ac42693511519005e37e82b302690016a7a81a70c5600140d48017016206f40608657154e0ad41609404800b20b40de80050c52005c1e585f705ee29444c894f7161e23ac47788ed109a20e442389bb03022cfc087801d0a1218443d2854f264a16dc59448c582f242940a7889d8a5e0a2c32f482d834e212227ac39905a604749ff41a7834e06f43ff84f490332a744f384a2834f06f42fb81a705ee16c41ec88e511d621343fb47338dc61c8a0d3c1a7167113d653e85b11579069e549863b185104d61c9946106ca0b32098c2c30e72292a062cab10dfe2bb2002d4f7018a06f42fb88eb1182001455a8aef01621bf444e40058c56069c06281bd002e23a4862861d235223ac46085f704ee00140988bcd162e125c40c413191de244c41c813101621bf415a80f50ea2031c3958cd882630f0c47488c9218a2ce406990ab031a1cac09782c106a6078c6898c84800b1874477883911d6230447488c9218a17dc6138a27169e125c6bb80d3215613d40588365031a03cc35284b1105a04d409880830e66242c0024857966e1be459a40c5a9ee18ac0d3885711d643343ff80c4913b4cac56f40c5837a031242bc62b034e1ffc00b88e9218a18748d481bd113a0fa442b88c505ae23a486280d3031a04bc64248c5985205cc59c489d97ba05cc58b485791d643342d885f7118a22745a88c29073202c430e88ef107223ac460888d11d243142fb885701a64cac1b1935d031a03cc122815f05d5279e11c8298839f00040e748c5913a2efa031c39500c64ec244ed32d11562c3a440ccd119922c3a154c89d11020aa244ec5f7118a227499948e595522a4c4728a50927b1bfc62547f7932a33245a842cd999202cc8ce4017802e0b345ba47838bf62a322e8c14f19d50dae1d0836a859b005c0de8c0b16662524546427d859a0d54111401793f2) (ReplayFast.packedGroup 6 0x38347b945af85ca0a041e58179176e26cc11b93711b1e15de881918a8ad30f2c9e286130fc205e42ba92510aee15ac24f849d13661044044848d0db21b4c5a0805289bb18ac27e84dd28fa0fac1f4856905ca0a041e583a5094a11142d8869108ee12142d786d30d861cbc36a867a8e5f1fcc3838e0d0e760a7236ac2e505020f2c26e93c5025e03b465846c39cb6401c7d5802d22511a46a3e83a505ca0a0426e85b107964f1409785af19ca01f4658467b9e523c5c6388efe8cbb415483d8c711f7516be30987e1079605e40e489b3046e46241c684c905f2534a2b4c2e505020f2c26e93c528fa1f8430981790c56494424f849d096e13f44d983d10902120c1f481e721a11376a3e87e10ad20e941728281118a0fa41f582e50502036426e862905ca0a0406d862b09fa16bc06c83cb02f21854236862d8446089414581c90d21185631485870b16143c28893ad067a0bfa2d7c47122da168e2d185868ad30b94140862b09fa120c240861307d20fac1118293143a15a40f383d0895723ac42684aa8ad3287431584fd090211a430987e10c5205e438b84b70be6143c2b4805303ce1b0a2ccc23723111586284904a89b71ffc05a442d96a229442168b3e895730845498c8116710bee70082fb1a150dae989805285c70fac7fb4281a4b603260648b5705020b8c064801d0b6212ac2d88635165a18ac1b5898b10090dae47588d3074a29842fd836b05ae0d3c6468b81171e26749c9436b91d2236430c8b8106d62d7a255c63511d62134530936516090b8e064828116ae00743ff8b8f0bf218ac3ff82e30956166447584db0e2a0b2c6548a6089b7166c30c8a6126c62c12171c1bd14c22c149af8b7c85030324a7a8b688307197488241118f120b8a064c0c929ea15845968619037a18ac0c18bbd14da16c4157801d29ee17ec47488eb1192234c14084230e3a1e349c98bb302222eaa140d4f711d6213400e85b114da18643158bbf09b618b433d89110e6a26520c1cb2d037a18ac00e8715173a29b43ff85fb12322efc47588ef277e0e8c42690cd117a2ecc0c28183121a0a04050810f0f1a13c47688bab17420ffc21485ae8ac303242a9cb0f14da4d7c5d544db977e29b426d8bb28a53087419e946688571b5470a42818c1e21348668911132a243468c810f01421e3437784d90bd20a021b5c503066d0d761aa830e866f04f43de856085cf072ca4b42818c1e1cbc2a9417581aa13a2088c0d502ea1cc449484e881930324a7a8a7d02221ffc55382e7153e186400e86130ffe2a9ca7b88ef122620e447488c911060abc2d883ad1526039406a873102ea03dc274893f050231743a980a11506125403e81d70dde1b14702835512121ec4110829f14dd0b9ea7b88ef107223a446488830aae06f452882af1526242c06a873109d603dc473828107761f32141c73117c904460888a7c82eb03549ae4111803a21245498111037a1c5405a859b01aa48a4050833700fa021429486db1505044630d801d022216c45548a5101aa0a9c2fc8c6b074224fc9ae88eb010a02848668a8327da1fba088ca5115520dac54c40d18f7a2f72064d4f501a2007406489490bf60f6447588d3075a18ac08887ff1546230458f878d17d24e4c59641118b6203942fd83d911d6234c47488c9110603544a486130fc2186c0bc862b022205d40de8b2d084616fc3c6879d050613a47958495286a066c97342838e624e4c61c417581aa252430d8b4f14322cfc39888cd06ba0d6414141118f4a4a4421186ef169e28643988c5c8193007442485fb07b223ac42689490c3618ac0648b2d0e2a166c404811102ea30242158c3b05ce1852215c7150bf63bf4050818107d2043c5d2417581aa0214173833682230b2c38a8ca8819317ec1ec88ef117a23ac866884d0c3605c40bc862b16a226343ef83a3085a265448887ef0fda16c459f80a10156028c08781110dde1e343c78efd1da2000c59483ff0b5e10a421584ab103a18a459781750191034600e94f510422f943ff8c2910ee166c06848778ffe30a43158b2d09562ce49b2884d11d627445fc8b7f277e3082068c3a50c3224649b188eb16720b2c1aa80d09043309c4b38c29104221dc59c4821965a108c3c687a51842046441049678746341459c8b2d0c32166c48c897b0c5a23ac377878d109a285c4ca4959a77e2cfa460c3ad118123d630988f492af2d143de8b169217186c54948f58f4a4a442848873226d2396119918891831e94551880c912300ec90c4881955231ac549487595524d945a848538dde431a421c4d7232210644bc4831902239d2409c37124010ec61d8838c90232fd41ad47f79cee52242268e6e8fd3012c21047b1a08a3d440b28e628f2f04048ed4015a8d6005479781631c651e0e0038124845b08b48dd47198b421ec237fc5590abe05a232bc1190c024b7a323c6e7045d05ae0b5916280ff045c0b480cb00fe210a317c0e51ffd187624e80a48bef1e9468545a58472445a2cac59d13c115263ce89ca89631c5c1e8449b892e126a08fc5030b2a047a257c4b9273d126e30f934289330e8c43a43f1989a236a13ec27d244d02ce30286fd01663324745932a87330ebc38c86870ff50d6e82d908308aa39da166c3af0e322c3213ec79902d5096e11883c712cd0956a6c81d50a9105ae35c91550535)))) (q (q (ReplayFast.packedGroup 6 0x5640c0c2c50351056600281590aae18ac0d485b107d216fc81a415985ca0a041e58159033a178c2eb862b03520fa402883a50a3a13c43b687730ec64dc47b983811ba606040e4825718cd060611292d106150566002855700a218ac0d482e5050214740ac8269140235fc05d85b10c5616fc4954159800a155c2d880510c5606a42df82e5050214741e584f10ec64dc41348a01017646e471841078da61b640294051803a18ac028880c81f74a8c07d874b0e9a427207dd0a30e9e427a028c3eb00a203ec31582e505020d54083923705fe0c543d28804820f00142ab85b10c5616fc02882e50502066c1aa812d02f2205407d889d018e0e9430c83cb100a1f1c309863511d212ac46481071b1e0e341c18495093a13a4395829903ce12c402941078c26036c0638179070208e4145815905fe486408394d3061e53242f98495096e139c7f28f8f211610a447e41078c263f0c3d181af020e04341849396820f17a48da84d9257a11e4083415983924e9427140fb832a01461d280050aae0b9414083cb0c560d54160812d00a206749fb88050f8e178407d92370f4a4a443d08315130a16c438380530326079c11b829b004602ec3578223010e170427e892a81f70b9414083cb00a206742eb80050aae0d5416093f70f8e18ac402812d074a12942df85b10c6a23ac42680fb07020b6c14b829d102e079c0f29109103e064ca6982f91612090403e820502b206f405086a90bf653ac22283e1231611e40c0865c84832c2440f8ce50dba111481a84770cba060401c91288303419c2af8f8a81f70b9414083cb033a17942eb85e1000a155c9fb87c70c5620140bc89bd071a08dc07d81e707a22d0438b864e81f7155c2d882e505024fdc31a88eb109a18ac2df87c7100a09dc14d873b0d5e1ae419e8223103e02ec03e81590fe60c3c087812701f606040dec241027a29ca0c0c5fb030203ac05180ab1e3604fc78241598bc645bc893847909f901461aa82e505020b041d280050aae0f2c315826900a206f417383cb02f220143e387e10f4a0e341878fb5024217c43278159020e079c6568dd284d30b041aa83a505ae4fa40f185fd053608dc88e89cc837b00142ab82e5050204bc1aa82c1074a0f2c50091ad00a20b94140862b100a06f40f3829b0d5e088c03e82418b6232c20dec3cb02f226f40d7830e820f079c369822280a30e040834005a8fa090426d8051000a18a4a3e82e50502090416283cb02f206f406c80db0626000c597849d06aa065491b82ff0246072418a84e30f4e1e7c0da923900a506f600280510c1e51f412082e505020e9431483cb02f20bec0018b2f093e12744d98123083644dc3d3879f0262014a02fd0cd155253bc528405184820b94140800528fa06f431482c50c560d54237805101b6065402f82690b860a348b5896c851b036c243426985ca0a04a3e81bd048200142d887ff291a18ac237805100be09a430d863111d223240ca80c706aa12941628747088a1b6c067808924320a3430a84271636420c76c84eb20b21a740199120851b523431888eb219a21340de847d09ae1bbc43a948d0fde0e8421640cf86aa0e9463785ae80a351f412082e5050200141d281bd214a09a430d83cb278a0534098862b08de0d542d887ff291a18a4162817900a2170c8b18de91bda3c7483684e109ca4a5484385010ebe16144f887c5051a363a028c7ff0c360f2c9e28355037a0b143a38277088a1b6c24690831e3a186c49592b1019e135493c878d0ce60c4402881f71fc9123636d83cb278a1ffc31482c5074a05e42ba856b091a11f42088ce51366000495d8598891b1b6c0de83cb02f2123404489b3046e4dc414b8d8f0e6e1d6411781f70d321e3426ad48d0c6223ac866884d09aa2aa4a77842c89ab4d94216446f86aa18a416283a5079613c43b987630b86000c6e988c513e245540f385a3032a051c9b88f7300460e040e4830b25a23392134c5b10ffe5234255863110ee242a02fc7ff074a0b5c1a785d1029e231413487bf279217742f781b100be1362120c82d0482040a189c5b71c02158423742fb8a120f2c9e28147029a18a40bc85b705f6342c2b08a03137a1e7c0298313122d0906424947d09ba16c412083e92069121e30a847ba2aa27c2120c1790c520b94140947d165a13742b480d901b611ec31582410b8511ee3f08b4911e911be090802284831644172828128fa2cb426e85690fc2184c1d283cb02f209dc22285f70c6a23a447684ab1192211c30d857707d20fac316846f08f6121c36c86d304820a4c1458a1d17510906063821b0482370c26a849509ce13a4352843311764a0c0ee8fda8c5b164406d80d90b5e01f404486f300464f3c99445af81b603641e581790c5915de596947d09ba06542b4c1790c521f84172828107964f140a688c50c560fa41f585690b5e19ec2d88f1d0c6a12ac2bb931720da139487a90868aef27c48aa85768cf71f842848b2f0f4a4a4425d94fc8aef16c478e863520da12ac2729087221615da2d7d3c50c261f84314817924a2170c24f88f5024626ca2b4c3eb07d20b9414083cb278a1f8446283a50bee15a433d85af0d2208140448211052e46b427146918b620f2c9e2848b0f2e51dca34467b8c520fac1f483cb278a184c3f081790af610dc2f9849f093a26cc39d81af0392) (ReplayFast.packedGroup 6 0x14640f181c704ce07a459241c7857601141378841038e03dca13847d0a560e9c1ba823121d214641bb8a9d03c606840d4819b01b20bfc0a28813242e13d409481050a663032295d427008a0aec07b81c5288e09ba294c59713d512ae255826e89eb1adc9608cb70f8503dea1387590576011413781c5078e0dd4118942701ee06d41fa83a718c20fe428c8a9d1012068417f86270a26099632285f281ef1c3ca1f4045808a0e9c4039427008a099428c80930576078c937875f043d011628c8093057608c427a80f704da011405e40f78dde1c3c01480f689eb0aeca13851903c608c40498af3284247ac93783e5038a12ae4818685043d11f6118943b21f511767d0873110ba244c97a442fa0da22147c743f98fc61f9402943ef872a4ad47fe43e785921c54a0743d9800a2e221cec39d15821e44561439d8f261dda18ec31d0f1a23c4434904c86b720c423e94c106b50e460028c4886cf00145f64269800a2baa0f7ca21174d052e002814a817f2cec37d86f9165502c60028bd8804300149bf401d984a0016002801d0042154a00ec0bf28fa00743ff802101622efa064ca0903dd0076a3e801d004229b45de8d05161e02c6596859b06cd0076a3e80bf0bf60084064862b177e16c400e8635016223b4587882304d20e445ca40bf94da00862d8802118fe02fa1b3c0c9165a0af41d3842f18bd02fe554890b07dd008663f80bf0c22032431580210ffe0d9c5538a730c6a23b4411839114a20ad4160839d0b5e2a7a1cec63511da208c42388ef117a23a446c801d0c3211742ca840d15050e4600e8b2d0a9e108a010ca7d00422a9c1c8895d14a10e4600e80c9165a0e442554367817e007430880c90c560ea431a88ed104609a4160835303c6068c0a187b50fae1f643c686c50a521fea134c7e10e3a068c0f7c179078e08c41d380a9071a02e405b82dd05fe24c401140bf817e0d9c49c8b2d03de186c61483e704d10d9e54c83e7155107be2fd89e4817f53d41fc81ef017e2cb49be8a9914e6294431a88eb111a13d20f7c3f9017e2cb45b887ff26fa04a40648a99154e294408e82b505820d4c79d41e19c02512468541cf85820d4c9fb40f784620f1c1fa81b5057e08c41e383f509d607bc0e781cd04d9032607b925b019229840f08b7c82eb45ac3bc40f7a4b6032400e81750fce0f9c1ce8367165a02d41ec80f726fa2dfc42688eb13a231ac5fc40f78bf21f9c00e88811526294447588ef01aa0a9c866883901ee1fb44aa8a8287b309a454c4175a4b60324a3e81750ffe0f620bad25b019205d41ecc991155105d692d817501921f841ec94f7003a05e447488eb119221349be8aa712162a4c54f80d50c5215dc59743d9803a18ac30c89390b362a9c5498635055e035439888e926ba317446480a10dde16420bad47d24b6032405f8b2d02ea1ffc5548b5126be30a20bad25b019216f40ba83d90b4e18d20bac8e911d62324426852b26fa174c5538a930e6205d2295c5d10b7a2134469937d1532529c29540bf927202fc54c45d1823a045c54c45bd8bf617d454c446f88de024ca2041d183a2342a2d7c3e91fee3fe42db84fc8b2b1c8470c83370f1a043c5024591a86615de39887c888bb021499286cb08ba16522b5c5410b7915a60d884f109b114ee2588a9e82ab01a40aa44eb857e4452271c37129d1138626a8a8089bb1ef45e044d5822e047453b44b7827a032a258c7bd14e512ae53e89e9147502fe30c80bf0bea1e54932945087772da41dd8bc082eb186c0ba43378b420cda246c3c7267d0c2615f8308890f18049c9447d8b22204212dc17b04b504460bc8b428217042c088446f816e2392216c61112e10f860bc898686d70cbc3784341875e0d0218ac3ab12990c3615f88d086130ddc58342478cb201ea073c0e728de091c75840e79f96039c81042fb8d1a1eaa17cc6fb18390b9e7ad82e921110a768d584d70fe6176a146cf792026156c80542819f2e422c2ad907684f740e41228ff684d32cfc9af8c2084ab0edc530424f8c9e1bb20eac1d5049d090653f8b3284730b5c642422f84f628dc55741e58a1a2e6a0edc6370e750016002925a83ab000418641d3a9b209540ea853b0ba9072e1188a8f0e0a076a0c0c38106e6048a0acce851c8a157c73841318bb24b72091c03f29050016002801c819f08e414e405f9f1e157c836405183ee0c32002c62b00be01441728281000a0b140914005819e0b5c002855705ca0a0431581a907d232140ca82688247230440440cf80be01441728281000a155c31581a907960fa43e39493019e065491b82ff0246074c0e481b509c60a640f381b106d5033e1d28131019e06c40ac8297053a1cdc11787a703964f920acc38105ce193a067c3a50ebe3dcc14d838104721ad4a57805280bf014417282810c5606040ac819505ca0a04002855702f218ac0d483e900be0b5c44e9211071633c202fc1590c5606a41f48195000a017c2ab87c70b6218ac2df8f8f2116157c83686432315017e172828107960014028851d02b2036c0ca862b03520e943ff83e90aae1f1c30c85b1291a18c447583cd0b7e1d1c0bc827709e21db43b9876304fa27c4067881f051607dc0f3808b25a2363c989831116120094029878d0cde06fc433888b05724d8c02f41bd836a0a74098864e82b318ac02882e50502)) (q (ReplayFast.packedGroup 6 0xe540e2811702322e845ff83ad25221ff43778c07056e0f5c44f88a111b2213443e91d517ee1c7459480ad26a2094c2e285c7044e0cdc6948bc883a32a0c60185a1038a07445d0811703ae2b5409c8a7103e3200460441d7833e07120e8c1c503a2067c56a41d19506300c1aa81c5100620046038c091a0a2ca4163812d1572350c5b7414185ee2a140568b2a82671a9474d4005800a15dc295410b9f223e242248f8c8197032c2d6851a81ff042c1d840cf8562294203ac20101fe080c198807503a2454c0fd81330926033c2f7838907f21a3c2078417133e075c0a991970281075e0a381b305fe030404f40cfa4fa075c1988203040204cc248826901fe15ec2c0849305a6033c62880bd012e0992067c0ff026608041018493092216042bd833104d2075c169807503a2454c0f881fb05aa00240ca80cf04c90b56198807503a207ec07f820122a6051c17f840885a7104430592bb10e6475c0d9426982f248ac65541d7866201fa067c4a30dce033a0a0d4cb081104ce1008203026605020c7c4212a06107a0a0d155066201fc07f81410662063c266819f0379063e0a08a8303ae04bc3da818f064a224c451819f07da2f820c7c33117910506541833100ea03fc0eb812f02821ed45e48325112a224c42f88a304d20ef40c7862317f109a61f483ed1595074610080ff04060cc403a8eb70d821afc30c81410c52161428483e9037b2f84541819110662ffa0c8c3b5179105060a981090b0a18940e24133a2aa1862089c3e906620d5a07fc81704060cc40898201092203fc3e3908b0406080424881130b42300a089c2030402186207fcc030f7a2f22065c4270a36111c226900881670f2c0de40b182660b54089850501fd01fe05881a9028205e41e285330dfa27242ca8117050a0f942d383910e8e184403f86290a1200742f980cb025e4f141f48191088a059c05981e88323071427e80851e96397403392d082cf18a42db899b1a16304c4a140cb80fe045c4e4859505a6032c2d981c5032221140b3807d016607a424e840d03a102ce1cd80af0c0a258405985d710a2141c46186f083230e6c426888d28b607840f440cb822e0e6c065816903d22114426888d02fe0bbc056878d0846071a03fc591004204f403f41418a6609a4058871708ba0f640a58553139216540a0859105a60e6c2d787f1003a064490d8859218a07a444690cd113e078487883ed07ca0e441b3874707520fac27e82e3056a071c11884230e3a1e3413681b705d90b8e1f482e288bb052c2a989c90b2a05042c882d3073616bc3f8801d0322486c42c81e9111a43340f090f1038a0f94157845c8e2f034c00e4173874a05ca387c04d2149064e11883ab03860aec166819327291c1603992588d871b0c5de46fd8296154a37cc3cb13650f961f281a88d6f00843e3903e8bc302741c643e586ea1ffc1c84143828a268c01140718702254a026c3eb078e0d4c0f186f906e20e0416e82990346314c0a186b701b60bfc67d833d07ca4d143af91090e76444c3738089043601346e18049224e01c42f046f998a60d4c64246f3857e4522378c4970959191e11b9371013e0a5c884910b0c8d1bb68af91628dab060c96b46c38f261e5461b45a5852e169414d46b98722200c62542f9847e0be2352c6a502ca058471346a59d22058c712469d8d664d2233dc67b12e9006e7fc801b1e751a4675f8e9302c23a8a26ac4e109aa298a33dc9b70096434a339c3550615146e80f851b20190c9e36883268ccf41dc849844920c5197615b88268cb340b4817844b1cb9193e0a78bc68673087419c929c8c87143c31481b300464b042c74577823215da065c605019518d638b86668c630e54316c91f1289105620a8afd193a1542315c351135d0fbe61d83ef1551186e7c08e5d02c640d226fd20922f6137c35c897909b118663fb948908b2113c83746158bf6306a141c28317dd184e7f18fed0abe3dd21ccc60d073117f634986608bf72dd43988c0a85070a0c5b44387870e26b203fc5a100fd17e61ca8c5880ff01fc2e280ca8bef0514a04802289bb13745f545f5872a226a2f3c3b521c108e61a88238817f02fc59e45d7822e448c2eb45e594ca02b452b45e387f217ca2f0cf851e9e057c73045dd9c7e3e0c0b28f3083b7455c0ed42f985ee02b45464071815201c440082418482177437e82f88bbb24f460d45db96aa2abc37d8ad8818b031456b407186ea07a437e81c680df0f0c1c383eb02fa05ec591802300e20a64039806f02f2068c4b188010bce17b432588030b0e02d486d8d9d1b4a15646d945d9870a0004185454f855e0a9c2a742cb874e0b2c8ef45d785a6045c17545d586e24c522e9c47f00824af2002c005152916f600292d48b6300145dc45af800a513a2d3c00523e1166e0028afe8b2b001461a4591800a31022bbc005175d154e0028bba8a9f00145a34533800a2a92295c00514d112ae0028b7288fb00145bc4375800a311a0f4c0051831071e0028b4a838b00146024105873e116a07bc5bb0aa101160f194270576011407b81c7038a11f41d3837706ea08c48748519153a07a406c82ff028a204c27a8129020a099e0cd924d035107160e28089095507a60229427057603dc23e83a70341071e0229427057603dc0e386af0ae21b720e3c04501ee509c15d847d0a56) (q (ReplayFast.packedGroup 6 0x8426784bf09a21c44015801709e205e431480b326b216e440440b38e1a05ac0d840218056005c27880210216205c0b382c5016601cc33294da82cf008408588170056005c27883cb05aa189c0b3819d01b61c1427592190c9622441af41678796056403b886d24b21bca085c0210056005c27886db04d210dc21c81a90c1616e4628810b1636134c24f8023017606cc48e851d02ce18cc3e2410b8056005c2dc860b09e205e40858493086a12f42bf410b886e18a40bc860b0b7224746288493122a103c25e857b0bc502ce92c86cf22850086015801709e20b0c36d87790e720084059810b03020fa417141818c5216e40ca85a2816718a401580170db60b0c278817900fe182c2dc8489081e12f4059816b87f25152085c62901b20a4c19e81b305fe059c2d185110b72163c0a5863322050086161802b002e13c436d877900421adc08586270e721b6c16184f1079605e40ce864b02d635ec215825319264aec05985132585042e015801709e2008435b874705861b6c3bc81030f8e09dc149810b030215642af864b032a3e0a0c0c1950c9625a2085c05b209a3f7433895092065008608582c30056005c27886db0ef21ce439b802106ae14745c194ab0c4e05ae1e58159033a0a4c4488dc3043d05666bf8a01017500863e3819f0ffe0d545898021025216c40028f66821700ac00b84f10db61d1c20684890b760f943f3932e81970f740d8402b80fe192c03f819b09e6067c1e583570ffa189c161816b01b611140ca802b019645ac8aa8fb90dda1af41c08373131e2474a3982ff0392048c10f40cb8796162c2d191190b0e1ce435881e728e6144414c861903020bfa015c16b00fe0654279819b033e0f2c1ab87fd05ca05e40e582c301b6111413b9165016a1f1c06582190406083c3b4875f1612167c0ac86130216207c01593c701ce06e4431874112760db483e410b8f8e14f2065c7c7016a111430c807d1122022c96882010082468c0658667021614ec26e84c70aba2c744f582b116290b8e0a583568337066c17682c302d6036c222808b0d52010426b82e30ed232620cdc2ed02d606540cd864b0c350b8e8b5847a84fb03bc764419b85da1adc0b580db05860bb40cd82ef088a052c3a383e50fce09f41718689032a03640bc83250d6a0fe42d1927f0b86142420d92bb10e6190c42143258d12052c1e586d10436168c64f917f24fe445417081b484fb036c1e58179246645ac13e8fb90dda1de435e8183071212ec26582fd06390bbe222865922d6455411142ed89e601fa171ce5d21f240ba0b5c16b088a0b8c0cf87ff058a02d413e80210f8e007422285c10852177c83f42e382d6111416183cb02f20b8c1ab81cb0296189c279819d1afe280405d91b908110b8e0b5844505860f2c16a862709e60674480825885ab1d1c169c3e50fce20220b5c2c307964f1403f84f302d6053422282590d520b462328ff682d705ac1ab8269833e01fa0b5c3cb278a0534222816b029609a416882030ebe0a6a168c4f30c961862134c3cb278a0534222814b09e6022c354820100820a6c3ac84d684a7124430c801683e305e42f9809b0339074e0e9801683a3100400b41c58aca173c2b14185813622ba047c60f0c0e0e8c42690cd0932061468c85e910a5005e00b808f17c1062e0a790a5128620bca2e408f838a067c0e2880104a62a0c04793e11811023e5d081c51002023c5418253181232245ff408f83160d3c1e081c50c12094c541800303e224444ca810f014207440b98cb70c4a16d428494910ac219341f5854d011e3434204852f165251ec13a41f183e207120c5c253038a2a0c0c5810f122207c20c5c1d104d22f241de81c50c12094c54190d30b6a14243d28c090c0e265424c80a110b204dc0c581c50b6a1824312854d0c9a0fac4eb4269838a09a44018ad084d309a45698a8304a626540508911021e4f8455f8d05155a0d5416384fe84a70714400825310aa24cc0e28a83100630244868d190f1a1bbc5d08c0711ba2ca41f483eb126d09a640081c484a7215449981c5150620048788c08837b02bca014191a842497a00bc01716de064415b8747038a2fe425380e501aa221c3268a831e4618c43259173210e05847ca4191838a301c54187fd04a5005e00b8191138a2fe200bca83002e30244908190802f071400b87fd180d005e0c88ad5150602b415881790fc207140e88625002e1dc45fb8ba10b962ffc3d29291136e12ec5974191a5722ca4541817904d2301c15b82d31812044416881911742511408b860507ae2fdc4508423111a2f520c8ca8305a6302400183cd21b206f40c8898b0a4e2fda169c2b703a2000c1ca81c50c0e51145d090d9179206442f38833114219a45ff4269838a2a0c3fe8c0904d214741428ba084d32fdc8ea884d11420fb40228bc884cb0d441b441d7883606ca0e8ca8303a22f840eb825398120a145d086070f722ca40e183ab04a6043c3158bc90322229c45c94750f1a1bbc0508cfe84a7181c1ca89d30c5a1bbc9ca8b6e83af07146018a8303a22f842d081d704a62e843fe8c07056e51141eb87710b921714302889f114602b45fb88c9108e208c594816d084603a43c68bf909ce1bfc3eb425383ae0e540e287fd180e0adc2e583d717fe2284948884d128e05fc5fb80ad2271075e3f085f915aa) (ReplayFast.packedGroup 6 0x43c315416b8ffe0f040b544838e52001409485b11ea507163de81c481230b5c2a281e301220c6404491c921a112063f98bb488ef0dbc94444758c1e26a2235c1810a6511a6a2693b88213042498f445f8c9a0b8a22bc6090e36434a140c4571e39017e140805f0aba15647c640df8126038401080de88af3c642ad8ef888a33b6471484591db510ce07584059daa3b6c2298ed88697418c83b844b1cfd0cfe02384c523d50a9e01d803f0ba9070611b8231017506160c282b105562bea0c2cb19054e2d920adc6090a1244640c285f2822729e41578a5480cb0dd42a782b50b35016636182b7150d015e35981c080ab396422a900480673964227900a805b00b47d580651c9200cc22c844f08aa3eb403d8fa71f4a1acc3b9815a80670194724802d1f56059479a8fa300ae3e9c0198fb30fa61f4419f8fad1f6222ec10183e925063e7c4b983171f7d00ce02b80651c9200b47d58fa302ca3cd40198fad091e1f54089403380ca39240168fab1f46058c7b480330b9a3ec2019c05500ae3e9c019802d1f5601947248fa304063e7c3568433116e44bc65a8fa508ee01ea02bc02d1f56019472481631ed2059479a81011f46015c7d98583066a4ed202bc02d1f561f4c7d6846b00f501560328e49005a3eac02a805700b23da47cf8fa71f46080c7d687d30695100e08080431362008c04a82f30a364b821a5c4431f65044e6a08fb080cb01ec7d1864d069608047cf8405022611b47d38065090a3eb423c8fa50cea1a840168fab088a1cfc47f8f350e8246f47df8433062e04f42ab85f11ed10d2e08984a5090a3eb423c8fa508da3e9c1008f9f006600b47d586750fa63ecc03286a1086622dc45d912f2506100c4378fbf0faa145c79a83171f620c149fd4113805a3eac1a58fa7089a3eb403d877327c600b47d5834b1f4e11347d684471f4a329c21f807b096a25f4698843b0226040a21dc625165d044e0168fab06963e9c2238fa50082044c2b0434b912e01b40168fab0d663eb422992a11f49044e2ab802d06963eaa019c02d0b423eaa016c03300f6120c240802d1f66192c0a5821f044a33941998356805b192c019807b0906392423a8fa5005a12047d6867508d23e9c02c86a1029610ec252845f115a46f4219855f022510ee325803300f6120c724814b090210ec77d80e91d56064479a815f02273e8c7b48113043d10ee019807b090639242408fad08ea3e942348fa700b21a8421d8f690abe14f42198eab116e44bc66e89990a2e3ebc3e78a251f6110ee7d1864b032a2492019c4811f5a00cc72484511f4e154c01984811f5a392403d84571f4a11447d3897d1a6210ec25a84c105fa057c79a86490ad510ee2408fad0066392422b8fa5264214aa019cfa3006608047cf403389023eb42b180331ed215d47d384490ac900ce03d8b5b00663e949208fb100f6158c4be8d310b6a10ec7d9856f0a6213da21dc4810f9e3eb2019c56309023eb403d84491f4e10ec0368fb30d523aac5ad85170b6a00cc33a849106ea007c3b688711f5e44bc254840a8acb284c7d24563a60601ea2b0d1b91ed1154e9668f6889033e8c24082191c91120603d8481010914f691e852a8a5f001c95e452b82be3cd228dc32d05e5144e3348a508a171b1c3dd87d88a0f0e5434145058c3e1632187d493061e53244c244f586a23832278c4910ea90e861d183a114a110be326864b085d139e1ca82b72171134e36f806089a302bc06980f3106a20dc862884d019b03346bb44cb9dae3b642ad8ea6898f18244d342418e4a09041af8ec28697156c910834b1f4d111622286cc88071114201445f888a46fa219c4450865005e22f801688ab115400b445788ae005a229c453002d129e2d980168103020400b44998b3a005a249c593002d11462288016889f113c00b444d889a005a225c44b002d11262248016888f111c00b445988b2005a248c6cb002d0d7e17b835e82870f240a1438787120e1a23dc3c90bed0f461d28672861b184418643bb9fd60eea134c26907a1118e2be878488c31ff40a5445d86ee176221fc6890ba510ae13494d28853181c24c441b81362062007c3f9001d105e00987828803491c2848c8687db16a400b43e584620e9c1e1838c878b297453c43bd8dd617ca1d8c64d04a502160428016818b176c06243918bca0bdc57b43699b420d5a0f9c78b0f7e46c49aa849f153501ae8aa846103ea1b0403581f306d20e44983825887234554230846303ea1b04035861a86d3455423081f50d8201ac0f9827d84fa3fda1b3d46904fb09f472e435f85f22cca1adcef102c23bda162c04105890cf6072828309ba429a198d36922c50c962389356864717744fa816102c638d2186c79b0a150bbe0b18c9b1f110bb660a82ed02c2059472142ed9eb63ccc0b18e3685c70d6c249801685ab174453642d38fe626da162d1110bfa1082134c60d029507262f48511181e008a0dcc429002d066e2d089da83031ffc3a386fd050a1ae20bac99f064609b20b5d3e903c601342d240db87960afc0f194270a32011406d80d9032a1c54a07830d069a13d448a4167822e046458541598f221e4c5d9410b887e05d2015c1831af500863a382690042189c16940218216008426787150056005c27883cb02ce536c0ac9367112206720b3c26900421c44939410b84d2))))) (q (q (q (ReplayFast.packedGroup 6 0x1223ec7fd000911de313800488df200c002446b900200120cfc19f00091196279800488bf13bc002445b8c8a0012225c63f0009110630680048817182c00243fd800a2a6c0f441db800a182c35781da87b722cc00243d98ca24af21dec355100d0ec63f287e11d590afe15f899e87530ea400243ab8c9200121d4c64d0ab10dd6325800483a7123c0e9436d8c9a00121a5c2990e0a0a5a190c45f000900e601c9100862f001432582fd87620012152c2a500090bbe02a86dc85d304a465b40339cb2404c22c803329e640520d1c21f10f2094a03fc00723d901360269012809330f4092804900861752002c1a3000a01fa150c07d04ff307c958427b8966451c33242718136024c89d42458d1e257a0f4c5110cfd071e73e887b08b242420ddc17d02f6008a0d4d09120c2114c844418181ce0fdc599416b80aa444a0a5cdeb1be2116463a40f595124b42076c4d90262135c9aa849d07b619fa064c15f1d51019633b81ba809b40142299014803b03641504005835211ac0d4804d058e001440281a906a605ac27d85bd01ca40ea002c1a9100a0ea402682c7000a184400e87fb06ea0d4c064940f08de03940a28245132e02940f586b10286088c621808709f901360d488050a8e05ac03285bd0c5d00760d4853306a61bf41cd801d015e01340c082c706ea20142a184fb02d63fdc15784aa809b052c0e3401d8296071c0d4853301da05fc42888c310721bbc0c083750a86013428c81e9037a11f400e941c809b0dd40d48533018e013407a82af095606f423e414b835214cc1cf86ef015a09c4428887f13ba0fac076814b047e0d4c13d82b506ea09fc0d483d906a601340f1875b08c909fe1a980c10c7213247a5427b815a08fc9f342718a6603b422d401d81aa0072122d34b08f50016002824510190016122814b0252001413887190b7e0fa47a642718e1e16f407283e91ea109160d487ff0352052c1a98482802f149400b421b994e523c4af41dd80aa2f7a0ecc539088105de2a283bc81db131429940818c16475a030cec90952092c599405da05a40d422a8e5c80ab11dc34486d900c24554102805500b9018623b80550d0a40e436b9109010211dc02a86890d0e1b64328866f01da225c7dc9317205a40f47ed8e5d20763c3c7c084550dbe09fc03090350f6640fa076c0550d121b647fb821700b90206345847700f6015434486850dae1b6432882a30436225c04088630e8207640bb82a30102218c3a080ec83b3194444b920904ee03b60768fda82ef09dc45a827881db0db48174081a05a09ec44c405da05a40bc2258e5c80b30dbc7f8405580aa19341d5805580aa080c10c868b0d121a1436b86d900f614f402c81d90c7a218c3a0808080b3017407682190d1223e402c82711ccd016602c86d90109016602e80ed0d16086403d80550d0a1a1c73c8e7d1c6e0914174852507fa016437e405d8d160864344853d00f6015410186850db2195402e84a71ce901760ee81d108aa3f94842863d10c61d0449d908724663c7402e8177062e1aac881908a83bb074482c905d1cce3f7c31e824510c61d0449d905f24663c540bb86ab07da418c48282ee83a3074482c8e67089e414a0e8c1d108aa112c83641d19cde111c73a40ed83a21a2c03d805504321a2429e86d90d0a076431e88630e8203b20ecc56120b903b602a820304321a2436b86d9010303b436c86d704321a2402a82030102102c49d82fd241209dc0ee81d90d560c5c190834a88173f7c2258fe08643195449d910305fb156c82f40ed9cce39bc72980ed06da09dc90441d18db2190447c868b04321a2429e807b00aa080c36b86d90ca2074425294f322c61ecc17e866f06ea170c28b82b5237621ac458840b1cce3f7c7c4832120c50bf64c78a8883a31b6400181d1042a28520e8c6d90ca619440e840558d12085410c86d908ee015480990050d0e406c2b588f91ef219bc36b86850406405c32887b31f72407487a82fc88ef1b6436b92e887571b5c8db42fd9fae09e42699018817f15fc84b4059894a080c10a82190d161a1436b86d909f201ec05f823f133e24d42b8889910c61d041cc805908ee0bf40769209161a01141d383ab06ad0bf6329865129e6458c98b801109460bf495982ec88ef1a24329865100aa404c72c844b20160746a7991632a0a0bf202cc6d90dae086410a8203017e0e642b884a509f219443048af322c615ac36c86d7094a13e434386890432194410a857115e6458c2a7868b00f608fc44c88630e82080c34280ed24122c341d584770d760162076c0ed1cde394c95b8e7a81db112c2ad893b1fc102fe34584a509f201ec34486850d0e194407684a9017e200433080c106de0dcc8848ebd0532281a05fc4a509f207442b280bf048a15ae72c844b201502fe25284f910ae02fc4db81030372021473745659f72458c986840881db405c73c85611f7203b4790456396a201145ee4561a0e2112c73c45378fd214dc20cc651083200448b1408d85c6023426b455f8b562a62289d0cd265a144a046d1330dc602322adc44b20e5156632582e28aa7147c5f1454fa0ea39f422590608a8b17842f9453d80f6539c01c8e668a63461476444198ca610642514393872a0e4c528452b8232047451a451b952e045c27bcbb1023229aa0b3c16714a1131608b86fc8983) (ReplayFast.packedGroup 6 0x30a44bf8ade877311bc0d084cb07720dd422d84d90a12132c23e818b18522c845498bcd08524f7226cc47d185230849df8a92899711bc5f243b988fa30a423784cb15be0ee44939471114230842998a9289972a4c9df82850c0e30845d587b90a662dfc59c88a118160f5c4c982a3097a1bbc4cf895a898f0aac5c642f7898e0bdc0568a8a898f0bdc59841b58a1e06d225ecb8717c912d6254854c80ff0b8c03f825282bf15940af446598722a9c4198bee88ab021c129445389ca3c3a227cb1d13d511160608141030a1a42210ce5d02ca40d2146ca5f14a629543b08a588503181c3018a8c82670bcc09440eb881204cc23384cb01d60a02099c40908ce0a32064c6a502660324715441d9476271454943e588a22aec43d84590aba03a472143319db23b5c2278e288643102c26c431998a2156c05e430f87f205f2165c1bf22f21112162c18904bf11ac0d041f988ee06720f6c503023226ec30088d4834b14ac572418f89ee0b9408e851a82df0c64187415f89520c82095c483024222a205fc73114c101be03780e281531abc0f6406f823601bc1e180a9057a08c45f986af00aa0fe41f2809321e62f3c8cb8c4d23d602fc10794390596442a05fc375024a0c8a054c3a701c60af405482310ed209ac0fc8a450c2d016e1ab87bf064d009e20784c8803f007c1b68027089e0dd4842401f803e0db4838402786da39e200fc01f06da0dd473c84552109007e0c7833104be05bc162841d22aa3fbc0d280bf259a1ecc7cd805b003e21c443284210956159c254815f2576095c7b08eeb1f9e15b4013866f0ca206fc8b182e50255108605f92cd1f36101c2a0815f1ec102fe20581a5213a423425a80bf00b6108444281030aba3e6a210c1a5095617cc2bd8f9b02be1f447b0919b21511076162818f0662097c0d286b329e645ac7dc8007295a10ec25a84bd250a1dd420442c5866241a4359818f058a41720c7c33104be06940c3906920ba1dcc27c418792ee12ac229818f0012001c8b181870ca2107429a853884bf383c6e4868904bd05be1988e6d1d0e1a24359846502de1082232c68919060694a79916b000e4af421d84b51cf10cc60d280851cda320c1988e831cf21194744919b1c7213ac20584b5017e016c26384ab0be615ec0b08e4689d71a4c50784210012001c4bb81870ab102fe20584b5017d131e08188850aba391a232c3310faa3a0a198c465095219ac23284a904ae393433b85751c8e15cc02d85670956320c0d292bb1c5a45540188e55003e21c443281bf05ca1f3c744927506611196203853f1d121ecc40544538a6e3db2224c3d91f71101e8b292270ca214ba18fc3751eb50b9e1b6908a858b119417742a78a12532210ec82f09f5052e7ab84531eb901b6a42835680af0dd402b831f0d0a052c036836d099a3cdc226406d80ae040c24c82e680af0a9c02b836d06ea112403687f300ae116c1ba8ae722aa225c631876f28e6060c284822529220c1410e42a780ae0db41ba9199089101b602b836d06ea01b4328868f112e0b8a036c05706da0dd4224806d22aa4bfc1ba836d00ae0b14237847d0eb21dbc22491990892068444b806d13e24b4435486bd0d3a0a9c4ec90a506ad0a9e15386a9098d0a9e20392f901161aa4153819925a227c41a689d906ad131e4b2836f09d50b1602b836d06ea0b14224c07f05c50b16728805706da0dd416243f78a4a4162162c4490e3e1c8c1d782c507ee06a2224c65b112d0fde253918085cf0db41ba831f0d0a1da46c9814b05de08fc8458c630fce1fcc844877d07ee074473a8841290e3874a73807b0a2e0b9c34043f7994e112218fc36d06ea09c4573831681cf0db41ba80e707ee131c18b804108421a4c1fb8041063d039e20f856f042e0dd410880e68adf107c1b6837504e201042108693063f0c7c46d892a863f0db41ba821323fd039e073831e898f329c20fc36d06ea10660428e74863f09bc599414b8ed2444a03fc14b00fe45aa0a5c31f12ee000c28484ab0906052c2f9841908421fa400384c6863f3cdc20e831f083e19440b78252889b1134138454d8956120c2a64447893206e48364271888e09c2226c1d108930864224424f958a151a0dac053036a093a218c4ab0bd21b9c2188586830309bc0c04447889a416c223906e889b09c4226845320a515ae255857d12d60c4425c817d22fd10069348400898f120c263814b001228320dec2c900d505f6205817d21ed03360de88bf118e431442a80cc8acb12ac177816b130515863469134844b14242a242238a9e250427d406b844601ac11243dd84a60b8c3f084ab08e2104421c863512460f7222ccf1f08b238ba238c4711d6d156e0608095217d15662558534889340d48168447205d09c682c906d0892420a002c271000907a60f4800481db03b40024081810200121ccc3990009023604680048a27144c002454fa9fe0012217c42f0009151e33f8004898f131c0024545a49e001221dc43b0009056e0ad800488af115c00242d385a60012162c2c50009150e89980048a7b490c002418f831e001229cc67b000903de07b80048a6719a400244fd8cc2001227dc98f000913ce5058004899b133400244ef936e0012269d0d3000913269118004898b44ec00244ab8c4a0012254c5b50009128e2dd8004891f16e400244838c12)) (q (ReplayFast.packedGroup 6 0x1dbc3ba801f00f611441258b3e80530db4254877500fd004e3ba837505860db41298213116a1d94229401188960db429e86ef0051001e008800706da0dd4226401180260042012c36d0ed20602008c0110da2145c1b6916b112e4c5c7dc8a8915e6016c9b94013800e0044368836d22d6225c00984d729b60b2423783750342154c02c820f00b9004e3b48010800f004428b94ad000e45ac012812f002614fc26d8493085d004e0128517002252dc23781a1032a10fc1b6801300b7085420440138896145c0088f37295a009423781a1029e004c23086d10dae0fe464880cb0096001c005836d0ad60dd429c401388de0d5c009402588de145c0088f37296e0094019c36d093a1c0c19040258896068428b8011295a012ca5b843f04ae1b441b6832700b60b6c012830b06220dbc06e8781033a163c9de83750a7e136c1618032804b145c00894ad000e0024a5b843f06da0854101802501c21022012c51700223cdca5683e700960094a5b843f04ae09dc1b6808500f60db47218e291c6e39bc7298e5901fa04fc12180a314a1016e00883270342145ca5b843f06da004c10a820306ae0f2416f834d00b60dd429f84db00670cc4019849301de39c2009c517002252b4a5b843f06da09f490982c3277900462258517002203d4036825713862c6c02091b9257a022c46d86510ca611bc00981a1122a07e43a283c9290a0d5c229406d8a2e004407a806d08fa052c008851706da51cc44b827082970fb41b6837507ee06a2036c36d02960c7a008c31722aa145c1d48257045608840d080031922101c10f82c30022194495e93bd214a0d5c1728047009600940c384a506da1d1c23e87650ede0dd400f947300f6114433e81bf0496219c483841d0e023c8a008c1a10a2e095c8b18fb90022001c54490a511ee01b44d9409186a20242024c3710091060626b818081ff17ac07f41ad890606b2076c40b01d916e6241938482df0b6c0b74415811210522cbc48f1789147e22f851e83af14240eb421d843a1652111c4a9044507b62cb81ec84370db410d410b86da042a2b4c40b0ad1114e1b6845288e3123c23843fd80320ff20c5c4a903150c9624783248b6f123c75b45b589462bf22d9c48f143d16c6220875c8b5f1b6c84045ad891e4d622d4c6db26f500761e5801c8b4f11ac35c41e5894607922d2c4a31bb5167e20586368b3b0db43bc459b811e2cd20ecc78103b1089625482248b2b12a42a745938e2a13222a5c4830a950cf63e3833c81ff17b407f442d88be10b220ac4a30829137e20584de8b230dd426c458d86da11321adc35b1e21160e0fe865e8b03466473a4577811e309a2bac71d09e515ce1b6861a89eb0eb43f084f51a5115b61b690828acb15b4760455d8a9603dc28693da86bb1dbc03541a7874a0d720abc103034e1f1c0ab836d1f2d0bde17b83a11dde05022a9d31722d601cc0fc4477910a1e640fc41b58bd206d2224cbf10aa62fa20add3bd286a056c22441d788ee05f40eb452d86ea39d2255c05327023e547c987491f2111968118f4502c23df2231cf5d210605847c8443382324e62026c433009910760e3845110f603a4647429f978204dc5664247853e091a1e7c1611ef1091e700824708be102c1bf8147061e16648eb849f231203942628ff7071208ec10c82010aba103c233850f08c626e21bfd3c506f20dec9949189061f02240438022853f091c01d80bb0032127c14f830e86272c7c59f85cb14a10c3e123803b033e05e4700845f0816123c25593c5003624541bf83b3043203942f984650a1e310c2678a1f0c6a201a14fd0a5033e380404a845f091e12ac0cb8ff700ea086414b80e50776119462184cf079e15ec6be817c84ff0304a6d848f0956010c31c8509054a0c4c5018437061d091e22f848f04fe3962030c46b14fa01841e68a9880c311ac53e80610839029628484a9010a129c24884b50aca3a02030c47d06da142425484410fc208fc296937505a613bc50f9291053e029431c807b0c6e01844a7824680c340b403090388a5b2a9c11f840d0aba03041af93b315190f3623e83cd047e0ac455385ab002e0f5c24788a111a60db426c9035059e084c4a781fb040e085413b8e7507fe3f9403d90830a5a1d0a00bc3d7114a228c45e8847104616ac042849102da005c3ed40c38946030a2b8c1e106c624b22b7c2a70a8d00a601480b288a7023c817845320750b2e33b82ca8adb3afc3ea8ec4848b12e4122826e8087010ca7680ba8acf2d3c1588bee8abb1a3c23b81790be621cc399455985c601ac129448791ae121a2a6c50d0a8915061b6827186ea09c2073c05701cd14fe26d81b9011d14e626683db296e04c229bc3752069136e26d82288a5f0db40e84525800a432a28ec44b10e5146e2058053093a15a2281c5a1020513e6225817c89ef0dd4171448b87f2103c00141d189160742275c285183913961aa812889b30db480944cb86da3fda25ec6b305dd10a612b826c80ef01dc12943b98cc650c215fca99187630e49628c10817f2a9c05f8a92801f318c0078724811f11bc5f283b908de11f4214817918522a4c142860717561ee459c808f181628c44c983b517221bbc5e682bf21b1023e23e836d06ea11bc1dc8429152630a430387b916720a145d593bf1842023c28e88a1097a0f5a214c22917ca) (q (ReplayFast.packedGroup 6 0x9440928093004e11bc648837508b611f400385f30b0e16243f1831b198210dc3da84570ad20bdc2228c5b192e1484662407980b20382013c05901360382005c01500b2078c03c809b00160234011400b889601e42f785e9092a078c1e38015018e0dd423e846f000e1b6c1b6800b07fa32dc0a48427086e043c2c48251011e106c3df84a50362127402981290b3a009c28b872b051e028461e838f016613b42e280bd0a3e05fc2248bbf109e141c447809e817b11f42378a7d155226ac53640b388de001c46588cf109a2234414817f14fa15c4536409f86c6078203cc44b03c60f1c00a837508b611f400386db013e002c1fe8cb715c210dc087838900020fe414c939f043e1d64008805b0d32518c3c680790a46294204fc1e3002a0164237808d05fe0682046c375000e1b6c1b6800901120b8c8bf821e80ff112c2378c9108b606d42f1405d889611bc648845b000e104c28485e280b30dd400386db06da10e422a402186da3c8a00ac44b08de32441ba80070db60db40d090a500b23144010825305c601ac1ab805d0346000418081c300fe4aec2bd846f14560052010c44b000e11bc0d0837506da1b6c02c8c511922116c23e808d0042030405e9421012e027c1e5803f00ba0c240e585f30ef615f418e409f889601641ba836d000e1b6c6288021017a025c046846708de068404790a51922116c01a8509099a17cc11a8cc31ba900d62129411043500860038087011a119c23781a106ea0db436d805918a2429423e8021081a133c2ce824f046a512c7b88197028e06cc93c83db290227dc04a80ff05ca0c74106809f000e1b6c1b6802d016600d480a80070e8e0b2c35086a31fa902ce1ba80070db63d2479f87d31e81027e2378a2a811b001c23781a106da1b6c02c90a508b616b40468021002212fc24e87450b39023622580070db60dd41b6805918a211bc648845b018202f4119809700b617cc2878597151e001c36d837506da122402c8c51017a025c2378c9108b6030402d857f0342429423e819106ae0894045c7290639016e00387e30b2e267a02cc44b08de0684852845b000e0db402d8089010e01640e4808b0b260e1c874835705a1022e225800708de068402d8087011201640e4837508fa119c2c28587028e27dc13a824521d204940d6405ba14a0dd423780070db60db412982e300d60d5c02d807f043e01d401f81a280ff0c0c18084d3097101761ba836d079600fc4d9807525b1016e225836d000e1b6c1ba82e30b6e11bc64885a90066122c20780cb00a6167404086f928950166225846f03424294648837508b611f4003808900b2016c02e8467081a01fc3ac84bb016651cc2298357041a022c8d6856e81175214a3f809f136501fe1ba80070db60db42ce8321046a4ab202ec44b00b600cc003846f0342429402c8089010e0dd41b685ad099213143a291530dde17a424f89b30366008c1bc8589021a49a40878d0b04f2017202fc47d08de2fc202ec47d00ba274c5c7405d88fa11bc146405b80b2001c23781a1010e01b4852837508fa1b6c02d859d0356341c8a987c5123a0c3c02e809f0bd24d54250843d0b7204bc02f406d88fa11bc58e83a1072629ea02fc36d04f2001c36d846f06ea11f41c88565051a226c0c2405d889611bc648837508b6001c36d836d07020dec1b98389047607e40bb80530af61a3c244405b8896001c04490a508de32441ba845b06da08d448e830f00b6027c1c0837304760dec1c481770e8a142432884250b59016e1ba800709424ab421b874480b3001c044846f03420db41e589b3046e0a5c10082d0809b1f844b7403f8896273a012c3c903f1001e23780068027019c03481f8800f02141ba836d000e009425a82290026288c223808e802712d4114849906ea004c1b6892b096a08a424c837500260db403388db25a2010401f91a300ae0602012c1a106ea004c1b680250812065410e8229093239d2012c44b03420dd422d80031922004c1b680252562126411490a50a1217cc04b802909de0ea436884008053112c02392bb017900961ba81a1032a066410e853f0452126423b8e70800f001c0d08025033206541ba836d05da2a2401483a90aa60742014c01300964bb4a56810b062d00960d0819506ea004c1b6806711b61aa4020803f004a09c4919859d00ae150c3cc8e5126a9001e22581a106ea004c003836d005206741b7837b0796016407a805b009a3f140c28f3d1ef20584495404d80260db41088257041a01341ad405b802618845ac8a230e2a10a42c6405986ea004c1b6805880530dd4009836d0052016625392b080530dd4009836d0e8e03d403491b90d52010401f8025009a09c44828f1f1de63c9c4958f150d3e1cfa012c6a906ea004c253802480270fac00981a0803f0b241af401388960b0c1f5836d002608a41ba8775003e150418b88b5008246e40ce805f07921f1a00fc77506ea004c164919922ca221484b879929b60fac114836d07c9004e16480130182536c310844b07d632441ba877500060bf41d492bb22c6011c28483d88027112c1f58c9105860b241b68013003e120c2548509096a11f44c0876f0eea00a404685ef03ae03b40ad81c710f6114422c80e90faa39da00fc01f0592001c1b683750ede1dd420284d70281007e00982c9000e0db458d825706ea) (ReplayFast.packedGroup 6 0x22ac0048ba7138e29b2018c02714c20a145ab402d805a009c004847d174e29b451881ef076a01145ca402d8896009c140846f03420024000810308fa0a144d5881b151a043c2588d3701b62942013c0090002040c23e8027177e1684554802d183a18144e387b9096e158c5c7402d88fa001c0008103004e2efc554811f18760db41ba845b0db600ae20682e300561572013c0090002040c1ba847d08de00b401381a10b4200cc1a8803116a20ac42e58ff9001630ea019c0010206001c23e85a1001211bc01681a1004e0e541ba836d0f8e2f74068813d13c63e6461d81951afe0794005830f256100c622582d706a24a5c00080070592333431585af0e2a0f9c0ec911d133e05f423d402d88fa2aa2013c00908fa0e54013884d114249ec4a28b8f183a2f7430280450f722d42013c009072a11f457c400988fa11bc5f880090592001c01684a5004e09dc000810306ea11f423786db06da00c40e18033074609940d1807d0a521122019c46f14f900c62378a7d005a0dd423e846f000e147c54384e1216100b600482c906ea11bc00386db06da29f45f1828513262e7437781c3063248a2004c46f00122c7a013c46f16d20024000810308de168458f82c300020dd423780070db61d1c00a87c709ba409c85082b91112219401382e5038601947e6402780021f1c1ba846f06ae412200ac44b04620b0c000837508fa11bc00386db06da0f1c0f180450eae0d2c24481a1081a04a406d400986ea11f4237800706da29f45f893bf0c761122000c01500120004164837508fa11bc003836d004e29f458f9339277e1122013c015011e002400082c3059211bc57a8a551c824efc5b0800b16c9005602f800980020024164806d05860a8c23e83d7114221345c783b715f2002c1f7400988de0684000876f058601641b680090016005485292a7010201e2004c00100120a8c1eb88a510720b0c16480c1004e005485280c7286a4ef4093835f06ea03c4064402780020a8c1eb88a1059214cc2898a8c8013000415183d711420b240048195214a0054299851300162a3200ac46f05860eec16482a3002251c418988e300622f42008c6070bfe2a62005c76f05920dd400386db06da13cc77e849f18a202ea004c46f0341000622580090a12000400a846f1922001c0d081950b2a266c21b843524d21f141338d0b0cc650da004c001002a01641ba845b08de001c436800901be002c013807d005a10dc2338011000a13249aa830f0dde06c43c39329021e00cc01a89d314f900d623e846f14f62f9c2d5844e806711f40198aa916a230ec15885ca8067274c53980318ec22a62016c44b000e009c044800b002a0164000800901be21b41ba847d08de093c0f485a30b16008c34d94730d7e00b40d080d9024e0dd42378a2b003500b6003808910da031c1ba846f06ae08341728031024e28ac016869080630834237835700fa023c00e8ea507665214087847d08de00c45728af128e22b32018c46f10b604dc14f89c5162d00b600386db0b3a1d1c0168031059644c2013c44b0016005402c80010012037c436846f19220dd400386db06da16dc12982e300d616a4245840f06ae032c28d859d010204c4a2582db052a08f401182f30219002e004801500b2000406f803310da0dd423780070db616bc2c98697049e495c1b481bc8013000400a886d018e01642378c9106ea116c23e80070db60db4004800b00f250d49de8b5d0126026401a80b3024e0b8c03e802700b643a42bf83570115009e2378375088a0d7c3488027106e03ca013c06d08de21346188a408017112c00a8009000221b41ba845b08de001c36d836d00161d6439c87370526093c03f80b304ba0b8c2c480890bd60f840d0400b80020054436846f19220dd400386db06da167404f843700160b8c1ae80b30d1e0d5c145829107f20bcc176400b800e027c21b86db0b3a0054004800108fa119c0058d0724961f140138063000e1b6c1b6909106ea0db43e9908880c70db484d402786ea001c36d80270fa21f3c2b6405d86ea001c36d8eed0faa3ba2013c375000e1b6c1b690930faa422a005c44b08de324422d81cd00b65152004c0070db62a741df859c8003017400a800b004e01e40048093011a07ac04d801900b245cc01a80010a1e15e4031835f039a329413781f509c5018e005801500f2002402e8027012602340f5809b006a00042bc850f0032038c093917306ea03241008cf100c63a52000c44b002a002c03c801900ba00240939173004e024c04681eb013611bc648837508b617cc2c4838506ee1f8c0008cc106660c2c031835f1d29017622580150016009c03c8009012602340f5809b08de324422d80070db6142402e85f300b613bc39383b10b39026e225846f19220dd422d800703e615a2046c0150016038c00a800b00f2026404980190012009c2378c9106ea116c23e80070db60db40ca819904a2049404685eb0a12143c394809b00c600d42bf8349102602cc171820d04d60d7c7508e9d0f9e3a7a059c4af000d00d61ba80070db60db4244803504a5027e1ba80070db60db4244821b04a5026e00386db06da02042b487591459018e23784d5002a01e400c8009024a024c1ba847d000e0db4031818f05da34dc01a81670b2e09bc1068530811b112c00a800b00f200640048199032a)))) (q (q (ReplayFast.packedGroup 6 0x78403e84d100fe00240f080d30312129c1f8821c801300dc01085a700124efc0684037858a06240228037034101160f080d30312129c042820f043900de01b845f00420fa41ba806f008a30ec6828b3f00e20a140968bb280e307840c480e30116481c5c0404588be00840f080d3031216ac08c821d1eb6465c8ed804480df00dc22f81e101a610340228f0e806f00840f0803703122dac60e84eb03b2341459983e906da04b404580e3240e2dd2022c45f0312465c62680050a4a008c03981d0806f00840f080af019a00dc3a58b6d21da20dc1ac8d3a806f00840f080d30c4600dc8558359119e21846bb4021812604e40f080d30c4606241018a7d08d62aa4022818d10b22174866891300420b040378c4d00e229441d09219056a1bec9d484f102ce1fac4aa8a9880e307841018a7d08d62aa40698623008a063442c90cd10ba209401080710e5606240379197284e2f5c1b6811480e307840698623105613a452885c91156046c536406f83c2034c3118045031a080c53e802105820f0c42c846b155204e410e85ab094e2a64241850900de0e9c11884b3031e19944a5899f272a079c1fd805d013501be5288513056a05dc546402183c2034c0c480e3011602fc010404583c2034c3118189008a038c530821d055e058c124404583c2080c53e846b026e29cc022812f1552034c0378a5110561cac0e7835307d601c437a406f83120e9c15e8231039e0d4ca13942b232e01bc9a08c7b19f63292022c1e115522a3406b8e4114c201145284139953e168409c81e101a6062410d8307043b0dd41b68f1c84370dd41b68f8e841f0fc40f9420383c2034c31182b70cd907d61ba8f5e83e70db4296400b8922002a0f0ca93058a30a42bb81e11a0a2ce20f8c08502d907be25381eb86ea0db476c400180020adc15a8b1e83c30b140f08c290aee4b14605410788be041c385859e83c32dac2bb837508d6078461493bf1852002461041e183121244253856d03ba01bc0c282c709661ad47858b7c83b7070c1e8417788be3c22089c177022507665d38a6d258a027a0bbc2b702ed075e1d5845f0021064e2478437039616ca072c111079603940d18a9d0326193a0e6c57b09f206ca0e5c797009615ba0e4c4a10135071e30280af02e21f7c9c3884b10a2215441f88c312661404256890d07fe1e342a5401184520db400841bf856e03e441c88a513a906f64f78a8c836b0ed45184011893202142ab8581002103a643d816528ca03a4779407788be01dc17182530b6e10442bd848b09f2008a03bc06900ed06c622584aa800300042b341ad8002091a052c0010149003e000800e8357000415f41a9800212f20d1c00108610676000837c831f000413d418780020ef20c2c00105dd060600081da82fb112c23441138002044a0bbc001078905ae22581f082cf00041204161889605da0afc0010679056e000864682b3000426f414b88960e1a0a0c0010c29031600080c4817f000405f413f80020a0a098c44b0b45049e2258bd2821b112c48a410b80020a2207fc44b257503f6225853481e7112c1c140f1889646c2077c44b0b110396000910a81bf000488440dd80022fba06dc001171903460008c38819f000439d40cb80021c92064c00117b502f60008aec81670004563409f80022ef204dc44b0be502660008b4e81270004553408f800228e2046c001059d022e00080e480ff000460d40798002201a036c36d1d7901ae0008c1b055e2d82032c001056e131a031c1c30f4a13d2003c001000d017e1b6908680bb0004373873a80b7112c28484a913364edc2c3405998fa39ea01ac27f1c0100ce0008509096a057a018c00102d500b632886871af500ae05c80b7004606cc8e64027804627dc0498080803f103422f87e11a1616cc30e843a802b1f8422f8423075e436411883f526d250f43d783991af500461b6844680170db41ba90828013128c28f4007a216440a000c01f0002001c0678008800f000400f80110012009c1ba80070a3e0ac44ac80268003001c00080150f8e00b400f80110016009c004810306ea11bc81384b10c0e147c3dc8312802b00b400f846f0342002c00a837506a20b5c0158a2b1ff100b600085028057001c0158089252e000436d81e3028608dc4ff401f8016005401380090002040c1ba85a1003e09941a887571ff20aac530401f8002040c2d08009002a070c0058027072e0dd41b687c7003e0f4c4508ca30a76422a00fc46f19220ecc0e583ba802303041af8015004e00040818375000e1b6c2d08ecb1dca0d443e38ee90962255c3e790ae801700541ba80070db60b24005801f018200c43c6920b06a200b2005c2c305920a8c013800908de002c008803306261ee412a40338012009c1cb82a307aa2284426800b00220b242378b9306264d4454c403185860b24151802700120a0441d836504aa24bc1db82a9160900b623782c3077600043e382c90546009c0048281003e030441d94750a760172015c375000e1b6c1b68558802b009c004802d002a00c41db94710056009c00481590ece2a6200ac001020600b42d0802700120dd423e846f058600ac0ac8729025240948238f5f05620d5c00a8166805700041ba845b08fa001c36d836d005500b60008103006600c42d0802c8067009c1408009072e0edc1e988a1219a) (q (ReplayFast.packedGroup 6 0x4340358b65015e16ac2194023834200140038a15091e01e43f080030096013c01180870112012400d80550a9e162c0f4810d14560ebc13a8339091e12e41b6848880ab123c3f08441086e11b423382252316118c8ff857f0e9a1d3c0ce805d21290126247804908da15ba011c023009f0684003819500aa06840a3814f029a06540cb804b000a001c50a848f00f21f84220800301120c3c02782b7055e01640608097012a0ebc04d850929920c5462a405982b62da2027ca150fc21104800857d0136025c04e804f008a01b2027c7e1075e43a446f404b8342001c0258197032a05340a78147009e01561b68258809f1b4c02a8005000e285424780790fc2121423982110112013c1d789ed04ea09b43848059107a1f742a4405984ea315446f83da809f001c00280c105a1012e36981a1000e123c002802308e60814108808903d204c42b7810d004a0f241a1801b28c617545154023891e15ca003c48f000e008c10b82150ae5008e0118007000a01e41b681a11922084c024848f231647fc3fa87f3009610dc19282231915012e3bf9269123632dc1e4946303fa08241a1838104e60234044810c8093110424787e1007a0a9c2b780ef086e47fc3fa88f324d20f240b04023800e123c00280790fc21104001802319220db417682e30b6e012c153809b034650dc1df86630ca62a8490281630361008e003836d003b001424780790006097c852803f01160eec0138058800f123c03c802306da097c0a781950092001c1298443157621ec8c587d10fa60d5c73b9091060a03a2003c25f091e051c0a78213041207f4187801d000e462a00ec48f003a02348ff83af0466483a024c07906da008c12f8195042e08549094045815e02b4599402386da008a01ac32913d9008e03c80050182098c13084fd2842123c3f084410006097c0bc814f032e49ac374876b05ea1e9401182bb01160eec3d88027827e149c0a04023891e49bc04b8217013615ec645400580f21f840118027091e117c12f8035000a023410b8213011201140d984f90afa462a022c3cb0112021c0fe8213091e00fc0868891050e03640f4891d028610dc23387c509921fe4a12400580f2009c01a848f00460114024804f000a117c12f848f011204340f484670aaa13243f9800123e50016033807908be28ac0708005010211fc3f991f2809f01240228079004e324401a801f08be097c2478023007e07e4515808b06f60dfca788129007a064c2b781af0aaa47ca024c04500f2009c6488035003e117c12f848f00461f8400180430076224405d803f09f228ac045850f0036012410c8c42808b01e40138c91006a007c22f825f091e1f840018197032a051c187849f09f2143c2be8045012a012429e847f2316310c03a82970115012622f86351b0616ca022c035004e01e412f8147032a0c3c648801f0d4e008c2cc8a2b035900d603c8023004e00d4648845f04be123c3f08003008a16ac0328071011a013c0248043028e01dc10a8e5d02ca3d2a038ce5918d205940ca8f3d00861022032c2b7056a2c62027c0790046009c01a845f04be324424787e1011a01240ca81470b3201dc0d98215041607fc3698411009e13240c081290e0e130c407404987960bb430d81f9050e04ca01ac03500210116013807908be097c24780230fc2000c022808d079640d44a782150822094c0e683dd03f2042c9024045992a4ac4021819505d9009e253808503e6008c00080270057085c10c84ca804f129c0058002804701e400184230046129c042800b014a07cc0c28219042e03d418a9368804701e438e84230fc2123c22f825f1922007c011802b09922ed42cf853d016e02e40d993550a8e0c943bf843904d21f1417480268057324422f848f0822011405b80ff0a220c3a011c3af003e117c12f848f0e3a108c3f080230822011407f94c9005501160768081036500ae207841108be123c05b80ff036614442878471064600ac1b587c48047117c12f848f0e3a108c3f084c90b3e074409a82e3016e02e421c81cd04d20e64011812905c21eba001c0dd0006012404f804501a1012600180d10b9617d4419812f076a019411c80c8808b25444194037894e07c2001c00300f1003605682b10ee1000e01b809f022e000c06e83950a2e0034022807f0c0a02bc8ea8a310f72214442783631186223c175859b00721bc2022c011014200043b84011881a117c251829c801b00dc0d080110792000c251800d00fe117c206871d16ee15d45da849f0a8a051409281f904b650d2006c3af03421f8401b809f00220f24648800301ba18144e3944501b60a8c118811104b61bd428c82cd07ea05d402486e105fe003420a40378022068400180dd00f201341b6803300fe18144e387b901b608c404c40338f4a10ac37284a3081a262c470847503823ef2008c0c901ba00440da807e8023000c06e8395081a032493d88a11146213442388230022040c216807880233864390810f0f1a03da001c4a7010a000c03f836d015e0dd401b400386ea129c04281a11922000c00885768007000c25a84a90a12062c0198e5f0a3a0d5c9488186806712a401940379db22d6473a40098312068402280090043129c20f4009806e169c0f08037001201fc24b846b0042188c9df81ab0946071a037c27d23ca0962022c0370042) (ReplayFast.packedGroup 6 0x460008a98800b0044094800105aa0012008c0010abd00360008092800f211c45189d5012500161ba80488007018452840018012000c008802300f2001c006800504521684000807d13aa228c423816d021e004c5728d6d027a04bc5e88025018e1972009c45f094610342d284810aa10046006800100fa001c00282290b4201e40098b9d0736045c08f816d108a21340bf80a100222fa2009c007001a000400282290b4201e43f08441075a06840bc8013002a008400e81ea804301e400282290b42001c000800d03420054009842317d21e3432b89ba803b00ec02180bb0032127c27c809501e64cd428a838d01e205bc1069484802b117c251840d0066262c3d28011009a224407b85f1007e057a009c079000e00340508011015a028458f800d000a08a403c842317d21e340188486801b001411485a1008a000403e8003001a004c01184e71821004e006800100fa001411485a117d204645f18e1f1435003603c83af0002001c00282290b42128c00a800d0026121423f830d03d6011c579942128c649bc01d851904ea025c3698211042e02a41a0400d800201f400184e70019004e03c80070946068400a8001000a08a42d0836d002607ac02081790fc22bcca10946324de025c07e804723fe0f2401a80248027001411485a1000e128c11f851706da007401c800300f2001411485a1000e000425181a10026480c03d9087041a1c4a009c4a308821fcc2ae80f7025600f40098046803b0db482c4015815e0034a54401382f20f2416b801313d90036000807d000a08a42d0800313aa228c423816d1ada045c097813d00f20ebc00081a1174e2f2c0bc87a5246e0f2416b8013024627b2000c007000a08a42d080790006008401380010046275445088a3109a2234423882312c2003460889f3008a08fc00a80a3015600743c687a50fb62e9c3648117033602c4178813b045900760118c1113aa229448982b70b420ebc27e836d0dde128c3a89013057617ea00ac0231822128c15b85a10ee207ac5d392910f4a098c1b691f2801b000c00089d5114221f4426889f11b2008c0028229004e0adc0d08021000e01e40178015062602b400687b9020a2ecc2e285c7021e0eb419b8bd105ae0134113824d036e0d441854015805e275445188231142213401182b70b42108c3c6872117a20054050877102fe13045d9401587921c74017845f02f20dd426c8253240a00540ac4001804e00840038005045201e4000801d084600bc3c6848717d10076a548079034205e40108007000a08a42d081eb06ea0db4156801c80930db47ad4001800a08a42d08001008b030402281ea8003009c0d08179000a08a403c80490232047c618848710a2213c3c6887f108e386458f8001173a2f041d6842b06a20f2416b86ef03a90126003802117d200be22f80c2804f0e540108007004e117c0178031014213dc003800504520ffc20681ed17d100c603c84230f1a1c74003845f072a0d84002822902e200441908be9092a180408c850517c900be1cf8395163d00ae06081ea804f0e545f18005045216841ca839b034205e4010800700f202bc0f580c115e6508401384a300560b9c3e391450792074c2da8253067e27b419d81f8805713740318b9c804f00141148605072a0d840b88be91436212c24d8be480430db4003800500f2008401384a3054a004420686b322860c3408394da804f1b1400282290006009c5f4811f173a01e41d681a1000e001411485a10fc200ac018802f008f1f1c26e8375211500c6045813f145e3c8c0ca8f94805f024411c402b8b4204f45e083510a6d009e2d082b713aa008c45288a31842244c41190b3005e1d4c3ec850b0fb62e0433c872d0f7a1edc4e08bd103c60dd47f2402180420682011c2b70b95008600380050452168403c8179004200763f08375256221ec00e8af304c60ebc9b384fd008e16c48f180fc80430014114819506ea1684176861b247a085464a401d8182011476c4007800a08a42d0808503e6000c00282290b42002c0158005000608a42d080070342081410c8217006207740d482b7055e0ad400e8b63027e06e40eb9072803b08a41e5829b091a44540ca8b1109ba243a003cb590016085c108805703de09bc02240058006001c253800b000e00740028b59094e06a4073401d8042001e003800500f2000c0d08023003a065c0ca814d029e051c1ab836d00920834187804b02b60eec045802720323b7c15b80af00d5012e1d68a150fc2030420187cb0b6202542ad85b31b1e20f2024c005091e001c01181a1003a06540a6814f06ae01e41b68a150fc2000c20492b10142100c3e585ab054206fc5f4401d809200741b6848f05d9007602481a1000e123c00280790006012c21c836d003a31a40cc923d056e32542d58be9009f28543f084410a12026c0b5943701c2198c20d81e300b5012e2a781cb0a5d01260118219004600140038a15091e01e43f084410006012401e820d040215bc153939f086e11b404d805d18864d1c16980190d4d01260d08007091e0014025843708da119c112804f009224741708cb70f89013e80983cf1e79012e00281a10046123c2a781e90092001c03c820d010e0224086804b0d2201141d783f28097001c24780050006518c852808b0776009c232404980fa000c15b82af0112))) (q (ReplayFast.packedGroup 5 0x54251800100261f1c1e0877f000611ac16b87a7069e057432f8155241a00640bd850d0a9a07940ed845d001e00a400bc22f018a3b3a00ac00100261f1c3bf8011002a057432f40158002004c00883a50f8e1dfc001833b241a0cd42358fb68027000c000801300160f0400a801702aa483416e8353068a07dc0b98010802f005400080030026002c6758010802b0db400080030026002c00a8ceb000a128c1e083e908d60d1ca1684130059005600284a30002000c0058155241a15341a9847f08f2462a009c0050002123c00984cd08da11cc1f4918a8027000c12f80090026000c57285ab000a123c0008729002a162c07784730f021ea41f580df0d1a03ec0034015801200040018ae50b560014247922b263e01a40849151229e00641ed83d103b6432c05d846d041224aa009c001001a1ca467589bf02921a9c0fb8172802311ac394400580020fac002400d88d60002002c003000a12d400584a700020d4c00e400b82ae00241598ae8800b00042358009094e000c00280f50002002c51a83550039002e004800315ca129c03e8001023227ac01b83a3073e21145df8ab3109a0d544dd80a109fd001e0048003011e4efc05e4005801203d40018ae500020b9408e87950e523d4c10c83531ec6124404789c90165000e0cf80018016001c000800314fa024c4ea88a1219a06f455440038002024c1b68007000608a42d08001000a29f400884a30019004611f82f90055003600085a1000e0adc4ea889f114a228c54688d91226208c37b850b003a164410981f3042a07ec10382531fca01ec21381df027a0712001c007000a06843f081790906142404d84a3000229f4006807d024e0224001814b00220a8c08983cb01ca2b8c8a68147009d00461eb8827114a031c41c80f901422a4c06a8a6107960aec0ad89b2801b0004001836d000a120c00381a10a12052c1d787e102f2026c25180010022004c0a7800d0c35004e00380050002004c0d083570842186c7a581950322484a009d2910f4a1cf41df90e90106484c10a80bf0116423c3ea90988023120c284814b075e1f842518179002a40d41e5800d00420d5c4c490e8800f06840bc8005001601e400f80110016001403c8013021e128c0d0840d08be000411485a1000e05b40b48e1900fa04bc53982a5026a44fc012400b8002002c0494011800229f2006c5090906003427d832d06520582006c32f06560582005c085094e002c0f982190039001603c800114fa003400885ab000a000415b8017003a008c1a8853b0f8e0dd417340238b5600041e6848f14a21364010c48f0576005200ec36d0a6d005604580bf00bd) (q (ReplayFast.packedGroup 4 0x44247800300262b940438001001a11ac0078007074a069c47d83550622029c1bc82db22a2070c104821103ee006c18e82b5055e440c14c8aaa80230024001801315ca16ac000800d08d6004400a839d03ea00240008003001a004400a8013034900561d288fb00150046000800300260034906801502520e94008800a802b004c27280008027003400280010946004c07b8c5708fe0fa48ff4013800a021c006800300264834080914f09de1e2c2098467003a1332009c0050946120c043808903760004006800306da0f7c1f583e907c6004c00881250aba006416e840d25660d1c1a18223020603ac1c58d3e8027002c11184ee80230b5c028865e801f0024000800315ca16ac006846b073a14ac7af400d80120044002800f00261dfc001800106aa003400a87a7003a006409082d903ca49bc0ed80cb002d00762848483010e02240dd830f003a014c1fc81c8803b10dc3e081530b2900560048013001a44d434a80010022000c002800f0ac225ac12e81730ca651cc0678ae50b5602242478007235a160c07d4011800211ac004800f000a123c00080130022060c3bf8509024e022400a85450f8a0d4c1e089a50772033c17d80030f5a23cc0be834303fa310c04780bd050a027a007c013001e003436a401588d64852007c009000a) (ReplayFast.packedGroup 3 0x20fa41b68003000a00041f5837506460d9c12c819f2609000e0018a890011000e00083eb06da0fa40018005000e002c0048259159e01cc2ca400980020fac1b683e900060022003c00107d60db41f4800308d6003c00385a1016a00240a884390b29001e00083df07d60db41f48375001a000c00292b128f6001a007c36d06ea00142538418801b000c00083e906da0fac20b8009800a01ba003c0052562479464a4005800a001c0098128800b00041aa8007000a004424780130112021c00686a7235a53240f4817d08e647fa003c009000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36999 : (runProg 6 (evenMask 217) (s36999,get4 s36999 0) p36999).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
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
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h28 h40 h60 h63 h64 h72 h76 h78 h80 h84 h103 h124 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36999 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 Z3306 128),(R Z7641 u28 28),(R u1 Z3 1)⟩,⟨(R u84 Z1023 84),(R (R (R Z4646 u63 63) u103 103) u127 127),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1723,Z5774,Z1723,Z1723⟩,⟨(R u45 Z2336 45),Z6630,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u12 Z150 12),Z3533,Z7789,(R u12 Z150 12)⟩,⟨Z1171,(R Z5155 u78 78),Z1171,Z1171⟩,⟨Z1861,Z6010,Z1861,Z1861⟩,⟨(R u49 Z2531 49),Z6863,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3794,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1347,Z5427,Z1347,Z1347⟩,⟨Z2083,Z6188,Z2083,Z2083⟩,⟨Z2757,Z7095,Z2757,Z2757⟩⟩,⟨⟨(R Z693 u16 16),Z4346,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z5571 u63 63) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2233,Z6468,Z2233,Z2233⟩,⟨(R u113 Z2927 113),(R (R Z7345 u28 28) u40 40),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3331,Z7668,(R u65 Z32 65)⟩,⟨(R u84 Z1039 84),(R (R Z4707 u63 63) u127 127),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1761,(R (R (R Z5822 u63 63) u103 103) u127 127),Z1761,Z1761⟩,⟨(R u45 Z2395 45),Z6692,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z247,Z3615,Z7821,Z247⟩,⟨Z1200,(R Z5183 u78 78),Z1200,Z1200⟩,⟨(R u109 Z1917 109),Z6052,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2578 49),Z6915,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z495,Z3864,Z495,Z495⟩,⟨Z1380,Z5464,Z1380,Z1380⟩,⟨Z2152,Z6260,Z2152,Z2152⟩,⟨Z2782,(R Z7147 u40 40),Z2782,Z2782⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),Z4408,(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1509 29),(R (R Z5616 u63 63) u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u60 (R u12 Z2252 12) 60),(R (R Z6502 u28 28) u40 40),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z2989,(R Z7493 u40 40),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3427,(R Z7712 u28 28),(R u65 Z65 65)⟩,⟨Z1101,(R Z5091 u78 78),Z1101,Z1101⟩,⟨Z1815,(R (R Z5856 u63 63) u127 127),Z1815,Z1815⟩,⟨(R u80 Z2474 80),Z6770,(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3672,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u84 Z1232 84),Z5240,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1961,Z6086,Z1961,Z1961⟩,⟨(R u113 Z2617 113),Z6976,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z531,(R Z4138 u78 78),Z531,Z531⟩,⟨Z1406,Z5494,Z1406,Z1406⟩,⟨Z2177,(R Z6372 u40 40),Z2177,Z2177⟩,⟨(R (R Z2837 u103 103) u127 127),Z7232,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z908,(R (R Z4511 u63 63) u127 127),Z908,Z908⟩,⟨(R u93 Z1580 93),(R (R Z5662 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6544,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3045,(R Z7540 u40 40),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3467,(R Z7745 u40 40),(R u1 Z102 1)⟩,⟨Z1135,(R (R (R Z5114 u63 63) u78 78) u127 127),Z1135,Z1135⟩,⟨Z1845,Z5978,Z1845,Z1845⟩,⟨(R u113 Z2514 113),(R Z6834 u28 28),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3737,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1299 93),Z5292,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1990,Z6134,Z1990,Z1990⟩,⟨(R u113 Z2708 113),(R Z7013 u40 40),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u12 Z569 12),Z4194,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1472 29),Z5533,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2212,Z6430,Z2212,Z2212⟩,⟨Z2872,Z7278,Z2872,Z2872⟩⟩,⟨⟨Z962,(R (R Z4587 u63 63) u127 127),Z962,Z962⟩,⟨(R u80 Z1644 80),(R (R Z5716 u63 63) u127 127),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u109 Z2318 109),Z6586,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7597 u40 40),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u128 (R (R Z3313 u124 124) u127 127) 128),Z7646,(R u65 Z20 65)⟩,⟨(R u84 Z1027 84),Z4660,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1736,(R (R Z5788 u63 63) u127 127),Z1736,Z1736⟩,⟨(R u109 Z2356 109),Z6640,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3546,(R Z7800 u40 40),(R u84 Z183 84)⟩,⟨Z1184,(R Z5160 u78 78),Z1184,Z1184⟩,⟨Z1865,Z6018,Z1865,Z1865⟩,⟨(R u113 Z2551 113),Z6875,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3816,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1353,Z5434,Z1353,Z1353⟩,⟨(R u109 Z2110 109),Z6200,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2769,(R Z7110 u40 40),Z2769,Z2769⟩⟩,⟨⟨Z724,Z4356,Z724,Z724⟩,⟨(R u93 Z1497 93),(R (R Z5580 u63 63) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2238,Z6476,Z2238,Z2238⟩,⟨(R u113 Z2939 113),(R Z7354 u40 40),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3339,Z7679,(R u1 Z37 1)⟩,⟨(R u29 Z1044 29),(R (R Z4718 u63 63) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1770,(R (R (R Z5837 u63 63) u103 103) u127 127),Z1770,Z1770⟩,⟨(R u109 Z2421 109),(R Z6723 u40 40),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z255,Z3619,Z7834,Z255⟩,⟨Z1205,(R (R (R Z5192 u63 63) u78 78) u127 127),Z1205,Z1205⟩,⟨Z1943,(R Z6060 u28 28),Z1943,Z1943⟩,⟨(R u49 Z2589 49),Z6925,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z3874,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1389,(R (R Z5472 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2158,Z6274,Z2158,Z2158⟩,⟨Z2786,Z7153,Z2786,Z2786⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),Z4426,(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1530 93),(R Z5626 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u12 Z2257 12),(R Z6512 u28 28),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z2993 u124 124),(R Z7504 u40 40),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3439,(R Z7716 u28 28),(R u65 Z69 65)⟩,⟨Z1112,(R Z5095 u78 78),Z1112,Z1112⟩,⟨Z1821,(R (R Z5868 u63 63) u127 127),Z1821,Z1821⟩,⟨(R u80 Z2479 80),Z6794,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨(R u8 Z303 8),Z3680,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R u84 Z1240 84),(R (R Z5257 u63 63) u127 127),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1966,Z6102,Z1966,Z1966⟩,⟨(R u60 Z2639 60),(R (R Z6984 u28 28) u40 40),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z554,(R Z4154 u78 78),Z554,Z554⟩,⟨Z1410,Z5501,Z1410,Z1410⟩,⟨Z2182,Z6388,Z2182,Z2182⟩,⟨Z2841,Z7236,Z2841,Z2841⟩⟩,⟨⟨(R u84 Z923 84),Z4538,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1591 93),(R (R Z5671 u63 63) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2299 45),Z6552,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3049 u124 124),(R Z7544 u40 40),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3493,Z7754,(R u65 Z116 65)⟩,⟨Z1140,(R Z5122 u78 78),Z1140,Z1140⟩,⟨Z1849,(R Z5986 u28 28),Z1849,Z1849⟩,⟨(R u113 Z2518 113),Z6841,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3758,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1327,(R (R Z5302 u63 63) u127 127),Z1327,Z1327⟩,⟨(R Z2001 u40 40),Z6142,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2720 113),Z7020,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R (R Z4252 u63 63) u127 127),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u29 Z1476 29),(R (R Z5541 u63 63) u127 127),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2218,Z6440,Z2218,Z2218⟩,⟨(R u128 Z2877 128),Z7308,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u84 Z970 84),Z4598,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u128 (R u80 Z1651 80) 128),(R (R Z5737 u63 63) u127 127),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u109 Z2322 109),(R Z6601 u40 40),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3179 u64 64),(R Z7609 u40 40),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3317,Z7655,(R u65 Z24 65)⟩,⟨(R u84 Z1031 84),(R (R Z4671 u63 63) u127 127),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1751,(R (R Z5801 u63 63) u127 127),Z1751,Z1751⟩,⟨(R u109 Z2361 109),Z6674,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z218,Z3572,(R Z7805 u40 40),Z218⟩,⟨Z1191,(R (R Z5170 u78 78) u103 103),Z1191,Z1191⟩,⟨Z1869,Z6030,Z1869,Z1869⟩,⟨(R u113 Z2555 113),Z6901,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u12 Z460 12),Z3827,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1357,Z5443,Z1357,Z1357⟩,⟨(R u109 Z2122 109),Z6214,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2774,(R Z7121 u28 28),Z2774,Z2774⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4368 u63 63) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1501 29),Z5588,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2242,Z6484,Z2242,Z2242⟩,⟨(R u60 Z2958 60),(R Z7371 u40 40),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3372,(R Z7698 u28 28),(R u1 Z41 1)⟩,⟨(R u93 Z1070 93),(R (R Z4732 u63 63) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1788,Z5843,Z1788,Z1788⟩,⟨(R (R Z2458 u16 16) u64 64),Z6741,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u8 Z263 8),Z3639,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u8 Z1215 8),Z5218,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R Z1948 u40 40),(R Z6070 u40 40),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2603 113),Z6952,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u12 Z513 12),Z3878,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1394,Z5479,Z1394,Z1394⟩,⟨Z2164,Z6354,Z2164,Z2164⟩,⟨Z2797,(R Z7177 u28 28),Z2797,Z2797⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4452,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1552 u78 78),Z5636,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u60 (R u12 Z2261 12) 60),(R Z6524 u28 28),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨Z2997,Z7509,Z2997,Z2997⟩⟩⟩,⟨⟨⟨Z88,Z3455,(R Z7730 u28 28),Z88⟩,⟨Z1118,(R (R (R Z5101 u63 63) u78 78) u127 127),Z1118,Z1118⟩,⟨Z1828,(R Z5910 u28 28),Z1828,Z1828⟩,⟨(R u113 Z2506 113),Z6809,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3706,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1254,Z5273,Z1254,Z1254⟩,⟨Z1970,Z6118,Z1970,Z1970⟩,⟨(R u84 Z2661 84),(R Z6989 u28 28),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z558,(R Z4165 u78 78),Z558,Z558⟩,⟨(R u84 Z1441 84),(R (R Z5508 u63 63) u127 127),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2186,Z6404,Z2186,Z2186⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7244 u28 28),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z927,Z4556,Z927,Z927⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5692 u63 63) u127 127),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u45 Z2303 45),Z6564,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u60 Z3055 60),Z7559,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3500,(R Z7771 u40 40),(R u65 Z126 65)⟩,⟨Z1145,(R Z5132 u78 78),Z1145,Z1145⟩,⟨Z1853,Z5994,Z1853,Z1853⟩,⟨(R u49 Z2523 49),Z6849,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3762,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R Z1333 u28 28),(R (R Z5312 u63 63) u127 127),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2068,Z6150,Z2068,Z2068⟩,⟨Z2736,(R Z7042 u28 28),Z2736,Z2736⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4326,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1485 93),Z5553,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2222,(R Z6452 u28 28),Z2222,Z2222⟩,⟨Z2882,Z7318,Z2882,Z2882⟩⟩,⟨⟨Z988,Z4615,Z988,Z988⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5752 u63 63) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2326 109),(R Z6606 u40 40),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3183,Z7625,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3321,(R Z7663 u40 40),(R u65 Z28 65)⟩,⟨(R u84 Z1035 84),(R (R Z4692 u63 63) u127 127),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1755,(R (R Z5810 u63 63) u127 127),Z1755,Z1755⟩,⟨(R u45 Z2383 45),Z6681,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3591,(R Z7812 u40 40),(R u65 Z232 65)⟩,⟨Z1196,(R (R (R Z5177 u63 63) u78 78) u127 127),Z1196,Z1196⟩,⟨(R u45 Z1879 45),Z6038,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2574,(R Z6909 u40 40),Z2574,Z2574⟩⟩,⟨⟨(R u12 Z472 12),Z3847,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1374,Z5457,Z1374,Z1374⟩,⟨Z2144,Z6246,Z2144,Z2144⟩,⟨Z2778,(R Z7137 u40 40),Z2778,Z2778⟩⟩,⟨⟨(R u80 Z758 80),Z4388,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1505 29),Z5601,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u60 Z2248 60),(R Z6495 u28 28),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z2971,Z7381,Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3395,(R (R Z7707 u28 28) u40 40),(R u1 Z45 1)⟩,⟨(R u93 Z1083 93),(R Z5069 u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1800,(R (R Z5849 u63 63) u127 127),Z1800,Z1800⟩,⟨(R u80 Z2468 80),Z6759,(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨Z292,Z3649,Z292,Z292⟩,⟨(R Z1223 u20 20),Z5228,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1954,Z6078,Z1954,Z1954⟩,⟨(R u113 Z2613 113),(R Z6971 u28 28),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u12 Z519 12),(R Z4130 u78 78),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1401,(R (R (R Z5487 u63 63) u103 103) u127 127),Z1401,Z1401⟩,⟨Z2172,Z6364,Z2172,Z2172⟩,⟨Z2820,Z7212,Z2820,Z2820⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4467 u63 63) u127 127),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1556 29),Z5645,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2273,Z6536,Z2273,Z2273⟩,⟨(R u60 Z3003 60),(R Z7531 u40 40),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3462,(R Z7741 u40 40),(R u1 Z92 1)⟩,⟨Z1127,(R Z5108 u78 78),Z1127,Z1127⟩,⟨Z1838,Z5958,Z1838,Z1838⟩,⟨(R u113 Z2510 113),(R Z6821 u40 40),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z340,Z3716,Z340,Z340⟩,⟨(R u93 Z1286 93),Z5283,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1974,(R Z6126 u28 28),Z1974,Z1974⟩,⟨(R u84 Z2670 84),(R Z7009 u40 40),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4185 u63 63) u78 78) u127 127),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1468 29),Z5525,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2197,Z6416,Z2197,Z2197⟩,⟨(R u128 Z2868 128),Z7254,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R Z957 u20 20),Z4568,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z5701 u63 63) u127 127),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2314 109),Z6576,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),Z7571,(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3506,Z7776,(R u65 Z130 65)⟩,⟨Z1154,(R Z5144 u78 78),Z1154,Z1154⟩,⟨Z1857,Z6002,Z1857,Z1857⟩,⟨(R u49 Z2527 49),(R Z6858 u40 40),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z3767,(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1342,(R Z5423 u103 103),Z1342,Z1342⟩,⟨(R (R Z2079 u72 72) u103 103),Z6164,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2748,(R Z7060 u40 40),Z2748,Z2748⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4338 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1489 93),(R Z5561 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2229,Z6460,Z2229,Z2229⟩,⟨Z2889,(R Z7335 u40 40),Z2889,Z2889⟩⟩,⟨⟨(R u84 Z1019 84),(R (R Z4620 u63 63) u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5767 u63 63) u103 103) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2332 45),(R Z6614 u40 40),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 Z3199 128),(R Z7636 u28 28),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u128 Z3310 128),Z7643,(R u1 Z8 1)⟩,⟨(R u84 Z1024 84),(R (R (R Z4647 u63 63) u103 103) u127 127),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1733,(R (R Z5778 u63 63) u127 127),Z1733,Z1733⟩,⟨(R u45 Z2337 45),Z6632,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u12 (R u8 Z152 8) 12),Z3536,(R Z7797 u40 40),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1172,(R (R (R Z5156 u63 63) u78 78) u127 127),Z1172,Z1172⟩,⟨Z1862,Z6012,Z1862,Z1862⟩,⟨(R u49 Z2532 49),Z6864,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3799,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1348,Z5429,Z1348,Z1348⟩,⟨(R u45 Z2084 45),(R Z6192 u28 28),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2763,(R Z7099 u40 40),Z2763,Z2763⟩⟩,⟨⟨(R Z694 u16 16),Z4350,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1494 93),Z5572,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2235,Z6470,Z2235,Z2235⟩,⟨(R u113 Z2928 113),(R Z7346 u28 28),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3333,Z7669,(R u65 Z34 65)⟩,⟨(R u84 Z1040 84),(R (R Z4708 u63 63) u127 127),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1762,(R (R (R Z5827 u63 63) u103 103) u127 127),Z1762,Z1762⟩,⟨(R u45 Z2397 45),Z6696,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u8 Z249 8),Z3616,Z7823,(R u8 Z249 8)⟩,⟨Z1201,(R Z5185 u78 78),Z1201,Z1201⟩,⟨(R Z1920 u103 103),Z6054,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2579 49),Z6920,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z505,Z3866,Z505,Z505⟩,⟨(R Z1383 u28 28),Z5466,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2154,(R Z6262 u40 40),Z2154,Z2154⟩,⟨Z2783,(R Z7148 u40 40),Z2783,Z2783⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),Z4414,(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1510 29),Z5618,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2253,(R (R Z6504 u28 28) u40 40),Z2253,Z2253⟩,⟨Z2990,(R Z7501 u28 28),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3432,(R Z7713 u28 28),(R u65 Z66 65)⟩,⟨Z1107,(R Z5092 u78 78),Z1107,Z1107⟩,⟨(R Z1817 u103 103),(R (R Z5859 u63 63) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u80 Z2476 80),(R Z6771 u40 40),(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨(R Z298 u78 78),Z3675,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u84 Z1234 84),Z5245,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1962,Z6088,Z1962,Z1962⟩,⟨Z2626,Z6977,Z2626,Z2626⟩⟩,⟨⟨Z538,(R Z4142 u78 78),Z538,Z538⟩,⟨Z1407,Z5495,Z1407,Z1407⟩,⟨Z2178,Z6382,Z2178,Z2178⟩,⟨(R (R Z2838 u103 103) u127 127),Z7233,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z4512 u63 63) u127 127),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1581 93),Z5663,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6546,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7541 u40 40),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3488,(R Z7746 u40 40),(R u1 Z103 1)⟩,⟨Z1137,(R Z5116 u78 78),Z1137,Z1137⟩,⟨Z1846,Z5980,Z1846,Z1846⟩,⟨(R u113 Z2515 113),(R Z6835 u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3738,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1304,Z5296,Z1304,Z1304⟩,⟨Z1994,Z6136,Z1994,Z1994⟩,⟨(R u113 Z2713 113),(R Z7014 u40 40),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u12 Z574 12),Z4196,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1473 29),(R Z5534 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2213,Z6432,Z2213,Z2213⟩,⟨(R u128 Z2874 128),Z7280,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u84 Z967 84),(R (R Z4588 u63 63) u127 127),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u128 (R u80 Z1648 80) 128),(R (R Z5724 u63 63) u127 127),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u109 Z2319 109),Z6588,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7598,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 (R Z3314 u127 127) 128),(R Z7652 u40 40),(R u65 Z21 65)⟩,⟨(R u84 Z1028 84),Z4666,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1737,(R (R (R Z5795 u63 63) u103 103) u127 127),Z1737,Z1737⟩,⟨(R u109 Z2357 109),Z6648,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3547,(R Z7801 u40 40),(R (R Z189 u72 72) u76 76)⟩,⟨Z1186,(R Z5163 u78 78),Z1186,Z1186⟩,⟨Z1866,Z6020,Z1866,Z1866⟩,⟨(R u113 Z2552 113),Z6876,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3821,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1354,Z5436,Z1354,Z1354⟩,⟨(R u109 Z2115 109),(R Z6202 u40 40),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2770,Z7111,Z2770,Z2770⟩⟩,⟨⟨(R Z745 u16 16),Z4362,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1498 93),Z5582,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2239,Z6478,Z2239,Z2239⟩,⟨Z2942,Z7355,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3341,Z7680,(R u1 Z38 1)⟩,⟨(R u29 Z1051 29),(R (R Z4719 u63 63) u127 127),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1772,Z5838,Z1772,Z1772⟩,⟨Z2435,Z6724,Z2435,Z2435⟩⟩,⟨⟨(R u8 Z258 8),Z3620,Z7835,(R u8 Z258 8)⟩,⟨(R u8 Z1209 8),Z5208,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z1945 u40 40),Z6062,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u49 Z2590 49),Z6947,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z509 u76 76),Z3875,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1390,Z5474,Z1390,Z1390⟩,⟨Z2159,Z6280,Z2159,Z2159⟩,⟨Z2787,Z7154,Z2787,Z2787⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4436,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1531 93),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u60 (R u12 Z2258 12) 60),(R Z6514 u28 28),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R Z2994 u124 124),Z7505,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3451,(R Z7720 u28 28),(R u65 Z70 65)⟩,⟨Z1114,(R Z5097 u78 78),Z1114,Z1114⟩,⟨Z1822,(R (R Z5871 u63 63) u127 127),Z1822,Z1822⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z6798 u40 40),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨(R u8 Z304 8),Z3682,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1242,Z5258,Z1242,Z1242⟩,⟨Z1967,Z6106,Z1967,Z1967⟩,⟨(R u60 Z2645 60),(R Z6985 u28 28),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z555,(R Z4156 u78 78),Z555,Z555⟩,⟨Z1411,(R (R Z5502 u63 63) u127 127),Z1411,Z1411⟩,⟨Z2183,Z6392,Z2183,Z2183⟩,⟨Z2844,(R (R Z7240 u28 28) u40 40),Z2844,Z2844⟩⟩,⟨⟨(R u84 Z924 84),Z4546,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1593 93),(R (R Z5679 u63 63) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2300 45),Z6554,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3050 u124 124) u127 127),Z7547,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3495,Z7761,(R u65 Z117 65)⟩,⟨Z1142,(R Z5125 u78 78),Z1142,Z1142⟩,⟨Z1850,(R Z5988 u28 28),Z1850,Z1850⟩,⟨(R u113 Z2519 113),Z6842,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u8 Z356 8),Z3759,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R Z1328 u28 28),(R (R Z5306 u63 63) u127 127),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R Z2002 u40 40),Z6144,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2726 113),Z7022,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4314,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u29 Z1479 29),(R Z5543 u103 103),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2219,Z6444,Z2219,Z2219⟩,⟨Z2878,Z7311,Z2878,Z2878⟩⟩,⟨⟨(R u84 Z971 84),Z4600,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u128 (R u80 Z1652 80) 128),(R (R Z5742 u63 63) u127 127),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u109 Z2323 109),(R Z6602 u40 40),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3180 u64 64),Z7614,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3318,(R Z7660 u40 40),(R u65 Z25 65)⟩,⟨(R u84 Z1032 84),(R (R Z4672 u63 63) u127 127),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1752,Z5802,Z1752,Z1752⟩,⟨(R u109 Z2363 109),Z6676,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3575,(R Z7806 u40 40),(R u65 Z221 65)⟩,⟨Z1193,(R (R (R (R Z5171 u63 63) u78 78) u103 103) u127 127),Z1193,Z1193⟩,⟨Z1870,Z6032,Z1870,Z1870⟩,⟨(R u113 Z2556 113),Z6905,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u12 Z462 12),Z3829,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1358,Z5444,Z1358,Z1358⟩,⟨(R u109 Z2128 109),Z6218,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2775,(R Z7124 u28 28),Z2775,Z2775⟩⟩,⟨⟨Z750,Z4378,Z750,Z750⟩,⟨(R u29 Z1502 29),Z5592,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2244,Z6486,Z2244,Z2244⟩,⟨(R u60 Z2959 60),(R Z7372 u40 40),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3375,(R Z7703 u28 28),(R u1 Z42 1)⟩,⟨(R u93 Z1076 93),(R Z5058 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1789,Z5845,Z1789,Z1789⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6752,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z267,Z3641,Z267,Z267⟩,⟨Z1216,Z5220,Z1216,Z1216⟩,⟨(R Z1950 u40 40),(R Z6072 u40 40),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2604 113),Z6956,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u12 Z516 12),Z3879,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1395,(R (R Z5480 u63 63) u127 127),Z1395,Z1395⟩,⟨Z2166,Z6356,Z2166,Z2166⟩,⟨(R Z2809 u63 63),(R Z7180 u40 40),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4462,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1553,(R (R Z5637 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u60 (R u12 Z2262 12) 60),(R Z6526 u28 28),(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R Z2998 u124 124),Z7510,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3456,(R Z7733 u40 40),(R u1 Z89 1)⟩,⟨Z1119,(R Z5103 u78 78),Z1119,Z1119⟩,⟨Z1832,Z5935,Z1832,Z1832⟩,⟨(R u113 Z2507 113),(R Z6810 u40 40),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3708,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u29 Z1255 29),Z5275,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1971,Z6120,Z1971,Z1971⟩,⟨(R u84 Z2664 84),(R Z6990 u28 28),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4172 u78 78),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u84 Z1444 84),Z5509,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2187,(R Z6408 u28 28),Z2187,Z2187⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z7245 u28 28),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z929,(R Z4560 u103 103),Z929,Z929⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5693,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u45 Z2306 45),(R Z6570 u40 40),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u60 Z3060 60),(R Z7567 u28 28),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3501,(R Z7772 u40 40),(R u65 Z127 65)⟩,⟨Z1146,(R (R (R Z5137 u63 63) u78 78) u127 127),Z1146,Z1146⟩,⟨Z1854,Z5996,Z1854,Z1854⟩,⟨(R u49 Z2524 49),Z6850,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z3763,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1336,Z5418,Z1336,Z1336⟩,⟨Z2070,Z6154,Z2070,Z2070⟩,⟨Z2743,(R Z7045 u40 40),Z2743,Z2743⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4330,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1486 93),Z5554,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2223,Z6454,Z2223,Z2223⟩,⟨(R u128 Z2883 128),Z7323,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u84 Z1016 84),(R (R Z4617 u63 63) u127 127),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5754,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2328 109),(R Z6608 u40 40),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 Z3195 128),(R Z7633 u28 28),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3325,(R Z7664 u40 40),(R u65 Z29 65)⟩,⟨(R u84 Z1036 84),Z4694,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1756,(R (R Z5813 u63 63) u127 127),Z1756,Z1756⟩,⟨(R u45 Z2384 45),Z6682,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3594,(R Z7815 u40 40),(R u65 Z233 65)⟩,⟨Z1197,(R Z5178 u78 78),Z1197,Z1197⟩,⟨(R u45 Z1880 45),Z6046,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2575,Z6910,Z2575,Z2575⟩⟩,⟨⟨(R u12 Z473 12),Z3854,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1375,Z5460,Z1375,Z1375⟩,⟨Z2145,Z6248,Z2145,Z2145⟩,⟨Z2779,Z7138,Z2779,Z2779⟩⟩,⟨⟨(R u80 Z759 80),(R Z4390 u103 103),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1506 29),Z5606,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u12 Z2249 12),(R Z6496 u28 28),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2978,Z7383,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3397,(R (R Z7708 u28 28) u40 40),(R u65 Z62 65)⟩,⟨(R u93 Z1088 93),(R (R (R Z5072 u63 63) u78 78) u127 127),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1812 u103 103),(R (R Z5852 u63 63) u127 127),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u128 Z2469 128),Z6766,(R u128 Z2469 128),(R u128 Z2469 128)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3651,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u84 Z1228 84),Z5229,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1956,Z6080,Z1956,Z1956⟩,⟨(R u113 Z2614 113),Z6973,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u12 Z521 12),(R Z4132 u78 78),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨Z1402,Z5490,Z1402,Z1402⟩,⟨Z2174,Z6366,Z2174,Z2174⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z7227 u28 28),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z4468 u63 63) u127 127),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1564 29),(R (R Z5646 u63 63) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2279,(R Z6538 u40 40),Z2279,Z2279⟩,⟨(R u60 Z3007 60),Z7532,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3463,(R Z7742 u40 40),(R u1 Z99 1)⟩,⟨Z1128,(R Z5109 u78 78),Z1128,Z1128⟩,⟨(R Z1840 u40 40),Z5962,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2511 113),Z6822,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z343,Z3719,Z343,Z343⟩,⟨(R u93 Z1287 93),(R (R Z5284 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1975,(R Z6128 u28 28),Z1975,Z1975⟩,⟨(R u84 Z2673 84),(R Z7010 u40 40),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R Z563 u76 76),(R (R (R Z4186 u63 63) u78 78) u127 127),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1469 29),Z5526,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2198,(R Z6418 u40 40),Z2198,Z2198⟩,⟨Z2869,(R Z7265 u40 40),Z2869,Z2869⟩⟩,⟨⟨(R Z958 u20 20),Z4572,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u80 Z1638 80),(R (R Z5704 u63 63) u127 127),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2315 109),Z6578,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R Z7580 u28 28) u40 40),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3527,Z7777,Z139⟩,⟨Z1155,(R Z5146 u78 78),Z1155,Z1155⟩,⟨Z1858,Z6004,Z1858,Z1858⟩,⟨(R u49 Z2528 49),(R Z6859 u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z406,Z3773,Z406,Z406⟩,⟨Z1343,Z5424,Z1343,Z1343⟩,⟨(R (R Z2080 u72 72) u103 103),Z6182,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2749,Z7083,Z2749,Z2749⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4340 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1490 93),(R Z5564 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2230,(R Z6462 u40 40),Z2230,Z2230⟩,⟨Z2893,Z7336,Z2893,Z2893⟩⟩,⟨⟨(R u84 Z1020 84),(R Z4624 u103 103),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5768,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2333 45),(R Z6616 u40 40),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3209,(R Z7637 u28 28),Z3209,Z3209⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u128 (R (R Z3311 u124 124) u127 127) 128),(R Z7644 u40 40),(R u1 Z18 1)⟩,⟨(R u84 Z1025 84),(R (R (R Z4648 u63 63) u103 103) u127 127),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1734,(R (R Z5782 u63 63) u127 127),Z1734,Z1734⟩,⟨(R u45 Z2338 45),Z6634,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u12 (R u8 Z159 8) 12),Z3540,(R Z7798 u40 40),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1173,(R Z5158 u78 78),Z1173,Z1173⟩,⟨Z1863,Z6014,Z1863,Z1863⟩,⟨(R u113 Z2549 113),Z6867,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3800,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1349,(R (R Z5430 u63 63) u127 127),Z1349,Z1349⟩,⟨(R u45 Z2096 45),Z6194,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2764,Z7100,Z2764,Z2764⟩⟩,⟨⟨(R Z695 u16 16),Z4352,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1495 93),Z5573,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2236,Z6472,Z2236,Z2236⟩,⟨(R u113 Z2933 113),(R Z7348 u28 28),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨Z35,Z3335,Z7670,Z35⟩,⟨(R u84 Z1041 84),Z4714,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1763,(R (R (R Z5831 u63 63) u103 103) u127 127),Z1763,Z1763⟩,⟨(R u109 Z2409 109),Z6714,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u8 Z250 8),Z3617,Z7825,(R u8 Z250 8)⟩,⟨Z1203,(R (R (R Z5186 u63 63) u78 78) u127 127),Z1203,Z1203⟩,⟨Z1924,Z6056,Z1924,Z1924⟩,⟨(R u49 Z2587 49),(R Z6921 u28 28),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3868,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R Z1384 u28 28),Z5467,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2156,Z6268,Z2156,Z2156⟩,⟨Z2784,(R Z7149 u40 40),Z2784,Z2784⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),(R (R Z4418 u63 63) u127 127),(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u93 Z1527 93),Z5619,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u60 Z2254 60),(R Z6506 u28 28),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z2991,Z7502,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3433,(R Z7714 u28 28),(R u65 Z67 65)⟩,⟨Z1108,(R Z5093 u78 78),Z1108,Z1108⟩,⟨Z1818,(R (R Z5862 u63 63) u127 127),Z1818,Z1818⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6772,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3677,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1236,(R (R Z5246 u63 63) u127 127),Z1236,Z1236⟩,⟨Z1963,Z6092,Z1963,Z1963⟩,⟨Z2628,Z6979,Z2628,Z2628⟩⟩,⟨⟨Z550,(R Z4146 u78 78),Z550,Z550⟩,⟨Z1408,(R (R Z5498 u63 63) u127 127),Z1408,Z1408⟩,⟨Z2179,Z6384,Z2179,Z2179⟩,⟨(R (R Z2839 u103 103) u127 127),Z7234,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u84 Z921 84),Z4527,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1582 93),Z5665,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2297 45),Z6548,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7542 u40 40),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3489,Z7748,(R u1 Z104 1)⟩,⟨Z1138,(R Z5117 u78 78),Z1138,Z1138⟩,⟨Z1847,Z5982,Z1847,Z1847⟩,⟨(R u113 Z2516 113),Z6839,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3741,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1307,(R (R Z5297 u63 63) u127 127),Z1307,Z1307⟩,⟨Z1996,(R Z6138 u40 40),Z1996,Z1996⟩,⟨(R u113 Z2714 113),Z7016,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4250 u63 63) u127 127),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1474 29),Z5535,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2214,Z6434,Z2214,Z2214⟩,⟨(R u128 Z2875 128),Z7285,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u84 Z968 84),(R Z4592 u103 103),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u80 Z1649 80),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u109 Z2320 109),Z6592,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7605 u40 40),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 (R (R Z3315 u124 124) u127 127) 128),Z7653,(R u65 Z22 65)⟩,⟨(R u84 Z1029 84),Z4667,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1749,Z5798,Z1749,Z1749⟩,⟨(R u109 Z2358 109),Z6654,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z194,Z3564,(R Z7803 u40 40),Z194⟩,⟨Z1187,(R (R (R Z5164 u63 63) u78 78) u127 127),Z1187,Z1187⟩,⟨Z1867,Z6022,Z1867,Z1867⟩,⟨(R u113 Z2553 113),(R Z6893 u40 40),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z455,Z3823,Z455,Z455⟩,⟨Z1355,Z5441,Z1355,Z1355⟩,⟨(R u109 Z2116 109),Z6206,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2772,Z7116,Z2772,Z2772⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4365 u63 63) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1499 93),(R (R Z5583 u63 63) u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2240,Z6480,Z2240,Z2240⟩,⟨Z2946,(R Z7362 u40 40),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3363,(R (R Z7689 u28 28) u40 40),(R u1 Z39 1)⟩,⟨(R u29 Z1056 29),(R (R Z4730 u63 63) u127 127),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1782,Z5839,Z1782,Z1782⟩,⟨(R (R Z2456 u40 40) u64 64),Z6726,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨(R u8 Z261 8),Z3632,Z7844,(R u8 Z261 8)⟩,⟨Z1210,Z5212,Z1210,Z1210⟩,⟨(R Z1946 u40 40),Z6066,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u49 Z2591 49),(R Z6948 u28 28),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z3876,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1392,Z5475,Z1392,Z1392⟩,⟨Z2160,Z6284,Z2160,Z2160⟩,⟨Z2790,Z7165,Z2790,Z2790⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4442,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1533 93),Z5632,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u60 Z2259 60),(R Z6516 u28 28),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R Z2995 u124 124),Z7506,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3452,(R Z7721 u28 28),(R u65 Z71 65)⟩,⟨Z1116,(R Z5098 u78 78),Z1116,Z1116⟩,⟨Z1826,Z5883,Z1826,Z1826⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6801,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨(R u8 Z306 8),Z3684,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R u84 Z1245 84),(R (R Z5267 u63 63) u127 127),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1968,Z6114,Z1968,Z1968⟩,⟨(R Z2651 u20 20),(R Z6986 u28 28),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z556,(R Z4162 u78 78),Z556,Z556⟩,⟨Z1412,Z5504,Z1412,Z1412⟩,⟨Z2184,Z6396,Z2184,Z2184⟩,⟨Z2847,(R Z7241 u28 28),Z2847,Z2847⟩⟩,⟨⟨(R u84 Z925 84),(R (R Z4550 u63 63) u127 127),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1606,(R (R (R Z5686 u63 63) u103 103) u127 127),Z1606,Z1606⟩,⟨(R u45 Z2301 45),Z6556,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3051 u127 127),Z7550,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3496,(R Z7769 u40 40),(R u65 Z118 65)⟩,⟨Z1143,(R (R (R Z5126 u63 63) u78 78) u127 127),Z1143,Z1143⟩,⟨Z1851,Z5990,Z1851,Z1851⟩,⟨(R u113 Z2521 113),Z6843,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u8 Z359 8),Z3760,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R Z1329 u28 28),Z5308,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2003,Z6146,Z2003,Z2003⟩,⟨Z2731,Z7025,Z2731,Z2731⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4316,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u29 Z1483 29),Z5545,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2220,(R Z6450 u28 28),Z2220,Z2220⟩,⟨(R u128 Z2880 128),(R Z7312 u40 40),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z979,Z4602,Z979,Z979⟩,⟨Z1659,(R (R Z5746 u63 63) u127 127),Z1659,Z1659⟩,⟨(R u109 Z2324 109),(R Z6603 u40 40),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3181 u64 64),Z7616,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3319,(R Z7661 u40 40),(R u65 Z26 65)⟩,⟨(R u84 Z1033 84),Z4686,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1753,Z5803,Z1753,Z1753⟩,⟨(R Z2381 u78 78),Z6678,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨(R u65 Z226 65),Z3578,(R Z7808 u40 40),(R u65 Z226 65)⟩,⟨Z1194,(R Z5173 u78 78),Z1194,Z1194⟩,⟨Z1871,Z6034,Z1871,Z1871⟩,⟨(R u113 Z2557 113),(R Z6906 u28 28),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u12 Z470 12),Z3830,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1359,Z5447,Z1359,Z1359⟩,⟨Z2133,Z6222,Z2133,Z2133⟩,⟨Z2776,(R Z7129 u40 40),Z2776,Z2776⟩⟩,⟨⟨(R u80 Z755 80),Z4384,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1503 29),(R (R Z5597 u63 63) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u60 Z2245 60),Z6488,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z2962 60),(R Z7373 u40 40),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3392,(R (R Z7705 u28 28) u40 40),(R u1 Z43 1)⟩,⟨(R u93 Z1077 93),(R Z5060 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1791,(R (R Z5846 u63 63) u127 127),Z1791,Z1791⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z6753 u28 28),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z272,Z3642,Z272,Z272⟩,⟨(R u8 Z1217 8),(R (R Z5221 u63 63) u127 127),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1951,Z6074,Z1951,Z1951⟩,⟨(R u113 Z2605 113),Z6959,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u12 Z517 12),Z3881,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨Z1396,(R Z5484 u103 103),Z1396,Z1396⟩,⟨Z2170,(R Z6360 u28 28),Z2170,Z2170⟩,⟨Z2810,Z7203,Z2810,Z2810⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4465 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1554 29),Z5638,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2269,(R Z6528 u28 28),Z2269,Z2269⟩,⟨Z2999,(R (R Z7514 u28 28) u40 40),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3458,Z7734,(R u1 Z90 1)⟩,⟨Z1121,(R Z5104 u78 78),Z1121,Z1121⟩,⟨Z1833,Z5938,Z1833,Z1833⟩,⟨(R u113 Z2508 113),Z6813,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3710,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u29 Z1260 29),(R (R Z5276 u63 63) u127 127),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1972,Z6122,Z1972,Z1972⟩,⟨Z2666,(R Z6993 u40 40),Z2666,Z2666⟩⟩,⟨⟨(R Z560 u76 76),(R Z4174 u78 78),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u84 Z1450 84),Z5515,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2188,Z6412,Z2188,Z2188⟩,⟨(R (R Z2866 u40 40) u64 64),(R Z7246 u28 28),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z934,Z4564,Z934,Z934⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5697 u63 63) u127 127),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u45 Z2312 45),(R Z6572 u40 40),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u60 Z3066 60),Z7569,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3503,(R Z7773 u40 40),(R u65 Z128 65)⟩,⟨Z1147,(R Z5139 u78 78),Z1147,Z1147⟩,⟨Z1855,(R Z5998 u40 40),Z1855,Z1855⟩,⟨(R u49 Z2525 49),(R Z6856 u40 40),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z3764,(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1337,Z5420,Z1337,Z1337⟩,⟨Z2073,Z6156,Z2073,Z2073⟩,⟨Z2745,Z7056,Z2745,Z2745⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4334,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1487 93),(R (R Z5558 u63 63) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2224,Z6456,Z2224,Z2224⟩,⟨(R u128 Z2884 128),Z7325,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R u84 Z1017 84),(R (R Z4618 u63 63) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5759,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2330 45),(R Z6610 u40 40),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 Z3197 128),(R Z7634 u28 28),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3327,(R Z7665 u40 40),(R u65 Z30 65)⟩,⟨(R u84 Z1037 84),Z4696,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1759,(R (R Z5816 u63 63) u127 127),Z1759,Z1759⟩,⟨(R u45 Z2386 45),Z6683,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3613,Z7818,(R u65 Z239 65)⟩,⟨Z1198,(R Z5179 u78 78),Z1198,Z1198⟩,⟨(R u109 Z1905 109),Z6048,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2576 49),Z6911,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u12 Z475 12),Z3860,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1377,Z5462,Z1377,Z1377⟩,⟨Z2150,(R Z6252 u28 28),Z2150,Z2150⟩,⟨Z2780,(R Z7145 u40 40),Z2780,Z2780⟩⟩,⟨⟨Z776,(R Z4392 u103 103),Z776,Z776⟩,⟨(R u29 Z1507 29),(R (R Z5607 u63 63) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u60 Z2250 60),(R Z6498 u28 28),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z2979,Z7390,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3399,(R (R Z7709 u28 28) u40 40),(R u65 Z63 65)⟩,⟨Z1091,(R Z5088 u78 78),Z1091,Z1091⟩,⟨(R Z1813 u103 103),Z5853,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u80 Z2470 80),Z6767,(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3656,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1229,Z5233,Z1229,Z1229⟩,⟨Z1957,Z6082,Z1957,Z1957⟩,⟨(R u113 Z2615 113),(R Z6974 u40 40),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4134 u78 78),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1403,Z5492,Z1403,Z1403⟩,⟨Z2175,Z6368,Z2175,Z2175⟩,⟨(R Z2835 u127 127),(R Z7230 u40 40),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z906 u20 20),Z4496,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1565 29),(R (R Z5649 u63 63) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2290 u76 76),(R Z6540 u40 40),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u60 Z3009 60),Z7537,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3464,(R Z7743 u40 40),(R u1 Z100 1)⟩,⟨Z1133,(R Z5111 u78 78),Z1133,Z1133⟩,⟨(R Z1843 u40 40),Z5968,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2512 113),(R (R Z6831 u28 28) u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3733,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1292 93),(R Z5286 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1976,Z6130,Z1976,Z1976⟩,⟨(R Z2675 u124 124),(R Z7011 u40 40),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z564,(R (R (R Z4187 u63 63) u78 78) u127 127),Z564,Z564⟩,⟨(R u29 Z1470 29),Z5530,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2199,(R Z6420 u40 40),Z2199,Z2199⟩,⟨Z2870,(R Z7266 u40 40),Z2870,Z2870⟩⟩,⟨⟨(R Z959 u20 20),Z4583,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u80 Z1640 80),(R (R Z5707 u63 63) u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u109 Z2316 109),Z6582,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3105,(R Z7586 u28 28),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z141,Z3528,Z7778,Z141⟩,⟨Z1158,(R (R (R Z5147 u63 63) u78 78) u127 127),Z1158,Z1158⟩,⟨Z1859,Z6006,Z1859,Z1859⟩,⟨(R u49 Z2529 49),(R Z6860 u40 40),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3774,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1345,Z5425,Z1345,Z1345⟩,⟨(R (R Z2081 u72 72) u103 103),Z6184,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2750,(R Z7087 u40 40),Z2750,Z2750⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4342,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1491 93),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2231,(R Z6464 u40 40),Z2231,Z2231⟩,⟨(R u49 Z2895 49),Z7339,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u84 Z1021 84),(R Z4642 u103 103),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5772,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2334 45),(R Z6620 u40 40),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 Z3304 128),(R Z7638 u28 28),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u128 (R (R Z3312 u124 124) u127 127) 128),Z7645,(R u65 Z19 65)⟩,⟨(R u84 Z1026 84),Z4656,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1735,(R (R Z5785 u63 63) u127 127),Z1735,Z1735⟩,⟨(R u45 Z2339 45),Z6636,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u84 Z177 84),Z3543,(R Z7799 u40 40),(R u84 Z177 84)⟩,⟨Z1177,(R Z5159 u78 78),Z1177,Z1177⟩,⟨Z1864,Z6016,Z1864,Z1864⟩,⟨(R u113 Z2550 113),Z6869,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3813,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1350,Z5433,Z1350,Z1350⟩,⟨Z2107,Z6198,Z2107,Z2107⟩,⟨Z2768,Z7108,Z2768,Z2768⟩⟩,⟨⟨Z696,Z4354,Z696,Z696⟩,⟨(R u93 Z1496 93),(R (R Z5576 u63 63) u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2237,Z6474,Z2237,Z2237⟩,⟨(R u113 Z2934 113),(R Z7351 u28 28),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3337,Z7671,(R u1 Z36 1)⟩,⟨Z1042,(R (R Z4717 u63 63) u127 127),Z1042,Z1042⟩,⟨Z1765,(R (R (R Z5834 u63 63) u103 103) u127 127),Z1765,Z1765⟩,⟨(R u109 Z2412 109),Z6715,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u8 Z251 8),Z3618,Z7828,(R u8 Z251 8)⟩,⟨(R u8 Z1204 8),(R (R (R Z5189 u63 63) u78 78) u127 127),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1931,(R Z6058 u28 28),Z1931,Z1931⟩,⟨(R u49 Z2588 49),(R Z6924 u40 40),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z3873,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R Z1385 u28 28),Z5471,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2157,Z6272,Z2157,Z2157⟩,⟨Z2785,(R Z7150 u40 40),Z2785,Z2785⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4420 u63 63) u127 127),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1528 93),(R (R Z5624 u63 63) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u12 Z2255 12),(R Z6508 u28 28),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2992,Z7503,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3434,(R Z7715 u28 28),(R u65 Z68 65)⟩,⟨Z1111,(R (R Z5094 u78 78) u103 103),Z1111,Z1111⟩,⟨Z1820,(R (R Z5865 u63 63) u127 127),Z1820,Z1820⟩,⟨(R u128 Z2478 128),Z6774,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨Z300,Z3679,Z300,Z300⟩,⟨(R u84 Z1238 84),Z5254,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1965,Z6096,Z1965,Z1965⟩,⟨(R u60 Z2633 60),Z6980,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z551,(R Z4150 u78 78),Z551,Z551⟩,⟨Z1409,Z5499,Z1409,Z1409⟩,⟨Z2180,Z6386,Z2180,Z2180⟩,⟨Z2840,Z7235,Z2840,Z2840⟩⟩,⟨⟨(R u84 Z922 84),Z4531,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1590 93),Z5670,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2298 45),Z6550,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7543 u40 40),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3491,Z7752,(R u65 Z115 65)⟩,⟨Z1139,(R Z5118 u78 78),Z1139,Z1139⟩,⟨Z1848,Z5984,Z1848,Z1848⟩,⟨(R u113 Z2517 113),(R Z6840 u40 40),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3756,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1315,Z5299,Z1315,Z1315⟩,⟨(R Z1999 u40 40),(R Z6140 u40 40),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2719 113),Z7017,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R (R Z4251 u63 63) u127 127),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1475 29),Z5538,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2217,Z6436,Z2217,Z2217⟩,⟨Z2876,Z7290,Z2876,Z2876⟩⟩,⟨⟨(R u84 Z969 84),Z4596,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u128 Z1650 128),Z5736,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u109 Z2321 109),Z6596,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3158,(R Z7608 u40 40),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 (R Z3316 u124 124) 128),Z7654,(R u65 Z23 65)⟩,⟨(R u84 Z1030 84),(R (R Z4670 u63 63) u127 127),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1750,Z5800,Z1750,Z1750⟩,⟨(R u109 Z2360 109),Z6656,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3566,(R Z7804 u40 40),(R u1 Z195 1)⟩,⟨Z1190,(R (R Z5166 u78 78) u103 103),Z1190,Z1190⟩,⟨Z1868,Z6024,Z1868,Z1868⟩,⟨(R u113 Z2554 113),Z6894,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z459,Z3826,Z459,Z459⟩,⟨Z1356,(R (R Z5442 u63 63) u127 127),Z1356,Z1356⟩,⟨(R u109 Z2121 109),Z6210,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2773,(R (R Z7120 u28 28) u40 40),Z2773,Z2773⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4366 u63 63) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1500,(R (R Z5586 u63 63) u127 127),Z1500,Z1500⟩,⟨Z2241,Z6482,Z2241,Z2241⟩,⟨(R u60 Z2947 60),(R Z7370 u40 40),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3370,(R (R Z7697 u28 28) u40 40),(R u1 Z40 1)⟩,⟨(R u29 Z1057 29),(R (R Z4731 u63 63) u127 127),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1783,(R (R Z5842 u63 63) u127 127),Z1783,Z1783⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z6740 u40 40),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨(R u8 Z262 8),Z3633,Z7846,(R u8 Z262 8)⟩,⟨(R u8 Z1211 8),Z5213,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R Z1947 u40 40),Z6068,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2602 113),(R Z6951 u40 40),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z512,Z3877,Z512,Z512⟩,⟨Z1393,Z5476,Z1393,Z1393⟩,⟨Z2162,Z6288,Z2162,Z2162⟩,⟨Z2791,Z7176,Z2791,Z2791⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4444,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1535 93),Z5633,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u12 Z2260 12),(R Z6520 u28 28),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z2996 u124 124),Z7507,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨Z87,Z3454,(R Z7725 u28 28),Z87⟩,⟨Z1117,(R Z5100 u78 78),Z1117,Z1117⟩,⟨Z1827,Z5907,Z1827,Z1827⟩,⟨(R u49 Z2505 49),Z6806,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u8 Z307 8),Z3688,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R Z1251 u72 72),Z5271,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1969,Z6116,Z1969,Z1969⟩,⟨Z2660,(R Z6987 u28 28),Z2660,Z2660⟩⟩,⟨⟨Z557,(R Z4163 u78 78),Z557,Z557⟩,⟨Z1440,(R (R Z5505 u63 63) u127 127),Z1440,Z1440⟩,⟨Z2185,Z6402,Z2185,Z2185⟩,⟨Z2853,(R Z7243 u28 28),Z2853,Z2853⟩⟩,⟨⟨Z926,(R (R Z4551 u63 63) u127 127),Z926,Z926⟩,⟨(R (R Z1627 u16 16) u28 28),Z5688,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u45 Z2302 45),Z6560,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u60 Z3054 60),Z7552,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3498,(R Z7770 u40 40),(R u65 Z125 65)⟩,⟨Z1144,(R Z5128 u78 78),Z1144,Z1144⟩,⟨Z1852,Z5992,Z1852,Z1852⟩,⟨Z2522,(R Z6848 u40 40),Z2522,Z2522⟩⟩,⟨⟨(R u8 Z365 8),Z3761,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R Z1330 u28 28),(R (R Z5309 u63 63) u127 127),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2067,Z6148,Z2067,Z2067⟩,⟨Z2734,Z7029,Z2734,Z2734⟩⟩,⟨⟨Z618,Z4322,Z618,Z618⟩,⟨(R u93 Z1484 93),(R (R Z5550 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2221,(R Z6451 u28 28),Z2221,Z2221⟩,⟨(R u128 Z2881 128),Z7313,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨Z980,Z4604,Z980,Z980⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5749 u63 63) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2325 109),(R Z6604 u40 40),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3182 u64 64),Z7618,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3320,(R Z7662 u40 40),(R u65 Z27 65)⟩,⟨(R u84 Z1034 84),(R (R Z4691 u63 63) u127 127),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1754,(R (R Z5806 u63 63) u127 127),Z1754,Z1754⟩,⟨Z2382,Z6680,Z2382,Z2382⟩⟩,⟨⟨(R u65 Z227 65),Z3589,(R Z7810 u40 40),(R u65 Z227 65)⟩,⟨Z1195,(R Z5176 u78 78),Z1195,Z1195⟩,⟨(R u45 Z1873 45),Z6036,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2558 113),Z6907,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u12 Z471 12),Z3832,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1360,(R (R Z5453 u63 63) u127 127),Z1360,Z1360⟩,⟨Z2136,Z6228,Z2136,Z2136⟩,⟨Z2777,Z7130,Z2777,Z2777⟩⟩,⟨⟨(R u80 Z756 80),Z4386,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1504 29),Z5599,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u12 Z2246 12),(R Z6494 u28 28),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2965,(R Z7375 u40 40),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3393,(R (R Z7706 u28 28) u40 40),(R u1 Z44 1)⟩,⟨(R u93 Z1082 93),(R Z5064 u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1799,Z5848,Z1799,Z1799⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z6756 u40 40),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z283,Z3644,Z283,Z283⟩,⟨(R u8 Z1221 8),Z5222,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1953,Z6076,Z1953,Z1953⟩,⟨(R u113 Z2612 113),(R Z6960 u28 28),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u12 Z518 12),Z3938,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1400,(R Z5486 u103 103),Z1400,Z1400⟩,⟨Z2171,Z6362,Z2171,Z2171⟩,⟨Z2817,(R Z7207 u40 40),Z2817,Z2817⟩⟩,⟨⟨Z883,(R (R Z4466 u63 63) u127 127),Z883,Z883⟩,⟨(R u29 Z1555 29),(R (R Z5642 u63 63) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2270,Z6534,Z2270,Z2270⟩,⟨(R u60 Z3002 60),(R Z7523 u40 40),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3460,Z7735,(R u1 Z91 1)⟩,⟨Z1124,(R Z5106 u78 78),Z1124,Z1124⟩,⟨Z1834,Z5954,Z1834,Z1834⟩,⟨(R u113 Z2509 113),(R Z6818 u28 28),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z320,Z3715,Z320,Z320⟩,⟨(R u93 Z1281 93),Z5281,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1973,Z6124,Z1973,Z1973⟩,⟨(R u84 Z2667 84),(R Z7001 u40 40),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4182 u78 78),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5520 u63 63) u127 127),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2189,Z6414,Z2189,Z2189⟩,⟨Z2867,(R Z7249 u40 40),Z2867,Z2867⟩⟩,⟨⟨Z936,Z4566,Z936,Z936⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5700,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2313 109),Z6574,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),(R Z7570 u40 40),(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3505,(R Z7774 u40 40),(R u65 Z129 65)⟩,⟨Z1148,(R Z5141 u78 78),Z1148,Z1148⟩,⟨Z1856,(R Z6000 u40 40),Z1856,Z1856⟩,⟨(R u49 Z2526 49),(R Z6857 u40 40),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z3765,(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1341,Z5422,Z1341,Z1341⟩,⟨(R (R Z2078 u72 72) u103 103),Z6160,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2746,(R Z7057 u28 28),Z2746,Z2746⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4336,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1488 93),(R Z5560 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2225,Z6458,Z2225,Z2225⟩,⟨(R u128 Z2886 128),(R Z7332 u28 28),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨(R u84 Z1018 84),(R (R Z4619 u63 63) u127 127),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5760 u63 63) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2331 45),(R Z6612 u40 40),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 Z3198 128),(R (R Z7635 u28 28) u40 40),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3328,Z7667,(R u65 Z31 65)⟩,⟨(R u84 Z1038 84),(R (R Z4706 u63 63) u127 127),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1760,(R Z5817 u103 103),Z1760,Z1760⟩,⟨(R u45 Z2393 45),Z6684,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z244,Z3614,Z7819,Z244⟩,⟨Z1199,(R (R (R Z5182 u63 63) u78 78) u127 127),Z1199,Z1199⟩,⟨(R u109 Z1906 109),Z6050,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2577 49),Z6914,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z478,Z3861,Z478,Z478⟩,⟨Z1378,(R (R Z5463 u63 63) u127 127),Z1378,Z1378⟩,⟨Z2151,Z6254,Z2151,Z2151⟩,⟨Z2781,(R Z7146 u40 40),Z2781,Z2781⟩⟩,⟨⟨(R u80 Z813 80),Z4406,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1508 29),Z5615,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u12 Z2251 12),(R Z6500 u28 28),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2982,Z7489,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3403,(R (R Z7710 u28 28) u40 40),(R u65 Z64 65)⟩,⟨Z1095,(R Z5089 u78 78),Z1095,Z1095⟩,⟨(R Z1814 u103 103),Z5855,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z6768 u28 28),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩⟩,⟨⟨(R Z296 u72 72),Z3671,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1231,Z5237,Z1231,Z1231⟩,⟨Z1960,Z6084,Z1960,Z1960⟩,⟨(R u113 Z2616 113),Z6975,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z528,(R Z4136 u78 78),Z528,Z528⟩,⟨Z1404,(R (R Z5493 u63 63) u127 127),Z1404,Z1404⟩,⟨Z2176,(R Z6370 u40 40),Z2176,Z2176⟩,⟨(R Z2836 u103 103),Z7231,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4510 u63 63) u127 127),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1567 29),(R (R Z5652 u63 63) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6542,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3041,(R Z7539 u40 40),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3465,(R Z7744 u40 40),(R u1 Z101 1)⟩,⟨Z1134,(R Z5113 u78 78),Z1134,Z1134⟩,⟨(R Z1844 u40 40),Z5974,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2513 113),(R Z6832 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3735,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1293 93),(R (R (R Z5291 u63 63) u103 103) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1989,Z6132,Z1989,Z1989⟩,⟨(R u49 Z2682 49),(R Z7012 u40 40),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u12 Z567 12),(R (R (R Z4188 u63 63) u78 78) u127 127),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1471 29),(R (R Z5531 u63 63) u127 127),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2209,Z6424,Z2209,Z2209⟩,⟨(R u128 Z2871 128),Z7275,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z4586 u63 63) u127 127),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5711,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u109 Z2317 109),Z6584,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7589 u40 40),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3531,Z7780,(R u12 (R u8 Z146 8) 12)⟩,⟨Z1167,(R Z5150 u78 78),Z1167,Z1167⟩,⟨Z1860,Z6008,Z1860,Z1860⟩,⟨(R u49 Z2530 49),(R Z6861 u40 40),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z429,Z3793,Z429,Z429⟩,⟨Z1346,Z5426,Z1346,Z1346⟩,⟨(R Z2082 u72 72),Z6186,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2754,Z7088,Z2754,Z2754⟩⟩,⟨⟨(R Z692 u16 16),Z4344,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1492 93),Z5566,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2232,Z6466,Z2232,Z2232⟩,⟨(R u113 Z2921 113),(R Z7344 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u84 Z1022 84),(R Z4643 u103 103),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1712,(R (R Z5773 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u45 Z2335 45),(R Z6624 u40 40),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u128 Z3305 128),(R Z7639 u28 28),(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36999 ok36999)
