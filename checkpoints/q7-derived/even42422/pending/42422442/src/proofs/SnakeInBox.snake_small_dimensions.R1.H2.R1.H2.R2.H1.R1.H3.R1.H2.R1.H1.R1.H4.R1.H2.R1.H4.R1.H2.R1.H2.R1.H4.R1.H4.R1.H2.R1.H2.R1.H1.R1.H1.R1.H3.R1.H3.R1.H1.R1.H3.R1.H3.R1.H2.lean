import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s37001 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391773) (lf 8781541969884674048014) (lf 57349)) (node (lf 1288063580369010702) (lf 864790088998453300) (lf 1153055660864077932) (lf 1288063580369010702)) (node (lf 17248559295) (lf 109961766567966) (lf 17248559295) (lf 17248559295)) (node (lf 8389369885) (lf 1130538756467507222) (lf 8389369885) (lf 8389369885))) (node (node (lf 1677795335) (lf 3457357) (lf 8707836062781040951318) (lf 1677795335)) (node (lf 15772016811) (lf 13691543628) (lf 15772016811) (lf 15772016811)) (node (lf 119311039013061) (lf 864786793483468846) (lf 119311039013061) (lf 119311039013061)) (node (lf 6778560549) (lf 1130537659237564472) (lf 6778560549) (lf 6778560549))) (node (node (lf 1543675923) (lf 3391869) (lf 135254426697816) (lf 1543675923)) (node (lf 101716973740197) (lf 95667712540696) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839167571) (lf 8265060184905422045248) (lf 5839167571) (lf 5839167571)) (node (lf 139104127639725) (lf 90169080578056) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 118208171532423) (lf 1134996726765027356) (lf 1044949475913433156) (lf 118208171532423)) (node (lf 11584834534455200006170) (lf 7084360458003596869660) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 9076798002144061571270) (lf 1130512367248523272) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13798700558169410289718) (lf 7969669056758351577100) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1204363) (lf 3326245) (lf 1153056754067488782) (lf 1204363)) (node (lf 1351717) (lf 1135006073083625524) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 7822203208151649861676) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 193520556802136) (lf 14496784472) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 5033287691) (lf 3490135) (lf 107763280150566) (lf 5033287691)) (node (lf 12684992653) (lf 14362632278) (lf 12684992653) (lf 12684992653)) (node (lf 630859) (lf 11677859886) (lf 630859) (lf 630859)) (node (lf 7047274535) (lf 1044943975603830854) (lf 7047274535) (lf 7047274535))) (node (node (lf 29139004465157) (lf 734172511369134104) (lf 17181884534) (lf 29139004465157)) (node (lf 9002857884217955877012) (lf 8265006119719660945432) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762089264516544363790356) (lf 138551351017536) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7584210991) (lf 7305658325498614562824) (lf 7584210991) (lf 7584210991))) (node (node (lf 31337759285257) (lf 963857187447791646) (lf 1153055658179723332) (lf 31337759285257)) (node (lf 9224227824150015983770) (lf 864776897878818844) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 53332287234073) (lf 1130512367516958732) (lf 53332287234073) (lf 53332287234073)) (node (lf 141304224719037) (lf 7969885229540465754124) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 4630814725) (lf 3408183) (lf 1153030366190682132) (lf 4630814725)) (node (lf 10847144912193109418018) (lf 963875884313002048) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 6912794631) (lf 100067101294636) (lf 6912794631) (lf 6912794631)) (node (lf 1153045214564909264) (lf 2097179) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 112710479093899) (lf 3514795) (lf 130854232637496) (lf 112710479093899)) (node (lf 11745419407) (lf 16913031292) (lf 11745419407) (lf 11745419407)) (node (lf 114912724082885) (lf 9298077846437966217268) (lf 114912724082885) (lf 114912724082885)) (node (lf 9076870068535266164902) (lf 1130534362850115672) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117108525670533) (lf 954846689523949592) (lf 8707836071577133973542) (lf 117108525670533)) (node (lf 135801968320663) (lf 123155503644696) (lf 135801968320663) (lf 135801968320663)) (node (lf 9003002018649834406084) (lf 1008918474234003532) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443662547) (lf 7969885227341442498568) (lf 16443662547) (lf 16443662547))) (node (node (lf 119309428007061) (lf 864785690951942188) (lf 1153052359779008582) (lf 119309428007061)) (node (lf 12685058221) (lf 123155772080156) (lf 12685058221) (lf 12685058221)) (node (lf 1008925627905638552) (lf 1130531059349127182) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 141304157438144) (lf 9076473702282449567758) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 1543626759) (lf 3178821) (lf 118757322850326) (lf 1543626759)) (node (lf 1515685) (lf 109962102440008) (lf 1515685) (lf 1515685)) (node (lf 57729259986953) (lf 117659287601196) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925315) (lf 1130511269750145062) (lf 1925315) (lf 1925315))) (node (node (lf 3154370575) (lf 3457393) (lf 129755660517446) (lf 3154370575)) (node (lf 16308936883) (lf 711652311524687896) (lf 16308936883) (lf 16308936883)) (node (lf 8707854107422429315212) (lf 9298023804341949300790) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224444023324234301610) (lf 76974940848136) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 84023517546408279848181778) (lf 864776894858919964) (lf 1044949475108126776) (lf 84023517546408279848181778)) (node (lf 12416639157) (lf 6420241642551826022428) (lf 12416639157) (lf 12416639157)) (node (lf 12618104419007622332438) (lf 1135030259722092640) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 139104664576181) (lf 9002983960264349253640) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1286173) (lf 810743601377476654) (lf 1099008065410072684) (lf 1286173)) (node (lf 516127) (lf 783713204097630238) (lf 516127) (lf 516127)) (node (lf 1728715) (lf 1130533258775068692) (lf 1728715) (lf 1728715)) (node (lf 3178761) (lf 6789149494732342476814) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 286727) (lf 3522845) (lf 1107999867072856078) (lf 286727)) (node (lf 855771350710796430) (lf 918833290969448500) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1153027620231151800) (lf 9298077834343338311710) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101304989) (lf 11141341222) (lf 15101304989) (lf 15101304989))) (node (node (lf 4899151881) (lf 3408207) (lf 9076897045045469675542) (lf 4899151881)) (node (lf 59926403964965) (lf 1135019269370642508) (lf 59926403964965) (lf 59926403964965)) (node (lf 119310502109321) (lf 900815590502498350) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241445) (lf 138002669535300) (lf 15638241445) (lf 15638241445))) (node (node (lf 14161191059) (lf 3506557) (lf 134155988795496) (lf 14161191059)) (node (lf 134702322573461) (lf 810731503327019032) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309199059) (lf 7896161332227578953792) (lf 16309199059) (lf 16309199059)) (node (lf 139104127393965) (lf 108860778528776) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7895918115861830975622) (lf 810737553727979550) (lf 1107999870696734788) (lf 7895918115861830975622)) (node (lf 1548443) (lf 98966515908636) (lf 1548443) (lf 1548443)) (node (lf 9076798002144061472918) (lf 1130531058946473992) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 135805928259766) (lf 101164465455116) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 1597587) (lf 3309863) (lf 107762072190996) (lf 1597587)) (node (lf 10773348927598900822020) (lf 900819985864613942) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 112713432342661) (lf 7084360466799689891884) (lf 112713432342661) (lf 112713432342661)) (node (lf 23623114840) (lf 16846225512) (lf 23623114840) (lf 23623114840))) (node (node (lf 11476787339) (lf 3359067) (lf 127554489745446) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 123158389456992) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1053954476615417994) (lf 7896026217641687826484) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7986798631) (lf 1130537660177088582) (lf 7986798631) (lf 7986798631))) (node (node (lf 86321931657363) (lf 810737553325326360) (lf 1153049058962374692) (lf 86321931657363)) (node (lf 34638441930791) (lf 900803495874592792) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974726248130400518164) (lf 117661166649416) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 131407344877742) (lf 1153012773199069192) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10330573011789929414664) (lf 107212987826206) (lf 1062963874557165638) (lf 10330573011789929414664)) (node (lf 4362575901) (lf 7822338307344378200092) (lf 4362575901) (lf 4362575901)) (node (lf 123709622509781) (lf 1130533258238197772) (lf 123709622509781) (lf 123709622509781)) (node (lf 9445872513900345131196) (lf 1071971069919608844) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13221568645) (lf 3277113) (lf 140751448211476) (lf 13221568645)) (node (lf 12282355879) (lf 105560633008192) (lf 12282355879) (lf 12282355879)) (node (lf 127008023044231) (lf 7896071249239915102252) (lf 127008023044231) (lf 127008023044231)) (node (lf 942183) (lf 1130504672546062372) (lf 942183) (lf 942183))) (node (node (lf 112711552835717) (lf 3260771) (lf 108864805060676) (lf 112711552835717)) (node (lf 96218744414351) (lf 7526974227183351070744) (lf 96218744414351) (lf 96218744414351)) (node (lf 112713566560397) (lf 963869283820683316) (lf 112713566560397) (lf 112713566560397)) (node (lf 1621353597059760200) (lf 140754334449752) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7822122132367603810436) (lf 10201096216) (lf 1153052357631524902) (lf 7822122132367603810436)) (node (lf 9076626847213796245654) (lf 138548666662936) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002017000365523092) (lf 138552156323916) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16309182643) (lf 9076689871766028861448) (lf 16309182643) (lf 16309182643))) (node (node (lf 972878684850667668) (lf 954857689941966892) (lf 1044953874765250648) (lf 972878684850667668)) (node (lf 16980091053) (lf 6641602572536254922782) (lf 16980091053) (lf 16980091053)) (node (lf 761939) (lf 1130538755930636302) (lf 761939) (lf 761939)) (node (lf 3219847) (lf 107761669537806) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4765048839) (lf 3342661) (lf 134150485868566) (lf 4765048839)) (node (lf 15637717129) (lf 13423370312) (lf 15637717129) (lf 15637717129)) (node (lf 57730333745161) (lf 11543642156) (lf 57730333745161) (lf 57730333745161)) (node (lf 1597603) (lf 1130531060959739942) (lf 1597603) (lf 1597603))) (node (node (lf 86871016292486) (lf 3539315) (lf 17181491270) (lf 86871016292486)) (node (lf 1482805) (lf 6715389545532692463640) (lf 1482805) (lf 1482805)) (node (lf 7449665551) (lf 116560447045686) (lf 7449665551) (lf 7449665551)) (node (lf 59930564993069) (lf 1152999579059339272) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 100615582834835) (lf 918820090991370268) (lf 1107999869891428408) (lf 100615582834835)) (node (lf 12416639129) (lf 7527046286976412385308) (lf 12416639129) (lf 12416639129)) (node (lf 122610110881991) (lf 137999849668635) (lf 122610110881991) (lf 122610110881991)) (node (lf 134705544077493) (lf 9076842994153359736840) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10478164998020038606860) (lf 954858784151855150) (lf 140753998839926) (lf 10478164998020038606860)) (node (lf 12819292335) (lf 98966650126366) (lf 12819292335) (lf 12819292335)) (node (lf 1663131) (lf 10066550806) (lf 1663131) (lf 1663131)) (node (lf 3375377) (lf 8781478919489890746382) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1138821) (lf 3473695) (lf 8781623034677966864398) (lf 1138821)) (node (lf 8191210140077751713934) (lf 954870335466537012) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 614467) (lf 963857189192777758) (lf 614467) (lf 614467)) (node (lf 16980353229) (lf 13154607172) (lf 16980353229) (lf 16980353229))) (node (node (lf 13490004103) (lf 3391829) (lf 13959987236) (lf 13490004103)) (node (lf 11068532865973856059428) (lf 116555749425219) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128107132035209) (lf 112161863598126) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443547845) (lf 1130531062973005892) (lf 16443547845) (lf 16443547845))) (node (node (lf 7748434236364146507923) (lf 3408255) (lf 134156257230956) (lf 7748434236364146507923)) (node (lf 134702591025301) (lf 7379517368183718068248) (lf 134702591025301) (lf 134702591025301)) (node (lf 8929188018558074372242) (lf 9298113881832055013440) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135037413930401964) (lf 129751499767816) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 7896026205551422750854) (lf 864780749256523806) (lf 9076770969544670511172) (lf 7896026205551422750854)) (node (lf 1564827) (lf 7822239228152575868956) (lf 1564827) (lf 1564827)) (node (lf 48934106603593) (lf 1130538755527983112) (lf 48934106603593) (lf 48934106603593)) (node (lf 1112522164304265398) (lf 118756651761676) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1409359877) (lf 3359023) (lf 127553281785876) (lf 1409359877)) (node (lf 12148056197) (lf 13087719478) (lf 12148056197) (lf 12148056197)) (node (lf 117111747289221) (lf 8264952087519248678956) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709890961617) (lf 15973179502) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1155085) (lf 3490139) (lf 135251071254566) (lf 1155085)) (node (lf 11142112669538808283150) (lf 1135030259721961539) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 59929625468997) (lf 7896071253637961613364) (lf 59929625468997) (lf 59929625468997)) (node (lf 15638257863) (lf 127557308735592) (lf 15638257863) (lf 15638257863))) (node (node (lf 117108525670547) (lf 864780748853870616) (lf 936857585284857894) (lf 117108525670547)) (node (lf 65424633159703) (lf 918817894384107544) (lf 65424633159703) (lf 65424633159703)) (node (lf 117112149942421) (lf 1135017065582559304) (lf 117112149942421) (lf 117112149942421)) (node (lf 131407344877742) (lf 7305793433487435923464) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 84122774184073) (lf 1134993975838007326) (lf 140751448621126) (lf 84122774184073)) (node (lf 8389107765) (lf 9298077833243826683932) (lf 8389107765) (lf 8389107765)) (node (lf 123709622509721) (lf 10403037198) (lf 123709622509721) (lf 123709622509721)) (node (lf 25636552814) (lf 1153049057351761932) (lf 25636552814) (lf 25636552814)))) (node (node (node (lf 11074183301) (lf 3350935) (lf 1153052356423565332) (lf 11074183301)) (node (lf 15503646887) (lf 13087801408) (lf 15503646887) (lf 15503646887)) (node (lf 8486466154191170060422) (lf 109962706092076) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990885) (lf 1130522264732368932) (lf 1990885) (lf 1990885))) (node (node (lf 918828891447050372) (lf 3211625) (lf 129755526299716) (lf 918828891447050372)) (node (lf 12953444525) (lf 85772107743256) (lf 12953444525) (lf 12953444525)) (node (lf 130306960662733) (lf 1135006070466281524) (lf 130306960662733) (lf 130306960662733)) (node (lf 15638241481) (lf 140753058881640) (lf 15638241481) (lf 15638241481))) (node (node (lf 7822230220957885309060) (lf 734173611149213724) (lf 7969876246530466807864) (lf 7822230220957885309060)) (node (lf 35737953558581) (lf 7084261378811794538524) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106488855) (lf 123159530176596) (lf 48934106488855) (lf 48934106488855)) (node (lf 68727329415221) (lf 1062963870396416008) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 237595) (lf 94568939651116) (lf 1108004269548552280) (lf 237595)) (node (lf 4362592303) (lf 7895981169550786134046) (lf 4362592303) (lf 4362592303)) (node (lf 1810643) (lf 16845537300) (lf 1810643) (lf 1810643)) (node (lf 3326211) (lf 127552879132686) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355786375) (lf 3293511) (lf 936839992024809494) (lf 13355786375)) (node (lf 15637880969) (lf 954875282128011340) (lf 15637880969) (lf 15637880969)) (node (lf 128106595147973) (lf 98967723868206) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852597349) (lf 1130538757541249062) (lf 7852597349) (lf 7852597349))) (node (node (lf 783713206178758790) (lf 3162487) (lf 15973613678) (lf 783713206178758790)) (node (lf 33538930286629) (lf 7895981166252251250712) (lf 33538930286629) (lf 33538930286629)) (node (lf 183625824419854) (lf 1008906379606097974) (lf 183625824419854) (lf 183625824419854)) (node (lf 68727060930605) (lf 1153002877594271752) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 118208171548823) (lf 954870333855924252) (lf 9076897063737167347768) (lf 118208171548823)) (node (lf 12953526425) (lf 94568469331996) (lf 12953526425) (lf 12953526425)) (node (lf 135804250415255) (lf 1130485978969063432) (lf 135804250415255) (lf 135804250415255)) (node (lf 1103514964915290292) (lf 1153052355618258952) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 846763051944411276) (lf 11678277678) (lf 1153051261475323992) (lf 846763051944411276)) (node (lf 1581121) (lf 100066161770526) (lf 1581121) (lf 1581121)) (node (lf 6510321741) (lf 1130494776001740822) (lf 6510321741) (lf 6510321741)) (node (lf 3522833) (lf 936856484162600974) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1138823) (lf 3195173) (lf 9003083042754686468110) (lf 1138823)) (node (lf 1351843) (lf 98963563241524) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 9298167906335885885470) (lf 1663171) (lf 1663171)) (node (lf 15101321375) (lf 16845946950) (lf 15101321375) (lf 15101321375))) (node (node (lf 13490135177) (lf 3359063) (lf 130852890460196) (lf 13490135177)) (node (lf 11611234445) (lf 14228676692) (lf 11611234445) (lf 11611234445)) (node (lf 8560262138234951729288) (lf 117659421818926) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1892455) (lf 1130538759554515012) (lf 1892455) (lf 1892455))) (node (node (lf 29139004497941) (lf 3539327) (lf 135255903092846) (lf 29139004497941)) (node (lf 6936804533563976614036) (lf 7379562404179991855128) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48933972254741) (lf 1008911877164236864) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584211051) (lf 17180983304) (lf 7584211051) (lf 7584211051))) (node (node (lf 48929945346069) (lf 918823944785068062) (lf 1153049061109858372) (lf 48929945346069)) (node (lf 2056371) (lf 7527136358968959959068) (lf 2056371) (lf 2056371)) (node (lf 48934106505241) (lf 10403020812) (lf 48934106505241) (lf 48934106505241)) (node (lf 2072701) (lf 134149814779916) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2483134469) (lf 3375413) (lf 135249863294996) (lf 2483134469)) (node (lf 1368103) (lf 918839888039215168) (lf 1368103) (lf 1368103)) (node (lf 8412670170696942895236) (lf 7084369473998944649260) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9445746397716005191888) (lf 16846323828) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 5167620109) (lf 3408225) (lf 13960151096) (lf 5167620109)) (node (lf 11745452199) (lf 138546787516483) (lf 11745452199) (lf 11745452199)) (node (lf 12249124496039062568972) (lf 7896107282434980642868) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040911015) (lf 17181573275) (lf 16040911015) (lf 16040911015))) (node (node (lf 99516071190661) (lf 900803493190197272) (lf 1071971071664439334) (lf 99516071190661)) (node (lf 135802102669463) (lf 9298113859841822457880) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704738771093) (lf 116561923440716) (lf 134704738771093) (lf 134704738771093)) (node (lf 202317723697256) (lf 8707745983091911983112) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 119307280507017) (lf 810742501865848876) (lf 9076770970644182138950) (lf 119307280507017)) (node (lf 12953559221) (lf 9298113862040845713436) (lf 12953559221) (lf 12953559221)) (node (lf 119311307448473) (lf 1130504671069667342) (lf 119311307448473) (lf 119311307448473)) (node (lf 141304224555201) (lf 6124994650483552600078) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1006706695) (lf 3473729) (lf 101165136543766) (lf 1006706695)) (node (lf 1368229) (lf 918844280247222339) (lf 1368229) (lf 1368229)) (node (lf 57729259987013) (lf 9298077842039919706156) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990887) (lf 1130538757407031332) (lf 1990887) (lf 1990887))) (node (node (lf 122887) (lf 3244397) (lf 17181474884) (lf 122887)) (node (lf 3691421747) (lf 7084261376612771282968) (lf 3691421747) (lf 3691421747)) (node (lf 130305886822541) (lf 7822284278442500816950) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040960235) (lf 1130537662861443182) (lf 16040960235) (lf 16040960235))) (node (node (lf 47832447000599) (lf 878297595318222876) (lf 7969885253729721565240) (lf 47832447000599)) (node (lf 1405154423445291032) (lf 8264852999531353325596) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 65426780905495) (lf 123159664394326) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329169461) (lf 140751448113160) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1286299) (lf 13087637548) (lf 1099005866386817128) (lf 1286299)) (node (lf 4228309023) (lf 9297933719155262193694) (lf 4228309023) (lf 4228309023)) (node (lf 1827027) (lf 1130512368053829652) (lf 1827027) (lf 1827027)) (node (lf 3482023) (lf 135249460641806) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208417415) (lf 3457353) (lf 1153030366324899862) (lf 11208417415)) (node (lf 11745468587) (lf 1008918473160097859) (lf 11745468587) (lf 11745468587)) (node (lf 114912455614601) (lf 9297978763947629002798) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693637) (lf 1130522266074546232) (lf 7315693637) (lf 7315693637))) (node (node (lf 18253725708) (lf 3449251) (lf 127557845188696) (lf 18253725708)) (node (lf 64325524299813) (lf 9297933715856727310360) (lf 64325524299813) (lf 64325524299813)) (node (lf 15034097868) (lf 109964048269376) (lf 15034097868) (lf 15034097868)) (node (lf 68726792233005) (lf 936831194992132104) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 100615985488019) (lf 107212853608476) (lf 9002902928456405270596) (lf 100615985488019)) (node (lf 499739) (lf 7895990175650529263644) (lf 499739) (lf 499739)) (node (lf 135804653068487) (lf 1130493675550572552) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986896983) (lf 8781289767206029213708) (lf 7986896983) (lf 7986896983))) (node (node (lf 8117414155484147122316) (lf 1135014320159031342) (lf 9003074085033454960744) (lf 8117414155484147122316)) (node (lf 175926223028284) (lf 8265006123018195828766) (lf 175926223028284) (lf 175926223028284)) (node (lf 8389369941) (lf 1130531059885998102) (lf 8389369941) (lf 8389369941)) (node (lf 3277079) (lf 1153029266276384782) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 155653) (lf 3440925) (lf 1153030365788028942) (lf 155653)) (node (lf 10551816850382935736334) (lf 878307492533633076) (lf 1153056760509939822) (lf 10551816850382935736334)) (node (lf 12953559225) (lf 7896125284738862252062) (lf 12953559225) (lf 12953559225)) (node (lf 15101305045) (lf 11006148635) (lf 15101305045) (lf 15101305045))) (node (node (lf 4899020807) (lf 3490125) (lf 1153040261929697302) (lf 4899020807)) (node (lf 15771984011) (lf 13690830915) (lf 15771984011) (lf 15771984011)) (node (lf 128107132035269) (lf 105564793733166) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906709733) (lf 1130538758749208632) (lf 15906709733) (lf 15906709733))) (node (node (lf 82814444134824463330082835) (lf 3416479) (lf 17181638744) (lf 82814444134824463330082835)) (node (lf 101716973740181) (lf 9297942723055982067736) (lf 101716973740181) (lf 101716973740181)) (node (lf 7718215763) (lf 918839884616663104) (lf 7718215763) (lf 7718215763)) (node (lf 130307900154029) (lf 91268592222216) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118209782210711) (lf 1134992876326379548) (lf 1062963874422947908) (lf 118209782210711)) (node (lf 1564861) (lf 7527082315773431414812) (lf 1564861) (lf 1564861)) (node (lf 8191327264458147414166) (lf 114359612276744) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 135805995245751) (lf 9076473701182937939980) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1335435) (lf 3162407) (lf 82473304375316) (lf 1335435)) (node (lf 55528894341157) (lf 1135006070465912884) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115941660810297348) (lf 8264925065921484406828) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 193520556802136) (lf 16846094424) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 9597722763) (lf 3539287) (lf 108862791794726) (lf 9597722763)) (node (lf 15906349229) (lf 14362001475) (lf 15906349229) (lf 15906349229)) (node (lf 15772262603) (lf 138550143057966) (lf 15772262603) (lf 15772262603)) (node (lf 7986864231) (lf 1130531063107223622) (lf 7986864231) (lf 7986864231))) (node (node (lf 46731190509573) (lf 702645109250031640) (lf 1153029267752779812) (lf 46731190509573)) (node (lf 9002857885867424645268) (lf 864774698855563288) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726248130400632852) (lf 112163608428616) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7449960495) (lf 936839991085285384) (lf 7449960495) (lf 7449960495))) (node (node (lf 48929945329673) (lf 1008895937332641822) (lf 1153056757691367492) (lf 48929945329673)) (node (lf 1548349) (lf 105563585773596) (lf 1548349) (lf 1548349)) (node (lf 12691792317210438565960) (lf 972862741059141644) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 141304224653533) (lf 9076689873965052117004) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 9463472261) (lf 3424567) (lf 972891878654148628) (lf 9463472261)) (node (lf 10847144907794593103878) (lf 1008911880586788928) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217821732469624815622) (lf 9297978762848117375020) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1153045214430691536) (lf 2097307) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 112711552835723) (lf 3539297) (lf 134152767569976) (lf 112711552835723)) (node (lf 16040452263) (lf 6346382606463792283672) (lf 16040452263) (lf 16040452263)) (node (lf 130306155323595) (lf 954862084565925940) (lf 130306155323595) (lf 130306155323595)) (node (lf 1908841) (lf 1130537661385048152) (lf 1908841) (lf 1908841))) (node (node (lf 117110136348821) (lf 1008913529116033048) (lf 1153040263003439142) (lf 117110136348821)) (node (lf 7010591510958326464662) (lf 9298167903037351002136) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8117540287063797563540) (lf 123158993305676) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443662515) (lf 8560181037701221892104) (lf 16443662515) (lf 16443662515))) (node (node (lf 119309428007049) (lf 878307491996762156) (lf 9076897071433748742214) (lf 119309428007049)) (node (lf 12685058205) (lf 10469900316) (lf 12685058205) (lf 12685058205)) (node (lf 977398781112287384) (lf 1130533258372415502) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 17248813248) (lf 90169483231246) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 2617368583) (lf 3195205) (lf 127553416003606) (lf 2617368583)) (node (lf 1351817) (lf 109964249923656) (lf 1351817) (lf 1351817)) (node (lf 57730333745221) (lf 1008900882047959084) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925283) (lf 1130512369261789222) (lf 1925283) (lf 1925283))) (node (node (lf 96217938911371) (lf 3482023) (lf 130855172161606) (lf 96217938911371)) (node (lf 12282388627) (lf 86871619387416) (lf 12282388627) (lf 12282388627)) (node (lf 7449698375) (lf 7896107283534492270646) (lf 7449698375) (lf 7449698375)) (node (lf 1941613) (lf 8707493781512778776584) (lf 1941613) (lf 1941613))) (node (node (lf 84023517546404981246148614) (lf 900805692213452828) (lf 1062963873617641528) (lf 84023517546404981246148614)) (node (lf 101717107974297) (lf 6641602571436743295004) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311441748167) (lf 138553498501216) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664461525) (lf 9076770936559321677832) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10478020865789331144716) (lf 819750800632234030) (lf 1108016364176457838) (lf 10478020865789331144716)) (node (lf 12953575607) (lf 95668115193886) (lf 12953575607) (lf 12953575607)) (node (lf 2056403) (lf 1130534358286712852) (lf 2056403) (lf 2056403)) (node (lf 3211529) (lf 8781397854696597929998) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 548871) (lf 3359007) (lf 140751448162318) (lf 548871)) (node (lf 999886538786652302) (lf 918833285130903604) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1597507) (lf 954849989938020382) (lf 1597507) (lf 1597507)) (node (lf 14832804045) (lf 16845684774) (lf 14832804045) (lf 14832804045))) (node (node (lf 9740205143286557491204) (lf 3457359) (lf 91270471270436) (lf 9740205143286557491204)) (node (lf 33538124849165) (lf 963886874261880899) (lf 33538124849165) (lf 33538124849165)) (node (lf 128106595131529) (lf 109962840309806) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443613413) (lf 972885282054144068) (lf 16443613413) (lf 16443613413))) (node (node (lf 12013723795) (lf 3539325) (lf 135255500439656) (lf 12013723795)) (node (lf 103916265447573) (lf 98966247473176) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295916691) (lf 8265096213702441074752) (lf 14295916691) (lf 14295916691)) (node (lf 1135037413930598604) (lf 13959757832) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 7896026205551489900690) (lf 810734798842003486) (lf 140751448604740) (lf 7896026205551489900690)) (node (lf 2056381) (lf 9297969746852769595420) (lf 2056381) (lf 2056381)) (node (lf 9076798001593970114710) (lf 1130533257969762312) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805928128694) (lf 107761535320076) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 7158066364012550996100) (lf 3326247) (lf 108861583835156) (lf 7158066364012550996100)) (node (lf 88255274414894044026257412) (lf 954863182198366262) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125908377215173) (lf 7527082324569524437036) (lf 125908377215173) (lf 125908377215173)) (node (lf 123710025179345) (lf 15838961772) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 13624270987) (lf 3391835) (lf 129753513033766) (lf 13624270987)) (node (lf 1433647) (lf 15033720928) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 100067638165556) (lf 1679437) (lf 1679437)) (node (lf 6912794663) (lf 1130538759688732742) (lf 6912794663) (lf 6912794663))) (node (node (lf 99516071190675) (lf 810731500307120152) (lf 1153051257985663012) (lf 99516071190675)) (node (lf 31339772698647) (lf 109961363914776) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311307530437) (lf 9298122893429356281928) (lf 119311307530437) (lf 119311307530437)) (node (lf 131407344877742) (lf 936849886690082824) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10330573028832560988180) (lf 10940039198) (lf 1071971073811923014) (lf 10330573028832560988180)) (node (lf 8389140541) (lf 7896125283639350624284) (lf 8389140541) (lf 8389140541)) (node (lf 119311441764553) (lf 1130537656284774412) (lf 119311441764553) (lf 119311441764553)) (node (lf 9445872513900345000124) (lf 8707836057283482812428) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 10000375941) (lf 3391803) (lf 8707836061681529323540) (lf 10000375941)) (node (lf 11745419399) (lf 107215269527616) (lf 11745419399) (lf 11745419399)) (node (lf 1035945575462789314) (lf 8265006130714777223212) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 106994141370981130044981282) (lf 1130511269615927332) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112711552966797) (lf 3309923) (lf 13960249412) (lf 112711552966797)) (node (lf 131403384971431) (lf 7895909108658213191704) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510062301381) (lf 117659824472116) (lf 121510062301381) (lf 121510062301381)) (node (lf 1621357445551800392) (lf 1130533264412213352) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 7822230220957885309074) (lf 13087473688) (lf 9076897053841562697766) (lf 7822230220957885309074)) (node (lf 9076653869361651826838) (lf 6346391615862070296604) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002018649834291348) (lf 963886876006727764) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9224480056519836713138) (lf 1153030365385375752) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7969822186296669536392) (lf 954857684640227372) (lf 1062968273274765400) (lf 7969822186296669536392)) (node (lf 16980091037) (lf 6715389548831227346974) (lf 16980091037) (lf 16980091037)) (node (lf 761931) (lf 140754333843470) (lf 761931) (lf 761931)) (node (lf 3285391) (lf 108861181181966) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9597689991) (lf 3162439) (lf 135249997512726) (lf 9597689991)) (node (lf 1515657) (lf 1135017068199903304) (lf 1515657) (lf 1515657)) (node (lf 12101460469257547055112) (lf 138550008840236) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 8929278100447367282850) (lf 1130533259983028262) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95667109314694) (lf 3277173) (lf 14497218648) (lf 95667109314694)) (node (lf 31339638579237) (lf 7084324427007554584600) (lf 31339638579237) (lf 31339638579237)) (node (lf 183625824419910) (lf 963870383332311094) (lf 183625824419910) (lf 183625824419910)) (node (lf 62129722662989) (lf 81372987424776) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 118207768879251) (lf 918841536836894748) (lf 140751448506424) (lf 118207768879251)) (node (lf 12953526453) (lf 7895981168451274506268) (lf 12953526453) (lf 12953526453)) (node (lf 122610110881943) (lf 1130480481410842632) (lf 122610110881943) (lf 122610110881943)) (node (lf 1135041812513980628) (lf 1153049057083326472) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 85837127663780156267462668) (lf 1008901984982138926) (lf 8707908156658962727000) (lf 85837127663780156267462668)) (node (lf 12819292319) (lf 7084369466302363254814) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956932425629850) (lf 10403102742) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3408145) (lf 9076626824669780443150) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1204357) (lf 3490079) (lf 1153040261392826382) (lf 1204357)) (node (lf 1335331) (lf 1008905279020490804) (lf 1335331) (lf 1335331)) (node (lf 680003) (lf 117658348077086) (lf 680003) (lf 680003)) (node (lf 14832738461) (lf 16845930564) (lf 14832738461) (lf 14832738461))) (node (node (lf 10268778629) (lf 3424597) (lf 118758262374436) (lf 10268778629)) (node (lf 11068532857727317475340) (lf 116561319690324) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8560262142083443769540) (lf 954858786031042606) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443547813) (lf 1130533261996294212) (lf 16443547813) (lf 16443547813))) (node (node (lf 1220629) (lf 3441023) (lf 135255768875116) (lf 1220629)) (node (lf 103915996881045) (lf 7527091320773662916632) (lf 103915996881045) (lf 103915996881045)) (node (lf 1744981) (lf 8265105220901695832128) (lf 1744981) (lf 1744981)) (node (lf 9298226494919463764140) (lf 130851011411976) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1253401) (lf 864777994370547742) (lf 1153040265016705092) (lf 1253401)) (node (lf 2056383) (lf 8264961085922410414108) (lf 2056383) (lf 2056383)) (node (lf 48934106603545) (lf 140747891343368) (lf 48934106603545) (lf 48934106603545)) (node (lf 2072827) (lf 127552744914956) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2483101701) (lf 3457327) (lf 129752305074196) (lf 2483101701)) (node (lf 15369412773) (lf 1135007169977540662) (lf 15369412773) (lf 15369412773)) (node (lf 8412670172896167502018) (lf 810742498443296812) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 141302345474265) (lf 16846274670) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 1946263563) (lf 3539291) (lf 17181229094) (lf 1946263563)) (node (lf 11142328842320922066958) (lf 1335408) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 59928551661581) (lf 864790092018352180) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257831) (lf 138004548681836) (lf 15638257831) (lf 15638257831))) (node (node (lf 86321931657349) (lf 864774695835664408) (lf 1153030367398641702) (lf 86321931657349)) (node (lf 93696104730989123407855638) (lf 112160387203096) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510599237829) (lf 138551887888456) (lf 121510599237829) (lf 121510599237829)) (node (lf 62129856946281) (lf 936856483759947784) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 101715094462613) (lf 1135014319085289502) (lf 8560262136579375169606) (lf 101715094462613)) (node (lf 4094009373) (lf 8265096193911231774748) (lf 4094009373) (lf 4094009373)) (node (lf 119311441666201) (lf 16845488142) (lf 119311441666201) (lf 119311441666201)) (node (lf 25636552766) (lf 1153051256375050252) (lf 25636552766) (lf 25636552766)))) (node (node (node (lf 13221666949) (lf 3375425) (lf 1153055654958497812) (lf 13221666949)) (node (lf 100617059360903) (lf 1135012670153392192) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035945575395639430) (lf 7896125292435443646508) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876163) (lf 1130533259848810532) (lf 1876163) (lf 1876163))) (node (node (lf 918828892453707914) (lf 3260777) (lf 130855037943876) (lf 918828892453707914)) (node (lf 1581231) (lf 9297861658262689251352) (lf 1581231) (lf 1581231)) (node (lf 130306155323533) (lf 138550545711156) (lf 130306155323533) (lf 130306155323533)) (node (lf 128108541542600) (lf 140754334580840) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1237015) (lf 711654507528044572) (lf 8560172056890246201400) (lf 1237015)) (node (lf 31339772813337) (lf 7526983236581629083676) (lf 31339772813337) (lf 31339772813337)) (node (lf 65426915254295) (lf 14227996756) (lf 65426915254295) (lf 65426915254295)) (node (lf 64329148440629) (lf 1071971069651173384) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 253979) (lf 107213927350316) (lf 140751985573976) (lf 253979)) (node (lf 4362592287) (lf 8264916051025648255006) (lf 4362592287) (lf 4362592287)) (node (lf 1810635) (lf 1130493676355878932) (lf 1810635) (lf 1810635)) (node (lf 3350935) (lf 129751902421006) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134610055) (lf 3342663) (lf 936849887629606934) (lf 10134610055)) (node (lf 1044936279761125512) (lf 954875276826345539) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 110514274869385) (lf 7084369475098456277038) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047258181) (lf 1130511270958104632) (lf 7047258181) (lf 7047258181))) (node (node (lf 1006739465) (lf 3252619) (lf 16376266868) (lf 1006739465)) (node (lf 31339638464533) (lf 8264916047727113371672) (lf 31339638464533) (lf 31339638464533)) (node (lf 183625824387086) (lf 123157516910646) (lf 183625824387086) (lf 183625824387086)) (node (lf 62129722466349) (lf 82472499068936) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 100615582834823) (lf 1008895937198424092) (lf 936857587298123844) (lf 100615582834823)) (node (lf 864792845495992472) (lf 9297933718055750565916) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 135804116164807) (lf 9127026696) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298262528114529304756) (lf 1153055654153191432) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 990878240020267148) (lf 11677491246) (lf 9076897081329353392216) (lf 990878240020267148)) (node (lf 1441187619047702584) (lf 9297978755151535980574) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8389402717) (lf 1130504671606538262) (lf 8389402717) (lf 8389402717)) (node (lf 3522835) (lf 7969876223440722624526) (lf 3522835) (lf 3522835))))) (node (node (node (node (lf 1204359) (lf 3227941) (lf 9076870019049658892302) (lf 1204359)) (node (lf 1368227) (lf 12080930868) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 10604118046) (lf 1728707) (lf 1728707)) (node (lf 14967038111) (lf 1704091) (lf 14967038111) (lf 14967038111))) (node (node (lf 900803497552822404) (lf 3408215) (lf 134151425392676) (lf 900803497552822404)) (node (lf 15906218155) (lf 1135023665269669972) (lf 15906218155) (lf 15906218155)) (node (lf 8560262142083443769480) (lf 1008901981559586862) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449944167) (lf 140754334285892) (lf 7449944167) (lf 7449944167))) (node (node (lf 46731190542357) (lf 116561319460899) (lf 17181818990) (lf 46731190542357)) (node (lf 9002857885867424759972) (lf 7527136356769936703512) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327403610133) (lf 123158187999296) (lf 64327403610133) (lf 64327403610133)) (node (lf 7584211047) (lf 7969732104954111623176) (lf 7584211047) (lf 7584211047))) (node (node (lf 31337759301641) (lf 918821190502998046) (lf 1153051260133146692) (lf 31337759301641)) (node (lf 1400987) (lf 7822284264148849655836) (lf 1400987) (lf 1400987)) (node (lf 53332287332425) (lf 16845471756) (lf 53332287332425) (lf 53332287332425)) (node (lf 1711436585662906428) (lf 135249326424076) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 4630618117) (lf 3391797) (lf 17181081620) (lf 4630618117)) (node (lf 30239724199943) (lf 918839882200670272) (lf 30239724199943) (lf 30239724199943)) (node (lf 8412670172895966150788) (lf 7822239236948668891180) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1013431976714764496) (lf 16509747227) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 5167751181) (lf 3440993) (lf 118759604551736) (lf 5167751181)) (node (lf 11745452175) (lf 138551552344176) (lf 11745452175) (lf 11745452175)) (node (lf 12249124504285601153036) (lf 109963242962996) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16577781959) (lf 1044953871208480856) (lf 16577781959) (lf 16577781959))) (node (node (lf 117108257235077) (lf 918823944382414872) (lf 1098992669428711462) (lf 117108257235077)) (node (lf 100617327796375) (lf 117657945423896) (lf 100617327796375) (lf 100617327796375)) (node (lf 134705007206597) (lf 9298113888429124780108) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986913395) (lf 9002893888271801679880) (lf 7986913395) (lf 7986913395))) (node (node (lf 119309428007063) (lf 810742495423397932) (lf 1153040265150922822) (lf 119309428007063)) (node (lf 12953559213) (lf 963856089681149980) (lf 12953559213) (lf 12953559213)) (node (lf 123709622395033) (lf 1130512367651176462) (lf 123709622395033) (lf 123709622395033)) (node (lf 17249042656) (lf 6789077437138304417806) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 1543577607) (lf 3506497) (lf 107762206408726) (lf 1543577607)) (node (lf 1515687) (lf 918844288233209928) (lf 1515687) (lf 1515687)) (node (lf 40136939708425) (lf 7896161321232462676012) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892547) (lf 140748495478820) (lf 1892547) (lf 1892547))) (node (node (lf 3154370575) (lf 3285391) (lf 13960265798) (lf 3154370575)) (node (lf 7717953587) (lf 7526983234382605828120) (lf 7717953587) (lf 7717953587)) (node (lf 8707854109071898132676) (lf 8265006136212335362102) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726091) (lf 1130538762373087342) (lf 15906726091) (lf 15906726091))) (node (node (lf 47830836371475) (lf 810737553593761820) (lf 8560181064089500958776) (lf 47830836371475)) (node (lf 1405158271937331224) (lf 711654510547943452) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 12618104419557713788998) (lf 14362214486) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 13724936101522781798452) (lf 8560262102494514708488) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1302683) (lf 1135001675037114412) (lf 1108013065641574504) (lf 1302683)) (node (lf 516151) (lf 6715398556030482104350) (lf 516151) (lf 516151)) (node (lf 1827019) (lf 138002669142036) (lf 1827019) (lf 1827019)) (node (lf 3514795) (lf 17181032462) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355901063) (lf 3375437) (lf 972891878788366358) (lf 13355901063)) (node (lf 11611234443) (lf 1008918479804039244) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906183) (lf 7527136368864564609070) (lf 128107668906183) (lf 128107668906183)) (node (lf 7315693605) (lf 1130531062167699512) (lf 7315693605) (lf 7315693605))) (node (node (lf 18253725704) (lf 3187075) (lf 129756868477016) (lf 18253725704)) (node (lf 64324987297813) (lf 7084333434206809341976) (lf 64324987297813) (lf 64324987297813)) (node (lf 15034097864) (lf 9298059838636526469184) (lf 15034097864) (lf 15034097864)) (node (lf 110016382146554406048989228) (lf 7969669054559328321544) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 118208171532435) (lf 10940022812) (lf 9076689904751377694788) (lf 118208171532435)) (node (lf 516147) (lf 783712104586002460) (lf 516147) (lf 516147)) (node (lf 122609976533143) (lf 1130494775062216712) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986896951) (lf 81373255860236) (lf 7986896951) (lf 7986896951))) (node (node (lf 1302559) (lf 819754099167117364) (lf 1153055660595642472) (lf 1302559)) (node (lf 175926223028280) (lf 864777997390446622) (lf 175926223028280) (lf 175926223028280)) (node (lf 6241820701) (lf 1130533258909286422) (lf 6241820701) (lf 6241820701)) (node (lf 3424537) (lf 936857583674245134) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 548869) (lf 3473693) (lf 1062963870799069198) (lf 548869)) (node (lf 105014031999119) (lf 900818892459933748) (lf 105014031999119) (lf 105014031999119)) (node (lf 17248559293) (lf 918821192918990878) (lf 17248559293) (lf 17248559293)) (node (lf 15101305037) (lf 11007123492) (lf 15101305037) (lf 15101305037))) (node (node (lf 1677795333) (lf 3539277) (lf 8707908120375079010326) (lf 1677795333)) (node (lf 8633859947400709554314) (lf 13691805772) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455598217) (lf 9298023799943902789678) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443580645) (lf 891820488761327684) (lf 16443580645) (lf 16443580645))) (node (node (lf 10134659219) (lf 3441021) (lf 129757942218856) (lf 10134659219)) (node (lf 134702591025331) (lf 7084360455804573614104) (lf 134702591025331) (lf 134702591025331)) (node (lf 7718232147) (lf 112163071557696) (lf 7718232147) (lf 7718232147)) (node (lf 139104127590605) (lf 101164197019656) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 118209782145159) (lf 774708756708950046) (lf 1071971073677705284) (lf 118209782145159)) (node (lf 1548467) (lf 7822230220953321111580) (lf 1548467) (lf 1548467)) (node (lf 9076798002144061571222) (lf 138002669043720) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 135805189939383) (lf 90169349013516) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1597579) (lf 3211559) (lf 1153003977911222292) (lf 1597579)) (node (lf 10773348927599370608674) (lf 864791194952532022) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 97926681115943859833552900) (lf 95669054717996) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 193520556802136) (lf 15570108443) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 11476770955) (lf 3178841) (lf 13960003622) (lf 11476770955)) (node (lf 15906218125) (lf 14362894422) (lf 15906218125) (lf 15906218125)) (node (lf 13758980235) (lf 7084369478396991160372) (lf 13758980235) (lf 13758980235)) (node (lf 7449927719) (lf 1130533262130511942) (lf 7449927719) (lf 7449927719))) (node (node (lf 46732801187861) (lf 711652308504789016) (lf 1153030367264423972) (lf 46732801187861)) (node (lf 1499191) (lf 105563317338136) (lf 1499191) (lf 1499191)) (node (lf 102762974708232082422267924) (lf 116561655005256) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 909359) (lf 7969741112153366380552) (lf 909359) (lf 909359))) (node (node (lf 48932092846101) (lf 89620801781790) (lf 972891882009591878) (lf 48932092846101)) (node (lf 4362575925) (lf 9298023790048298139676) (lf 4362575925) (lf 4362575925)) (node (lf 12691760790363645214744) (lf 1130522263121756172) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 141304224653501) (lf 972891878117277708) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 10000343173) (lf 3178809) (lf 1044949472692207636) (lf 10000343173)) (node (lf 10847144912192639614982) (lf 1008913531800387648) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 127008023060679) (lf 7527136367765052981292) (lf 127008023060679) (lf 127008023060679)) (node (lf 843877) (lf 2097403) (lf 843877) (lf 843877))) (node (node (lf 95118293049477) (lf 3162467) (lf 135252279214136) (lf 95118293049477)) (node (lf 16040583343) (lf 6715317487938654404632) (lf 16040583343) (lf 16040583343)) (node (lf 114912724082829) (lf 116560312827956) (lf 114912724082829) (lf 114912724082829)) (node (lf 1621357445551800420) (lf 1130538760896692312) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 117110136283269) (lf 89620399128600) (lf 8707908129171172032550) (lf 117110136283269)) (node (lf 9076653869361651925158) (lf 10201464856) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002018649834406036) (lf 9298167931624653324364) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577880275) (lf 8781541966586139164680) (lf 16577880275) (lf 16577880275))) (node (node (lf 828746454143238280) (lf 918828892922937388) (lf 1153055658313941062) (lf 828746454143238280)) (node (lf 16980091061) (lf 1134992876326748188) (lf 16980091061) (lf 16980091061)) (node (lf 1008925627905540248) (lf 1071941932995690510) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 141304157438144) (lf 91268994875406) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 2617434119) (lf 3260741) (lf 129752439291926) (lf 2617434119)) (node (lf 1908901) (lf 13423108168) (lf 1908901) (lf 1908901)) (node (lf 48933166948361) (lf 123156845821996) (lf 48933166948361) (lf 48933166948361)) (node (lf 1990851) (lf 138002669289510) (lf 1990851) (lf 1990851))) (node (node (lf 96217938911367) (lf 3539313) (lf 134153707094086) (lf 96217938911367)) (node (lf 16308953267) (lf 9297870665461944008728) (lf 16308953267) (lf 16308953267)) (node (lf 5033746447) (lf 109963377180726) (lf 5033746447) (lf 5033746447)) (node (lf 68727060930667) (lf 78074452492296) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 84023517546408279848181766) (lf 900827138327379996) (lf 1071971072872398904) (lf 84023517546408279848181766)) (node (lf 12953526455) (lf 6715389547731715719196) (lf 12953526455) (lf 12953526455)) (node (lf 135804250415315) (lf 16912449648) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104664461493) (lf 1153040260990173192) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10478164980977407000588) (lf 864786796906020910) (lf 140753461969006) (lf 10478164980977407000588)) (node (lf 12953575599) (lf 7896017198347805163550) (lf 12953575599) (lf 12953575599)) (node (lf 1728667) (lf 1130537656821645332) (lf 1728667) (lf 1728667)) (node (lf 3293449) (lf 9076545759876487626766) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408159) (lf 8560262105793049591822) (lf 77978150488493595035746308)) (node (lf 999903581552459926) (lf 954862087988478004) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 565315) (lf 116558836432926) (lf 565315) (lf 565315)) (node (lf 16980353237) (lf 16845832248) (lf 16980353237) (lf 16980353237))) (node (node (lf 10268778631) (lf 3539279) (lf 107763145932836) (lf 10268778631)) (node (lf 59926403915789) (lf 1008922871206674499) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668971721) (lf 7822338317239982850094) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906676933) (lf 1130522266879852612) (lf 15906676933) (lf 15906676933))) (node (node (lf 14161207443) (lf 3359103) (lf 17181769832) (lf 14161207443)) (node (lf 134702859493557) (lf 9297969744653746339864) (lf 134702859493557) (lf 134702859493557)) (node (lf 16309215443) (lf 954868681635692608) (lf 16309215443) (lf 16309215443)) (node (lf 1135037413930598572) (lf 118756383326216) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 7896026202252887867526) (lf 819744752982736926) (lf 8560262135479863541828) (lf 7896026202252887867526)) (node (lf 1564851) (lf 7084369465202851627036) (lf 1564851) (lf 1564851)) (node (lf 1777753) (lf 1130534357481406472) (lf 1777753) (lf 1777753)) (node (lf 1112522164304265398) (lf 108861046964236) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1089541) (lf 3391789) (lf 13959856148) (lf 1089541)) (node (lf 12148121765) (lf 12215148598) (lf 12148121765) (lf 12148121765)) (node (lf 117111478853765) (lf 7822230229749414133804) (lf 117111478853765) (lf 117111478853765)) (node (lf 141302345490649) (lf 16846258284) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 13624500363) (lf 3440987) (lf 130853024677926) (lf 13624500363)) (node (lf 34637770711055) (lf 15033172035) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928551710789) (lf 7527136372163099492404) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040927463) (lf 140754334302278) (lf 16040927463) (lf 16040927463))) (node (node (lf 117108257235091) (lf 819744752580083736) (lf 936849888703348774) (lf 117108257235091)) (node (lf 65424767508519) (lf 7896125281440327368728) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704738771155) (lf 123158724870216) (lf 134704738771155) (lf 134704738771155)) (node (lf 16040935598) (lf 7969822176946659196936) (lf 16040935598) (lf 16040935598))) (node (node (lf 10330573028832560988168) (lf 10603749406) (lf 1098992671576195142) (lf 10330573028832560988168)) (node (lf 4094074925) (lf 918820093407363100) (lf 4094074925) (lf 4094074925)) (node (lf 119311441764505) (lf 1130538755796418572) (lf 119311441764505) (lf 119311441764505)) (node (lf 9445872513899808129212) (lf 9076770938758344933388) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11074117765) (lf 3506491) (lf 1153040261795479572) (lf 11074117765)) (node (lf 15503581351) (lf 12886237248) (lf 15503581351) (lf 15503581351)) (node (lf 963880284776317062) (lf 105564659515436) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1892581) (lf 891802896575283236) (lf 1892581) (lf 1892581))) (node (node (lf 774704907278172292) (lf 3342691) (lf 118760409858116) (lf 774704907278172292)) (node (lf 8781505959233624260750) (lf 8264843990133075312664) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323589) (lf 123157382692916) (lf 130306155323589) (lf 130306155323589)) (node (lf 1621357445551784008) (lf 1130537662458789992) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 7822230218758660702340) (lf 1134996726496591896) (lf 7305793459875714990136) (lf 7822230218758660702340)) (node (lf 9076653868811560468630) (lf 6641539521041959993372) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 117661971955796) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 972891877848842248) (lf 2007157) (lf 2007157))) (node (node (lf 972878684850667656) (lf 954870334929666092) (lf 1071975472529522776) (lf 972878684850667656)) (node (lf 1564735) (lf 7379472335485979164702) (lf 1564735) (lf 1564735)) (node (lf 1558296054108602394) (lf 1130485979774369812) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3293443) (lf 13959806990) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134560903) (lf 3211591) (lf 17181098006) (lf 10134560903)) (node (lf 1908921) (lf 1135017065582231619) (lf 1908921) (lf 1908921)) (node (lf 114912455614661) (lf 8264952088618760306734) (lf 114912455614661) (lf 114912455614661)) (node (lf 1876069) (lf 1130534359494672422) (lf 1876069) (lf 1876069))) (node (node (lf 95668115988618) (lf 3309941) (lf 15570960488) (lf 95668115988618)) (node (lf 29140480991253) (lf 7527046284777389129752) (lf 29140480991253) (lf 29140480991253)) (node (lf 183623408467982) (lf 117659958689846) (lf 183623408467982) (lf 183623408467982)) (node (lf 62129722662957) (lf 936830095480487944) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 87421443301511) (lf 954852741669879836) (lf 8560262128882793775160) (lf 87421443301511)) (node (lf 106115288703129) (lf 8264916049926136627228) (lf 106115288703129) (lf 106115288703129)) (node (lf 135804250415303) (lf 1130481580922486792) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135041812513980596) (lf 9003074032256896827400) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 103914386137229) (lf 95668451278894) (lf 9076843038133824847960) (lf 103914386137229)) (node (lf 12819226783) (lf 8264961087021922041886) (lf 12819226783) (lf 12819226783)) (node (lf 1810525) (lf 16845553686) (lf 1810525) (lf 1810525)) (node (lf 3440913) (lf 1153022669206519822) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1335429) (lf 3522847) (lf 8781695092272004923406) (lf 1335429)) (node (lf 303139) (lf 1008913530995081268) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 1008893185466564638) (lf 1614019) (lf 1614019)) (node (lf 16980353181) (lf 13288128539) (lf 16980353181) (lf 16980353181))) (node (node (lf 110511187370117) (lf 3473749) (lf 127554355527716) (lf 110511187370117)) (node (lf 11068532865973856059404) (lf 14228414548) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7969930299079227113608) (lf 116559910174766) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15369543845) (lf 1130534361507938372) (lf 15369543845) (lf 15369543845))) (node (node (lf 29139004465171) (lf 3473791) (lf 17181802604) (lf 29139004465171)) (node (lf 134702859460757) (lf 100065759117336) (lf 134702859460757) (lf 134702859460757)) (node (lf 46734814781461) (lf 963875880890449984) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135037413527748780) (lf 134149546344456) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 13745439023113) (lf 900806791725080606) (lf 8707908145663846449220) (lf 13745439023113)) (node (lf 1466539) (lf 100066027552796) (lf 1466539) (lf 1466539)) (node (lf 53332287348809) (lf 1130481581190922252) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056435) (lf 129751768203276) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4630585349) (lf 3506479) (lf 130851816718356) (lf 4630585349)) (node (lf 99517413499013) (lf 900825489529700416) (lf 99517413499013) (lf 99517413499013)) (node (lf 7822338331541218279556) (lf 98967589650476) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 141302345474257) (lf 16375513115) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 3020005381) (lf 3318163) (lf 107764488110136) (lf 3020005381)) (node (lf 11142328850567594852366) (lf 917571) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12249124504285601153092) (lf 105565196386356) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16577847527) (lf 138004682899566) (lf 16577847527) (lf 16577847527))) (node (node (lf 99516339658901) (lf 878307490654584856) (lf 972891879862108198) (lf 99516339658901)) (node (lf 101717107957911) (lf 9298077831044803428376) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704738771141) (lf 7896161338824648720460) (lf 134704738771141) (lf 134704738771141)) (node (lf 202317723713644) (lf 7969876220142187741192) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 119307280507029) (lf 783720904101576748) (lf 8781623065464292442182) (lf 119307280507029)) (node (lf 8389107757) (lf 954848890426392604) (lf 8389107757) (lf 8389107757)) (node (lf 123709622493385) (lf 1130493675953225742) (lf 123709622493385) (lf 123709622493385)) (node (lf 25636487230) (lf 8781316789903305113614) (lf 25636487230) (lf 25636487230)))) (node (node (node (lf 13221798021) (lf 3408193) (lf 90170020102166) (lf 13221798021)) (node (lf 127005875364007) (lf 1135012667535679552) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646665) (lf 8265060173910305767468) (lf 1646665) (lf 1646665)) (node (lf 1876131) (lf 1130534359360454692) (lf 1876131) (lf 1876131))) (node (node (lf 918828892453707908) (lf 3309929) (lf 134153572876356) (lf 918828892453707908)) (node (lf 1581229) (lf 6346391613663047041048) (lf 1581229) (lf 1581229)) (node (lf 130306960629957) (lf 7379562420672666271798) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449976939) (lf 1130534364192292972) (lf 7449976939) (lf 7449976939))) (node (node (lf 30238650343447) (lf 774708756574732316) (lf 1153029269094957112) (lf 30238650343447)) (node (lf 35737953558553) (lf 7822131141761518780444) (lf 35737953558553) (lf 35737953558553)) (node (lf 65426781003847) (lf 1135023662652325972) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727329300565) (lf 1098992667415445512) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 221203) (lf 11544059948) (lf 1062977069367787624) (lf 221203)) (node (lf 532543) (lf 774706004842872862) (lf 532543) (lf 532543)) (node (lf 2056413) (lf 1130494775867523092) (lf 2056413) (lf 2056413)) (node (lf 3416479) (lf 130851414065166) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11208351879) (lf 3375433) (lf 936856484699471894) (lf 11208351879)) (node (lf 1400875) (lf 954875284275494988) (lf 1400875) (lf 1400875)) (node (lf 119311039013063) (lf 8264961095818015064110) (lf 119311039013063) (lf 119311039013063)) (node (lf 7047258149) (lf 1130512370469748792) (lf 7047258149) (lf 7047258149))) (node (node (lf 149534520999944) (lf 3277175) (lf 16510484598) (lf 149534520999944)) (node (lf 64325255864357) (lf 774702706307989528) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709085556937) (lf 12214730806) (lf 123709085556937) (lf 123709085556937)) (node (lf 68726792429613) (lf 6124994647185017716744) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 118207768879239) (lf 89620667564060) (lf 7969885260326791331908) (lf 118207768879239)) (node (lf 516157) (lf 6715398554930970476572) (lf 516157) (lf 516157)) (node (lf 118211661586583) (lf 10402988040) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135041811574325428) (lf 1153056753664835592) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 990895282651873428) (lf 13087653934) (lf 1153055659521900632) (lf 990895282651873428)) (node (lf 1441187619047702584) (lf 7527136360068471586846) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510321693) (lf 1130511268676403222) (lf 6510321693) (lf 6510321693)) (node (lf 3277077) (lf 8560172033800502018062) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335431) (lf 3260709) (lf 1153052356020912142) (lf 1335431)) (node (lf 1400995) (lf 12080144436) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 1134993975838375966) (lf 1613893) (lf 1613893)) (node (lf 123160269340830) (lf 2056400) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 1138699) (lf 3424599) (lf 135250937036836) (lf 1138699)) (node (lf 11611185293) (lf 1135023662652096579) (lf 11611185293) (lf 11611185293)) (node (lf 8560262142083443753096) (lf 123156980039726) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7986815079) (lf 972886381565771846) (lf 7986815079) (lf 7986815079))) (node (node (lf 46730922074117) (lf 1597475) (lf 135256305746036) (lf 46730922074117)) (node (lf 9002857885867424759956) (lf 7822284261949826400280) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327135043605) (lf 12885819456) (lf 64327135043605) (lf 64327135043605)) (node (lf 925807) (lf 8707601867903835865096) (lf 925807) (lf 925807))) (node (node (lf 48929945346057) (lf 918841536971112478) (lf 9076870048736472842308) (lf 48929945346057)) (node (lf 2056363) (lf 7896071240443822080028) (lf 2056363) (lf 2056363)) (node (lf 53332287332377) (lf 1130494775330652172) (lf 53332287332377) (lf 53332287332377)) (node (lf 1711436585126035516) (lf 17181016076) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 2483200005) (lf 3424565) (lf 936856484565254164) (lf 2483200005)) (node (lf 56628540203047) (lf 918841539252813888) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630279) (lf 8264961094718503436332) (lf 1630279) (lf 1630279)) (node (lf 1153045214564942040) (lf 16510050422) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 42334217805837) (lf 3473761) (lf 127555697705016) (lf 42334217805837)) (node (lf 16040452267) (lf 16912769148) (lf 16040452267) (lf 16040452267)) (node (lf 100344827939107644646129676) (lf 918833287546896436) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577781927) (lf 1130531064315183192) (lf 16577781927) (lf 16577781927))) (node (node (lf 117110136316053) (lf 918817891968114712) (lf 1107999868683468838) (lf 117110136316053)) (node (lf 135801968418983) (lf 9298122867041077215256) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510330671253) (lf 963882477960216652) (lf 121510330671253) (lf 121510330671253)) (node (lf 13651122103080490516530) (lf 1153029265873731592) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 101715094446217) (lf 819749701120606252) (lf 9076843028238220197958) (lf 101715094446217)) (node (lf 12953559197) (lf 117658213859356) (lf 12953559197) (lf 12953559197)) (node (lf 1008925627905638600) (lf 138002669092878) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 17249042624) (lf 936831195394785294) (lf 17249042624) (lf 17249042624)))) (node (node (node (lf 2617319431) (lf 3522881) (lf 108861718052886) (lf 2617319431)) (node (lf 1368201) (lf 954873077803057219) (lf 1368201) (lf 1368201)) (node (lf 57730333745223) (lf 116559775957036) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892515) (lf 140754334023716) (lf 1892515) (lf 1892515))) (node (node (lf 253967) (lf 3375473) (lf 118760544075846) (lf 253967)) (node (lf 12282405043) (lf 7895918115857467949080) (lf 12282405043) (lf 12282405043)) (node (lf 8117504253868195217548) (lf 864791191529979958) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726059) (lf 140754334629998) (lf 15906726059) (lf 15906726059))) (node (node (lf 47830836371463) (lf 819744752848519196) (lf 1153030368606601272) (lf 47830836371463)) (node (lf 1405158271937314840) (lf 86871887822876) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 12617969311018801217558) (lf 138552827412566) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 13724904574675183108148) (lf 8707836055084459556872) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1269907) (lf 1135001672419401772) (lf 140753059315816) (lf 1269907)) (node (lf 4228243487) (lf 7895990176750040891422) (lf 4228243487) (lf 4228243487)) (node (lf 2056415) (lf 1130522263658627092) (lf 2056415) (lf 2056415)) (node (lf 3547567) (lf 8781388847497343172622) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13356032135) (lf 3391821) (lf 1062963871335940118) (lf 13356032135)) (node (lf 15772000427) (lf 112157702848579) (lf 15772000427) (lf 15772000427)) (node (lf 119310502125705) (lf 7822284274044454305838) (lf 119310502125705) (lf 119310502125705)) (node (lf 7852564549) (lf 1130533261190987832) (lf 7852564549) (lf 7852564549))) (node (node (lf 18253709320) (lf 3219847) (lf 130856380121176) (lf 18253709320)) (node (lf 93089501971846011145191444) (lf 7527055291976643887128) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123159329734856) (lf 7822338327135587500096) (lf 123159329734856) (lf 123159329734856)) (node (lf 110016824868412175078228012) (lf 8707538817509052563464) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 118209782145171) (lf 10469531676) (lf 1153030369411907652) (lf 118209782145171)) (node (lf 516139) (lf 95667980976156) (lf 516139) (lf 516139)) (node (lf 135804653068439) (lf 1130504670667014152) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986798679) (lf 7231790286609372577804) (lf 7986798679) (lf 7986798679))) (node (node (lf 1288046537603203086) (lf 864790088797028387) (lf 1153056760107286632) (lf 1288046537603203086)) (node (lf 175926223011896) (lf 105563719991326) (lf 175926223011896) (lf 175926223011896)) (node (lf 8389369933) (lf 1130534358420930582) (lf 8389369933) (lf 8389369933)) (node (lf 3490073) (lf 7969885230639977381902) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 155655) (lf 3490077) (lf 1071971070053826574) (lf 155655)) (node (lf 122606218043535) (lf 900818886352986164) (lf 122606218043535) (lf 122606218043535)) (node (lf 17248559289) (lf 112160789856286) (lf 17248559289) (lf 17248559289)) (node (lf 16980386013) (lf 16845668388) (lf 16980386013) (lf 16980386013))) (node (node (lf 4899020805) (lf 3359055) (lf 1153052356557783062) (lf 4899020805)) (node (lf 1417261) (lf 1135019264605519939) (lf 1417261) (lf 1417261)) (node (lf 128107668906181) (lf 7896107279136445759534) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241477) (lf 1130512371275055172) (lf 15638241477) (lf 15638241477))) (node (node (lf 12013707411) (lf 3473789) (lf 130857453863016) (lf 12013707411)) (node (lf 99517816152213) (lf 7527082313574408159256) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430150867) (lf 9298077853035035983936) (lf 14430150867) (lf 14430150867)) (node (lf 139104127590573) (lf 107761266884616) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 6715326495144419672198) (lf 783715955963707422) (lf 1098992671441977412) (lf 6715326495144419672198)) (node (lf 1548459) (lf 810733702350274588) (lf 1548459) (lf 1548459)) (node (lf 9076770979996205891734) (lf 1130522262853320712) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 135805928259798) (lf 91268860657676) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 1335443) (lf 3260711) (lf 101165002326036) (lf 1335443)) (node (lf 10773348923200854310916) (lf 900819991971561526) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111747322053) (lf 6715425585324827770924) (lf 117111747322053) (lf 117111747322053)) (node (lf 23623114844) (lf 15570526312) (lf 23623114844) (lf 23623114844))) (node (node (lf 13624254603) (lf 3277145) (lf 118758396592166) (lf 13624254603)) (node (lf 130303739076749) (lf 1135024762163740739) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772246155) (lf 7379517383576880857140) (lf 15772246155) (lf 15772246155)) (node (lf 7986798663) (lf 1130534361642156102) (lf 7986798663) (lf 7986798663))) (node (node (lf 83418980840614172431630340) (lf 774708756306296856) (lf 1153040262869221412) (lf 83418980840614172431630340)) (node (lf 31339772796967) (lf 9298023787849274884120) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726246480931749908) (lf 963880278936961096) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16040935654) (lf 8707610875103090622472) (lf 16040935654) (lf 16040935654))) (node (node (lf 48932092846089) (lf 86868935335966) (lf 1044949476047650886) (lf 48932092846089)) (node (lf 4362575917) (lf 109961632350236) (lf 4362575917) (lf 4362575917)) (node (lf 12691792317210438467608) (lf 1130531059214909452) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 9445872513900345131228) (lf 1062963870664851468) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 11074084997) (lf 3211577) (lf 1062963871201722388) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 105564055928896) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 118210990497927) (lf 7822284272944942678060) (lf 118210990497927) (lf 118210990497927)) (node (lf 942181) (lf 1130494776941264932) (lf 942181) (lf 942181))) (node (node (lf 112710479093893) (lf 3195235) (lf 17181376568) (lf 112710479093893)) (node (lf 16040452239) (lf 7084252369413516525592) (lf 16040452239) (lf 16040452239)) (node (lf 130305886871749) (lf 9298113875234985246772) (lf 130305886871749) (lf 130305886871749)) (node (lf 13282160193960349040712) (lf 140751985139800) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 6641530511650192507012) (lf 10939990040) (lf 1153049059096592422) (lf 6641530511650192507012)) (node (lf 9076653869361651925142) (lf 1134990677303492632) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9002984002601856041108) (lf 13691125836) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577880243) (lf 9002902895471056437256) (lf 16577880243) (lf 16577880243))) (node (node (lf 972861642219094152) (lf 918841537910636588) (lf 1153056757825585222) (lf 972861642219094152)) (node (lf 12684992669) (lf 138548935098396) (lf 12684992669) (lf 12684992669)) (node (lf 1008925627771322520) (lf 1130534357884059662) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3187075) (lf 101164599672846) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764917767) (lf 3293509) (lf 130851950936086) (lf 4764917767)) (node (lf 15637880997) (lf 13422362691) (lf 15637880997) (lf 15637880997)) (node (lf 57729259970569) (lf 9298167914032467279916) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990819) (lf 1130522264866586662) (lf 1990819) (lf 1990819))) (node (node (lf 783713206178758790) (lf 3424627) (lf 135253218738246) (lf 783713206178758790)) (node (lf 8929043885775664726162) (lf 6641602569237720039448) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7449698319) (lf 112162400469046) (lf 7449698319) (lf 7449698319)) (node (lf 62129722712109) (lf 8781289765007005958152) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 87421443301523) (lf 918823944650850332) (lf 1098992670636671032) (lf 87421443301523)) (node (lf 106115288719513) (lf 7084324429206577840156) (lf 106115288719513) (lf 106115288719513)) (node (lf 119311441748119) (lf 137997836312584) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664330421) (lf 8707908112678497615880) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10478164998020038606868) (lf 918829992434565166) (lf 140753864622196) (lf 10478164998020038606868)) (node (lf 12953575583) (lf 8264952079822667284510) (lf 12953575583) (lf 12953575583)) (node (lf 2056395) (lf 1130538756333289492) (lf 2056395) (lf 2056395)) (node (lf 3326217) (lf 936849887092736014) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1106053) (lf 3440927) (lf 8707836058382994440206) (lf 1106053)) (node (lf 999903581552459918) (lf 954862082686738484) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 581699) (lf 9298113863140357341214) (lf 581699) (lf 581699)) (node (lf 14832803997) (lf 13153894427) (lf 14832803997) (lf 14832803997))) (node (node (lf 110511187370119) (lf 3375445) (lf 108862657576996) (lf 110511187370119)) (node (lf 11068316684945203691532) (lf 1008922877850550356) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 119311039013001) (lf 8265060175009817395246) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906676901) (lf 1044942876092203076) (lf 15906676901) (lf 15906676901))) (node (node (lf 14161436819) (lf 3383707) (lf 130857722298476) (lf 14161436819)) (node (lf 101716973625493) (lf 7084369463003828371480) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134419) (lf 116561118134336) (lf 14430134419) (lf 14430134419)) (node (lf 1067481769849749676) (lf 127552476479496) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7896026205551489900678) (lf 819741998096760862) (lf 9002983993249698086980) (lf 7896026205551489900678)) (node (lf 1564843) (lf 7527091322972686172188) (lf 1564843) (lf 1564843)) (node (lf 53332287348821) (lf 1130537656016338952) (lf 53332287348821) (lf 53332287348821)) (node (lf 135805122822326) (lf 13959790604) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 872488965) (lf 3457325) (lf 118757188632596) (lf 872488965)) (node (lf 15369347237) (lf 12214362166) (lf 15369347237) (lf 15369347237)) (node (lf 125908377247941) (lf 7896017206044386557996) (lf 125908377247941) (lf 125908377247941)) (node (lf 141302345490641) (lf 15972810779) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 7453250302387237781643) (lf 3473755) (lf 134151559610406) (lf 7453250302387237781643)) (node (lf 61026049777679) (lf 15033983072) (lf 61026049777679) (lf 61026049777679)) (node (lf 42336231399437) (lf 7822284277342989189172) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577798375) (lf 118761215713368) (lf 16577798375) (lf 16577798375))) (node (node (lf 99516339626131) (lf 819738699561877528) (lf 936856485773213734) (lf 99516339626131)) (node (lf 65424767508503) (lf 8265060162915189489688) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704470319301) (lf 13422690376) (lf 134704470319301) (lf 134704470319301)) (node (lf 16040902830) (lf 1153022668803866632) (lf 16040902830) (lf 16040902830))) (node (node (lf 10330573028832560971784) (lf 13087522846) (lf 1107999870830952518) (lf 10330573028832560971784)) (node (lf 4094074909) (lf 112160655638556) (lf 4094074909) (lf 4094074909)) (node (lf 123709622509769) (lf 1130484879860072462) (lf 123709622509769) (lf 123709622509769)) (node (lf 9335178535360133824700) (lf 1153040261258608652) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13221601413) (lf 3522875) (lf 8707908119275567382548) (lf 13221601413)) (node (lf 12282290311) (lf 12885450816) (lf 12282290311) (lf 12282290311)) (node (lf 1035937878814244998) (lf 9298023798844391161900) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1925349) (lf 1130512369127571492) (lf 1925349) (lf 1925349))) (node (node (lf 918820095354028164) (lf 3178857) (lf 127556503011396) (lf 918820095354028164)) (node (lf 1433773) (lf 702645112269930520) (lf 1433773) (lf 1433773)) (node (lf 114912724033677) (lf 12080513076) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638257865) (lf 1130538761970434152) (lf 15638257865) (lf 15638257865))) (node (node (lf 7822230220957683957892) (lf 1134990677303123992) (lf 936856486981173304) (lf 7822230220957683957892)) (node (lf 1515577) (lf 6715326497336932417564) (lf 1515577) (lf 1515577)) (node (lf 65426915254343) (lf 1008922872280514644) (lf 65426915254343) (lf 65426915254343)) (node (lf 68727329415253) (lf 1044949471886901256) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 972878684850651272) (lf 1008900885470511148) (lf 1098997070293794904) (lf 972878684850651272)) (node (lf 4362592311) (lf 7527046288075924013086) (lf 4362592311) (lf 4362592311)) (node (lf 1827037) (lf 9932333076) (lf 1827037) (lf 1827037)) (node (lf 3318163) (lf 118756785979406) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208302727) (lf 3260743) (lf 7305658333195195957270) (lf 11208302727)) (node (lf 1908873) (lf 1135017070347386952) (lf 1908873) (lf 1908873)) (node (lf 119310502125765) (lf 810743597954924590) (lf 119310502125765) (lf 119310502125765)) (node (lf 7315726437) (lf 1130537658029604902) (lf 7315726437) (lf 7315726437))) (node (node (lf 95668115988614) (lf 3342709) (lf 15839395948) (lf 95668115988614)) (node (lf 64324987412517) (lf 7822194189957278826520) (lf 64324987412517) (lf 64324987412517)) (node (lf 1504262753647902734) (lf 9298122883533751631926) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 68727060930637) (lf 8707529810309797806088) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 100615985504407) (lf 954848888547205148) (lf 1153051259327840312) (lf 100615985504407)) (node (lf 12416622745) (lf 774704905331245084) (lf 12416622745) (lf 12416622745)) (node (lf 119311441649815) (lf 1130484879457419272) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135041812513849524) (lf 1153051256106614792) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 121506572181645) (lf 107214061568046) (lf 1153049062452035672) (lf 121506572181645)) (node (lf 864796144030826654) (lf 819742001116659742) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510321749) (lf 1130493676490096662) (lf 6510321749) (lf 6510321749)) (node (lf 3457297) (lf 7305793436785970806798) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597573) (lf 3178789) (lf 9003074035555431710734) (lf 1597573)) (node (lf 319523) (lf 98966986162228) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 123155906297886) (lf 1630403) (lf 1630403)) (node (lf 15101321431) (lf 13288824902) (lf 15101321431) (lf 15101321431))) (node (node (lf 13490004101) (lf 3539285) (lf 129753378816036) (lf 13490004101)) (node (lf 11068532865973856010252) (lf 14227767363) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8560226109437932765320) (lf 963865985285799982) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9003074085041038983332) (lf 1130537660042870852) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 46731190509587) (lf 3506559) (lf 134156391448686) (lf 46731190509587)) (node (lf 134702322458773) (lf 9297978751853001097240) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327403610181) (lf 117660629778496) (lf 64327403610181) (lf 64327403610181)) (node (lf 1957999) (lf 135249057988616) (lf 1957999) (lf 1957999))) (node (node (lf 31337759301653) (lf 900827138461597726) (lf 9076843027138708570180) (lf 31337759301653)) (node (lf 1466523) (lf 9297978754052024352796) (lf 1466523) (lf 1466523)) (node (lf 53332287348761) (lf 1130484879725854732) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056427) (lf 130851279847436) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1409392645) (lf 3522863) (lf 134150351650836) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 900825483422752832) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412634141899923931268) (lf 9297969755648862617644) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 141302345441489) (lf 16375832692) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 3020136461) (lf 3375457) (lf 108863999754296) (lf 3020136461)) (node (lf 11142328850567594819598) (lf 1597552) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12249052438445024641036) (lf 9298023803242437673012) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16040911047) (lf 138005085552756) (lf 16040911047) (lf 16040911047))) (node (node (lf 117108525703317) (lf 900809545872900120) (lf 1062963872409681958) (lf 117108525703317)) (node (lf 101717107859607) (lf 116558433779736) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311307415701) (lf 8265096220299510841420) (lf 119311307415701) (lf 119311307415701)) (node (lf 202317723713640) (lf 8560172030501967134728) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 101715094462601) (lf 878297596391964716) (lf 9002983994349209714758) (lf 101715094462601)) (node (lf 8389107741) (lf 116558702215196) (lf 8389107741) (lf 8389107741)) (node (lf 123709622493337) (lf 1130494775464869902) (lf 123709622493337) (lf 123709622493337)) (node (lf 210014640652350) (lf 82472901722126) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 1105927) (lf 3440961) (lf 91269531746326) (lf 1105927)) (node (lf 8486322024707295297670) (lf 1135014321366990912) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964805) (lf 112161729380396) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925351) (lf 1130537657895387172) (lf 1925351) (lf 1925351))) (node (node (lf 1171471) (lf 3342697) (lf 135253084520516) (lf 1171471)) (node (lf 12886327468) (lf 6420178589958019465240) (lf 12886327468) (lf 12886327468)) (node (lf 121509793800333) (lf 7527136373262611120182) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315742795) (lf 1130537662727225452) (lf 7315742795) (lf 7315742795))) (node (node (lf 47830836387863) (lf 783715955829489692) (lf 936857586492817464) (lf 47830836387863)) (node (lf 35737953542169) (lf 7895918118056491204636) (lf 35737953542169) (lf 35737953542169)) (node (lf 65426781003799) (lf 138552693194836) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727329300533) (lf 1107999866670202888) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 221195) (lf 11543273516) (lf 1071984268622545000) (lf 221195)) (node (lf 4228309039) (lf 94568603549726) (lf 4228309039) (lf 4228309039)) (node (lf 1810587) (lf 1130504671472320532) (lf 1810587) (lf 1810587)) (node (lf 3449251) (lf 134149948997646) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355835527) (lf 3408201) (lf 936857584211116054) (lf 13355835527)) (node (lf 3154485291) (lf 1008918477656555596) (lf 3154485291) (lf 3154485291)) (node (lf 128107132035271) (lf 100067235512366) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852630117) (lf 138002669436984) (lf 7852630117) (lf 7852630117))) (node (node (lf 149534520999944) (lf 3342711) (lf 2097360) (lf 149534520999944)) (node (lf 64325255864341) (lf 94568200896536) (lf 64325255864341) (lf 64325255864341)) (node (lf 14027423944) (lf 138550679928886) (lf 14027423944) (lf 14027423944)) (node (lf 59930162339885) (lf 7305586267904576503816) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 118209782161559) (lf 85769423708188) (lf 8560181070686570725444) (lf 118209782161559)) (node (lf 499755) (lf 7084333436405832597532) (lf 499755) (lf 499755)) (node (lf 135804116164759) (lf 16845438984) (lf 135804116164759) (lf 135804116164759)) (node (lf 2023543) (lf 78074720927756) (lf 2023543) (lf 2023543))) (node (node (lf 990895282651873420) (lf 1135002771931029550) (lf 1153056759033544792) (lf 990895282651873420)) (node (lf 1441187619047702584) (lf 7822284265248361283614) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6241820749) (lf 1130512368188047382) (lf 6241820749) (lf 6241820749)) (node (lf 3162391) (lf 8781532962685419290638) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1597575) (lf 3309861) (lf 1153055654555844622) (lf 1597575)) (node (lf 1466531) (lf 13087703092) (lf 1466531) (lf 1466531)) (node (lf 46734412161093) (lf 138549069316126) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843297) (lf 14496235547) (lf 1843297) (lf 1843297))) (node (node (lf 1006739467) (lf 3473751) (lf 17181212708) (lf 1006739467)) (node (lf 15906218149) (lf 117660831318102) (lf 15906218149) (lf 15906218149)) (node (lf 1663051) (lf 9298167915131978907694) (lf 1663051) (lf 1663051)) (node (lf 7047274567) (lf 1130522267014070342) (lf 7047274567) (lf 7047274567))) (node (node (lf 46732801155093) (lf 1335363) (lf 17181868148) (lf 46732801155093)) (node (lf 9002839869819446395028) (lf 7896071238244798824472) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400632900) (lf 1135012667536048192) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584210991) (lf 1153011673687425032) (lf 7584210991) (lf 7584210991))) (node (node (lf 48932092846103) (lf 954849988058832926) (lf 1153052359644790852) (lf 48932092846103)) (node (lf 2056347) (lf 8265006121918684200988) (lf 2056347) (lf 2056347)) (node (lf 48933972287513) (lf 1130504670935449612) (lf 48933972287513) (lf 48933972287513)) (node (lf 141304224719085) (lf 1153011673955860492) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4630683653) (lf 3522869) (lf 936857584076898324) (lf 4630683653)) (node (lf 10846928735012479320070) (lf 954868679756505152) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5839069255) (lf 819749697698054188) (lf 5839069255) (lf 5839069255)) (node (lf 1153045214564942032) (lf 16846340214) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 95118293049483) (lf 3490145) (lf 129754720993336) (lf 95118293049483)) (node (lf 12819226791) (lf 16912449603) (lf 12819226791) (lf 12819226791)) (node (lf 12249124504285601103884) (lf 112162266251316) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 15503777959) (lf 1130533263338471512) (lf 15503777959) (lf 15503777959))) (node (node (lf 99516339626117) (lf 954852741401444376) (lf 140751448358950) (lf 99516339626117)) (node (lf 135802505322663) (lf 1008889886931681304) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704470204565) (lf 117661435084876) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577896691) (lf 936857583271591944) (lf 16577896691) (lf 16577896691))) (node (node (lf 119307280490633) (lf 864785697394393132) (lf 1153049061244076102) (lf 119307280490633)) (node (lf 16980123837) (lf 1008892085954936860) (lf 16980123837) (lf 16980123837)) (node (lf 8265118743802991411352) (lf 1130522263255973902) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 141304157438144) (lf 8781325797102559870990) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 4764803079) (lf 3547567) (lf 13959872534) (lf 4764803079)) (node (lf 1908903) (lf 963880282359513160) (lf 1908903) (lf 1908903)) (node (lf 48933166964745) (lf 963864885774172204) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990891) (lf 1130504672680280102) (lf 1990891) (lf 1990891))) (node (node (lf 385039) (lf 3408241) (lf 127556637229126) (lf 385039)) (node (lf 12148170899) (lf 8264852997332330070040) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898132620) (lf 105565330604086) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15772246187) (lf 1130538762775740532) (lf 15772246187) (lf 15772246187))) (node (node (lf 47832447049751) (lf 864780749122306076) (lf 972891881070067768) (lf 47832447049751)) (node (lf 106115288719541) (lf 9297870667660967264284) (lf 106115288719541) (lf 106115288719541)) (node (lf 12618104419557713788950) (lf 15033303136) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 139104664576213) (lf 8781623031379431981064) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1269899) (lf 1135014320024813612) (lf 1071986467645800556) (lf 1269899)) (node (lf 516143) (lf 8264925058224903012382) (lf 516143) (lf 516143)) (node (lf 1826971) (lf 1130531059751780372) (lf 1826971) (lf 1826971)) (node (lf 3383707) (lf 1153011674090078222) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122313) (lf 3440973) (lf 140751448227862) (lf 1122313)) (node (lf 11745452171) (lf 112163273179212) (lf 11745452171) (lf 11745452171)) (node (lf 128106595147913) (lf 8265006131814288850990) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852564517) (lf 1130534360702631992) (lf 7852564517) (lf 7852564517))) (node (node (lf 1204243) (lf 3375485) (lf 134154915053656) (lf 1204243)) (node (lf 93091568025198314593337364) (lf 783709905562746904) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728595) (lf 7896125303430559924288) (lf 1728595) (lf 1728595)) (node (lf 139104127639757) (lf 1153003977105915912) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 100615985488007) (lf 13087506460) (lf 972891881875374148) (lf 100615985488007)) (node (lf 516123) (lf 9297942725255005323292) (lf 516123) (lf 516123)) (node (lf 135804116066455) (lf 1130511267736879112) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986667575) (lf 7305586270103599759372) (lf 7986667575) (lf 7986667575))) (node (node (lf 1288063580369010710) (lf 864790095440904244) (lf 1153052362329145452) (lf 1288063580369010710)) (node (lf 12953575609) (lf 9298023791147809767454) (lf 12953575609) (lf 12953575609)) (node (lf 6241755165) (lf 1130537656955863062) (lf 6241755165) (lf 6241755165)) (node (lf 3375389) (lf 8560181040999756775438) (lf 3375389) (lf 3375389)))))))
set_option maxRecDepth 524288 in
private def p37001 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14fc0a7869125f24a7c3ba48a780ba016402b88a726262c4412f93151fa14c4e97790a896230b0412f8fd0914f105c3bd80810106017402c8057114e4c4c7e292e301de4284236844d030605c4588531380ae1afc9899315a58a1afc20b92e181de060c22948a7882e0204041805d00b2015c98a92f325c6429c970846d1b8e1134855854d0e6619bc36688d30f96229c2d3861f09f54c5616086bf00ae4c4e96f846d1f92208412c8fc2a62314e42e0453b8ada1142297c52f0a7617aa987c2e507414c3616e8344a617014c0a6530987560fe2423d2f5108d4c1e0108188a60b23ec4675301a41a2ebc05d8b70a5fb04140c652f1874e487296ec8db10911dee02d805d00b2015c19292dd0ef63edc82b82c125894b76192808300ba017c02c80570012000486d8fcb21460b0410d82570c9a195c34c86b90d66096487190df211e19d441086c925ba23443e48819044e0a1c14692fd21c11dee040808300ba016402b8417260242947048fc51c161dec07780eb040e004405592e3214211b496f844d0c9a15d421b84cb0bd54b8e02b92f3214e4bbc854841725c642b435b84530afe4bc434e90b08ef74c0402e8057214a01647e292f3214e4bbc854808101060b1c85692e325c211b496f8dc70d7642ac3bd90b0a5e7105c97952e380ae4bbc854869b082e4bc4229864d0cae1aec85892e3095612cc41090ab21160a7c38752f180ae4bbc85486730a9a15fc85892e309564bc43645301864a016402b92c526020b047e6530180ae0c9496286bf00ba016498092e1260711b496f5301864a015c962808300b20b0c160825f04b23f547e888211f854bfe28385eaa5fb133438752fb88e24bb297cc68d09aa10ea6e3c4cd09ed23b646286c88f9f1f3c4764dc59b8e37142f548c5a5ea23423e3c69500aa10da3bdc6a30016002433786d50d92233c3e388c50ef6192a97bc8b510cd4bd647e8818a5e715bc23a844ca5e3234c3e584f9114e187c2d352ef88ee4bb635892dea583041c1d048218d3619cc004800125821b2405d88d7044e1f4e3e98820815f077c05742bf857e0ae41d052a789664a9a975c8db114d4ba620b844ca5bf105c22752d3882e4b7a3eec8150c4e1f74461480ba5a6202a973c4ed247f1f64408488ba47e222a972c6d90e4d4b8e34e92a6a5c33f2416090a0a5bf1afc22752dda1924b1485052db8436095a96cc105030d4b5e27a863aa427182490952d5878e07d2443c88725a7243c45b52d1828204c401552cf825a04ec01541f58c1e07d2966c60b0a854b2e20b8452a5934acc31352c7882e1afc22952b183b24ac2962c21b0d7e095a961c60509ea1372960c69b254d1ce633986790e714abe0ec92ae91e7243c4434865824e21943fac8db0fe9236647988d8a57f1cfc3b5483f8fba20fa95ec607078a4aee3c987aca57323f44314899921e226295bc80111711f663ec888aa56b240c41652b3a46e22e2450c8c111411f5e3eb889ca553076495452b18c264abe1de81f6a55b219c45a881ea42b184c90a483d907a23e440152ab82e20732954c615253d4a9e00580010ce61084952c6c92547218c47e88d0a543076c0ef80e8a53f0f2c0fb529d91ba1cd294dc83d11f2241294cc6af0da54a5e342876d0cb21b4a94ac64d0f114a4e32c865f0e4d4a46326864f0e4d4a3e3ed8908921b1ad43c448dd921a243c46e528da4ca1bc4483873511c31f64470526587664992945d22911fd4a2638e87b0a50f0d34942c39505994a0e06381f6a503087410f83a0a43b1c7490e527f904623ec430527d870e0b3293dc4a50bd549e63c983c90e121eba93bc07301d149d63ec87ef01f149ce42a880192062002938d22507e949be072820e90772154481883aa4db106420d85eaa4d714042af526982261d342a252678de20a52932c60124c71bc43ce526185ba497e13c83c1074149760e8860103cd489691b88548fbf0ed4378873511ba237c3ef87d5110e2404912525b878604d41fe525983ee07cc1e1814ca4af0da40e652558c021e6a929c13d039d49460ed816f0419493e34286d2a49b1a4421c524b902e492647d88228e5f0384924472d8e5a195c39752498e423f52923c0dd245903b6076801901dd491648c924387ea21763ee885c906f1f7441b52418f8e2314325523ba4761ed291fc8e3122948f60b981cca4772454419c8e3106520c64878830a4470414015521f83b6083a90bc4f5242e18bc90f80d701ba30040ed9222a46b141c2a2521f89ea485c6979235243d48e61188272a46f240c480521f9a5e1c7490f87bca46b485c3dc8d330e3a0b4c64583df0f6a489c37882d518a1488e911820ea467074c1e983f9040248c6429922f921e202a916c1d30e3a0f843da82012457245c409c8c1102548a6487890ca44f243448a87df0fb223fc44592258f3a172c27852239a5e0f9c1f68c8b0f7a1c8490f52218c96233c47d88c4a43f1ee467c921d87aa1ed490dc3f9243324344878852a42f181490c8c51242a2e9c1db83a9242d48661da83a7242f34cc3dc8cf8a42b07640659213878e07da403c3a903a20fe405b885b03d21f6e3ed8806a42303e4907c80112061faa906c0b70172315a0fac1d9026e07d21fec1d903e90fee1fe837507f5482e0e885f50752079a904c1d307a607fa903c099039d48161aa83cf07f5) (ReplayFast.packedGroup 6 0x17442a5540f80d2503a21cc415087150669ed8442a82f183c0f954158c9e1caa3fbc8fb0fed504e1958244a8230aec1d0430386160c0c1d0540fa7d24f6c9a7c217269d50362a6878aa77304040b1447b8d62105c23d93b8a8170aac0755409881e0cc49e293ef27b74f6c43844d789ae13242f553ff8d0e4ffaa03c5730bd514ee20b86af08f614ea14dc2bb053602a4142540582ee073247ec05f27d10cfe3cf87bc867b0cf419f83a0918f214447b486791fa231c32547cf8f9e219a478c8fb11e1500e10b805d269f1aa49a754018db21c3a9ffc4710da54ff6206803508454fee36c872aa5fb06cc97e53ed882a4fb29e8d3d10e154fe639f879f0ed54fde2bd85eaa7eb2004406533b85020e82431d33b10c54fce01a8588a7e3085c354833104894fb602993eca7df085c3558244a7db121c21c53eb881e085c355824508860c942a6878ca7d3103c353854f08854f9e46a86c891af235c41553e586560bdc9dec84527794f8e007801f0d2214d421c42a18a6e052214cc2a105320e829f0d2b910d94f7e29c93dd862205329edc8b510514f662ed84daa7af19bc36453d58d6a1e44398c65f0e6115ae2b585670bd54f4e38693d18cbe1daa2c4c40d0cfa145c21145878b0e17642c452d380fa4b4a9e7c5ad279b141c2c253cb8a32108a9e4c6910a6a4cba926c4152499000e02d81630006022a9e3c3312779235e42888d70d894f16353855908854f0e9c4805f11aa4f0604587e5916a1f921a5c6bb00e211421a4c349071a0d2a9dfc04326d54c6610a9318a77b085c9d953bb842e0cb412293390d954ee62b78450a76f003c0c453b5842e090c9a0808aa7671a8403282448897105c22553b1842e04040cb832b048a4ebe0b193ad904e1fe646d87f8864701dc227431f86460e1418f53ab8c064ea630b863aa74f05c430d8584a74b04dc3078544a74715b422553a189ea1dd29cfc4830d0e1b4a9cec3ab074a0e9c61b418f831e409c0d190ba831f06840d3902e8317063c00d818aa7373bac78a82fb1e014e661e988a6a72f4e5c81790bb032e41829cbd397204e067c8115397834a066482c5395820a051a9c9c759176d1dd630185b50c751dbe3ba86510edd1c5601080c124b11c4638a864f0e214e4631e848f0c7d4e3e2fe80bb20ae1be414a8907105f238c417538d83e6041492c538b8f7a19029c4c69f0d914e1e34a8236a70b14c42f547df8e3a1f7a9c1c0a301994e0639f876ca6ff1cfc9bec6910ed9083e1c483830c32083a9bdc4150d2a08dc09781430056030421d537987d20d0a9bbc10503114dd643e890311114dce06f8721200d48ee91d82b4a6d3214446b482da6d220b2113c21500720a341135371820a05329b7c0a301d54db605180e6a6d7028c068478f8f261efa3c5c78b0cb21e3a9b4c90312214d760ed85cf26b94d8e0989362a6cf186c0c642578d7a095a321c4150c06181421d46418c86173c320484f8702217c42753658666210e48988f910854d8e30783fca6c31e243c383410b054d7e19c8582a6bb03ac10741f783b207da9adc3e50e514d6630c863aa6af028c0675355814603a29a9c303028d4d4610e827b00554d3e1968244a69b0074335534b87d60632162c2c50e514d26207806908854d1e40e88eb91b623aa9a2c2dd07414d0e0298148a68349243f0533f821a159c288533d871217aa40cc819267723f43f15339a492233a99bc86b11f61f8299ac01b004203a2999ce8105e63792998c51f120a224e47c8892a65f1054244804908714cb633587950e8a17aa995c4870da508ae10a92ad045524061e883f48fab24043ea932991721892993c3a907ed4c9620684209efb00e40208f7ca64723ec4355321842a089a98fc06d01354c7635686d2a6371e543a085eaa6330bcc33a803d04514c5e33984630d914c5610b80650656090c422c359104623ec42253138ece1eaa984c10502914b8e10683ed0e59035625085f1096d034e069801101a949461f59250914f229c31252e183a60f640aa81fea54f074c1ee80e104014a7e1e89308a1471d8c3af866aa0af0ed437c879c9bd70eac2f98b118c4e229e1fc84bf917e230442d420d83b6083225cc4b90b9612fa3d6c6110f5905463c987ab0f5a1cfc345866a8297052c00981509093014c21a4821814e131406840ef80f603ba3fdc6270f971ed43bdd229116d114e47c87fa81df105c2bf86bb08a5020e34384328013016c02e805f00b2020c040877b01de3f2c82e90a305821f2c34c80088f9319d4113400984be437c004800104b2096c84790b70cea1f223e5c05704be437c10d80090002096c12b90b704b20d0484790e70cea1a743e4c6c911a2234c3e487cb10322124113835b050e0cde1f882d681df016c02e805900ae105c19b8deb1f6e415c16086bf01de114c962861b07d6083219bc41700ba016402b8337114e3f3485288210d7e4b8496248a7866e0204041805d00b2015c41088a7215a1adc97192df08da4282453c0570d7e097c962931506823f447ea8fd90d3a4b7c395846d0db23f249538fd2904320847e282c72159208616182c11fa90cde20b80830162017402c8057001200044538fcd214a386c160825f258a43b419b82590d3642e4848867510421b2486588d10f922064114822705d20bcc17a828d205a43cc877810500a6)) (q (ReplayFast.packedGroup 6 0x11dc19154d183724c7aa67c03f05e608a2a66c0650656510aa65c893115553060208459298208a2a59d4b311a1532616e83e9068d531e2e78584a98b193496f54c382d60442a60d2f511a24e22a5fc5d90c7552ee020868129760bcca5ec8690fa608a2a5dc51908454fde2ba93f6a9730bcc98c884706b921ce43984428b4b50f42a885a4a96f1a84a5ad3190cea23b2a59d2f5045111fe038847ea96312ac27b47f58fea2072a57c135078652b630983fca9570b1c9b7486b8082108c114851310d552a6350824290830e044208332a94f0174a1f5487a492502c9f78021290d502e35580692492502c12154a587d60d1aa1ec0672879528e36e9496a94318943e688b8a93f0b7418c4281850219aaa4ec5530f01526e29f843aa933195c3855497814a0a12a4ac61328f521be9f4854f10dd524e30387a6866b0cd40c6541380ca504aa48c6b72595523e3018542a91b19cc364548b864a0912a44c6730489521e192818ca90b19f4211548382b2110aa40c537087151fe1c1834ca8fb1a1c21b547b877a0ff2a3cc3e7041121be43785a7a5d6169aa3bc3eb0411415682a908ea8eb0b7c08854738d5e5072366c61303e51b2e2ed863a8c8b1b3432286caa8e318641055055a126154482a546b8a7e4932a2bc07125d1512e25280ae9c9b393472785eaa50f0fa49435437801a20a2a15d2a3283719cc36354198d6e11429edd3db27dd50263468436a7d74a4498e53dfa526517a9e2c3eb2787186490f53bb8c1207ca439c8731056090a9dac6bf08a14e3e03493eaa71b49b4a2553618d7a4d829bdc6a127754d4e02e93b4a65711849e1531383b24e32941c21926f549660ec925888431034210526f8d42515a398c6b50e61499e02e9426921f01a4a0c4903876a4e3a47cc3b524cd23d620a946a91d307049ef48e788ba50da463c32d118d238e02e942a91b701a4a0448cd881e4f12465c0692835232608393528f9308543e448c18f264c4a45fc6872655079e0e881e68403074c10048b58c264a0a112c215044908a610a822883d307440f441eb83a207aa0f1c1d103c507960e881e4884b1034212420383a6080a0ffc1d303fd07f60e981fc848f085c123423f842e08fa221c40f0885090e10b82428483085c120485f87da49ba081c85f0205205642f88149013217c40447f190be1fc23f9c8c10fe5220e46088be90a3230444147fd91821ff23e8c8510fa11f9e42887e6801b22d40064871916a21c2440c8e3110121e647188788fdf238c3f748b191f222c23e6c9030f990e06481838090fb240c43e484b921e212a459c8db11e91cf6474873c9163239c39e464b919a192a457c8cb0c9522b6464864a8b9b22cc2e648ab915a1732454c8af0b99212e45485cc8fe722c42e647cd915617321c0c84b0701040e3f98102801b1f3400647d18fa200329e9c79f0d164f4aa37c65f0e19505e0ec9416a8db1adc22553ab8b524eaa9f7c06927dd0d2e20b834a91fb117c47e4323882e0c8a9c3c219270d089e33d8226a67f106c99f4f7d807a3df23d6c7930f59212620a8848a5e701ec97952f9882a4be2041c4150105484e0ec921282230774088474b8f2a1d2a142c21d050912a620c84a883e307640f841f383b207ca0fcc1d903f108de10c8236886b105421a443b882a10ea370c7970dc11eae3c987aa8f531e4c3d447a78f261e9a228c41708a10b9e10f82e68a23106c288420b83b6082a108c1db042108260ed82088f5f1e4c3d75255876e495221bc415086d10ce20a8432a8631aeca18429b843a0a6a962c07d25891f1e20a87c6a4f3184493c546b899e10daa34c395071e0d12a33c5070b0151660b3802aa867118ca2c42458d42085ca2a8244a7bb04149ee53b380e24b2a426c5cd0702213445853ad80ca085ca1993ad27654f2e23193ca889b105c2a6844ca8cb0084066546380e24c1635b92de90471a7c4119305271149861f49260909b2304426486b85d20532415c8511055208e10b840f104621ac1228443064a15340c65461894a137a210c03b01761082a2fc6b50f0d517699c86c6a8b702ac0755459807e4c5c95193ca913b173444e855ea8af4d3ca2ad3390d911c563098714a7471aec9d154538a3e514645c8891920622429e5c40d0ce64f2aa27c05d0d924da4a1f544da4e60fcaa1ec40f2879512e98d85eb021a1442a24c2c126dd4b1e03e92c6a70b04242f547318e621e1a29ec53d2709511e10b82af0485108e2068422a88b19c43645443842e0912a09c2170d42504a14dc6dd053551061e283a084af01e410d834104ad4fe634593f8a87f00c40d1808aa87b1544221489d913a23e4456543b814e17aaa1cc077259550de3389388a6d34da43f3543590c6022aa19c1010332058aa03c579280d11ee03d847aa863105c03d857f08a14ec603293b0a85f182c2a2444f882e01c422748c780ba1aa4463542d8b362cdaa15c1a105ee509aa14c67d0a3a1d72a13c32d108a4d3a9d7c05f032a04049d75425804203c29d7c3310ab24ebc9f754238a6a170a9f6c68727d950869a7873b11df20ac3ae885111dd4fb629b93eca7ff1ac49ff541f87820c82a0ec73f0f0d50662a8840f0d565064a0dc32b27dd23ee0df88a5808a026a2d2c86b11f622942d2447f882e1ac423f844e918f4d3c39d854b8f02231c41545478a8e) (q (ReplayFast.packedGroup 6 0x1f3ca1446b98d720b0c9fd565982ee0722b22c53f2c89049e33f82fb024d595e40c9318ac931a44b245655a4964c82b29c043019d594616380ecac9f16ec2d8844aa66f19bc3634ebb80d64a82750c601076e1e7274ed23107ed0a860ee81d905413a3e0ce8551266d3a2e35593b09d0b3a14750845908c63a72742ce851d1e11747454ea19d763a82b1ec68d00921214b1e4ebb88ae3aeab26c1dd03be1054024802aac931204b244dc58e3a3712aa8c6832aa21c3ab0cc0512c3152363f288d52919592e24084cd2c9314d4219564780be110ab22c317029d590e346963cac831a74364563f8d1a1204b1ec4cd086d58ee02f9639834e022ab1bc6570e2558d60ee8391072e076c0c4819103760d12b19c7330d8958aeb158226ac6311d4982562f86de0c62b16c4b308ce4c92b15c81f0fca00229cfc6ad273d4ee602d8195277158a61e983f6918318341e288c0ac4f02f40f456258c1e02ac05185eb071607dab11c5f52aa55886954804b2ba1587e0bd8181005558760e885f50f99586e28385ab0a85586618b95e2ac2f105420c84daa44317c425d47658ec21d9433546f78dee1ba4910560584ee037cb02561587d6186c0c1820cac2719643268770ac23127424a86b12595583e2fa95eaac1b0fac0b78208ac17186c0b8820aac1313b444fc7d9113d581e30d8171041958161ef87252475580e1f5817f041158062fa95eb2bff4adc31255fd8bea57acafdd2b70c4d57e606e8201101618a2afbc62901f257d63f888c2abe71a44a3584392be3031c0fc55ef8bc2176c2c255ed84020a5e405862485270a5c1bb8292abd70ecc05b81e8abd30f9c3e1424f849e0d22910d2210d8d579e1e587aaabcb14042c9852284070f8410155a98c2a56a2ae8c6152ba1578e3498236aba71854ae955e1826e505a41bc3c3106d415e2f887d520ad577e280884aabbb1bc491355db84920d22aecc1370a85575e0ba81ccabab182492d55d3826a57461e583fcab9f0f2c95484d30f590ad639282b4ab9b48643d955cb84b60b32ae4c6170b6218eaaddc6072b75571e05881f0ab8b09dc481522787c2037491355c3877e1ee483755c1877e4aeaad9c3e10efe56caaccc3b906da1022482d599120956fe38f95bd87c21ed2913c71d244e55ea41bc13503e113c615a883709e155b6089956caa1b1a2ca86870eab771ee495d55b98bfa1e72adbc1092b6b1d1428855b382be1edc101d22b040520d615a8813106956c61dc906eaa7b180ca9e55af877a1022ad6c6930d1e1ebaad5c277052956a61e592baab4f48a4abd55a58bfa415aad1c3cb03e94a6e3ac929a8977128425d55a18c2e18faacfc68b280156761ea959b8e3a4a72accc8930a45565e1299378ab2b0034457559387aa1ecaac8c3b10eb21e6aac7c8a10abd56361f0957aab1708b418c55898e3e1ed2ac3c2dd063956163468438ab071ddc0a98348ab03093c1a143f587ea55fe912879c9087214425a43338666210c3d9557d8c12484c1fe804b017e04a4015529b87624a6c3cd450b8a16044244bc809112d55ee38e87b4aaf30dc404681ccaaef4aa430a82a5257555d609a831caae708b418d557191c21cdaab7c5070b0555b63a6831caad7185c2d8863caad3128427846cb8d96137aab3c71f2539559627b8640a53b4a743da55638c324942ab0c3e10f66557e9158200aabb1aec225488d81c21c942788889111a1f643e68815122a080c2ab87b6aab71284aa755598e4a1ed2aabd2290f6555563bf8d5aaaa704640f355518cae1b4a94dd29b05fd553e3da888b09e155362838540aa97050c1fe55499a5e167c6a955478df22f123f9c7f3122d5516449851eaa871824a3d55418efe1ecaa9ec6172a7954fea6f84b4aa7754ec25b553d8b5218f241bc837111954ee44088049143228448b55398d76113a428c851121154de25485eaaa6b241c44084baaa6715142a0953180a65022a97c65f0e1554b60a98777068d54ae30492aeaa5318240fb552780f64ba2837c3e306ce1022790c0db04023bde07c88118fde204277ad06f1dee01a40338ef49def41bc79080651ded41be02d805d00be41ba99bc05d08be1aac0459337088554960d89376aa47536417a87f4aa430104a6c92ad0b1107be025814f03b207bc2f5522380e6488aa8fc6ab048551063b8876b05ba5102a8ec10705cd5096039942503210026004808aaa3701dc982543f806a069ca1ad4350b114f2e018943f10c64f2aa42c51d290954663ec88a8aa2f1a5424088f4aa2b1f9446a95138d421b22a88c6a1262d543e2a6844aaa1b197c3b8550b85aa08daa84c46f087153c634a94f0aa0f2064114486b8d0221aaa82c61b243d1d0e3a182e6aa07226c2ad5501809e10d2a40c46f290153fe33894fd806253ee0d0932a8af715ec96554f98d2a015421d54f7806a022aa7ac65f0c9e1dc2201c40307410c3e082830f029953ce2b7846f276953c602a8438a9df15a42b185eaa9db13042f54127824e08a29f3c7e527cd53ae15794a8a5074a0c06654e988da23d2a73c1950115539629b8848a9c71a1c24188f4a8d7014ca3548f5809e23d2a70c4bb29bf220445452fb80fa4beaa6cc2f529b1537603d92eca9b71a0499254d38d62534aa6cc67f0451535e25186e0908f0b741a347f5908e0d62093c7f5024d53563528242a9a7) (ReplayFast.packedGroup 6 0x5b04485577187da497a935c59324d55dbe1fc885324525562bb6c3cf06aa0fdab7ac1132de95d2606e969097272e4c0c65347a68e1d725c9c2df020a0c62566cacd06aa2e4aba2c3ab0f351e3e3c78e4485275d2414948358e3e20d25b6c85307f50a4e1b797512e8a2db41ea83f910aa4874149576b8eee5a725b6c3a9074e2db2bb4c3f924e62f046a885fb03cd5d9e3e190c6ae8b5d443e183c50f5a0f545e083a92e8a0fe2b4ac3a92d295d9609e831eaec70d8cb2c5761a54236c2bafd6cf01ba3bdaba4c1352e9257446b1575dae1a59fabadc04f01995d3693681509a9f08c418c4293a56a20041e28c63177e353c05b974d0ece04f41495695a89a59fa6a7cc632d2a353aba6c6110c1a5d32149c7af063e1b8c1495757aeae2f02bacc0b924215d5e1d496e507e65d1642a88012e895d5606d9232aea70e3c1545751ae92358aba7c13906315d361d48bb32cfe5a5462a574b875259faba4c3ab243a357aba3c5d10b055d165e0967f1a855d0e7229280ae8306ec106573fa45e0f4cb674b5997a63054b5b8b58ae7b0eacb61573ba45e5b3ab9cccf12d6e2e4ab9bc175088e161ab9ad69d2e6748ac0ff552dad3a54b40ff57318ba21784270572f843e5beab96ce431c8a4982b95d28f2b215ca62f6925aa8b305b4a2c56f781965bdab93cbd32d722d62b92c1670a155c8e21f9000ae4316b428393a4ae3b18041db971d03cd5c060729700ae3f08d409c831ead93569442896c8abe304fcaf8571da51e4952417c82f10095c6e90f80a32dbd5c666ac85931aa15c5e90f80a92dbd5c563b5831cae2704bc09f802aae2333cc1aa8b40ae1f220425d570da4e60fe2b85d23104015b262fe86f92d915c2601280e8ae0f587c1065705894a5b7aa0ac64d28295c0e1ca838706355c06071802a8f9f1f3ca4247fd8ffa216a579cc3d06aa2bcab7fccf106aa2cfab7ec6f118a95bc69d996f108755bee16f802aadf34a9c1ee8834adef184c0fc56f58e9a0c82a79c613078653cc45a83fd10be1c54b79c12f00555bc69d9800f00924b2c24d56ef8946129414256eb87fa5bac0fb4281a5020a041d056ed81ba2fb2b72c3d12dc95bae02580d0add307dc1fe804b26d55b9e93983faadcb0f3c63a56e3a69a19ac01280eaadc30b841d04d3781b608025d9cbb32cfe34da3c6c6510c9a1e32b5ad6b5064109f61d0928104fa19aa5efc0df01ba2f7ab6fc20d243e01cc07556dd809e10eab6dc02103195b6630990f709a607dab6bd24b04515b563a2866aada713e487b56d19a0213e405c82a51f1d4ece24e93b309254ab621392ad21b15b3e06e8200ad9b109c2dc8546ad971d7447588aca4c717e4931430186020aa2b4fc60f2d3d5b2605d84baad8f09f4a6b56c58452492ca2155d98b725762b61c0dd2465240e1d595a51206242c1be96c190ba0fe2b5fc3eb07415af61e194f2ad77057c0ff55b98dde56e2b5cc6012bd55ade9328601251e57aaab9c2dd2ae55ad61ca82a88527088414954a585ba5292b59c135078607e2b58c3c307f9559e1ef9566a5070154941533d8c224cf2973c45925cd4cde3509336ac4b0764b1256af80ba58e2b1dc45f2c7558ae01c962aa797118c9e554c18d025302a44c46329111c560088714abe71a44af9558987be5622b41c6712c8159c633f9670aaeb0f0caba5577879255daaa9c3af2aa500260178008aae70f04ab954a788d2529aa75c05d29d50cd608583348207075408153e5832e4f92b13c3b32c4d55061ed9540ab230edcb41544980ea5122a6dc04129b5547e034951eaa9717e4ac853f388ca4fcaa42c03f290915ee35b857aaa4b01b4a9254f38c1e552aa40c05329014e8e03d94f2919b105c9d1406780ce2332b56c3e7278522d60ec88b490bf076c42f4743877a07d2153c68f054d0c261848742a9371a44a4d55bb877e56eaaf3c6152bcd4ed603e93b4a70f01549c3533d8f261334260933d25755aaeac696a98ef6189ab53c3e72c0d5a962f88626ac4f17fcb1356a38c3216dc31e56a183ee5884068569f87fa07dc05192d0ad3b0f843d9556d876e1804400923703ce55b492a569b8bf2046c1db81e6ad3309249bc5697874e0fca37bc6f30ded57ce21986132be55a562fd95eaad2748bc91481ff065e1ecab3fc5ff2cfd55f61e3957c9b4b17d43124da39b4a368c2f556918402204407d568f82ae07fab46c5970c515a2e31296898ef61ecab43c4a10bee1732b42c16f07d60d0ab41c60103d15a0630981f68f5b1c243d6567f817207a2b3ec77f1a510a9e02682a7046d135626384d50bd54b9e01a867326561a7c3399389006a234446792b92646108c2c9964683fb4b9c0fe56098a0258242ae567b806619d49954743820e1d0aa54c05d295121ae95c92f510d5526e029949aacf301043408422acef055c0ac8bf0aceb1adc39353d18d164f42b39cd9901e636c2b38c2fb0451592e346964aacdf003c96f566da7c64b7ab35c261063959a61988a2ca8bb5174121566786560912b32c07301e1598e7088e2108ae385a956c68100824ab2b30c0410d024c829a6c01f26994ab699292ad2641590e2419642a783533c0d093c1103d533e34094ce8fef205c3fb8162acbf047c114565d8ce64c92b2dc46d2c8550a62369428a5934b243ce5429899a1f1a9fdc4070f790a8602982a08f9f)))) (q (q (ReplayFast.packedGroup 6 0xf143c987c30f565d9c18283a104fe0aec066921f0412004c0079366ae23555cbdc56d799e61dfc6ac52639f12098412d826d04d63e147c38f932dae3b82678d55719e20884931966b96b259aab7fc4cf216959ae3e18c7f218d498e6798b2f24c5555e16997cc99e32cbc11095d319e2498e60b97d72fd134661ea957a9a0359ac1904cdb97da5de40684c4b98ca4bc46af4c15801e05225fcc31d00a20c6a5f6c019001e03425e9d7df019a077c1d04bbf84625d3a5cfc3e103fd2aa61e287670c1a1eba521c3e12d250af61f08200844308841b59710828b10c40a292cc8527182c27085e10a9108866b18b2f177e5f3414982dd04425fcc1f681db0f8239141249699068a05e43bb97fb14862e7c1e197d325020e8413f82bd0056446c38e8aa8973f5e14579c3d52aad290e59797fb1a325b24b5b8a43173d2b36b0682c12d090a4e5df87c1218e0a4c5978af3076a2b3490e96fe959b5ffc66d4293965e0a4c6258cdb2ffa3462522c71d0de24a72521ca4514865bcc68042219ac62b341b08acd2f9a0fa45f68b2f04922fe41d587c11c8a390c16e97ad24c608f45e98c1507862154378933b256a4454bf8822097f35eb45fc572781ba3f6a931d73317a62fe4b9383b524c55cceb99952d2f0b0ed43ff88532d7208f45cf573398960eac1e983f92a5a214a5f6c3b9159a0d7cbe683e92f092b365f68acd2e235f3415582e90f82096c136826b04c242cc8868f19213e5b5ea54867500665b5a931d27304792fb61b58acc96b35c4468d485190a25692566cb59177e2b345f68bf915be0d54b994acd977e2d643e090c7159a5c4466d4acd965e2bcc56696bd07b20ed4b49885311fe08f468592631a312b3657983d92d261ffcb5c8acd173d5cce3df90c6977f5f341dc83e52f092d665978b59295e2efc1498c4b19b62fe468083d90f7e431cb9995a4977f5f341f287bb2b312d665978bbf16b1350637c8d40afff34645978c4b2ffb1bc4beec3db2b355da613f80c128955cee1e783f2987b035cbb44bbf987a5f741da973b2bba2efa134c269063d5fee6258c632ff30eac90e57c181ba5f02bfbc5ab0a0e5fd621392ccafe705fcacb57f18d161c32bf7d2450f69557eade83e12abd5fb6347870c8f6f1dfc3db533b8f2e4ceabf5c5070b56182c2138540afd3037477b97e2ae775cecb5c57e78cae1c32bf2c17f02f200aabf1c3d92d9d5b863ca96e0afc3012c026831eafbf0e5413f80cd1a9f012c6a757dda48e318a97fc60b25fd5f6e008809aafb3003c0754c7f98fe579abebcc65016e2f02af8c613078657c2beac50f0bd55f4e1e1813f1a9d2bce5798c4aafa30e9c1fc57cf901e06ae22981aaade75af41e181d90c2652bc45a87152de65ac253dc6f10e3e3b5253bca7714f600aabe6cb2f193a5814632552d87c248bc914952caf970c64349831caf7b1fc407e57bb87d60d12b5fc07b031913c61ef80df0e4a1284278558187d6560269bc2dd2d7d0a4604080890489088618d83a1044209d4148483581b620d469b54a3922e1eda408d4a3074103d640880f4905f01140a44295905e0a5211ec3d507f108ee11e823b2b295df60398186aed3186c1085757a44a495215ac3df01be0ad2ba8c3e7243d5ce6401845303515b9630d818304215b4635d87888fb71f6c48b4c3dae7230f25accb59183155ce0a981aa965f55cc597975107825f0aab9d751165e55cc3cf9576aae75d4459797692b5131fe18895d0965f2f04167975105aa2cbc5efc7c311812cbe63f975107522f7c93c97bb165d31fe16a975117be49e4b68975117be0b54bdd83c10f5e0b3c3068c7f2eae2e7a63fcbdf2ea249e41e087af0c1a0b3cbdd8c7f07522cbe597880110aa0fec1fc834f2ae65b9263fcbdf2ea249e41e087af0c1a17b42e782cf0f520b54bdd97bd1a0231fcbd580b9100a1fbc07c80d701b62fe4af4921e97bf5d441e082cf17be1eb4bb4c2d50f855d5e64e8b41178235441e883a902365da25efd77d17be0d3c1b0975697bf5df45e097510ece1d34bdd822d07820ea45978805100620043f7889310aa5f2c16e831902262d046a18d510bfe02e4af280f91ab258545ef57cbae225b941f957c989fa43dabe2c3c12ba20c44be157bd96425f145cf573b87b25cea907d20f01f92ece2fd97bc965f0ea459785fb17655f1e30a95d106221ebabe2c11b1a152cbe1d48bb303ce59fc08d8b2eaf87185495482a50f5d5f061ec9690af7f17ec1d497bd8236079abddc2d52f730a4c68d57b782e6565abdac11b2bc95ece32d86610e4d5ec61f38408ace759cc6ba57af871a1022bd6c3e105ba0d14bd197358eee054cb9a57ab81720792b9dd73b0ffd5ea61db967eae675a4c47f4fe1876e49727dccfe1065e3ee2b76c3e12e6656f2916c71d223533c65f68cf12dda48b2bd3c3db2b4d5e9622c8f3eaf470b741a14ef183323bc2bd0c0df1fb15e7e1068073243d5e769149540af3717641065799a6de0822bcbc76b06355e56021809aaf27036c77257918d5e1e22bc7c06b26dd5e3628885eaaf17483c07a578987c255040af9732af0f0f74bb957858f761022bc1d0fb21fa1ccc87c5781860e0e82bbfc3c1046a04fc18c5751aea25df616a8d1aaef701b40c6577980260632bbbc4550d915dd6022831eaee71c7c69b922b2b7956060bf9580ad83) (ReplayFast.packedGroup 6 0x45d2646c5f10bde323211ec3ab04795f86bf0936aa987143ca61587b82ee5e8ac3cc7c708662124348831eb0ef185495480a32d4161d63438438af8f0f14be358738be617bc68858718efe345ac37c3a9074e2dc2c36d86d163a165c684586d8b3a163c58f586b87aa5b02c34d2c504e5619e2fa85f10bde2ea2c32cc0d0b1e304ac31c3c50eca1ebac30c3c3027e013c0f8578d8c22136a16fc2df07320b84bc6572f87865cbc18e831b04325c4a3b4c5430a8a1da421b585f8432086c139580786de04f4c03585d879e229a5a5c0b91695530e16f94c2ac6f1934b1b585b8be617d42f88bb0af975f2c2cb85a11a51218e43196ae84fb0f0413e4bb98be617d42f78bb8b0b3341462696271745615e1d483ab178d61568d291c908c23d32c29d49b063561463468432adbb1a34b6e584f9f9a3e3c0798f0ab09b202c0ff584b852e07fac24c0bb016e2d4ab85c3d32e15611e0329666b08b06c410658438ae2083259bd82b1676163c59b582fb05e345ac20c6590a2134962ce85a11a4960fe0b885b30b0560f603980752f4560ee06d89e4ab8b571460356fb8786076494096fb074160e64418626af2f1964326876aae8b086410f9796ad830eacb609744af2f199c32a9796b06f0f4c313880b040160d6592859d1a1d60ce74e8200b0630f74af64d3b8be617c42f78d3ab05f163c687582d87a657b2be5cb3b0b2a2caab8ac31d0e7e5f2cb8a582b8b2e16746a658298b42609e044846aadb70064b6d58258036003c0a755ab8cca194c3b8482dab5620b4ac4559fabce567cad4582382ae5f3cb47580b8e9a602ac10c17304a60d22c0fc1f50ee16076349876ca78300d49e05707affa5c1c335581b80e60622bbec68f046d039e073977cb01b183c2a15803818a04cc0f857d980225f62bbcc011001e03a2073c0210036039ab6ad26d2daa17aab83d34d004a039ab7bc21f004e00740c4834cadcb0f4cbaf56918e8e0b9a95ac0df301948feae8812930365832164c2c906993506306854083e7184c09981f2857305a415c48f9a56a23e268dc3ab06a2552c912890099e705d403581cc9897186cb834c31878e5bda3dbc3db0f6d2f9e06d9690866f48fcab441659a3605946258337059e350219bc2212ef20fc4679834f066e09245f3980302de4944b0a838505ca0d242e7981d03ea1e1cb0987aa97cf0fc41108cf32dca30c41d38be6adcb08841f88cf3074a5b9460b581d8442357cc0bd39d24395de61f8977885ff0e9417f4c4b9a36312c1ea83fb10a648a4abd83fb10a648a416798169897312c68d41f3818e07cac0dd6212e01606615282d6b02f0f54aac8c9ab02b0e941fc581387561e72c08c67f26414cb635d932cae0b176cb82580f891e23eac06c7252ad1602e08982feb0130d4c17f57358e5a1b02b7ed5d12c420532408d5a92bce0f2c3c981d907ce5ec495495d106ca0c2416982d510211c5e06b8716ad330fa412483e12d325cd41a24d4587c60d942044d1b9a360b4c6a0c72d2fa6446a633cd411a8a319c3798d609a83350437796fc9a83350463147ad87921eb2b73c3572dce554abbcd7791999601e2dc9206b00b0f241d0580384920da4b4258018fa22032bf9c60b09c25fcc26f57ff8d221dc2bfec023003a039abfdc021003603aabf9c42709f5132630585eb0992152241ec83d2aa55c461db9710af5b1d2428782e699e7346cbd68cf2afe30b941a257ef87aa5fbabebc47901355dbeb03878aaebb0ea490e4bc18cba198c39341e38042004c067416583c60b3c5e0416187525d72003c165000e05825e0d7d7193a2f0468d83df07525dbabf4d74f251e552abefc357289a554a921c7d124855f5e16a81e2afa71c9438e8c9aaf9b1bbcab3412182b20482bdcc2e3068d078e0f18c64af5b0d446665365881e4d925f3c2212dca2f9a99dd22f24520af4ade80d726754976917925c83c7078c5e05785a17243cc17a9090aef3346c1ab8b40adcb0f5491983f901ae214c917922903fe5a74ade871782a61ddc38b9286a6771c5c16641e383c60ecc99d54378e7e1e22636c5ff0975078e16981e2906b09dc1ee883489e302dc1f0975e87031ac433542ed87d65b920f1c1e318c90a3e13b84f083c72f040f183df1939078e11081e32c0a31b20f1cc9d04ee02dc0f189112b12357a0f1c3b303a2200495a838103c60bb4147536580d250dca8f525d90a65a5a0d5c1ab10051f461db925c85730b8cb4c412187b61dfc9b29540822b045409087d0856f0ae4a3442b3856e0df4159525d900248dc92e82f724a95d3e1d785fb024a079ab99c045028d5c46bd4928f2b715aee1ec96baacd719343b6555782ce0b9a9b3c3db2af54cee6af921d1a35498e08582e69a9f20040f34bd38d0a1db2597c4790b050c160118015019d08861828361165e08841e28bd32f9a0c141f482dd0f2607641d0827f26764a04b4c824905a60d143e195d1025e588430a83c52bce5864557815100561abc036827297a70c141b097cd05a61f0c11083c52f9a0c1416e8b2f0f260fa45e98f9d165e5f5a678c41b082a15025e9cd4f17a50c1611083052ba6555cb354b59878a31fc2044305aaae0c14be682ab165e0ba46788b592fae498a678d7cd19e20fb4b03878b060a2cbcbeb96d71f350c16aab971116b2088459780d30c225f3467883ed03b6)) (q (ReplayFast.packedGroup 6 0x233c46d8dfd1bf64f5c23088ef1bed21b63cb879310d9236e02e934f2492233c41487e50d3a066c93382e911b649bc045800927ae19b40168237053e0a746d448db8336499c174805d269e20a43f28ebd08aa11a4230868f11b623bc74a94f1290214d46f193e51db123be3cb967491b71ddc2ee85e30b163a1ca7885130a6e14d4477468f9d3e3a3476086b731dd191e13282631b1235ec6b886a10d1e191c6548d8d0d6e360446d8559321611746c34647a78e492446788271166019419686a104c64dec36284550c8e19cc33887811afe363c2a994f10a6a361a654c7970f261ccc6c5886d853e5fb2347d3c72492233c35082630f2e1e5410c98ef1afe19ccc6e86c51b02105c335868f1b161ccc3938d8c800709941cc83930686098c3ca800310da5b446c8486d882e1e5c2f38795073e17742ea821910da39a46f88e7100b6066c35d932d31de1e443498e610ada39bc75e8e671d461f8a436c05d10da1a6435d8ecf1c02504c0cd882924921f944678ebd1d3237d422a846929e23b1429b853519513af623394f690db017420b87970f2a0864c77866b0cda1a4c4368ebd31ea1e442b68ef4b1eb599c7004ef58f2a17742f187890b093af643687951bf23b3c7488ecd03361e4401a808b0ada1f8c75e8ea3a5724fca436c79510da3b3c748879108ca15b475e486d8f2a11a42338e991d1a15b43c8400384ca0e641c9834304c61e5443698ef00066414c8198e931fe1e44c76854d1d4611842338e869d47098cc858d8080073bd43ca80030f123642001cea3000663d2751c7950f123802001c32b0336000c46594131d45000e3ca882710521fe43f280030116153401a87911d3163d63ca98f490db098c77a826507320e4c1a1869910da39a46bd8df11cc639c423099090fc24c8ca068442b213066c23080090116367401a8031053a39846ea96191cde51144678e652646545ca1e8e6690db1a641318ef504ca21b435a8ecf1b22380475584612826066c41492490fca233c6fac009011651146d680311dbe0a74b0c8de690db098c77a826507320e4c1a186c132120cac6b88df90f1637dc230864d0d321e542ee87930bc615342c1844310da21c495c88d5288a37fc3b585350a2637d433993fcb2131a6413282630bba178ca21882710521fe43f288710f1615342c1990d1d4637dc6c093b103363764001845508ce6424743590d84c6110c22a990b08c237e4c7493b129e214dc6ef590b88aa098c6c48d7108b24ec46bf8d6f321314dca7856338cde58cac83cebd08c2361ac82cd911d56116c74c59039af6398c22d8e60b203397c6f98e7511b63a0ac7fd7911b0e3a7c22d8e8caf235e446bf845f1d0d5e4622b84651b0137363ca979099df14e43b54ca99bce4f9476f48efb1da23bc6f88e631baa39bc197855905ee32a2477c32d19de37fc6e68df70ce20bdc39d88ef27dd33bea098827116633bc2ac8ea927ca3762677c32d0f264ec46778ca90f021d446f254818d2a5202c7ec5b128ad63ee67a83551a3963e62b79526b1ef386422e8e22b1eb1e2473858f38d7615fc3c858f18c9a1e1ac77c7970f2a086420a86950cd563b634f86a11cc563ae73e963d1ced63a67518e9108b63622c73d4f109ea53e2c5fc3bf317d639631894eeb1c71a4491a58e1829256640a758df8dde4b22c6ec67308b24e22c6dc3bd03e10c1e183951ca8bb1a84a2e54a387be4a9c39288132945636631284bf2e7506ae08d81ab1765635e38f87fab1ab0f4c58858d3876a1bc4964583781ba60dac68c61907ce0832970c15525c20d4cbe7422b8d0208aac67c5792ab91926324875c908b21149f7505385e60bd482958cd80d6026a9a4c6ab2691632e17a9186ae1b5c3490555cd87aa573411e56a9ad52564ac64c6030a81631e313877b2d39480630b956ea337466c90058c587b65a228f8c60b0a8108ae1158424982b006c60a519ba3e2145c8cd58c38772624c20458c1a8a2188a625c3e7189562fe3dc87aaa46b180c2d49234ad6b0f0411696b486030f041ca8300b17b180431092b324a962ee7f093f503fd048616c8120b1730eac378957f2fa162de38e86270e6a238445e58b58d62112aa6bc6ff29ad62ce38287630f5d2416aa58759120962c61d781e6af870f24be157ab8bfe5eaaaecc60f2bb158ee019963a8e2b076438a42b986d20ae2c57c3bd2f615c960969724aab30f7caac56a38c065a8ab38c03d2ce1588e1d796228af701ec2bd58ad80664242411c0691045521e0399486911b0f8444652c98be64b22c50c3a931411f2e3e58624b1572bdc2cb8c60a85b1684a1658a9863651ac18c58a7876a1e6ac52d54117d5628e35d8790acfb59f467258a1a89a07a2a61c12b298561f6343987cb13f14d418e583181b660c2c4ed28f2b49626e1e9968eb13301e49bb532787a64c9ac4bc019001e0332c26d84d0c4d5b7630a95d1062e62527adc4d92db90a0e14186e09e6b45d479a4f4187522c4279acf351e823d6ac4ac3c50f5d5a26b448626b1270e341c1831ab1230f54588588f8042004c068588d89663e3ac45c1090291622630a87aeb10f0f543fd588581520e82c41c08903596206233917e9a6f076c69b587fae260ff2c3ec04f087146ce20d86650cb61e242c5518d875207a28bad175231a116c8d94f4188b23d028bac46108ce) (q (ReplayFast.packedGroup 6 0x17742ea8e991d0e105c99640559c1a1a3c4718b2911fa000c02a81050d6a13646ca866f0ce221b476b4d95805e11849958193034e208c07980731b7d23f602a853f1b29136626c88fc9913069c71144d9b1de1e4c33786711b563b5c14e84d92c6d23f670686c30d1e238c59480550d6a118402f843d31de1a64001926f048a544c19288cf24924c8c121844301be15343c586c11b5a372403994aa8d6b63bc7338c89005e367414e93872c3239bc47388cf264623f473886b51cda13a46db8e65099e5f82644ce67034e3224995829f0ce25864737405580aa3754018886d191101566c4846100be63bc34c80551b4200c46ed40559b121184c77869900aa36a40188d971bba0a74267940f26d6379c6d786b509d2378a6d4c46100be3686995808b26a619bc3f288d50c8a1c84155872d10da3b526cac6950f2a1e4c3b54d89834e06846ee4c899cce39ac0d3866f26552ca634788e31c1a2ca46444d01858e1cb2644c6951b4239bc3388e650902545ca788d9d0a6e00bca7d8dd49653238c34798ef0d2a383400187950f26322435a85711b1263bc34c838b073236a46809387053e0a746ca8d971b76064c5944dbb88c2017c04593530fca2354a228721266e3b5a6cbc02f0062365a6caced929fe378a594c46109d22ca4a2288cf11aa521c3f28daf1b2a06840044b299d6e379476b848103421ccc5944da988c204140da853729e2120475a8eb709d219c46de80731045322634788e308c2017c21e98ef0d321b0c70686c1191236a476f9445119e492412182ab0e5936a634a8da18f2a1e4c6c44c8988c2017c937866f0ce221b43968ed7059e4e1cb0c82e91bc2068493348e38d1e1a541318e0d0f2a1e4c6bd88e31b1201a4c77826307160e646c78671191253c428985371ade340417b938705aa3684a108d909b431e4c3bb86b51b1a32a466895cd196532262408d8491c701a413198ef0d32361c22e940f1b221ad46c68ca90c8a233c924932327de110c192940c91b70154b22468fb1de1a5420a82631c1a1e5c2f3839f0bba0e4c2ea839904321a3c6bd8d81265a1adc1a28d911b1a0cb446bcca919e91a3e46b868f10da3a92347c8d71c1a1a3c34a84150f2e179c1cf85dd0baa086499688db10da39ac8898ebf00ba11a49bd48db8bba1a5410c84150baa1e5c2f3839f265a0e2c1cc948108de53c429a8d01270e0a7c7358dc12225235e706868f0006236c03d8c8931de1adc2ee8695043210542ea87970bce0e7c996807b0cde1a6447188d71c15238e33798ef0d3239c476d8ec500ba11a40d393d728ba235415787e51b92529c0048de71b5236b246dc66f1c1a1a3cc7786990006398c02e88d71d561ad475388db119e235492487e5288653ac1928dbb00e6238c74f8469034e529c0048dd91b4236a614e80a32505238e2b8878a91b763bc34c866f11ae3aac35a96331d4d235e46b94028d1f63bc20e886d11b6398c752805d0cde1ccc75386b51d5649bc22a846929e21a3c29b85351bb2238c75448dbb1de1a5420a87970bce0e7c2ee85d504324cb435b88db1db61ccc88948dbb1de1adc20e88db1daa39b4337805d24de115423494f10d1e520429a8de311c63b6246dc695083a1ccc46d8eb3280653a423688291b5253c43f2802f1ae23afca4085351b8337844718ed69ae311a4b574c898ade11bc974490d85a61cb2363c71d1911191e2bf844d8d761e1a001c2630f2a0e4c1cc834304ca000c6be8e5f1cf637cc02e86a10c8e3a0c6b886c71ce6113446a8da70fca39d475e86bb033a1e442b68e78889b1e54a0d886d121a113473e4da78d42017446788d524924c8c3f293ef0886056475e46c784c635f41328e7b1ae21a8402e87970bce0e7c2ee85d50432105434a932d1cea1b1c46788d524924c8c3f293ef088650f40ac8e79001239dca8b8d9e8d8f63bc35a8e7f0bba086420a85d50f2e179c1cf8695265a39d402a82631afa099473d8d710f2a1e4c3638e811b4e08b4c0e46c78d4219c447386c71cf239dc399963f1cf9369e9c385dd043210542ea87970bce0e7c34a932d1cea0e2c3c983992c32375c0188e8f1cf214d4b8a4d7188ce11847398e750d7663ba323c263000635f472f805d1be6099473d838b07324f1c41492490fca233c3238d7108aa11a423384611cf239cc73a9481270e627ca784d71ad063a04b0c8dd70062539a323c265000639ec72f8df3278e492446786a104c635f414f8e7d0c8e118473a88ef2c6639fa323c66f1cbe37cc9e39249119e1ddc35099010d8e23bc226c7331cfd08be017866f2c59019e25993248007099413187970f2a086400187770c8e019c7348df900ba0cb435494030336209c41487f90fca369c748803501161154c74841724ce0ba42268dc1045e35c43354dc1abc608dc766864d2a1e231a226c00f00a2377c22693b09b4f0994734940310521f9441387f903360cb43bb98ef1ae24e1c17492669b1314d43b54d7184ca0a741678da7001211540798dc12e6a03b403b81fb25d21534003406780060e641c9834300ce21b46b88df11cd60cbc3998cf49ae31a7432394032492233cb19886d1c59236e7328e611cc650a473540678006191c1cc839306861a7443688db1cd637c4736866f1b121b24467932300ce35c26c4c4611ae323bc73148db90da1a7402e934f2492) (ReplayFast.packedGroup 6 0x18a492a82f7142900ee06c8a8508b2365c22a845721f2116c7878a93217a1e64014801f002e00947c9803b1b4623eca68809b2062418c0c98101084a22e43148a1514ee0ba4bf48d6d151d10966ca87d110ca48dc6ca92550cfa10926d1c6610ca612ac259870b22092a4e00f80170386026a542c0d9082e365c86f8463150a1d34c5e8aae950b036420b8d9721be118c5578629117220046ca8daf2b222a6454280b11525368692594d89b2f11546c6c65b0ca61b4a6b8c4672f4935b63cc86530cca1db4549c419082a106c305854909c2044c3718a759b2e3f8248dc2dd0782562a421d89d2c4d1f3e1b1987a8ea335b4bd441158c02210c75040d981b2045455746698a2a212a08ac1150a2f362470d8e1d1b4243da08aca691ae2045433487cf1236145c3a8491ba1d618d488147cf8f9e246a4e6c0dd0579246e5348d71022a1d463a88a748f9f005c0f0802514d235c406786690a2e1f3c05c8a848f9f106420d8da31f4a18bc7d74751ae222a4a08aca69022a16d46c6471b87da0832220c3b905ba0d7cab64115955e036630086271b5a2a14334840b082a22dc45c88f3100248dc6ca8fe12b22495475081130162019c3a686e310c221a4149891b15265adc37280b3139a03643a896b51421036633e87cf2482045438d80d9088213ca6d6c6691b5a22e46d7c801246e56442598ea09b5b18043134d6d817254ea334c6691b562abc30095fb2b2119a605b8d6d1b561e6433486610cb6194c33284150f8a2adc4ec82d12dc627d439580df0e423fda6d5cdab1ada105431786351c2638449364dab882a432a6d4c65b0cca1e1a6b8c4f51ae13686319862d24d9200e40188930a4136761ea83f69ae318146b84a15844228526cbd28f1d41365640092371fc2147492a4d8d882a106c3018d8d0a861d34089971c9b1b105420d98c89b1318dc72186370c5618c4722926c9ae3106420a961709ba1b8c058972b1d41145e28b85192e3935b620a90d89ad74d34075430f88ce19cc1874d698c9a195c3874d67a4924c8ca41944299c7186431e4ca9876a1bc42f9879c96530ef4b4f4679aac65dba033c67900cd238e47190ea953f2a7c82e855321cd2a7e2a8854f20d523f647e90290a2e40da47ec51b0a324352471d0ed08ba436a46bc6030c7522c60208422913b181cc5f486d9172189a391d2170c791bee2ee85e30b0235ec6c88d811b0e0cb42a78ce28d6b0edc9388ea08d2711cca2b468f8d5a1abc3598edb1d8239fc73681a724cd192e3c993fa8c8f0aaca5445898b124a8c98b40678076019a2bfc5012996579204ec6af01391416271884a861f234446788d525724c8c3f2869f006a4ff41879647264a140425085f71139136602f80310342022a226c71d153d110e31b87930f750e7e10b9364870301f4b1843418daa1ccc37d4247842e1cec198864b1056091a193c1150c950c3e02d819b1d79000e12c800284671e5435e83410f2108be3ca81d78d7a1e1a001c26100050756028830e820719cc23393fc813b1e543c387890a9a0c9404e400380060994714409da7b64d2202ac5710f0d00363cb8795082e0e02001ce0d0006098c1c9839900aa07546bd8d7f0d4219cc0068d81013a00040318d6d01de0d146c8832d0206544c36284551952546c6c6410384c6364433986a10f2a1e4c46888cf257223c4081854d0ade1e046c3873b08c650cc6c784231ade1a4c471410380f6098c96586b711ae363204ec263001a36043508795013a233c924934f2886364419298f2813b098c0068d8100f619cc35095111b0e15bc04e8d9124de1b1422a8ca92832363204ec7950899003613198dd0ce61164034926f1b22103435082171ace054c46888cf11aa4ae492493230486510c22182ab064a0c9c2a693d51b1a13a427187231ada219c039936f281614146b5809d0076003421193250bee5a1c4558103290a22c20eac0551c1a000c0a9822f081e1a7c02f84611c2600d433992e731ba234446788d52572492499193fd264a110c2fb85010942075445587d70abe500c70541d583aa075c6b48217001908be02a8e0d000608641178e611d0e017411994032492233c1cf84691d124bcc746439f8d424f5c4368e9284673a1c3ca8e9909b215fc35d94310cda1e4422a948a845f3834001867308ce08bc35a823325722344364951331da03bc73842338006383411786b508ce19cc11987e511aa544c32342338006383411786b508ce08cc347839f1cde52146ea439f88ce19cc3ca805d048a3af419281a11b1237642b898a2846719cc01a846727fa144c0018e0d045e1ad410c8051020a191c02e8d71048a3af41928193029a08cc70c87970bce0e7c2ee85d5082e5afc996856f1d89191e3ca8e630c8e39c235ac4670ce60e4c1cc87770d3a0d1436488d1119e4ae492494031cc639bc03d93f3290a399c6ea856f020a06d40c6422f88ce19cc01a87970f2a1e4c34986b50d3a1b2446888cf11aa4ae492487e527fa4c94a01851309561dcc118822d062e1c4c6ea8e6b034208bc0458d9d00b24dac6db46b58d26119c33987970bce1e541cf85dd0baa1e4c10c86b5082e19ac99686990d92234446a92b90fca4ff434788e38a260c5c3b946b588ce19cc3ca87931cc6544c46892b927fa144c3b5468f9ce2379c02e81a11d7913663cb85e7073e))))) (q (q (q (ReplayFast.packedGroup 6 0x1e72078c0f10f722672078c0f10c0a181c38980f10f22181c1dd840907ce26ca3c8c0f10c0e007c01283ff0f220b449ae89b28f2303c430286070e2719843298713138d03c66c4861701e20d9432d86650f0e3e0489040f19b12185c4ce83bf12ca196c332840907ca0f8c3c88f81003e009407897b3082e439c88c84e91fb1362631f8d8909253e06518877f15493d0e1f5820c99df33bc18c458b8b9e162a2a4c415083604dc2a44f3787b61fea55dc3d32fa12a2655b89d90de22b024efd67b213d271e88a89c71576277c3798a889deb579c29c95d09db716c4837878a9d9f0f441fc4ecda19662348774ec1aa264ce41204eb786ea56e2751c417082a3a8a759c60f19e13a9e2a78fce9d47026424a48738d5601a44394e9987520fe274ac3ab114d3a46c4d92312c513a260ab906c9cfb17d41d498d492e317d42f789709cf703747fd4e77887e13aa14bc597052e626a736c4bf07ed39ae4d792a713e939a608f92e097cf0d7c20443dd87ba2f9a732c94b0b2e2a92700c76d2d7a1daa6fec4a12a6937ee20b861b02e258548d94df9804a5a8244bd74f112e148a6fbc2771beb0384b7c4df187961db26f2c415083660326f1c3cb03f1152630785489b830ee46e0431d878a0c726f0c41508361d9c30685489bbf1f0c0b24ddb8c3660fa6eac4150836372630685429b8b1e4c0ec861524d9370e93981e69b830b741af831c9b7f0eacbb64dad85ba0d7c6c6c3e30685298e1ea88a694b755a447987fe949743fc85d82f52125146688190d90a3240ea508c8b9246e552a4fcc7772b2507ae259851d03d527be3bd8620933b1094560496b8bbe18f24b2c6070f26106420d899c92871c74471c0dd1fa92236250888c90cb25ac560470ba54259ca249cab70cc2196c39384930e3a250c4714493882e1054385849504de124a385cd8d0925134630b8580892736bc26886610ca6105c20a849309ea25943858ab713de28f452b86ef1c56198432d87270e3a47fc76a886493df13d41ea84251512128438e959d2a9e36fc06b80df27860fb44fc496592ca2ada4cec1db1b59259638e8661082a105c249865b0e4e1e4c471d11b1c622192268c9650ca600a400b8665133a190447189ef0c320f9cc57863d0812181c30184d107760ee4c7087731582194c00b8237138e10548cd912b22de414c50849b3803e009407484252e4e26ca4f7c8e30cc2194c4f795bb05aa1c3a4f7c8e3084a26cc55d8dbf07c2566a471c99d0c82181427a863d11c618644f7499d9496105c20a87b9133a485c2498a62933b292c20b841514b61ee433086530e16267443281db1c5610946dfcabb1b7e2a224cec6350c5e1ee400f8025133a5ab453fc2d301d5271e4e38a7f0df2274a4e3c6ef0de2271a531c42514dd267633086530e16196c00f80250e4e03a45318ab7004a007c0748419083636fc4ce80dd1b8936fe37789b31b7b128438e83e101ba553a531c4171b863a942748ed492cb292c20b841512ca296e2498a6892cb101c6de8a4b002e298c47189ef0c3218f430386090c0a1344537935712ca296c37780b91f65238e52596ad11c536f620b841504d612626ddca9f20c136de30b85829b5f292c5344a7787ce5412268c6610ca6134453b4d958c32182431e4a4b9b2a292c1378daf082e36dc23190de9b6f105c20a90c89b5f105422b845d219d36b630c85ea9b570fb4b034da38b9e0ff26cacd951b4536a62ac8f809b47292c13790f89b2b365422c84152199365e35294cc9b2b105c86e435d81120d723adc81d11d61d6a6b6d17508be11a423291769a83115c22e8f36845701041154a9389a64aa2542c41508363502525ca4b150a115c22f841508ba365c79b4a8f88c63d0a542ca4b082a105c22a865b0ca62a1479884630da63d0a542ca4b082a105c22a865b0ca611a423286d322ed29de303870a9497105c20a8a15a19a437422d8f0c87b30f64c26496b807625fa212c03b0f3219843298425142a1814304870b12d625e437790ee942b1094330865b082e145c87590db0c761c9c30b90f11b5243d42a7844c93df007cb8449978e3a43c2471cfdb01ba265a212c8e301b200ec21286610cb6298c4f788650e4e48b24f7c8e301b2298c4a1c6610cb627ba471c03b084a198432d84f511c625ac53f8609128627be393871d1c65238e3cc803b084a13d433086530e16238c6d5865b082e12cc37c86ef13a625e430487271286386471984e90e4a27bc07c82d10fde292c42c823c9287198432d8727082e007c20c841b004a21942f590e92236186427480e91fb5238e88a8e2d10c910960ec897e81b3105c20a84248077105c20a80d9007610966d588e3084a145cb3148e3882e386422c8d971c511096212841908362194471862d0c6617aa471c4171b2e238a432c419083618bc31a85ea884b36ac20b90e908ae145c881403b882a00ec20b90c901b2365c867845d084a18a445c88011fc2118478390cd08aa48dc92a8865038642d40dc905b27ca09748504865803e005c04d4425942a00ec20a8417219203646cb90cf08ba43342308f0703c21e641748865205204642128943038642d2432c029002e06fc0a3442585d2194c332841505ee1db486a403b81b2365c22a801f150a116c22b845921f23c3c54990bd007602c4ac888fb1002202481888b91216) (ReplayFast.packedGroup 6 0x1bc45f9486f80be117c437491d8b0234a2432d2292ab1192e3258e44908f000c33a86711cad1e46289876e8d8f1c9438e8c968ccb1c94363465b8d5e1e1a02ac79507260e641a283430d5e01522c5c0030f2a0e2c3c983990d0a33bc5e94549865a32aa28bc04509d301b426ec1b1013511361ab8e908837141c2d485408833046c0f24417a53e48c4953440b872a0e1c18c415b8e221a3426e40d98f261ef2050cf5b2ffe1eba00fd86d003d018600993b6803f342c68985931641005e00f879101b2028420584190eee15240308a8907aa145c5578017082e106c54c85ef3096054c2c5925a81b3028420584190eee152454483d50a2e2abc06c801712e21894c2588b71186054c917885d1cd625fc0ad8df92d2628c220cc061003e106400b440b80c2007c00b840b083316b46d7440b8eee102c28b8aaf151228c454c8a1f0bde0e941a898d8882b556491592a68817018420b801702ee161c2d685491512145c5578a99143e17bc1d298d482b70d8ca64406181b201844d740a18a2e2abc5449593005300a448b4061954a007c28b8aaf14d2165454483d50a2e57e4557401f8a2e2abc00b84150836007c2fa85ef153257644bf401f8a2e2abc54480d90c4e22dc917922900c226a45448517155e189c45b92292b2648bc2a49209003e154c552401f8a2e018400f841880c32a2428b8aaf09d2189c45b9229310e005c2c6848f0b6612342a4844d1512145c557982d07aa612c03081d32b261a8c00f87c3082e102c20a877902b615642ab891d156e45f48df8f4b29421c643398035014256522a4c0d9135d13a65448517155e036400b8ea30b1a13a4c1689ae89d3007c28b87c309d1124e2ac90dc81b3005c06c8549155e16dc2494549951215241d485f50cb6298a2a4c54912fd196e2a4865b12fd15262a480d88cb716340f08865151203641ea83a91baa044cb86442587d605bc1b1884681b3109406c80171bf625fc557897115120f546c486538c4a230c42e8e98884b005c21295d301b256ac54995e6884b005c06c8dfb003e005c32d86530cca1e1c3df876b2242447c7c08a7f05ba0d8caba40d9926a10944b280d914dd24d649a8016933b224c43f49358b76124a2a4d6bd002e194c33281f51be21522282c5010bde188445b922911321ecc3d8855b06fe141200bc0170a2e2aba00bc01712fe24d42c689b31d6626724d9c9350b1a26cc4ce81431bc926ce54489350ca61994732876d1b96371430d9029143e26bc91783a510a658a24a5d0f11366436a49ac01f14a2005c4bf894b03b2270c5608793126a2a642f78625116e230c914885d14060e941d38a1f13b2481451892612ab227d2501c9c3158224d454c85ef14c5270e1ea85f31d2924d600b897f07aa41746e58a1f074a0fdc01dc85b0053220c314401783c244ac00b803b1b49005e2c688650052005c6ea8a850ece051a01dd12b003e00ec2fa88b9100257ac8bb89c3126a295cb118a031bc22aa408987092f5628f28bbc5f511722004461885d225607841d481e702260fec6e58de110c945d63e187aca2df17d431284bf1bf144ae4a5912b02362a62895ca89133a17d4aff920aa0bb050c6f0505b874a0d5c1fb44e9af66105c8d884e923c9414e1d593989f4b27bcac449a987aa105cac987770b0e054c904957b135137e61d48d9c8a2f145c2494dcb803e252c5288357143d33c62ea85dd0c7d2a4e00f87c29513007c52844198f86440a078d7412f61007e544801f242a2adc0788aaf08321054432897f0c221c242fa84e10c4e02c445c871d10021fec1ba81e895132adc07897b309f2265a012c3e30049271e1af930c92f30f7cc6b4959a16244641578fd8803f007c4ac47918b1a36ba330c3752af5187638e89d2804b0d7c423401f877a2a2430a8df9077a2a2430a89c70f5e007c0ec87910cc2009430e8cf1152518765448615138e0ef43d78dc501e225e430e8dcb1f492a4e329866507c651024e3c9c715262a2230ecaaf0c3a163431488b7245e40a64e689ae951303c433086530e1a1eec54491149f671674afb4edd87c25a3a00fc01f0c1e0ef401296ea8c3b196c33287891db90cd619a83a0803f271c30792af09a65af40ec879124da0ef40148665003e35141738fb3257603c430e84fa9f670ef40ec87910cc200941f383a119e30b4c142461d81e2194c332876d19e216ac30e401f877a183c1fe89c7255e134c0ec879124da03c43dd87af0a7225e40788aaf003e009416980eb1f662adc732861b13b226bc41a89f49f675ecc20b90fd21ba13a47e74fa5955e196c33287891dba186c7328f8122013b7620b8029003e061c2c3861c9b970ef430d931107f9362654c858f1549274e7cb9099051a443a4dbcf8d211e0a34870497992b225e41de82d306e203c43dd97b10cb6198433286532e0e5ecc20b911b21d213a47ed49798e860ef44e38017004a4aa430a95d301a2134cad587ae92b30b4c0788aaf136e25644e98978936f17d44db49d387be3624c6b49b78c4e22dc45c92291002583c4e99589136d36262fa897e9ad71f546544a7f9582287c3ac8a98938f5ecc330865b0ca6105c332802521b643c41698d6b136713a47e6499d9296167454c479d87be1c9406f954e8f231e443c980f10f765ecc20b8dcb1d5a13a476e4791803e009453f47138faa)) (q (ReplayFast.packedGroup 6 0x618a4fac0172df5278e00b971293b3005cbf249af802e51624d4c017247d25fe00b96f292e3005ca794965802e5c02140c0170501247600b969e921f005cabe4905802e587a477c017259d1d9600b876491a7005c96848c5802e4d4240cc0172145054600b81508cd7005c335402b802e00aa3c8c6a100ba19d401987912886206404583532966544a40cc67527cd1e46350867528a91c4e96f865709511af63dd81648c9319c432494448d1f06d42b7846f0c9714dc2e145a383761204b249423099613042b545498a923c2422b8f068a93119422f90c8888714dc985435d8be61c4a02ace4500aa110c70e43598bf22412126c049086901561ac92d300a908ce1ae8e0681b300cc02d808a80ab0d643c880550bc6179c00185dd0baa393406c868f04661ddc48e423386b201542f180030bba1e549b08e5881b3000c2a6854f0aa239641198dee80ab005c325805506b21524347821b00061e5c3ca838b0bba0e642f1867501b21a44a35866b06321a6435e86c90b02234497a824d197208a4128803d194e1dfc6f3424d802e015433a864b06b21a3c3ca87970436152406c86910cd61a6436488d325d6233c99188d125ea1e4c0018399071651ac18c87730a26178c2ee86bd0b021d343c88819118a4fa42a780011a56168c3e4824d0be6629c643886511fd231673a82f31bb120664b28e8281b3192c02a867506b21e442a4868f103203644b8869f2712014c46788d526461f94a1e8e0d05ea58ec6ff8d8f00f2137240cc00307320e2c325831b0d1e32ea3c8c5490d1e0d6402a864b0006394473c867510323a7c9c488d125ea4c646ee946b1d865364019825d1b0d1526347835900aa192c3c88e8d25a6000c72886750f2a1e4c74f94c127120ba42a488d125724bd445894db2cc2144c3b9868b11de3afa3c8c68f06b201543258819073a19d43c88e731d0e4e2446a87e52c7609746bf47919c1a19d43ca85dd0bc6548412e879125ce3aa446280410cea1e543c992b925ea22c4a6d96610452144c17487730d163a94477c6f30df234c23c8c6750f2636046c794c127120ba446892b90f2222c2462c8d12c824d84755486b820a06c4022886a90334b4c1ac468f80aa0d6434792d31031211e34d88c52c65206674f86c304ba641a347c46908ba4b4c12e8d8086b30154361864b00060d64139458b86a25cea1add5390b050d6602a864b1c8a0d64706835b0a2e162c711868f1ba11bee3b7937f0a850d6e7118e0b1c1a0d6c6f6468f8f26069434794b886b71e4c0cf832b2826209c96e835b0d1f0fc43de458b80060e2c1cc8e491ca2391c2c5831928d6145c7258def0ce6118cc23458b8006391c3508e491ca21e543c9868f1bde145c6e994330b151a3e00187950f260cac03294890b174df4725435980aa192c00185e70bba17542f1884706b239247288e470d42162c4b885171bde0cac03294132912599c9248e4b08ba233c8488e4d0d8a23bcb1e8e550e66394a2c5c0031c92391c728858b1bde067c19593bc8b17000c72b8e5107320e2c18d85d50bc6145c2a28dd30a3633121acc64b07321e4c2ea8e4506b2145c4b8800307160c6c3de8cd3199e0b4c16a83fd18e230d45c4871f25190d6632580551c8a162c7068359108e382cc238dec86b301c42ee83930d1e23bc1068e2308c60d6472f8e7f1ce637ccc7586a100ca58cc46888cf25ea492411382431b3e0aac157936d1b710d667058ded0d42067c19594cd104e492496e88cf06b225fc17a963d1db258cc76b468f8bba17543c9863b0f75162e325805531ee38647068e231c16243c6f640559c5209bc02a45499cf20bd4761435d9c1a0bd471c40d99d520bd473a409d813a036461586ef1865036637c86f1197902766608c370de6334202ace290c96027402a8d871afa000c3ca838b07261e4c1cc825f01b2363c5e9924f06321abc358946b068a5e4437d40d9802e35ec0018d791afa1e5c3ca838b07260e643a682f5063603646c886af13ea32ec50d866b0d0e63fa06cc777065a0d146554055800635e46be838b0732162c12f831b1b1e35ec02a82f51b9a15246c8409d9c523914325809d01b2162c1f88e39073a000c1cc838b0b160c6c706803305ea536440e8cbb25ba0d721cec0031c0d0276714864b04be000c40c8e51073a1a3c04e8e56873b000c7238e49073a0e4c1cc846508be42447258e4f29a623bc34389f5001a36d41668e55068a3964157832d13c502760018e4700ba39242f385dd0baa178ca1f8e4b0d0e26a4726940f013a39624d4c0031c8e39241c9839913ea00341a28e59065a289a40cce290c96097c01989a90d1e26bc4fa8a0313b23b1474188191ce1276601989af13ea280c1cc8393068a000c1c5831b13b239e473382f5065a329a4ecc00307320e2c18d8e0d034e276417a926694073a047618e6f1dbe5abc9a0940293eb0e4c1cc9431068637324ecce6f05ea54845028e610d0e00324d9ca610de229aa4d7ce231c1a00cc4d78ea91cc62066a6c88192d5d26be019805f2c761f8c3f092f5264653649f48e6f013a3b7a347ce291c8a192c3ca879317a6493c3de82e90d1e0b4c33249a99352388c22f8e18935338a49ff8e2308ca384a4bfce7305ea3a5a4b8c00312e2392472b82f71ba525c699982f505f6375a4b2c0031cb20bcc6f3493597de) (q (ReplayFast.packedGroup 6 0x1f9446794a721fe0a2c9e185c10a26249a145c21b215e198c32e8655003a0a2c16392cb0e1a445c872911108c21ccc99b423f8caa199c1b087570eda06bc0118325016a0d941b48223003a0b5c1f480e90432426c00a8023019a087471c81d9043e0e840f69037007a0aac10d90af01a2198c32a8fd700c609b4135823f22123c5438688250cea1a8488892b925ea2abc4a2965f124f43cc13684cf2212040c86a4757802a008c19280b506c20d941b48223019a07643ab48b18f864aea0d7c01500460c9405a836106ca0da411180cd03b206bc3abc79307e70f2c148ca71250106be3a6801500460c9405a836106ca0da411180cd01a2184c0ec801d128e275455e8a1b149a0ed43ac8757152a06bc148809b14ca02242d085991aee2aac55085070c2e135c20d42918b1a109c2a085d90a0e4e845508597155506be1a7821b07e611541488e23214e09b487c84270a8e06bc02e824487e7005400e8219013629940448d77273606be0ec811303da06bc229928110ae0f341f942918b6a2aac2f98d0b07f5088e11192a90caa199c3b68f99128e08647c2867f04363e1c136826b1f260a44770422384363e1c10c8f850caa00540138667028e3dec01e892711620bec1118f9912421dc4092826d04d63e4c77086a100ba510c412882925721f9408194a71f1614d47c848b184363e1c10c8f8504da09ac7c98ee10cea1a8402e96c48447086c7c382191f0a088c17d8119023e3e644b6826d04d63e4c77086a100ba068c04494431f22209429a88b11f15249e4dc89270232255249dc1d91bb10a2e00e802301d502d649d8de5127625cc0fd97fd13aa02dc05d80b50162005400e89811f8e42e407980db1e0a279c4ab828b1bc2026a4c0c93b06ca0b5a145c28b016e02ec4f3895709ea26024dbc0db13e10a2e10c83a30516381c70292809303076405892a913a626dc2ea8dd692e724ec4ea80b7017602d4058801d004625cc075898103b65b7c9e185cf0bba4a041d18dd313a702c495492af136f26dcb0289e4936f007401180eb0436087c1ea83f310a648a43d98777068a1efc7ed826b136703cc78c4981ac0a261a4b9c38307d62544b40899892cf4cec429493b87d2198c32e821b043a0074011893b01d21c9c166493b87d227540ed893b0162198c32a82190e1a2f044e9894d8e3a2aca49dc0b701621e4c954928107460efc3b9c95f243a25d237ad70b07f51086779819f1e1902d64ea834f0436087c19287731bce0d141a18dfb04321bd46f880b5016e02c400a821d003a087c6f983a11baa108404d9431136e24ec1468f01128a02244d94945928a1bc44a6493b869e197410d8219212e42ac9f7882525ea5364888924f30bd108610e8df3043e086437a842107411bd6702828d1c55108622a80b7017602c410d801d0432008c1d18dd5127625cc1e183bd12ce109c07789b713020a348458fc3211a502c50486f510c21082504c94d14420d5c52949818436007410c8023212e3f4c85590d128162184a6d497392ea260437890ef09ea4b244b94967802a009c30992589277259c49d83c3077a28241ab8a389bf71dcc6f383251be202dc3318655003a37cc3868dd52ec24a026f8c0b701e637c43318655043a087c6f983a11baa1c3410d8015003a08646fd828d21163c048488063013609bc2478485212a424ca44908c9bab0f141e583bf12b637541ab895e9bf7086c00a801d1e2242ac877809b04de018c2478485220a43eca4490d09be7198c32a82190f26381c386828d1c5937c60ed81d91bdf03744a84de787d237961f182d694e30fa416b47739ba602c49548773157a02c4af08837069e086c10f9685032602d405d801d0432008c192952314e2378478080f301d23f0a538ca090eb229c26f0c21b043e184c36681f7036237761c183428ee702c441b86550cce4aa4af087730cc6086484d828d0e1a44426ecc3e31baf0ef49404dd5924202dc4934dd392f602dc4ea4dcd84924c326e5c0fb2bea189a6e2cd411e6136e600c800f019d0cd61f386192f3e6344b5681db0f260efcadd87b908120a6c19a4db59d3a07fa6d7c5f90f99367e1f693c294b7296cb3f4d91887e13ca6c4c1570b2e612a6c3c3ed1855360634292be9aff1f744e64d7dabea03ea6bdc5970c4922360e9888c9af30ef4304952919a20ff2695d21f2f3e2472694c50f02f61612689c5971b49342e25f862499df5dec00994d099a3634454996ac99730eacabf83f88fab17bc3ea954a901f5794407968e994f163c280862328a2148a643c3a91b8637e2625c11310023f823fec1af0ffa0fda61bc3d5074a1804bef4c2b8c324f0c00b820c96530f4cbe781fe9583200491b8fe124d21e6a55bc3d52d15225e2fd8125112d203e449880e955f00cc02e965528851d1e35787470cd523c6a6c873b102e23c43c04aa5812a023c0154a998ce60174a8a8ebc9527028c02580169513487c1c181f6950b181c30c83cb07fa54a4b1093c3041a028c00b48b1807a4ae497a965f116103660ca80d894ff01dc9744a6f8db21adc3354a6b8bde1892534c5010ab907f606e84a103f9298630b946694af022c9b496828ea719f4206966104521d4c37b4a51809e3d6c21d86910f5d005e00b9222947b005c5944a31802e312a513c01730fd287e00b972e84fb005c13e4a03802e) (ReplayFast.packedGroup 6 0x2512100c94706aa28b20aec34f0afa05744bd8655002a009c33386b512f605742be8947069e0f546fc89c510aa200455e834f04025ae41e0830b061a48d44e448d78e9a24fa35ac76d028e48d44ad8305153617ec643457d82ba25ec32e86670b6227442be83630d6a180c283813d0a861e2430185b113c2298235aca950caa199c3b5815d13a225ec2be836311ae0d3c1d485fb07ee215440081e7022624ec35a880713b51ad632a86670ed625ec0ae89d10afa0ea42fd834f06c6235c1fb88551002079c089893b314216c410c89cf0d6a146c4ea828d2125235e1e69607131915f632a86670eda15f44e98abc8afb16c430b8603083648d40d9956f0afa235a4e8c9d1128b05744a2897a93a72a54bf48a1a928b2af41ea86010caa199c3b683a907f25b0442a896d100225124e8cabd12f60c9e10c832692d7087410f8e311c660e824adc95b060a5c7249dc21f0432507a2ebc5d712d5247e01196de8cef0d846e643278c0261ac11e874d10aa312c18f42138226353a100c3d50752087c10c8601139e5bd4643415d92f60ea432e82130cce1e1c4f383d5123e2af4550893b02ba251c4e28c371bf21ad44e788530cee48a43da95930daa1df43bc96ca82bb2af4300891f07aa0ea41099563135658a46da86b5139e321cc50885302a6057433b922f2452274c100969d2b7a286c04f877d0ef21b54193493b957a086c10f834f06920d140a9893b07060fac4e889ab143660040ff49d1843e08644e849e7957a2a84516877f2b9927862be95c893a7086c10f821906c65e8c1c189d1863204f4ba249cfaeae0fda4e2c3a9289a5efa4dccf652106065482649b782a615724c6c3d3079e26324c4c6170b5218e24a2cfe1127f044c91a49378b3a29aa490c5f32d810c161828921127d0c161828945141924b630a8de2889b28d449b8a05089a297a0d7c1af13f628941ab892c930326fc4ed89cf13a227141d598de92e71c9407095b292db2af44adca1b0eb22a52494c3e7077e4a02490c929024a24824a2c11912d924ee10d801d004e087c0c497bb031915262a48a149263186400e802328e208341f680ea924f291c92389908d9718143654333a13e431c179833291fb153c87448459a32285a3fac9e5148e198c32e801d004618149ac80eb0e5613d4b0580df0e4228d496f972314811d5e06e80f88afb197400e9302889b0f541d2835707ee214c9148193043611344d281212b122634ac989870eee0fa4b7b453b87aa552c912905a86670bd4b8e43058236047c4ad429182ae2ca2119c1d304650a2e00a8023019a1eb4182423fa4ba5b3a119c4a129c1088e1d797de83db16042c1877702a60cca0d7c1af06a60d4449841af92520d544ff40b58436005400e821f0432008c19280b5035e088c3a6829104660d0c0f6831b143e0c7c1dc80cd03623e147c3809b0cfe115413782d71f260aac3508ec083db07b450d423383da0a4403f82230e9a06bc05a821907d60fa4c4989890516278407ac0f5254d07b614882230e9a06bc05a8015004e086401182e90a7602643fa80cd01a2184c3ab8845149607b41c1823f029a109caa641ed84321d3411981d90436087c1a28343250215dc2be861303b21d341c581ed09ae586c47e8a94908b086c00a8027043e16ac0a6823f07060d142b883428eaf06bc013801d052214ec04c8757108a0622431c1d90f260f2c9404845843e086c1f583450cba199c3c34757835e088c10c821b043e0d0c9bc83eb0ead20a632e821b0cce1e1c1a447f59f0a0bd47c4453b852206bc10d8015003a087c011809b2d0a03a40d7821f0436088c1488015003a026cb4282190a7603744d54757affa14ec4db8219035e088c10d821f26f25ff429d80df130d14ee7e382f51f850a460d7821b043e0a441a193791bc90a4610c821b035e09cc11180b5003a0c941488f851f0e3e24770867f05ea00cc1148817103e49243f293ef28063e347cd853b28623e4422a96ae852306bc111874d002a007401180cd143e0a443ab8a1a852307643c983cb12760a423abcab313aa198c32a82190e1a2af437890bf05ea425a111cde7044508fe00a8023019a52b40684223844606bc05a86550436005410e8667043e08640118325068a0d0c11f80cd1b363e147c38d991f12510428987570a7214d47bd8f8b1efa1a04a678817103e492497b93ef08463e3422a94308eaf02d400a8023044608fc0668d99043a199c32a8d9b064a06bc10f821b068a0d0c1d094411f123e1c10c8f851f221d5c7bd82f3034a251c0bb9207039e0d2c4228f8c8eaf144c18a853f272a3e2c0d880410d023b84232886327f90fce1799319034a1fd211fc21b035e087c1a286550cce08fc3c98e00847f076432a8015043a007410f802313ea0e841e593808447005401180b51f32033471c893b1c6e0fcc0118015035e02d47cc80cd1c7224ec11f822307d25ff47eb8757307626423abcabd1356105c4f8428b9312036c4f042238046005400e8a1f1c72086484d90c31c6e087410f8222847f008c00a801d143e38e410c909b218638dc10e821f07d6088e1d081ed206e0bcc50d41af816a195410d8015043a199c10f8023064a0d841b48223019a03440ec81af0eae1db471c90af047e58541f583a103da40dc136826b22123c54350805d2886209441492492572)))) (q (q (ReplayFast.packedGroup 6 0x502c0089642939f06844e4c26d2189271e1378f1700661a1c007807300ee41ac8738e8f2202121c9f693e3087240e488e8513032a049e080812690d719cc135826304ba431484e90b1308e52eca88906b207221ac46849bf8bfa12842e649bd801e4ba24d2c3cb3111268e1b3878a933310dc21c89918996130429585ea931317aca77862b0b7d260601a846528690636009800f031925d6b1192b71a2512fe25f97d092e3163c53444198bf610624b6c1db2ee1257e22f8d40868319bc1a0412186a604824aec69b2c65256e30189888e8f087c3a349578b5229824aac61b1a51218e4318a8492a30f8c4e3441b8c06106a0eac1b303a9253630898b28e071c0cb63494788f2518a4a2c0031cb908ee10b823a927f1e4cba64931a95e25c2493d6db19b50e5e1e18a2685bf0e5c16f47dd86de2efa3a5c2e50e951dce1e596d92b5119967368624889b1e4cc02421d8556198c32e82018e561c8488d4027949a08744f886670cba1e1c890821b2166007401383ed07d20644100421d843642cc1e683830cba195400e80270cce087c10c83ab089a0fb41f48789224208743b5911f12da5d14190834f02260fdc42a88011fc225ec09a818704010876a9e821d0be6059210ed53d0432427c10e83cd0cba1954c5c866509561ad488686d308aa4ab235ac733197119961678980889b06dc10ec21d2236100417fc0b50f790b1690a82d68517198c32e935a843b198c32e82c4840359a483641b78e3a27b2067c35105b20bfa05ac0b510c60f2c067893f051502d62268793043a087c0db86b503b60fb41d083a30ee6113410e8793036e1ad41f6821f03b60e841e480b50746249c2fa8665126217d410083cf16211ad635a87dd12a225146f79232928b1ad41d38955059e06da3eec6b5124e17d41d487dd126357ec0f447dd8d6a249c10e8219016202e405b8e7d128a266235ac44d149906de493844d036e1ad44f2895f132217d4397c7dd254d1ad60db89270d6a0f4449381b70f26033c35a893112a217d410e821902c21cbc4038999016225164c283c9128924c6bfe821d043e036cbaa8db11fb60e8c49f83a08d6b255c73e8986836f113406781b722ea0b5a0dbc6b503b6249c226879312620f341ea928114720f240db49318bea24a44a389e4925317d41d498908d6b033c22686630cba1ca435a87c32235249e0678aaa8feb17d4403428ba552198c32a828b2aee5b64387444d85a611343fa844d2ffa0efc3c986630cba086c940872913e221167048db1055e38c2145d5a9051520a62fa8f408ccb257cafe89be8403257405b89bc836f257c4df960f100222e4b5241af875e59fa067c1b7019e218c332882907da0fa410083cd07f6214c9179229035d20a655981b70cca033c431882907d608041e683fb2b4e214a414c0cf10c61fd61e68ab313565dcc4f84665819e0f2c30386650f5e1b8c43183cd2b362aca0dbc1b714991e961888372836f033c43186630cba11341f28729036d199632a86672baa607a30ec3c51a6d15f6bac974a8a930fa41a643ef948e1c7c4f24305859a0b5a067c0cf178206de00e802301d226ac4a688e2835f5b3c68c89a4819f033c3038793043a087c0ed8619089a0fbc31f81b7035e0e843d783cd07da1b8c16b857d24f215244bd41af819e24c430c860707de18fc22681b70c76197432a83c9078a02d40d785bb037606e4369985e835f005400e8027028e06341b981af246a0c1481343ef87de11360ed879312510fbe5268bc107de18dc0ed86070f26446c30e928127860f2406b844c8c3b0e0c1e683ed25760b5c35a87090a910fbe30c81db019e181c3c9821d043e086431e87b9036e0fbc1e4927905520e84371897b079a15242bed59b148d15261d483f910aa2004ba58a8087df1ee40ed80cf0f260b5c6cf83ed01ae4a043d283ef089b1e4c94083a307aa0fe442c87ef1ba603e21f7cbc10432291c30e89be836f076c3c9821d043e08643cf87a105520e841f682d6819f181c3c9865d0caa005410e801d043e008c05880cd0516033c1e492790f72256c1f792170c6e13d436992df1ada3a141d083cd089a0fb4498865d003a4b7c00a821f0432152407e809b036e06c43f487ef0fea0c649148859302a2112226c01d1782008c074892701fa0b3c3f7857d10b23a621f7c28b002a008c06780cd0e121e4c30387b9079249e44ad89750caa0874333821f09b618ec2f483a1089a1dc433289cf2b920b3c1f789c9134620a24e7c015004e087c10c814906320b3c4e4c36107dd19965e08015043a0074013821f043234dcbb88931134605240c683190b5e15bc135826d21e2432c8768d710cc9268e10f8219036a58ba226c21d0f26005401180cd0792087c06787090c0e0a2c3dc927912b6136c2f483a112ea18ec32e8655003a009c9d085b715524eac369844d269624c2226c015003a026c32e92df089a26368658d7121d925d62ed862f2f19256e5e080150046033c00e84cf12b6186430b80e9003a1974965894a92b7005401180cf099e195401386670c7614d421c85af0a22386c26b4947b1ae291a4a2c709055124fe20087c292774a9c06d8ef68e5f0ea41fc885310aa48bc40081e90bea268c95389ea8d6b255c38f89748afb25d44ab872f12a10c9e1db85f32e1a0c3617d96c082bb25ec0ae8abd064e) (q (ReplayFast.packedGroup 6 0xbd4a83402f805e0524858402f81b2115401886a1005e09143f187e125ea4c8c130842721ea120423684cf099a44048738f9b222650f4113906b03aa4272130c2450fca235406c84550062526c88e86712a25091602e80d908aa00c4122909d0cea00cc045819321ea1204236910121ce0674835810504c2526c88e88e7119e208c92480732f4252a2130c10500a6109c26784cb24b24c22122c261005f036422a90c50f224274122802f1f360a749c390f5099e53e4b5e80d2848b1a8406c845500621f843f2924911aa504ca22906b223a0414a4d9619242a236a017c02f08aa5abc4f591008293052487382ef2202091450242ef93d60362122c1a72cf6096484e414981b211b487a40d98062014ca35911d0ce203640a482451e2e0bbc84e803329b24bd446882f92b0a444c4ae911906164e24873807d26090c2e23484612202439c1c090f485f30bbc84e80d9006251ac88e82451e2e00cca6c92f511a2207447582f50a2614dc324846922010bbe1228f170292086c018946b223a0364338805329e21f1c289853725a644048738469034e1a7c2d2932b165641ac017812d027a01e47cd802b01864e1a122c25d029300c4a35911d01b219c485882450a6e53c484e82ef308e1e448358f1703620522177c031048a14dca78909d21620364a35911d05de3c5c230803321ce5364347881720d64924a0942efa16200c4122853701b206fc0a4906b2826209497a82ee8293014c21c8655020a01b40a4802a85df00c4122853729e2427402995852226212411388471f350916858803101b2014c880824508d2117478b90e721ea01c4b1e8947222644644ae88cf2492504c26e906a848b0364361803128d642c4350911d0ce2014ca22984711aa41ac3f2824509d23c5a122c34f0062440403f81a704e6002459594f11f3604f414e938681b343144fd90c501b227d20a4c05310921c5498440d9a18a0524018946b223a19c471d86a104d63c5c019805d01b24404a89824511a2233c46a92f524921f943e482290486022c17782f907ae09dc0ce884081b309ac78b805d0d42052401880531c7a38fc0e085371092561488990f501b2133c26084cb021204147cd898920d6089cb1590e71ace205a0a4c0311c7a38fc1358f1708d2118488090e721ea070429b80d91092042426084cb131103660298537088621240a4830b099e132c0fb403188a2439c01888ed20d6279c06c90c5139e442c81c83f3223a53f49f285a31e2d0fce018845121ce036486283f3139e442c81c93c90a6a3c5ca78846109b2595c84e403188a2439c2b480d9218a0fcc4e7910b207211542448f170062068426c87e30fca4bd446a9319288a427488e91210a6a4cac3379113053e4f4a476c8ed13cf0fcc4e7910b0cea19c484e89e7223923b606c90c5139e442c81c845121ce0fcca7e8f1700925342228c0d9218a0fcc4e7910b207211bc228909d04b253c48588535223a4f943fbd8f920d511461f9846f01b243144e7910b2072114478b804927924474a68906b27ca168e12e90b088a315a406c90c5139e442c2d190b108a21e422d1c3f308de4b4a2b4c0d9218a0fcc4e7910b20721a7c350869b21ce42c488c846f04b24e8c9da825d05864274835854d1e2e4b1498c805b032a040419287f681b3273c88589ff13ea40e4130909d04d63c5c02e88ed0022003c0278f9b01b24474b3888172492090c07982ab01d63f6206cc8ed009e3e6c130909d0ad209ac78b83f3207238f471f8a0901b243d42d1906a94130fcc29a89cf221640e401e87e325ea1f24113828722264f4c89048ed84c242742b483f311da44743488535087227ae24090f491db273c8858675207223b4b384847899e43d22b4c261213a1144299c26b1e2d114622a89cf221608e41f9805d08c2439c87a84510022003c02796311f3614cc40b924904860aac07589588a670fcc81c9671044e4474b25911288a30fcc71e8e3f2cb6444c2b48287051a3e6c47a84cf0c9a54045f688210a6653bc2284569acb6444c4e7910b207200f411c83f31c7a38fc3e488171036492446c8243055615a488c8959068227ac255864d086d15a635b872b0896193c2b4899887e70fcc86289fb139e442c1f990c513fe44044238f1708d240e433a8a09289e42c2504c3f3140b096c86249ff8d4227d612d90b087e727d487389cf221644044238f1708d240e44ff909d0f2252d41f990b10d360c9488c82c3258927fe4e7910b2202211c78b89f521ce11a481c825921621a84a5387e511aa4f5c889942921e927d681c9101108e3c5c4e7910b08d21a7c4fa90c509b252d43f087e5213a492446a864504b242c4a8f82ab0e421cb488c49f5939e442c81c9101108e3c5c4fa89fb84c242724fac1a32cf5211e8808263213a211c4e7910b2072097413590b1296e43124f6d2d32161211e4e7910b2072117487390f52c7a251c889911904d64314423931893d711b419149e78a6a53c24e7c9cf13c309bc78b49cf939e3f644edc0f31f36538c87a49cf939e01d485889c713a5273e4e789d384ca42724e7d039139e274612f90b0939f273c87394d321e9273e1378f17007a1a1c71e8e3f21ea538c2418f9b139e274422f910113a6444c11388172492547c15584fb01d618ac008899893a7120c6e349d180ba022cb1587e12226) (ReplayFast.packedGroup 6 0x3322d1d2291a3115a617d85688b131ceca4e4569a68e08a200ac0151525157e00a8aa48a6700545374503802a361a274c0151855137600a8cd089b3005469544b3802a35e200bc015002d114600a8a3c87e70054518400d802a00321cbc015072d0fbe00a8a0287030054b6a4333802a278a194c01513b10c9e00a89ae861f00544d4430b802a25fa17fc01512610be600a896485e3005449f42ef802a2472175c0152c990b6e00a89048587005447742ad802a1d92151c01511a50a2e00a890e84fb005440c4151802a054212dc0150cd500ae00a802a848b59e434094bc848301949f8421f8b9e083210ec7251bed049e01e812684370e94c48421987be48ea100c6092b9106dec499845063d05761e28770819b17cc31340b5a45248bc12281fe804f60e442d4015802a2aca00ec7bd2235005600a80b51579005605a80150f7a0072011c6ef0bfa0f5465c401d803a005405a8023004e0574331865d059e08044f2402782ca009c16780cd07de446a066c6630cba1caa013c219213e3914721821b2166197432a8667043e25ec10e802725020a6413e82a31f3a286c88a822706660c9c40b834f079e49241fd824110b21a843529570804702d400a801d03b20f1c10e80272e85007605a801d05161954331870d2229007617f8015816a06dc202801505a60eec32a86630e1a008c00e80eb041e05942f991150de225e44da4015836e0eec1de82d30caa198c00a8023019a19743339707135627c46e980db1eed06de05a86630cba195412d81b705a60ab4940872905aa1c34161898714f62612161c5dd123d0ab60db81db135506de05a86550cc606dc168870d04b60ab4940828b1c550ab632a866305a21c34716828b8de227520dbc1fb04b6198c32e86550cce5c1c0db80db1b6236cc94041b78cc6197439481b712d5096e33386550cc60f9c32e83e52e0e0a2c20080b505aa1c3412d8987130a1c7c37891fe84b7096c4da8261876a577212dc0db0e3e4072122d5832d39081e28385a90b09039e0cf819b1e1903667ed89b31f3901662328f0e806718443d740318b5e4ea2017c07b25950026018910b005e435c00484671e2e036401990c50012115401790d70062442c22c90e7048a119c78b807108c6440496990b111f640e498c8817249253343fb40338062442c01790d70012119c2994009a1ea00bc86b8031221619cc00490e70d3e4a941308f170012439c01790d7006a00c488592e70d3e19cc71d81032cba17dc36488cf061e128499190c52c8e140445587d70abe369c4fa4009805e435c1308f17006a00cc018910b08ea440400486990d421a6c4ff90b122324314161807d0d72069c96292cb04b2444cb0a909d2ca23f6402c8ebd0fc61f9495c92f511aa5974b3086f30c89002601790d70062442c3399455006611d48808031221600bc86b82611e2e00d42c4911d055a3f6403b82db05d63e6c0048193034e06740d190c520d640e4073831104b6041485894a928860aac19280eb01da4bf400882070aea0534b12939485d7098478b8031221651249b7864721610b6e01790d70062523488542ad806611d48808031221600bc86b82611e2e00d42c4911d0ce60ab4081851327ce098478b8031221600bc86b8059279640e40798ebd1f36064c0d3819d009643149ee906a855b00c4885802f21ae19cc95242899b460832130c0330062442c01790d721ea123c4359100806743d4019802f21ae00c4885867327121b2412290e6806700cc78b802f21ae00c4885803511a24ae4a58965c848b00c488586a113d907563cf93d081cf01744fa40338b4600cc06cc263213900ce018910b0066234407340338066439c01790d7008200c488592b925ea59743e484ab050e07544679249048a444c6b490f50472251c1918fd900c60362122c031221600bc86b867300824bd411487c9257259e4b2e86a1042e01fc20686f709661d4c28182db2f7a1cf20eac0312216039e01790d70ce6544a033c65f0e1d00ce01790d70062442c019887111aa6372019d3490a9a00c4885802f21ae21ac880826b218a010401988252572597425584f721e900ce018910b27de504c192906b037233ba018c9e11392274c12f90b100ba00bc86b80351c761a0401880330fc61f8495c92f524924c8ca6d96792cc208a4a6c85f705d60bc487a806729a6439ca8f93ef269209dc194850109422132033d11d0d0a0a1c01790d729b612acb3c93232492097c8588681042e103471d8fd901b25004889806705121ba47cd8bed25de439c355951f269249041568501109e1cf206cd0b122322564a6a403384be42c402e802f21ae00c49e09039006a5abc88090f5005e435c340848d006608a4a6c82e9223a493c29c96128067207c97b94b129b500c612f90b1005e435c01a845508b6119487391010d6211ec835924f03360caca91911c805f00c4885802f13c100c60178f1701b2121487a402f806242740178265221500c6017910b0062439c23892fb216200cc4e392ec80673f6401789db221500c6017910b13a200c4017910b27da440422f81d500661a1c0298e3d1c7e3a3c355906b21ea538c241964309823e6c21c91130a7a19ec113828d2c56205c557819324920c94079951f1fb20aac10380e683ab00c4017910b0d0e014c21b848321e9052633f80332c76))) (q (ReplayFast.packedGroup 6 0x13bc2c685910c8229b44b195cf14b1149640185f90bda27842068abf113a1d34292811328f625f248fc91f12fa27843dc880303a217ec43b870d11fe244455f8ab52b1249944f982d113ad247e4f08609096651ec08981151006247c2fc84ef081a104c2088a67135a16440e98964923f27843dc8abe921f2784401840d0826103ca3d83bd022641bc290888f113221dc2ad81d30efe263a482c9e11006248c4978125004a24aa08ac115154521de20984111095207e209840f1309200e08a8aa313c2200c43b8a9709de1d0c53389af135a207c4a44803900625f243bc803121e2782401c8ef1006278408a98d12ac6054c5518a2f0ac21f5c4899540900727840e8811509de299c55189491366207c4d698d1066a054c55f860110d51dd63dc87ac897317dc25b899d0a4104564018a83128e278408a85b10b52163420684110eea25044bf887710fa24144b7952b016212dc25c85fd0dc656ec54e4905881a104405c85ff096d1dd64f081150b62163420684130bee241444a85210226550c4be8775123d24164a389e1022a16c42c6840d082221e4440897f096e02c405c952b1245200e08a85a9152e04542d8858d120a200c48281150b621634277891f112a21e44a4897f14cd247e2fd89e1022a16c42c6840d0826148428f811b0e9a22744a7490592fa24144f0860528f6044c08a858d081a247c292874d113a2afa48fc9e1022a16c42c684ef111e22544798879123e1ee4536897f129d247e4f084b30c0a185c31f95cf108e26c2482c9e10c0a51ec08984b3022a16c42c6840d082617e4290889510f224144bf8948920b17e42778995109b074c426484f8d1e59243d34751881a104c20885fd123d04564f081150c12185c31d8905095613bc27b4115920a12ac30b884f12c21d444be8115157d1d4655c8977081a10443a849d986624eb2482c9050c2e13bc206910321b218f4a9e8641099610cc4248a730d2240ec28d911e920b2ad43dc89d9082610444be8abf03a21804a8c890493b327644ed49e394e61d0c49e49618c0e1ee431e491f8dde54fa427c5ed0c7a247c42787b912c217fc51d484f909e260c2ff8a8693c3247c52749db896626b24ecc8470fb22454ac6486b8826103c43549d5a95e5af44a047238c0a1c8c31d48d7a46e20047f088d724a9081e30b820693a70b0c01584310a8527463b39278939f17342a9969c939301542f5491f923e2ad24e3c87912fd26f622592e90c9a003c21b49b5886e106a473c8e7136126ce55189af8b3225224d5c5830d760c8a4d4c85d1bf1140e1e39213017e0ff40628502931310d4219800f2989261e20684132a961d6499849858e1a540a4bfc40d081e609a4bdd5d1157d22ae19288aa92d71e2c0044965a99614824aec04900e2026a4acc74d1349251e2778a66927f26f421a4115881a104408a49318b5e00c432086070f7913be55a84ef123f0f54444491d885a586a476c26d04d61272455c78b0efe0022401c80312912226abd888b120921ae386889b0ab9200e300840d0826046c401969a8eeb180420684130a42046c4a444ef89de22245278abf11da07441db88ef0c321dd4455887110d522ae2dd860103c2074445589488eeb23bc30c8775152d23b647689ad121f12cc4be4905881e104438e84ea91a71864304863e9113293c47d88ee89df23b427a84ef0c0e22243dc95bb0dc623ec469899a91f71ee41df860707ce634430c84090c7a06ec2d7833491a723ec0e888d291f723b447d840d081e10444bb890f0e3a17dc48248fb881a103c20884b3255e269c058871d11f612e2487c8ed12a625bc30c85b50c792226476840f082228ec52489930e3a13ac44487d9122a243c2ff896110c60f34abd490f90fa1034208870d096e074405892a912c113be206840f082213bc52a8a3b121e2922277c413081e1044277899b150e29f4259871d12d213ac0e886012a3113be206840f08222474b5684ef01ae17fc05c84b710f623cc276491d881a103c20889b1134e243e2fe86ef0e3a241625a88fba6ea13aa277c4b309de1c744bb48ef91da26b2277c40d081e104425996ad130625dc06b85fd0dde13bc9ba84b491db0f84473c41101ba2ad446ec71d2a9d236ea6f84b691a7104c20885ff017253823fbc1d3082610442c98daf0fed1586209840f0efe1582455c4130822212c3ff969b12f917360e984130822173440a81fe82872a440a18a188fef226c3fb48a38bfa1bbc65c486b882610442fc884b11fe21aa438c60525ad21ae55a95b91505213e30085fd12d12136209841111521f64423c40f0822037427648418dde3a8208ac6ef0229208e20984110b9a217411e481f8fee228c40a8edc9033551445547f78826103c0ab855c8fc7186cab7452987724d1215bc2b70599149629285c90a511f2606f80dd17c11ebe1988aae8f230be4108431d85ba0c723b2c4c1270a4c2a3a9c3df0b961e7239ed6a50e574adc0d747298bfa189a386c41108261f3237bc6ff04b51ba639b88dd2b791b26364835306aa32d2364cb0b06a22c9235cc6070f5d1aaec4997a28d4333346a887591ac51a6e30c832904191a3e2669850848b010412243df87be1c943fd466b8f8a43da333c3cb30ed198e1d398908cbb0f1c0fb465585b24a6a324c38d2509191e871854f21f9191642d85a59106) (q (ReplayFast.packedGroup 6 0x104c2f785209033014ca35958513491fdeae8897c8a4b25f44bd8525149e078455184b5022625f409b96a7152e26b40e987f68ab726c4b538a548a4b12d41f8897d03c2045420984110ab62064ae88525153a17bc423d4a10f7e3902292d5d1022a16b429242f385e642ea40cc113026a04dc2df8a0f074a0f5401d83f88b7f1034209886a8ab710342098aa72ba2568c089886b151514963df910289db3d6c4d2404f8c3610342078a7707ce636c051820d07e6013c866856f219112e6ad18948896f186c53b83e725525744235c01504190de6209841110e9093e287817b025e51d20f8c40f082213b20f0c97d096a093c1bc81e103e257442068413022604dc40c852514e507c6127837903c257440898137255202c42358a9683c307c42ad81e1096a21442068411097228ec31090571172270443e83c72b8e12da25cc41308220eac42341e1896a156cc6d874303e2214425c88510b7e104c20881e110ea266a0f0d47b0b9e103c208875107ce078490f45bf8b7e636a25cc0b1081a104c207841114e612dc43d8899109615740e981530971156e0f88135026e045443b8137026621442068413081e1044a508e1f1c1e156c70a4877951a21dc509487583a652820f8c115081a104c5438ab10be207c408981370a4a2a720f8c115156217c4206841110ea188c45c887d096e02ec4ee83c703e121d608a8ab10be216fe20684110b7d214608a85f30bfa29e240cc11510322a342fb8a78897b103420886f910a212f240cc5ef0be229ca2adc46f08690de61278379096a2064443881903f6156c3a18a5507a6239a40cc55b096a20644d881f503e657841c280c12e4a0c9c43f875313ed20662ad8743096a15342f9881913260eac447481983ea07ccaf0838301820c9c43a82088ab712d4449855b0c2620644cf94af242a07cc50789cb0762223c51f947b255e04a4060832710fe58144f4488f8be6104c2088847a9420dfc4534819896a224c2ad8613242a52bc0f988470be61034207888f10321d647078e1f1c2a38d43489508911f10342098a0128f6044c29248478be6104c2088847130e528446189bb06fe2174be8455b93622a74a5785ef242a288c4ee83ad0ab628cc447985d14a9223e0f985ef0c261034209840f082251ec957811301821484193888f28f223cc06b84ec8ab717bc20784112c1a035c2ad84ec912712d455f888783a6104420985f3294121fe1f682f9041121de2fc89869033103420984110bf21d6440c4379849e103420983790e86574408984b5152e21ae2f785248fef103420984110bde25921bcc11506f22ab205ac24901690de6527824f2b460de4209841106fe0f3c1e983d1294217bc515899f061e27a21bcc413082218a445b88c310ba0fe41bc884b0ac317bc54b424f849e25222adc8870c45093e127897c89df104c20886250ab622dc1bc884a849f21ac0ab84b50fee15341278a4f09de2a5c4d6815902a62afc517856128ed13be2068413082217cc1d594a10ab613bc7078e1f032e14dc6e74875881a104c20784112942383c70a8e1f08de29fa2b0c3cb2ba20bbc03b88748ab7104c208866506fe5282127c3bd02ae054c12783fd0c1e12e63a8899e849f054c0ab824f077a0504025899f03ee0f9c10f424f82a6055c1de8159097251e44cf898f0c1e4d8c95780b10ac2266c060802b0c52104c20788b71132156c3bb8365049d158620684110be2158225cc40f0822035c25c862890eb103420790c90a6e4372435c4b5081e104c2ae87d7117618a2423c5f30c49207e151941689b30ef41f384d88fef1fdc25a480387961854528892d00a6526c21d868d13491fde3fb85ef08261044a5047f78a261534277c115081a103c70f8e1509de383a3a8c3e7043e51ea2dfc0b10ac312dc43e93288a4b630429044ef88de16fa25cc88709d912d608a8aac88d7103420984110971078606b81532c1104564f08803081a104c08a84b503a217ec43b888f03c211ac2c8886b103e148428f81530efe044c092874d31a2263c6e0898a88d71c3444d89e1100613bc4ca98d102a621ac2b085931452558c49c41e1822a200c25a85fb03a21c3440688770ffe247c4f084ef07c25a3c0f089392d765d3c51495b1140d078625a83e1022a200c2fd81d10e1a2034b478877111e21d40f089e1081a104c207859108d621ac40f852100fe054c0af87770226049448281c506da287225ac97d096a18142928115123e278440184ef081a104c259947b02261d444ca8591121e148449289c711291d46292884c896b149408a891f13c2200c2778847124612d452c89690b221824259890f13361fdc49e44b58a4a04544f0880309de1034209875103a612d443d887f1132224c4958609096651ec4ca81130b221482495c9e1100613bc209840f12c6254c2c889b731a112d64f0840d082212d425b86ef12551d4629289e1081a104443b875110f612dc495c0b12a5625da491c9e1081a104454389832a5612cc05889b1096e074c43b887a908f04544f088030a2613bc2068413082256ec3719851108e164452c8e0f2a7d211e4f0889d0e9a56ec3718803081a104c20784110a3e223c44a889910ee22042ae81d3096a054cc68899a8a4b278420784110a4a223c47984ed09d6035c38e96ad108e269a292c1150a4a200c2fc85f7123e) (ReplayFast.packedGroup 6 0x352a46fc85510025ae45de4881804622041be48af90a648bc4578903139a300a457c9cd17a122064408d3e915b22541fc432186ae332a011c37d048e008c45683ab242a22bc1f883210f7a390a190c3d50c025b9c1d583f92d8221543a688011fc2044cbfc8cc90782498416e8320915f48745dd48ad86fa0f541be83ab07f2214c9148ced115a5554ac948ad87560fe4443c5a310a51d763ae88eb110d226e3ca930e912733b40aa8c1280470df40118893112b0f4c609489387560fe44298855245e48dc44995b92d9e300a449d6cf1821008e30782470a060df401183d5047a058442985a31a79223e0b08d3e8a07182428140239756008c5dd44ed89da10e2123c87906f9001600282468477001411d4889800a22ba433c00510cd221e00288ac9103240c630487999324a7c4328852909b0d54676437d96760df44268d1690ef51940c4484d977a21341688644909b2ef4307884d01da1b1c396887591c6304a435c08901f521360ed861907ce5ab4c6896df002202a4b6d872d0d8e38cc2949395206a04646654823a42256421bec8231a2e183c426886b242a54ac0588c1117a21bc438e959b0e6a0df447c88de90db120c2a0484d909a21ae9238d5a90a30674836484d8c1e54ac0588c11180612ee37785fd097621ec4409229120e3adcabd4847a1b218dc866483b878613ba411c60f0966345a40cc6012aa5183e6ac8d5d0822183c68b432180060c823fbc2f92ed11ece39686c72235183e3078d588f531dbc87f470da56a222caac460f85a6183a366cc61108634fa34dd5fd18c1191663096b71ab5183e6ae85f30b9b0f7c64c45bf8762637a2d2cc5f2c0a325a2b0cbd131a630422adc2dd15990096012989912a114961f68d9f041a059c17c44ef8c1254a41fe804b09dd04fe1e195290c125ac409f84ef2dd2249ca3844ef87d61a6c05193c2866f574400a92a881c31c840708337254d13b6009851089b31704881433587aa486cac440f18c320f9c1df87b9066a03c44b044bd8e4a621a25ac71d310d11ae16e83612d3110a645b96a488271ee45ac44118c8a08f2180d71f0602497a207c4292c21103628d9254847f0f243d6843330a21a443d442198d2210ca002c4b5000a17d420984112c3a21b20f8c27f0651045636d92ba800b04540028aac82630f9c30d846b14ed033e1ab83d3047d013e30d82db0421002e41d80ce800b25f402781310016013c098800503e102d6be880b510a500160988561009e001409884bd04320de4206840f2ba24aa4b10812909b2582c051802b00ee432226cc84d135908660278005026212f41e586150b1a103420792a92ba6086426c89ad1bb6143405090c889b3074c1f085cd0e1a054c488976b0b0d0866ae881292c424aa420684470056031c05188032c1608644d644bd953a16742c7894f154e12f41ea83e10ab512f64448ab88973133c401446fa636096a1bcc3cb103257cc276892c85f705d417d430d811e0bee95480c78182031c01541e18d0a1a0c4d2418183ea0e0cb034131800a2afc02780050302568c4a485a114ce0f2c2c6840d081e57449548131016226b40f090c9088e0bbc10cc0dd1f910786209853f084e269454186e30be208ca0c0cabf1546165c25c41418c1e060416d82a31239002e4a4859d152d0016027840d02822a8c2cb858f000a002c10c8a7313c65af496a81371476078450583d51c1e373c9c3892105f6380a10cc5f31546002c0f892d52bc202c425e89d683e32a8c2c78a968017165c4a44005954616542c7859703e2001423783791291001655185970b1e16544ea85f3081a0f540f08e0f000a109c10c8938800b1034707840f1c2a0f54005800514ba11c423995cd1242389452b8d72843348542068e0f270e380c09b84271b9e0c3450341f18be62a8c10c85950b2e10340f88995124a1d0c21389931c1e078210cc4130822074c3f9821888df4ac43668a3f026e24ca1bcc0c1018e16341938a970e8607d409b8a3707065e6cbfa421987c2273a0f8c9a10b1e267a0f0c5f3104505060a085f303c207d4b9083a30e9a1e6c2d2890883c30504027858d152e07840b896072c160e0c1e683ed03e201dc07580a303ee17449d387770f66169448b41f18826103c20885870eee1ecc4888e151b5d07862c681e124b6173c2e889ad0be6104c20881d307c21f34488880d0f661ddc2c28153173d07860f885f30826104442581e083e3074c4d641e191fe552c50e4141809e25242ce8a970f320454b5e8141135a186cb0a84d9145e1efc527837306aa431a0a0c5f3082610440e9884b116e189a098c61b0a0e04c40a081e12c4a0b6c01584470fc5078630d85070c1e0764105921f15120b6c1c9943a828709dc10c404f83c225f425a81430be62a8c027846f03e20de449241f188de17ccb0a892f09de24cc53b80d70c4222dc47981f089df0f6c209840f08225284b4584ef1c3e3854197856f1bd111be2f98799022a104c2088887135a5a9c423404f954617cc209841106f21494a5085f30c4a22f443c846f009e26b2237c1130b7e10342078e0f1c3e385429b846f30522972292c9c3149d050e0f08aa312fa050c55f84b711dd050e55f8525096a25f43fb8a4f10a2144c31488b7118648a442e886b1a32050a435c3d520b62522428c629022622e44488a97081a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaa4b7cfcf01e63e424b4c3c707f925968ed91d9208a460428e867d0e7615a24b1c70112a753d44d24949815612a2364c9490d92337a4a7c94723e925263648948830b06140be802a92932c541ab8caa928f32d469087591a1d25063e296d2927b1744a6349398c9a1abc21d8498924f249c015493387aa416a497cd7d0c5124ae00197808f230fb43c84927918a512a492c3a50b1521360ba884c818b02fc06247078e0e1dc2491c1750b0601c40e3444d85c61132490c5ef0be234e248fc0712fad243e3a98be291cf026ca68806b041505ee30d83ed243e08340bd82f891bf485444ac61f11bd21d62d9973690c705d4abc4861981a1d645f4484d82d600aa40fc16b0252072240ec5b30056157caeb465d817e02bc2e9865c902301dc01547e7aa724f3237ac2d5027d1a6e0768fcc8b9b008c09f87b91ab2015c34d813f05a2008c09f87b900ae35645de85f50b99196e172865a861b5bac052806787420c24a8e89a50ca2019a02bc13f05a604fc0118615255e02c402b830c8dd7006c007814c861b304c49d8c988503130c27c40578046185409f83e728f6588495784b3077e1bac02b8289103a239c06080c7103e0c9c27d84d328f20c344d280752af2586424695cf080e09ca02bc023027e204409f86f5027e2134b5e80232c421bac40e83bf129a08dc30a92af018251ec151936309561e4c1f384b303b213ec26984cf134a4c443af805705f221fcb01806d00f60c2424c86cf0501015e22a8057027e1b1c396909921a643f420394db0082430404888691e261f9cb1c484d804604fc30a92af103a030425985c1095651ecb108861029a088459b90eb09f6134c26784552dba2132430c0230c2a04fc957947b07ce07641df879300360414083947928225e62426c4b30b82185495780b104420e5cbe38b3700ae42ecafb90cd2126035ca6d94792c06218403c878b2492429c9a78008903b04fc25984f90deb0b4c40f46eb827e12cc90a84f905a2207a2d3c24906d25fc22a4c2550a911456ae78640827f04fc6ad4247816e5d7a09fc13f0b4e345a09fcd170a2a04fc44a9215048d145609f85150046485448482d6827f356c68b813f0b4f5d745de413f9a7e345c28a8023027e169c48486eb2ba636f490e83a517c91bae6de8adc8b4f04fc28a861f00461b1c39695d1255243c427b82d7303255dc22a82872f860a7488786372936426437590fd21a6010499085a7103904fe28a8023027e24246de8c128643037437a413f8326345c28a80230d8e1cb44268863027e0fac1b98321218121360768874827f064c0118863027e0facbe2884d2181149e29389a484a7094c943490987da218a111c5ff0445241698d97fe89b32cdc26c4247848e5f4463048ad81a6223e4568f9c818b031401545159ab2241428a8d1512522eea28ac9050046145444792f11211223e8ba884b911e12d228ac90500462e74afe8c490a2a45d467f4515920a2e7428a80228d371a6c5de45158bea189c45b88b9100221f42fa81d1017206bcbd5922101aa128465886e310962aa428a8d088feb0f543fa490992522daa3b9c7c30ee5241668b80230f86356cad486e32b3923be9889102821b1d14086851091bf13e4457c7c321ed223e2fa85f11755102e1b0822d05ba34dc20595812efe09ec097802a90f31c84ab4485faaaa33aa394c8b911861f444d4460f8fa237e22d2d7a9256e1ca2144c16702520a222b0c3af03d1008e0118d5c8a8f1944a3743018c0a18bc27a89c885ff1b8cb98402380460b4c17f402380460c042d286c7251a3182180c2d505fd09862dd88708047158417f830100462ef490a8d5b182609846304023977a158417f854700460c0430495d5077a183c16896e88c1f1d0c3b7864505a2247c06e8711202e217c6ad45478ac20bfc1808bbd00461d0caea86450ede237a180c4b317790bfe2b0802310f2345c1d5860f05fe223c30083ab03b618641f6921f041a0f5407183272d82201c65c83f90e9a1b8c42a8801231a3f8405881130a8e191463083010f7a39122a3c5b70862151a447c3d5111d183e68b80230ac221e4457860f0c320fb490f820d01c6242419348af920a225448795d5115e4b5447786452d8122be44a83ab115e0fe248fcc032d922f42487d73d16ad24260f98bbc920b34fcb648bbd0a06318243cc8791a2d0df606f837c91f30e0cb8d48ef8bf217f469a48df81da237c7eb45278e9a149a469c8d30b7613da2b0c8ef07e21582322c645199523be6ac84111a2d23ae1e39802800f1fe40034881818e4ac23d9d28b2a9515863d985611a2d19163ac8d4c8ac3356416885610c8a23aa2b0c2d111de220495880b10be615843abc627117a1fbc3ab488185a22202477c02311ce2202475cbbb31a62daa473c613256207cca3d80c102520c9c43f48818e2213e487788811a7a1be462f480b8c4e202cbf148e38be6189c95995a491bf037406f8bdc915b22b405d80b916d522b662980b717551ece3dd87b291031c44877885f8dde1bc4629481f8e5a207a411c133018a636a40fc6c721e1008e6ae802316750df605c882280470df4011860f87560bfe456824790a648bc60983d32d9e304a011c60f1102008c123837d18c20bfc46f823c85ff18640ed82ff10be367c06b80e3047a21643f780f90162207cbfc8cc90a76) (ReplayFast.packedGroup 6 0x1482220c8ad0be2165c31288b7245222e4479831d01a628c422087110b4a238c2aa8b6e8b4b28e45b944418be2165c31288b7245255042d295fd0882310a18ec2d1115a165c2f88621116e48a4aa0831d19ea25e463b431d915a29342cb85f10c4222dc479922911720c744d9c55517850c762cb85f10c4222e440080b92f561cf420c8113063a26cc667431d86be0c743b38a08949b0b4445685970be218845268b7d12f23594be68bc2949b22e440088b7245259fc2d283750f6a292e6b2871f194522b651885cd0dea22b2524c7672b0d1556250871d251255ec275855506fe1f32523d87119bd2906aa0955916e927beb1093712ba11b361f08d88888317c43668d1311722004b1389ef30b2110463546cd8d9a357251fc72517c528f6aa98cac94775b245934a39817628947ca46db8db61c3a51bcaf52c4e2b3a37ccbd50df2307251ac3d52fa128ce12482729463187c08a87c3134d04561698114945f187c3dd89a6945b0fa49a24a2b9a323072514c35517e1289e66995a5186927beaa9962718691ec64f787b0944b1bccaa34295ac4e02f414a4a238b3a39a2147c0bb01722dc208ac115051d28862fa8bae87bf3bd48814115822a0f7c51088e3194528861ef89d71849287e57b859d18b9287605d8b4a9437068c8164a19980216845714a15942a12a2509caf52b4a2d1a4ddc6ef0de62f62432c9bb0b010f7e2f883de822b284c08a89d70be212dc3138865142f2df4afe8c2490cb219445b4a138be2189c45b922f2452284c38e8a172b7a2f8a50bc5f112f1285636f83a0923b183448e4a1398364a9c6504a0994123252495cd25285a2caa32ed8432205102e462865c80cb0f1c205400580ca0012383c3af0e0d0c4e189892a8b4f0fa42d3495d8b1e29aa17dc16b05f514a61f1852891571534455483f874a20fa37ac9d70de911ce239895c8cef0fa433b41ed87b607b2507c5ef194d14161e98db48963163c28241eb896207aa002c6a900092836057802a94070d545014a0b8dde604a497c089125d28264bc8d52940f16745db4a0586aa310208ac115051f1d4c6484115851e28142f88663022a3092502c28f097b17c425e4a0387525cea500c8b910026162147c28f18f60454b028c44851f320c08a828f189927fe16d820a93f727bcaac4283894e0a0a4fcc9d705ad24b611b8051009a24b24fbc467153127d62d593cc93e71ac42c049f187c62f9a4f6c04908751ebe35487ae93d73d6483f819520911f263968fdb0f92446a4f4c725194127564ea858693cf037c06e8be28f470f8c44d47018f461c04a9b49e58586073a4f1c5071b9127862e793d893bb17442e7858283cb4fd40f249db8ca24a524ebc2d502291f2638e87c893ab14343c449cb8a0e273c4e5809a939f01240228542939701b4038956e938f17cc2fa8bc693831e0c12d49bb84ae160a4dbd2d32a720d224d9c97918e11bee37d854491bf0e8446f96910b0926c60e7949b093126bebec83f387ce186c0ed820d07e602ac2b541a5831e3bac78281a51e1926b632694989353179446f499583ba4b024c1c5f30be22cd246fc5e32f5a0e8232ec02b018a02ba13dc27b0cb920fe1d883af17491c1e16c81193011103623484631e650bf62ce811f0c460bf441f88c2862f47c418b92cc822b262c08a840d1182260c44a466b932a4432206c2cf13161c1c46f861f112a1eb4206866b220616cc4d4440d9772189c45c8801246e343c5d18d21081a3f824d5d24715b126a65dc8629117220044d4897916ee31f4642969b15f526a65d08d0d1a3e5a6c59149a78c3e5b4a4d0c937256e5a6a4cec4f921d5262e30f87c292ef141c2c0807b27991c1e383811512ee27444c1c4ab0a0e144c08a82e9050e187c3e2898b2fd6109c86c822b0b565fd418b909e92ef1c1c08a861f0f8623044a0470792521c1a457c6b10b0d1c1e44a88df0c3e1f0c3d68bb9096a2f0a1f7c61107dd19a65d3859b176d045645789770cd2045446f87070bea0ebc31388b9100262c40f481132fee26124bbc669022a1c1c2fa8627117220044ce470791be04545d14669822a32d206ac5f503a202e425097ab0cd2035208ac8af11be045438385f51cfa25dc4c1862711722004ba5920b02265fdc60349838bea39f431388b910025d3c60649779cfa2fa2383c707074a5b0c5ae47078c3e2d34c1b85f30be22e2c8ba8b82822b22bc08a85f50c4e22dc45c922910025d2c90581130e0e141c2d597f7197e588c4d08b328e0f04542fa862711722004ba588c310ba187c383974f12ee45d469c497790025d3c3078d568e0f04541d482f1a43a333a08ac61b03b622bc46f861f0e0e141c2d589830f260f2430685eb12ee376c9d386bb0f8604541784977ac2a25da4c1c5ab0a0e187c3df8983274e1ddcb5485f3178d1c1e46f89a7135222bc30f87c313061c1c3d685b330ce4e9c313877715e622da4d4cbb90c4e22e491b8bb72a962f1a4d3c8df171126864fc93a6933f17bc5db499dae9e343a430c861183d266e2fa85ef1735265622c90e893271d4c64148af8c3e13ec45747078792174428687ab0e0e4aea4c7c1710c3626ac9d3498b8c3e19ae27d866a930f17d42f88bae930b341405c8ba2930758541b986c9218d25fe024940892fb187cbe4497b83ba5f524bbc3730d925d9a493c9270186)) (q (ReplayFast.packedGroup 6 0x31742cd8c50950f010c9c1499f8bea267a542c55921d12a0e2f78b109503187cbe585c5220529f63bf968894f7044c6184a798bea194a013c3ab0be6009cb9d4a738b4218a24f2c5ad13c9274e30589d294e3200440c4a6f82d25ee2536c40d1e9929ae1c2947e94d30e1408840138026003c0c8440d881a2822533d0fb1e22068c8194a6580e64c1cb324a61a05e408c0ce8eea94bf3d3cc2a845d1e7d29760298436916301ec0c448a1916235623dbc105268512f625e88a10f6d051e0078146872b0e3c1ca8369068529660e68311038d1f8e3c594370b5a1aec3f1488b8e4a222a52bc3851bb9142e171812d0a1527fe30d89fe8fb71f6c9b34a55ae060b32496c78b2dae0022458c5991a590d361e288b085970e84165834c87df1c141f741ab8b2606aa44bc3cb0c2a56b4496488b8f6e222c44b4a53931e582a527d6132839247601582c312391fce28087f30f6d29361b79206825704ac09c802a9493185492d95a32b525434af34a3d8b5a519a51cc63f0b5e13da51bc0df01ba2b5a510c77f162926be30387b90c7d08d611a802a91bb128446e49798e4a37d244bc4a11ced20d637195ba905b03c44d78960900b180c2a247d38eb2225a2ffc3b715810ece1c3827f2dd50a56bbc98cc84ef02ec379882c817b17fc37980bd100a589a070cb410fa628840708b44843b1cb47ea40e1843a0b443dc86070f26038430c96ad01e226bc31e40e181c22cca10ed5bb0dc620d45988af512f22bfc13b821d159e0ecc14a421d95fe2bd4259821d15c125e641a8af5166256ec44e868b0e1e1b7436c86e30f720efc30380bb14722b3c51b85ff100920d65998607077e1ee4add889d0d161c3c36c86dd106a034c4bc4835896628e40708afd15b620d457640e195c603845804a3987ca1024b7495ca944328845a28a39164925e64bc8f9c94770d445624a39a5e22bda510ca2116661c345804a2194422d12402d70f100928865108503145f491c5714a21966628bc5108d9e945f2b8c1f08b2502c22b42510c0d7164a15f45684a09a30247242328f4e93672cec4bec8ab1629113613c83e9089922b679a8d6d1b8904965638b1d024a2c123e9cb4116661f4c5a28b49115a1c444be952b133b02c425d497d8dde034c7ca8979817602e456148ad966622b45a2496d81ae5ab2456c2d116921bbcab38b008fa71f4c456896d16862c9c59a924715ca25e49788af892f3140c3868b0292db22b43e9896d16422c6c377924715b225e4281956715f525e651d8aea92db5fe4456c7d316622c8c5a38b3f12062bd44568ae10a061c3457f48ad968e5cf459147d3968a1f4c4568b348fa75fe43e98b1a915b2c9c569884b87aa05823e9d711158d17f62fe8a0a8ad319fc2b445c9b11e2fb40c445218b2e0f6c3bf84af0b925a2a014c7d30b2e28bc014884b1462187c3e185209097212c0148a2f00ca28c430f87c3115a2304c338d7b117220046828baf2f7e34e2456ca211af625b495b88ac909700a40328a311a7a212c67f40298fa601946a3859712f200a4ac4497980ca0b4c64844afaa820564257496d9a7e35ec461885d126632fa35ac6b50ffd23be1dc8be6915b28f45cc47d39462019469f46b5913249aa26cc43f19a912f60ac877f24d5106627c8e1a88170d7ca4f42b186ea59fa153c61f09b10a5e13f8a2c80cb0a9c1f885f1146222b409f96a90cc61dfc20c8065188228c415388ad083201942f896a90eee198c25e8677184901962f883f1027e5aa43bf8065052e0b3c63b42978be20fc409f96a90efe25e467a406587e204fc2f882970562102c3c981d924c201945f1440b87e204fc2f8829705620fc409f859707aa187c3df87d31bd6328a158d6a51186217445b88310be25aa43bb83d51d9e25e41bb83fb069e306c16e977f07860faca52930d02f205fc11c88c5056234dc06b85e70815106615396a511722004ba58a3107e204fc2f896a90efe1ddc33188ad08322d9433b84bd16c1106615383f12d4a22e4400974b146204fc2f896a90efe2e5415383f12d4a22e4400974b146204fc2f88297115a0b7420c86b50f262d744b68b7c8d6b0fc430f8a31027e5aa43bb8597310e0f543e0910312fa391487b8e43091a498488688ef0d6a2dea20cd6a511722004ba588c310ba17c44bc929f08322f120f8c1f11a6d23be33b8b7e883317c42cb862511720fc430f87c31786230420c8d52915b0a9c2f896a50cc6230c42e8933115a0a9c16785f12d4a230c42e8933097a12d463748ad896a30ca434d3712f7205323e9c1d92d7a49842e08ec88d9b15545d042a794620a9c09f85f10b2e187c31288b7245222e447987c30aaa440c87b85c50b8211d4240848f091a115428990e921b23c64886869f2856040a220c7770ced0c762e0899c854f28c430f831d00ae165c51786152d4a22ec229844128f64aa408984f921d617142e093110a6e115428996bd134a43cc86582a7212259e402088690fa65984143866729b255cca3c44419462015c2f886cd088216961698be28a43579c47795d0895f1dfcac7444192f2306a18ec441115a0c7425785970be2189445b88f3245226cc45c44af8be2165c31288b724525504afe8c410b2e17c431295fd1172106440097ab02261cf41df8c3518ba0d7c5244419912220042cb85f10a02046c20c961d095e) (q (ReplayFast.packedGroup 6 0x3172439cc4d2c022e8a41bc04d17ae58045ae4717ae7e214a2d5ca1d30922f3a28fcc07183e2ff44818bd68a33057c282429787d205dc47785aa84ab61942c7978919d1091616e97b7022204aa10fd897309d04460ef8296809b147c1f682e904960444ae983c3295e20dc0fa813524b6173c10f921f02a64dac9df804d30c2581c09f8d3b0c3e1efc78c903b21b2427c12291030a3260bc3318c5c848b581c30f858d2e8216f431290c708aa22dc9e082451132017c4b8411187da092c38b82dd02de10941b197b726f20954b0392512c1a1764071812b038a044443f8047283a0c7a04ac5b3012a072a3c7c71d1a191c5e28f83ed0496581c273813e8b8f17bc4ae850128a516ae09f982f1536163c2adc3d50bea201c62e451f84960db42ad824b07da566430f851f2ba61eea28fc24b2d4e0fb4acc85cd09cf22ac5ca8419abfa3102125c2e9154a092c30f84e70a3e0b443c7841924c1155e004905f0ab2436a273c24b13ae0ba4552861f13aa1e3c28f92611c86092c30f87c509ce274459b8e208a3f092c0a2897d0de9139e3e289d10b810516014824b07820ba45528279028a187c27387bb05a2147c37a89d70f1e16ac7218a2c8a3f187c1748aa5028a092c01484e70f760b441e082790dea1e3c7218a2d15e5139e1688a8a847b1f2cb4595ed0e2e612a013c23d004e290c42942bd83a6189445b922f07c21f2cb4582bd173e155c27394a087df0f84afc439796ba57f45eb424b828a092c1cb80291306189c45c88c3246e217428f83ef15ba284c55d8af914162bb21f7c24b072e00a44c1814507de189c45c9237116e48bc28f96bb0b8e0b741748aa507d20d7ca9645c796262ba4ad28b168a3f2b6c57295a515a90fbe0148a31165a2bc44718b3c872f092c51889d515b10c5e5188acf0a3e2b2a153c64d0c9e0fba125c24b2d7a144c17482a711820e5c2c68aa70046141c5908455084e436418b8245213d0e5e12582a71182144c0a282e9154a0aac88183971502115421390d90b8e092412290b3213e098c1328b1e8e2b4cd4c0d45c78046062c4be967720d916ae0c58e8912f90e5e2d58b20854f092c1748aa50c3e0b4c581424b89560ba4552861f13aa1f0c153854d072e440c125892a872f275430f87c3054e153425582e9154a171c125c24b151e184c38a8396849711542a682ab0496111c859887321d12a3e30f86a71642440c87b8475091a120424790e9221a436478c869f006a2c3a4afc5f50be22b22456cf35115a35b44af8a8e9647474c83f855123612c8630f84fb21ed08c6118977496072f7c3df49a791562e5a12cd07f22d6065c8244145828a2c0c4d34145960605142a682e9154a0aac54082a708aa144c21390d9048a427c12c826504c642cc58fd10d1e32040c93f94a8954f165c5534b118d9e1b4412d4b0385d22a94503c61f05a61f0a0a2c14513ab0ba41698aa48d4f287cafe834d940e2b42140c9d50b05093e13f944a828b05141748aa5027e28c4127861b07da08344eb81db154e187c3c78a3113ae18441a687c317be43dc140856b220660d450f87f50cbb4bc45e1414585d22a9409f861f1462093c0bd802d0956275c1f68b030f8a19742c6859d028a1a9c6a941458a0e0512353c59d140e287cb5b8d568cbb186c106861f0cba440c004856f21d21a9c87b8b0f89f612342408455091e443486c8f192cba4f84b234b038c360ba455283ed0c3e28c4127820d13ae076c3c98611069a2f7c5818a072bfa287a581c61f0f86440c2b5828121ed093e1f6824f2be20be4bb4804e9427284c5984aa7954e2d2257ec6270be62d224f8c3b913e12bce2908bf095c341b4203905895bb2c8c57598d3164d2b6630f87c311820a9a56bd60518d12a963a98aa4959f00a45964865a58a2192566c5f50bde2d52562c5f30bde303a561c029163d2afe2fa85ef176927e64fc813e8c47166c3114abd86c605dc3c283490d7e161a552c30b152f32849238be28fbb17cc829449f8efe12c2185c49f0ea60c2c6388c8307ce566430f87bb0f265a9c53d83b905ba34dcb068a970fba5fec552430b8ea631c455e875315862c0455f8ac50616485437a8ac5077218a445c889116fa14842fa8c7705ba0d7cab68ca324f227443a697b519292b162cb8c9886172afc1858629117220045628b7c86170c2c53d4ac5ac1e3092561c02916010c2e54b830a95831dfc63b4abf877204c44eb8a16957b1d4c24f8c82944f1964b3548238e3e050a3a4d237144e32fa13dc82304f60c9ca3c42e78e920b9a55ccb8b16c6634c5c34ab5a6e21bacbcc4ab3afb26332558d78f28f10a7e1b7829e955b22e44ae4aab887e314217fd5911d4202c417f4aa7968a2bdcb5b8ad0954b02a40154aa38b2e2c92550cd170b2a33e254ec58f2c010a7e3b38aa9053e5d9254dc58f176d2a663bf8b94822b04c408a4a9787ce0d7cc1e96028263184ca3d813103ed2a56aa08b0e9527022407e4a918b1e3312546ccc100ca2c3253dcc99115631da28fd62715e1127e3a98c710ea62a3454886f514f6574c5be85f50c4e22e440088912e96463464880b10c2249e4384874d0ece32542c785010a3e1074270849f2c3929ee58080292d1a49e445c874d0ece200464a97bf141e29ec5be4a91984a0e9c90e8ca0951b1d4c2088ca295171844384834c9513) (ReplayFast.packedGroup 6 0x75eb9892cc830305bcaab412d8c1617ac25289d2809b01340eb812d06b201340eb813f0c3605c49e78181025a08dcc2d87770c4e5aa45004237809a075c09f8347025b075c09683e72d4e008c2e683bf046d0d663a196a701a6173444743478c3605c49e785ad0a0e160c0ed87930c1a501c1a382ed0a16263c03b80ab12390d1e30d8171279e076c2d685070b0618343c994070d761e2432f84a90156582a096c1d7027e585402681d7027e186c0b893cf0b5a141c3f1942f027604b43c882d6861f1cac313429b84aa2e520ebc04d0c3e075c14d95a30e86250214dc1d701a6187c27c829b241a3e3a14dc1d70c3e13e40698bc316e22ebc37980bb1f4e35a4972871d1f51075e02681d70e8609fc16b4251874a48720ebc35907ce153402681db004e187c187816f24a258341b385db0bba0b4c18597d927065fccbbe81d705360efc38286ff20de0e8444d825b0f3e09441a4874704e6026427d978483af0d9c3dd8547046e0e141a381d706850c3e18788ab08310d6618788ab0a9a013430f835902de58343e18b2120da16e488185510aa643a400486bb28710d661ac95fd187d0d662fa95fd096a30e2187c30f1156013430f835902de494428585d90f862c842dc97f5027621fc16b435996ca33d49788b8c861f0f9c455804d0c3e0b4cb82830f2c1a5f649c197f30dc62f0cab38b7c861f2d94b028b74846f0dc4204404d809a08dc25f96051929013611b804d04fe0c3c62e96c91a710c3e11b804d004e355c033c27f00cd08de026830f061608dc1ac80572d4e187c3df80270ede127c2f784e51a410d66185858f0bde1f544fd8ca2846f013411b86672c16015cb06830f0b1e17bc31088b7245255044fd8c76861f08dc0268dab00ae0c3c1ac851f0b1e17bc31087d5116e48a4aa08d2109621ddc67b816f08d6583228fc58f0bde1f54272c66318d50d662c785ef004e18843a488b8861f013411b802700cd08de0268193004e187c30981f304fe0c2c272830f0a9a186cb53960b02e2581cb0a97fb07060f340fb80c700ea01ac03b87bf06b2163414085870c9a1abc11b910d1e32277c87443598c3e1efc013876f0bde147c013939d156e199488f8f19118e42ca187c4e5009a09fc185861300ae163c280830f28f6044c1ac8ca30b1e17bc4fd430f861e163c2f783d50faa292c3e5451f8bde1f544fd8c8489cb013413f84e500ae5a9c187804d09ca015cb0383cd2c1607cc95480c1064e574409480c704fe0c2c2f783a50a3e1634453451f80ee33cc2c3834f0eee4914ac944e5aba2044c13f85010b1e17bc31088b9117a224447085230e9a269437189fb19421c7439a430f99065814626427f83e609fc0b387f7064d09fe1f6887f041a04a414485d914d1019e1f681db0f26574430a830f07965bac13f8066893f1d6488f41e7abfa313209ac027186901360f396a7026a01342ad84e483cf127c09a804d09ca17d401395fd0c4e316c61688b711720ebc91488012a82079c61d811302de0d9cb0681c501ae01fc6e544e5abfa311a25fc7531841127e09a804d0ab504d65db804d8bde013409a81cb0616147c272849f02de58342358777096212fc011451f804e5a9c273d5fd1851127e013849f2bfa30ba24fc0270b1e580424f8c2689cb009c09f8a9d185112fe2e683bf20dd04d602685ef026a072eafd974e826b0f542f78027100e30d2026c4bf026a009c30f81cb2d4e13940b78367009a5832272c1350bde275431288b7245255645208b78897f04d41ea830b074a2a0a1cbc3692bb504d66d58397026a04fa1cbc5ef1b5627542738397174605bcb06846b0eee12c2235c36705820d221cbcb710c4a230c42e8a3484ab550490c892483972d9cb028b76826b5a9c5de40958e3a1ec2026d7d92ff6053c23581c8804f0ba4552824b009a009c30f82d30f8a601c590404d804e281c4604027809a095404a8ac509ca092c013813507860dbc1cb8bf1079e072c5eb84bf30ca18920e5c04d004e095427283f1012a072c3298bd68397092c1b7858d0396147a329c3cf097e2b1431244e584aa013432e446b8b7a02640e241cba98604d41e195f10c2607e406080c7109a072a1cbc2dd2e2a19da12ac39709ca0b4c026813f08d60952272c39709ca16341258027026a0f0ca61836f0ca60e9c334861303f2031c0ba81ca8cd32484c6a41cb811a072a329c397004e139432982d3125513962c6824b004e04d45268a88872f092c01384e5012a0b4c3349729072d19a6c398625117248dc6908ca91a39194eae9824a89cb02541698c4d0fba31aa04ac24b2ba6009e02684e517ae13943298b7112fa13943298a89004e0f143c9824b298619a416e83632f6e09140888177012a00aa334c5f509ca202a329c4e516e217d433483d30ca519a627282d31899139602684e5159a198c02684e50cbb0b4c5fe44e589ca197473e84e5abfa0b4c5d14397874e4e6214bc4e50ab9009e41b83971772092c01388ef12e2008c1f287cf1015009e12595fd0cd202641b7858d072e2ee430f87bb05a6282c0e68297004d282e3318ba4804f634c5d0802719e90e5e026839690e757f45ae483785a620da3e7c2490f9d20de5dc88370c4a230c42e8971157621ca4eaca9b177925f64778c6092e32dc473e8c4c92573484c698d1c9017202c62048ef8b1e)))) (q (q (ReplayFast.packedGroup 6 0x9441ab83a501ba60ca072c91d01c90486bfb980b2fd50396072879906160b3c4958c4c81cb094407281210bfa347c670852106a60b6402b8507248e1c749b38bff1e6e245448b861b0b961f6444184eb0c5210f42c681ec82430394090805702aa347c670987305cd05561288193005205140aa861b0547184c0ec861f0f860dcc36495e72b5245acb09868b29ea130c237412181ca09440908ce119ea33642f788730e9a269437198b681cb0944014830b05920dec02b85fd1a3e491c5ff82ed01ae039407182a32fee33ec2d0892e86f70b2469082fd84a2165c30f87c307bd0b26128814500520c2c33286ff0dea015c176818301ae054468f98731a22313c2ce83ad0e3a02547d998b70ff61ddcaed828d06f60d3c17e415185da060c1e583e90c26076430f87c32bce56a4a7a96130e0a05443b882e50592226a37fc251028a064c30f854d0b2e1bfc3e087008dff094430f87c32bce1d344398d0e8ccb17f468f98732d562ffa0aac25102aa2fac5fd8bf70e3a17bc79b41558cca288c0aa86fe8ccb33642f786648dff1e3cb7645fd84a208d401442e78e3a3cda128c89510160b9c2fe8251168917f612586fe8b7f491c57242e790162254173891d15b90b9e90a88951016092c1738627117248dc2df821b0bf916fe44a880b04962c2c5a285bf0f8a1ec22dfc89510160c2c5a282d10b7d17f65468b090bfa2c1a490c3d52fa22bda44ac92107e208d449083f111291f7692387dc9243202c18582d316492476169830a90ff22ac5f8477b97ea62943bd96a4901701343b9c2cf06151d4e9238cbc8cd319a4682471785a20c2e43f875306161bd450b430b8ee60c2c3a9880b0e2e21fe40580290ee60c2c174891d032621fc1de93630c264abc06381150ea629ecb0180d700ae165c05895f6923b27e440585970ea61dcc1858629118621744998c82921f1bd4026480b8ea62c04427880b13261d4c3b9830b16fa207e2fa821a90171d4c405881f1601202e3b987530616243c4058aff04a22bea487c753191a187c27c872d0ee60c2c878821b0e3a3202477c8ab0f16002454c87f719d1238e569974f1671231e67e873d1735228e5d0873d1a05223e45c80cc90ff0f9c30983bd256251ec45a8ab490e7047c507484f85aa01323fbc7f72e9d20de53e8b4e8ee7243c3a99247194108d630f877282230f041b18111048a0b74a4f97b7046920a64148b5e842722e42138212903f4b5402645bf80522c6c2df8b269017485402641e7974625d437a81e6861f261c5d1830f1a09201e1678b7c8fef200455647e385ca2c423eec04d15a906be56381af16351f4e0268aeb2c022b1a067c0cf16b91f3e0138b872bfa30ca3e5d5fd18d51f1602698d315ed1efe168804c8f6301345a447918d660d22311c6232bea2a4a3b2ca9917791d5e8048fbd0ab23fea3a4c06d03110bce84982f3205d1d1e974952700ee0822397c32704151cae28087d28e2f25d45be451f97460d5c28f47018ede17044a746ff88222c3236ec6dd12a5072e68881cb196d19a668e85bf1a411996b558cdc8cc70ebc45c9243118519760b881c68c1f2ff43078c1e825b04b44e9424586c609122e3c58f0b8d188e2f786228cab28c456146218a9a291a08ac3bd022916e6c159718881b1634206444d8052257a098c3bd026107760ee844c85cf260c070414583260512087c10f05cd019625580648053064c01442fd8bde0bf22cdc7930e01132e265876487e70fcc53b45698902213a2afc6bb1271156e240899889cf00f42b444e593161eb20ebc5b9084e62c42b081130162139cb66868b03ad0bfe31388b90427200491b82fe826b07cc2fa802717922f445e683af0c4e084cbfb404d826a01342728bd703e717d46bf413589ca04d40f9874316e1139e2dc96cd2fea14243b642ff85fe17fa272d5fd026a13940f98743248e2f0a109c2131171139609a81f30e8619921ecc55f247a00aa0f9c1f318ba197402681f317ad09de66398d3198507ce13b81f3248e354a13bc4e503e709dc2cd85ef026a009c33483bd07b2634c4718d47199e184c0f992b10ab60ff40608023022604a440e834f06ce195467a43d984ee139c2cd86210b6604d42f7872f06e2026416981cd02a605dc1ec8c788c4304d413b84e70046163c2f798310cc5139e0268c1b009a04d433484e70bde166c37f85b306e20b4c40f8be30c42571237fd8651ad5139e13b84e68c4307cc95880c11039169606993011f3909de02682770cba306a291c9590a4509de13b8669255202c42f7875684ef009c02681350b3619a437f83ad0bde1694310858d30ca0dc404c82d3039a2f8c17d8277180d169645b92292b12169237fd2a9016217bc3ab8be88cd317bc6bf8665809a21ca2cdc04d0b3604d42f78c010e5e0b4c645466385a6328a2cdc59b0cbb17bc6bf459b8b3617bc09a804d05a6306c7d28be28b17343c20f8cf887a30f44451451982ee495a005c00b0b1504d628c8135248e3472329c369146514660268bfd026b013428c8bd7026a0e94b614519896214622adca1112b9147e1ea86648a330e9c026850ba43a306a273c04d183d072e2fa81ca89cb0134606416982d2142a25fc02709cd12c638b8aba825b077c096446b8bea17c45a9441986a214621accb512e9e2fda1a3c14f03ba4e1211bd3011f4d) (q (ReplayFast.packedGroup 6 0x271c10d4095807602540669835166e1fd44eb8a1e819b00ec04a804f009a243c4eb858f305e355c1ea866301990256032834d1536243a027c11d012a0c2c1f2803b024a04842fa81350dea07e437a81ed0a0e079c30885f50f26163418580e503b6186c2f584a3094a189c45c88013162044c4f18545086209f402782f905b6255435d956e81cb17d40728d7f1431039637a80e503cd04d62cb8a21318a2c52090c065069a051437a8135177a2dc41d68ad10b422e9c5ca82d906a606bc41c8120828b165c5684125823a02541df87930076163409286f5028a079c30881ed03f2253428381830bea0824afd962284130824afe8af4841357f43ee41f980ca1a9a0f6d5fd3155079e0148a312bfa2bc20a2c125023a02541df879300761634032834d0c1a04d44a68bbd0a0e05140c1c1db0306186c2f593cd09461e144e0414580ca2f0c0a0d24716b904d60148a311595049608e809500760194185859715a257f41688af6823b213c04ac095023a04944878065103e0a6a08ec095023a04963648144823b013448789d7019f18844b54095819e025401d8929154604fcb0a8aa30dea60d432a861f0f862c84072c4552bfa04d2067c0951252013403284e5061d025604a890f0dea04fcb0a806516e203940678ad081cb01940f38ac6812b00ec0328597023a2b4201dc03b03f208d404a85f50c4a22e44009623024a17d431288b91002588c45b922900ca03943e8916f0fa62a5437a40e5964e2c5c1a8916e812b025401d81f9042207b42f986251172200407283b1246e1e6c3a680232fd622ec22988bd0fde0c2c0a083e5046a01945ca8ad104122e9c1a9988302a630f44354211807607e40f685f30c4a22dc9148065042107b60328bc6828308d4032883f028217cc31288c310ba2e8c03281ed1b3905060328ad302822e9211ac30b009a0b4448782351b4a22dc9149541117208f43e8916f19bd08f648782351b4a22dc914954119ed08d64878065046a243c03289a6846b17cc31288b724520846aa08b9483f324740fc420980ca0fbc5ae41f9841207e40aa85f50c4a22e44009623164908260fc815503f2025401d85f5121e369445c88013162044c2b080b11186217491b830b02d2019441f83e90c3e08241ae92550dc60c3c3a68293057a10c430782f902de08442ed97f2841300ec69041f98076019408a89c3178d06be1ed92290f6a054638e8bc2828b187c1b99766824b580438b8af6807724740928065028a00ec2fa86251172230c400885d2c4624843e9403b824a04541ea806515a200ec82d4145824a01942728029089a051431288b9100224a40d7414580ca00a42268151158d0496185804d024a0b4402684e5028a05561ea8a78828b0194187412586160134168811d809a139408e8065130e086a08ec90f00ca2e642f896a5116e22e491488f30d990256032809517720c2c31288b91186200442e811d2c4662c4ba7880b11c61f44b5c8df915de0b44092411d80ca2edc04a80650faa2f1a04ac065012a05144878155023a0e940f6803b1b3907b61ab8a3a823b02540a2815500ca04742f78b9107b62afc31495a7116d047604a8145121e055437a811d123a01945b383ad0a3d05162a6806511dd02560328095028a0fc41ea8151027e5854afc8acc82ab1bd448785f50c4a22e440096232e9e5804577414580ca051448e899a828b025448e862511722004032830b027e58541ac83e1049208f204ac095074a05120a8c3d5074a229a0a2c065133e298a04ac095028a25d43fb8b1d2c021c5c5774145812a01940a5854d00ca187c2e08bb7023a047c817411d80ca2b4208ac0651745025618580950f7e1394026409580ca619c31288c310ba02541ea9814812b0194c3386251172200404a80e58052019448786f5062d025604a884f1462187c18e409580ca619c31288b9116e23cc91488a3118e1fdc2aa8b9880cb0944072814500ca02542cb86f5186a4bc46674095812a01960aa80e504a2051403286f500ae04546598c2931a617f465b406586160b4c128806501ca051465987731852634c17e8cb680cb0394128814500ca04742cb859d0dea330c9788c2c823b019404ac3d50c5222dc91488c310ba5f4412880e5028a1dcc68c8c3280cb05540728251028a01942cb859d00ae0454657406584a205140aa830b07da00a4309819300ca0ef4a3d92b1116a02c49b8820901ae57da032c251028a03940c9861f196601943e08cb731a630a44eb870080cb09440a280e5196605541858629116e48a4014806502a24d9c652406584a205140728cb3061600a41678c29079632bc2f789fd0c5222f447086130326019402b871d012a62dc39b877d0ef21b8c37386ed1112269497b874d141e171c089811d2cba07e4058862282ab0394128814517d203941288145248e333a0a0c03b12650396151815501ca0944014830b03da24cc429885b2452220cac98777046a0b24173837b14e605042088d308283186c0a089f486f70944072888712650b9e07197688593189c2f98a2a846b094401480e507e208d2151c0e504a224cc429885b2452220c49b82a31a3203346aa42a384a20394499885b110624dc0f68853245205540a2802903260c2c1f882c90c36054415142c99a32302a0f6c25101ca24cc42d88832d1a015a0aac0e507a6) (ReplayFast.packedGroup 6 0x4dc64a40e580ea009c01d956301ca552c47f979d18ed01d601d802700ea12cc16b41118c1218649dd88f907f901d601d80e5004e182425995630c321e6417483c7242a0a2c96a88eb07fa00640b6872f00ea01dc088811d04aa33a208ecd1b0e1a339a088c54d0f161dbc4a38621229642248e1855123e616ec0e084d9065645c2072c03b004e558c08880e5022b095467b40e5807612cc07241118076009c2598d2101cb0b1401d84b305ae574409492a92b4618243c9854d0c320ba40ec8963017e12a42f585110e825f0a027c01f1bbd009e00f803b05d215340b286bd0f861cb40138897009e24b206ac4550115033e95483cb0c2a0764186404fa552568c0b7960d06ce51249b78ab10cce0734ac08273072a535c3f185bc804f007c0b295e90d7a0f2c144962125521f0c05f80c504f60c9c03a892d2b46009a026c8d31b2900ee0268be30076303496a960517ad00ee026803b009e0f54aa588ff245228fc3da404d809a013c01d83b10a9a03542db92d52eaa29ec61289032b9a32443bb80ce81ab105c64a954b2e7e23fa067d5e103ea04dc0b480c702e6071c0378a6a812b007c64e404f809e2f8c027804d012a3284067803b0762577461240cf8076328490a952b016212ec64840959906013e02780cf18361d0c01d80951819033e5fe804f809e00ec067978715ad033e3a192152f0e354c2fc888d1a8d013e027804d00760b5c6878d1d019b17e428092130162485468286ef046502563d99588809b00ec00f87990d7900ee01d804d194500ee01d804d074a0cd46b2404d809a2a5a032c5f70465013601d8065009a568c1d283f104aa303460d8bf10a025624488891911222174480834f05ae568c60695d1022648541458c0702e60234ab385f7039a1b8c2c6852280cb007c01d8c17009b0e94baa403b809a0ba401d8065012a328c174804d0076019404a8c1f00ca0134174803b012a485406d8d65104631aa04ac61328f61d0c2a687b9113a570cae7851501da16ec0da96130f16112c43f80951582002204ac54d0f16036c3ab40658076007c64e801f242a305c00f80db1abe208c632403b809a00ec0328ca3009a00ec032870d1a9101963dc9577149100ee00f804d0076358460c8c9f0e3e0f8494e82d518cd00ee00f8743193a007c60b801f1a86007c0e995d10226019428085f71abe56fcab389110dc6224401d87cc80cb007c6a8404fa5aa0b5a026cbfd1a3a5e1c641403b895a149a014c01f02c9009e1b38349149e5f0a00fc04d0822007c494804c803f007c125890f00ca00a4aa0891711062574b528bc7003e009c125830b05a2019430f8a8b053e2ea2014c04d003e009c125830b04f2275c01483ed00760b44032861f19ea2e5c5458b8f0be212d2026c01f004e092c18582d104f2275c01483ed0076033c487403b878234dc0b78363084a08bcbd14029803e092c487802910fe00ec00f802704960c2c1688029121e5e242088cde807700ec00f802706160b44032861f005201340278a8b17e62ffc1ed8828809f00a4494801f0496243c013830b05a21dea026c1f3007500a6185801f004e09e412582d10782187c01487c11c863914516403b803e092c487802706160b44032861f00762d7c5a8802915160f5423588368077007c013824b06160b44032861f121e5e2401d8a8b0f825cb45cb403b80ca007c125890f2f1200ec5c785f11532631a01dc01f0496009c032830b07d20b741b180292a5a10a45d840298f260774088401f8076013c0668717009a17cc3cc80950076187c3e0880b01aa0edc01495fd01ca1bd400f862506ba22e43718801246e3f84ac89255022602c43a68293084e2c8206ac04d007601942088b80809b013c01d804d019b57f461a404d8e2e013c01d80d5009a00a4afe80e50dea13942cb8b0c809b013c01d80cd0bea189c45b804d11710356027803b01aa580401480e509ca0332072c929185100a6014892916090356027803b1b4a22dc45c804d019b24a465b404d91e648a4487804d0bea00ec272892919661554656409580760c2c04a879901ca045406a80cd04ee0b44616411581ca025401d81150e2e0134b008c2d13422b9a08ac09501ca17cc31288b9246e49543cc8929128d039604a8799007601941858b8515721bd42c789c305a22e0204ac03b009e025406a95fd185a2a4437a40d5807616742c7890f0dea57f457340cd925232ba04ac04f0616025406682d10bea189445c8801116e48a401d80652c021f3c616866117650336027809502aa00a401d861f196e45d425f4095812a013c01d95fd12522b9c38b8b04812b0c2c02682d1009e17d404a80cd0752298a066c04d0c3e45d40e540958bea18940aa88b910fa200445b803b195e0354656404f807601945c4401f8b2a165c2c6830b003e013c49482d11631013e30585f5084e0bfa00fc54d0616187c49482d1003d00ee027803b0b1a025406685f5022a039437a802303f2182c09040e58bea16342a68597166e5f2c5a4860b04262bf2066c065028a1bd45b88bc731a62f0a04ac84f009e00ec2c68095019a17d407281150c16047437a80230243141c3e585ff111d04762cb8aa315fa1ca45a4411580521cf459940e5809a275c0668095009e03942fa804f007624a45508627256e075a072c9290cd1033608a804f00ca))) (q (ReplayFast.packedGroup 6 0x314a3c83e7041a173c95780a30ea2012c17c82bb002d032e06284b307ce08341de94790b9e5ba406592ae818b12cc0bc817f11020314169872d09f202549b981d6818b015c013817902fe220407084b3066e114412898db018a4efc2e081a506be042a128c17f08a20cdc02b802702f2220407084b3077a00540fb85d502160944199421b8966086a085c5c10b72084c3d4401787ce0ef40ec82772ea20834085801707421754a3d427787ce0ef42e785dd132a51ea065c0cb09f20b4412ac72d044243c2128c0a91a6d092e24884f6847b122c024843880030cb439d88f10f02000447b882b269d08d687c855121bd01661e287ab0e9a08d468e83c501e2092c070836d2b8616ec76d840930f20f9402c8c0b047a352a02cc0590e5a34f442f8d270d8e107c8ce424b9aa603c412581d10bf6046c128811b0bf60f844078d5a84a3304460284a10afd092e078824b18222d6c20983e507c628fc25e8bee8497074c1258d47178617dc2509543022615fa125c057177508f6649897319e908d630b8a38846712cc0b6401f803e2282110c01f2fa5038600f80e08437007c4964213803e1a82108c01f10dd082600f8c6683f3007c56f41f5803e31d20f9c01f168107b600f8c5483cf007c63141e1803e323a0eec01f1935075e00f8d5e83975e5c92741c1827a1d9c2a241b38b7607320d7c5b529f1060e78c8195207505ce78c8851220505be051965282db182492d800a82cb417cc7c90da82bf4694a93907a824b16bc30b8870819f1e543cb825a818f02ac29e40a18a02164421f855c813b007cac48c2280cf10fc2c890dc80cb2a7c249800880b3351c6978cf511163282005c04f0c12002c04e403b926a2f2a005d5d100164aa4094803b011a031a01dc02700ae013c0058609013213dcae4400b804e015c0ec804f0c2e18243c995c9011e4aa4b1088210bd6143427f80b12ba216c4ad183cb0076002c0f087710d721b8c2698519019e0f34acd8d531a8e019460d403b811e019c16b400b809e4aa430483cb011e009c02b95c900161ae426986170b621b8cae8815f03660d3c0ec87932c4220842f584ff0162568c1b48125079a00ecace8321183500eeacd8bfb1a060194686400b809e57440af81b3069e568c1e592a90c12009c02b81d90c2e1e4cae4808f2c4220842f5850d0142044c2d8863d0e9a1e7cb0994f500760da414083230e4e002c391805907aa059202ccd1d17fa1c7406e86e9202211a4773400b82da05bc02c8cf518d2002c667405980b25e0c23484631e0d05be6288ce5001632ea02cd0f900b2433a0b6cd1d189a34142c586f321a100ee02795a3004e015c0ec86170c121e4cae4808f2552588441085eb0b6257440af81b3069e0f2c27f826106d204941e6803b02cb0c845eb8c1b2af6246442e9696807734746878c4d17fa00ec682400b875a002a0afc04f0c12009c02b95c90b6207340af82fb09ed057e95496212ba204a440e80a70b66568c30a879303b207349fb849b097212620aac4cf2a0104de536840d31022822092d88f01a2029446f411d803e34b205ac01f0d79023e16a804f011e182404ec02700ae185c2d887bd0c79023e0138057009e0a2c1e3860911d648540fa92132b92185c2d88a5112c61e4c00c802700ae076427b84a910ea111c047855f093207841c04027804e0136aea8074804f009c08e804d024a12cc04e8be9242a02d466983e1186a2914667409d804e047409280b50966013409b8be9013a334c61a83b5244e333a09bc02705a204960268027024a09fc0aa813717d20516b9e8cd2826f0494013827f009a2fa40908154824b01340a28125009a04740138909026d05560268cb4828b013408e80270a0604de5f487531b7a333a092c711013a1ef488a41158c321492066c1b10685013601382d3009902d6aa1812902660f943a187b92b762274ad782d12a1a23a428a404d823a009c05a80cd0f321ef408a804d024a0ec420c8135a48e33d2026c27f0099045606687990f7a02d408e8cdf2a82244448b92371026552c68796a32d762ff2066c0b5023a033408a802712120484092c25517e1048695480b12dc9033605a811d004e348466f89092a822ff448b815f10262e7a05ac11d004e558c09080b50f321ef43b780cd024a306c606954b0b4623fa092d247093e354a066c027023a048405a83b12ac634745fe8d0f019a577462641218c12568c09b85b70f7a18f42ec8543274a1a449bf85a70ed902d608e9563004e02d460f92a9059e048205ac145024a0e9401383e9023a02d4a948387049204d205ac125004e0554635836901690556090811c828b0b3c013413587a6259c1fc4125823a558c30481252b4604dc2db95e10f7a347c5ff938b0c7a17642a184cf1b7a341a092c11d1a42347495481250243225c0904125aac62ff490a8dbd1a090486013854d05720da409080c7011a5edcc10865b0ca504860138249057257441e5879307d2558c304854d03b25ba41d996eb10062924166889b014e517c28885eb072e15ec316862f2a4a4a4424a931d0ca5047601382d3009d044600f8c64816b0f5405a40e5803e305a01dc0bb0de60192013c02700765754638803b2baa009c072960518690396aea92150e1a32fa01dc027007601d600f82208077007c666402781ca01d4013803b0222) (q (ReplayFast.packedGroup 6 0xd488b808b0fc2492499193e900121cfc9c7825f21590cb6a2b98b5026d051e00d8146865710941968fc106563faa196c32d076910967dc8fe4883f167c08e415da57605743d344198b9a04fcae08022882f141c4bb93cd02d604b2101c2032b7901960328dba82df03842db808280d701ac0b784f52f29104650a85ea881b126415984f529350226044811c8817005c0709215168a0fe657b871d15c60f8406e87df253a20d45a441318e2216ac7ca810b8262042a15cc643057101f635f807d0c2e4b2a1fac06d2ef64f140c443ef839e06940704213838e084a1ebd61325bd0f4608d8d0e86ff1c744f44357947e055c3634137826e127408e4341999e0d5c68e430d8c0e01d217ec0030f8e53c426092fe85f3047433590d885e310fc08e42b389360be408e42978e76139a144c07b2921007e00f81f284f7125c4c6811c84f322b408e423b883e0472119c0ab1021002e957800a84431ad45d941d1817231b208ec1d119f204745d383a9243a34ba08ec1d119f20f5408e8d2f248e55ec978921d1802245462883771066140c15a8c8a83a334bc08e81d11a6603c460082211b7a348a110c11d03a234cc0788c0107c21ee43d68c512ebe02c405b952b174d07469238c01002e2e9cb5b8c5103a223fc91482d12b12322a0e8d2471802005c5d396b718a20b4408e92471802005c5d397111a465adc62886190e463a84371822124aa1d3430298d107ce076c02a8c8b2e0a15ac0e895892ac637044888b2b14e232ea110c60531a2005c1f384dd036a0af4168970509c108762b285c28427066407041eb8bb618f20f4c55121c90786a7898a881e318640ed86070f26634407882792b761ee431f830d098609ea0e9c43731c610d20e8c78b2cfa00220a2c227051a206c46c834082470f04110821c822f180414440b38772102a050c60927760ff4bca806b041d019e66780670142491c4304067928e019c0a2886080cf251c6678cd3198a17e4109861900ce2c2c08b8123197e485461a81e10de232acb0a83eb0c8a08342c981530165048e1098067022e251c6678cd3024630d428183d118e1048e4a3890319a5045e58583ef171102ce28085f91972604c1bf88ff120e226447095df0aba138c39a40a180ce2c2c66780171712334c1db8cc517661ffc91480a10c8a58549b38caa8143019c0508cd300ce02cc4a383ab05e102ce5858cc5002e2e240a5811b207502866698ccf161633142c98501095e32ac10987bd07c6028443086192d5a005cbcf8b890296046cb5b902f186a5c4453a86370c660b4465f86e32e0a4dbc26f40a199a6333c5858cc50b26055c0e985012b1a0cdc48889131b5e1f5c14b4067842618646628cd301420fb46d58645046614045c480b3197e098465d8747087e436c033863721d102ce1db81d10bf202e425089bf29c2236c40481ea8143084c30c8cc519a631c405996ad2d4e634406b864502a6045c65f8261199e028465d41178166005c5c481d10426334cb5386452d5a035c662850119a617e425088a90fb221e41ef40b38166002c5c440b399a6251c1d582132ac632ac1eb8cc50eaa1d3c2fc8ccf05fa4a7c65c81170246214c42a86e5106220040f480b30e42037c11d82b287df33144a397bf1012242c400885519a6333c94f926518e20b3c61a43df999e35943ac8d5287b716c40e343c181ba03921dac3311f750ece05683a0876320f438343ad855602521cbd67714410e06aaa8cf486f74e4c5e3435d8ca263c21acca2728390d3608d8cc4866f080cac6431d863a26d2199c6a5288d0c9e34082288643046408f8bb6863b106c029923486333dbc3998f70862f0dac18c430f98ae3524b5b8bae80031aa4000430d8c6215aa185ccfd01722e6a17fc7050ded0bf61d48dc31d9d0bee1b0891a85f3297cc2a846908be469a173cecd0e3a351a16dd1071e2611fc87142d988fa515a166d0fd1e26067483342c9a1fa43040d38f12833f419c87e819f21810b162e894be857b14dc3db42b9a75600c421c42a387065d4a14fd0651e220654819429b8e6643c2149c293213619f484642938d0219fc86a41af835e1f1a145c1a720c106665308199032a068c83041999e1a066477942898dde37f44204281ab0a10d4926803284ff24f4ae4427b8c3226bc47d84f684f318644b042778a0e143c0a642518c2e16c44b041ed88f2113a050c7210141078637883b5079e0d541fa40a18142227c6c841dda48e2f5a087c10f074102560ee82d3012907760f682d303ba07845f141ed85a607b465141fb946e401a0eec2d303f603b4396894303b90786303879303c107b616982d5184a077416981ed12da1f7a10dcf111f2a03cc7e942098cbe525c3d141f5a67e033c2f541ed93ce1f7a0f3c64d2fcd078630c882d2d5907761698ca083af306c60f86ef180d050e5b486f1176104c64dd8bcf0de23022085c6f91809032e5b78a25175903160ab815917dd02761cc80030631005e00b8131096e12cc04e82090e2213e4877409d813a005c53b80d70262585425982d103ea07840ee83db11b9027600b8a7701ae04c4259872502861c3416a81ec802f086c25980cb242a005c04e81dd2c0a079a04ec4b3018a51e406b83e7041a032c90a80170b9e4abc058810b013a49d448a410b818a51e400b84b30442035c0a18094802f) (ReplayFast.packedGroup 6 0x47422690c70b8a536417a9523102e509c192924913b60ccc90145c59cb644947cf9127316a1364c7245c19e5e3dc47b98f3d1e3e0ccc0208da08b7f233481045bd83720184a6845b99e5a454422691588b5b2fc467b973d19bd16ae2d58457023a45f22d5cf4b087e3cf22d1c5a31e7610fc7a345a7889a46ea2d1c457023a45e22d0d18f236e11347b0420fad5a083c35c87bc89731aa439d84b88b3f167c8bf8f3308ae45ca2cfc59f023a11348d2459f9e7e10fc7a645978b2e460a2ced12f089a44c2278c4f1230913f601984fc8b37501caae45998c6a27222cbd1a9089a3d422c8cf0b089a436a0b2c15902c915fe0af863708f9159652e853d0a8f19340a1801925bd148ec37921c89e742f41358f0e89e311348d544df81de4b1c1a244bbaaba51b4a939286893f3884708811d0475122e8d68f55089a461a1a5c34b0975121e3cf953288ff3c44868844d21c111ae78c90d9089a43a21d9c3b30bd510761f78849026d0f46c498a54861b0b640af430ba12262b40208f3285db116478541438c9e10bc25440cb81962dc437981428463148c78541ad9e1a1144784417da3a6462c08e8f5880eb01d40be86330c6243da0bec0750c0a180c17680750c0a0fe40708603061a06b40be847d011208ec48f844f06c25e5c118423b9e1e1594786417d80ea06b431a817d07a243620d6c30d00ea06b41f8938a835b01d43028603035a08ec31a90cb05db0d84c3c423b847606b403a860507f2038430190f70c621274866824d01123c3211dc0750c0618141af9879047506b603a841d035a08ee4f8835f0772180c18682dd0c6607ec0e58265063506b603a86051a0a01d430181ad0c0a15fc1fc80e1061a08ec044830b01ae0bb407b8c0c87a3440c08e8f1884d30f445d1417d87f201d430181ad061a173c2e8846b08fe05f42c0817f105e360413443f980ea16c40bb836308d607320fdc4870c6a122c87641f59f223e2c22f8f9283e70d8c6d6825d039905fe2e785d102fd06b6304807482ff4d7c2c04179ae164c9a0b2c45d011206b20afd0db2196111c876415b9eb211348d8401f83e6007cc688164803f07cc070801f02b61dd4011415b8816008c07884f0803f2d1400f81f3075a1cb40ad83bb07f20f8c38e80e109ea18140af81db0c325ab49ac817902fe5c149d097d9118a1e8c99f8eb50bd5057e38e8a6503f5056e1d680e1168a007c0f9815f0f720fe41f1815b14ca1cb427a871d03f5056e27a860503b618649ac93a12e0a5c6c26f815b0a8e079c0fa43f983165b6c1f386192dbd057e014801f01c22d140af859107f1057e01486050c32127a00fc2f1003e057a0fcc60519c5007e00f8165945e2d1200fcb45003e03c4b5680d716921f7c38e8af709e61f6448a958905a22c020afc2f12a4e054c2cb816502be17145a296ad0c6e1c7468091aa82bf2d140af84fb2d5a1c7468091b482cb165c178952702a61c542cc816503f213ec73d416585e218dc0b245998e2a0bc4a938b4502a6057c7fe84fb146e0b441fc459785e2165a278cae315a213c457b4597aa4e43a22cac73f2ffd164607087ad0b220b445a289ab2ff216fa2c8c0ed146e163e396837f1fa9162e260853c83e30b7433b824903e22fe404b947324710edec078b2e861734445cd830b076e5e2cb3f457f973608ec5cc457b9ed6117c79e456588be3c1a2b0c5611fe63ff4223900c8ac315847f7845f1ffd158621f84511fe915767b28f6b08a23d2a2aacf09087e3c1a2a5c45708523ffa013c02700ad149e8c491af089a3d5a26cc0a709b1148e87684612195139627285228a4b3f2c22c8fd08a473c1c78784471e11148617890da8a3f147c228843f232d147e8f68447232114562d892aa8467180c283956f046617aa27fcf090a9e3c32275c7bd1e963dd42a78f6489cb1394867844d21bd139622c84612191138e7c684591f25136626284a8897f492c19944bd8c2e4bfa075c0ed01d601ccc6844bba76a0d2225cc2410662152a25bc00f087112d68608f130336419a259cf052176067482c44af80c2625c43b44ad82b2037c5ed44a58c12009cab58056893f13d431f449d883e343a148cb45178634746678d5b02320a42232cbbd176e2e545d785f7094211920ebcbf103ae5f7224dc7b92ac9125ea2b878b00c9124e49e956a8263034c09841e9a1fe07a48344491a8ae11f623e90df21f210fc867448ba196117c8754487a206436422f910c88fb11f4228845f219111f686e8447219911beab5846b8ba224f4a9c8db688d33f3c7e5843f1f9103de05c80dd01ee1fa43f5922f10020ac615896ce88cf185c320939108f25d1a232c71d0fe511562a98f7e86b7185c162835b04fd07ae2e981ea846b08d4831442388aa108a231c45526490476232811c88c3119c08e445f88c60472043c087023911762cc811c88b7164408e445988c2047222bc45f0239114622e811c889b116c08e444788b2047221fc457023910a6234811c882f16b420b427f8b6209fa0b7c48702dd002eb59800a862f0ee418b41c18c1a0702199c06306650af60da82bc8827104c03a410d8aee043204ec38b013908f6343823c884b0c34c4a42cb87d20b2a207c7090b350ed6007840e8117022c789845f08ca438c9ff90d281173c4c08e848d08ee120c36790fd0592438c869805f1302))))) (q (q (q (ReplayFast.packedGroup 6 0x9da060c07f0966066c14540b5804e0d9ca024059816a00a609180292b524aa402c84d30c820bfc0608187040e0f9400b828586fe1cb407689e71fa9081eae88615077a1eac18485390f26076420983a105a60a120c3c3bd1a89016609183bd1a8a048c01484a52ba24aa417f988f0c2a0ef4b7580a52b5235a4acf8bed0cce102c05887ab0f26005c1f881d90612061ca1b83a1079a0f941ff8095040e5bf41ad80590e42279c80e435b833e3c8451f4207840e14e402b8315a596019217fd5770247048c04a82ab002e03b2091c3ad0f72005c09142f7a562525445a80c1020a4dc40158175004d06ce34689ec82ff483cac8414393ce3de203ac075028605fc0058177013206ca0bfc3670f79050e3dd80758052002c2d9817708ce1462021d1d9230e117c8e7400b801613ec0a1400b82fe01540a1804302ee185c2d8863505fe0da44db96592ade36dc02280750bc20d1c005815508fa09161b48005048905fe0a1817f2a7a13ea0bfc14302ee0bdc27d85b1094a55ac24983db039a05fc1fc8785304a4b7a17bc14302ee108c27d42ad885204748cc42558af63d920a1d0f7028616c412a424583da1e4436941f3a7da07120a1c1770286161c0f981ed056507ce0bb816986b6013a088c2f700cd013e02782d50222581404a414382ee050c1b489b6828705dc969814306920d9c13f87c2828701540bb87850af215cc96f8019001e07b409b8169039a071c1b3814309aa135c36587c28287212421b81430a7907b6002929882d33abc75884291b05010e12a80432b8607b40b4404383e6010c3de416984aa16c402a8177048a1dba021c25502da16c430b81f302ee181c3cf87a10c7613dc0b4831505020ab40219613089e36da140c0490501010e28782550b620ab4b988043029e0da4b2c431584aa0bfe2d8851882d309542d886170c0e18ec27b805502ee05a428382072ade1d7c3b1812d0f0a54e412d86d31246128c29f849f25fd0ab612a85b100aa05dc122ca59048a5d8a12ac04f012a13ec155825483e700a4a9e81f306c611a43b741f383e616c4a0241f38b6205dc237407580ea55ac0bb85b106c626dc03a95c90b0e1e0c55e84f7055a07cc3de42ad85fe1092122c1770b62185c1b189b70b0617842c3846f157a0c549fc824506c61cb412e97a31b5a0e3c3de86e1055911fe83c8553238d11a6303956a83db4eac2d4861702ee0d9c90093cd039a1aec0f644238b6211ba208c06d08d1023eaea808e81cf039c79642858dba0a120f1c5bb0b6e61e2059c2dd06be0ee4c2980b2823f0ecc20840d583b20ee41f182dd0a520a6405296ea807f00fc46888d525724bd43f284230452047c06a41899b72078c0c444698c06026c0c685a913950f46302946086670014369408b98ae022c635423987a60582043c6370f761f0c1df84fc800b097c00240698b22432a020c4f11ea500163448087212209b434386830d0a1b44326800522c6460c8f091370082536440b924900d2113c191900525220cca034c0870d06001434386d104de165a002d291000901768a7915704de08e2002c689010e424413686870d0a1b44326866d00ba113c19198b529ba0c2c2a6800500d20f441998fe7200e365c7de43d1a25a44ec791913920e2047489a88cd227a1a8c19788f086670ccc7a99165280604748f188cd239901a6897918506663fc2002c82525ea08a423f882525ea08a40349167225a3cac8b28fe720e6047436a82af000a457c466916880d30bd4879405d8d1209b434386850da2017441292f504de11a202ec26d0d0e1b44137806900ba0f42034c59d1e4501762cf80691e7e46ac02e94030d4a510c29394cd064a12fc83b40698b3e01a446593ef269e0c94293878d0ae23be42269074897f15c43c6447fb196453a0adc15b231511a6848830b091653641e8d14f22ae08e62268f2a81171bbc6344087810e022c12f90b28117021c36884fb0d0e09bc31b825f214e3c0c08e90a0810f1b44043808b04de193419184fb0c6e1a1c1078f0d108e113486e420f8aaa047422b90c881171b4404384fb0c6e1a1c045826f1f923b9408e8fce811709bc34286830da213ec043820f13ce11a431b826d0d121a1c326808b25be53740e6823921763c1408e90b4847308e494886492b2e0f44364408b8da213ec23486850d06021c10789e704da08e41378637042e1a1c33684bf08fe4a4404586a506661b5441288670e7600243de89db0d720fa493e408b811643f225fc5a30b4111a636884fb010e18dc27b86870d061a1416984bf041e1a0c34386d104da0b4c25f93eb0c9a09bc04a8469316a4b7ca6e886309c20abc25a8a3689c313842df80891dc916fe38e8b4488d312fc06f846889c33b9c808811d1fed12fe30280eb014702ac05184e0810f193436884bf06464fac342826d0d121a1c04385bf04de3cbc7b88f3d1e3e3d2c02094d9102e4924392951e8b7f09bc7b94087810e16fc8d0844d238916fe02e85bf22aa448c8be94d9102e49249a793ef23460c944ed45bf80ba11348e0915d224a1a94a6c881724921c9412144bf8da24fac27d868504da1a24343826f00aa12fc7748fed1ff23f7c80f805d0112047422682f52026400ca1385be897f1a2434386850b82021c04480f3223e1a2434385c522aa448c8cf84bf29b1171603186890c9e) (ReplayFast.packedGroup 6 0x127e44e804e893363940274469b1ce013a233d6ad009d108eb51804e8827593c027440bab92013a1ffd5c3009d0ff6add804e87f354a402743f5aa56013a1f2d53d009d0f6eab2804e879b4e2c02743c1aac6013a1dbd471009d0e769dd804e87334eac0274393a742013a1bdc643009d0d9e9ac804e86c74b0c027435b8c2e013a1acc62d009d0d5e315804e867b16a402743138b6e013a181c5b5009d0bfe2d8804e85ef16bc02742cd8c06013a15fc5bb009d0a4e30c804e85171ee4027427989ea013a117c641009d083e31f804e841318f402742078c76013a0fbc639009d079e31b804e83af18d402741cb8c62013a0cfc62f009d061e304804e830b181c02741598c0a013a0a6d0db087e432a094c45121d9048e268804e821b193421c40f597a621b2073c03f009e1e4c2ea85dd0c7a1ef4169872d06fe38ca06dc1d7183500fe06d80e700aa013c3c985bb091e16d423a848d09ea12043b780e1029603d401f8dd0820f0dec033403f80060204709839d1c3238a4149803f0d3e5dda07ac7930ede363c6b7832100cd036e06d80e785d2013c31b894500aa11d424684811d5a3b4ca608e9a81b7013c06d85b500a9036e0278637094a17540fb83fd009617741c9879326e2083402a85af09ea1dbc02b80e11c7221840ab8dec818b26e40628ef11dfd03160d1819d204902d685d90590aa242da053c49904f1021e909804e80b3083c78690dd089a4332020d7391fc100ee04480fc80631f6c40c402581aa0164a9580b10062009402c80a5081600a4020802308ba550ca9580d5077a005c0ec82d505a600ec1048d4506ca029c12e8517069236b4398878706b228fc0f3819f010e43c2053c72d147e3d7c31b8f528077025416a802308ba062c05380b502b2031401d9566816b3bfc77d86371df1029e0c582d30046012c13598cd013609bc038872d147e067c05385c30a6e15fa053d01d095a421a020c0592a5602c406a809501b60b4c00b872d147e446c053826b00b20294205804105a61cb400b8a3f033e18dc87840a7802e01640208025014a102c30495432a5603540ec80a700aa0b5430b804b104202d431e85eb080e141c606841f01ce3bea05ac6371e31029e06a8f0a8083016401280a50816550ca95804b0c120354014801703b2005428b82d505a60254bc9804105aa185c2a6863d0c76101c41085990a0e15d40868c0d02aa107c13c85b91ec6099412f81cb1e363c940008f608083550c28b952b0c2e012c30480d503b216a42b3937106d601041c985e71b0a1664ad740418ade159c1de801703b215ac05388212dd6135c3968a3f0081009616a80592a5602c406a80250063036c04a402580b202d40148031014a102caa1952b0c1203541de801703b20f8c1698d4506ca082407a85b50c5a041c01282dd06ba1e1c3b586570636525c18940f58e5a03b451f819f020a0fd478940b580b254ac05880d5012a02d406dc0db01e902d601880a5002e00a40118059081659dc00b80590062025416980a5031654ac06a8ef301224dbc3968a3f01be3efa018c059014a102caa1952b0096182401480170062185c09285af104218f49b58bed080e02d409192d905a61cb41bf819e816b0b4c04a80b501b636ca05ac72d0e22042c51f8ed4814b0164aa1952b0096182401483bd03b2023c25295d50e86009cae485b102521004203861710420534092881d014a061404c80b4830b2fb4013804b019e26a40d883b6829b185c20384010b621664005815513520294426802b039a01c4137857e81cb0b4c07640d581aa005c07284f907820b4c34d40e5802e4ac405880d5012a24ec07240d581aa102c25284070299033e3b7882103b25bac38884f7014a033a0a6c0d5081601fc01386092b92129431b80b50c5e54acaa1804b011e1d0caea8029077a07640e6884d05ee0294388876f0096208403f84f70802033e4d485eb0732000c0c2858108ee11142368697019d035630495432a56005c0c9808901aa053430b81250b5e18f420380c105164b620c2c9db0abe033c3c48745023d053604481932a56550c025801703b206140c382070b6a101c1ff8cf1045e4cd4076814d05760c0a117c40705a61f22103c4070c81061e044818501aa01fc169819309ea061c1a78017031654acaa1872d040e0b341ab8ae0840f012c2da836b0299061e117952a830b03540c9801703160224a959543009603042da8207030a05340c384f5045f0b54c47420781aa064c00b818b018218ac0c34185aa8604bc04480d50326005c0c580c10b6a00a4011807f077a081c28881850c6e4a4c20484b507ca0dfa0c2c78b0326062c0c24207aa8603540c9801703160304a95804b0c120ef40ec81870c6e10241c985eb05aa20820c3c0d50326005c0c5878b0052008c0c2c009072e417a06ac089032654acaa1860900520ef400b81d907c606142da85af06ca1024316810705ba04bc012835d2b6a4afc18d800306260a742f580d505a65bba083c04b029a21a49b88109020e0d0c117833d0bd60afc14c86df292d06161b280890326550ca9580170182061c10390eb09ea06149bb828b85aa2fb2103d5432a5600540448193002e069c7e390b909ea06149bb8bed05a2279a0c2d52b2a86012c0c280a70245061e6448e0c8247185ca959543009618240ec85eb01aa)) (q (ReplayFast.packedGroup 6 0x16420eac30b302242420cac1d5005a079c82f819507a325fc14bc26f02bd065686d85911e16432c22c94e521da40b40ca816e83ab00b40f381d5137a515c127d8b50461075601681e7067a61440ea807108920ccc11841d5805a0cf4c2882ff0ac60d640f392ed25be26b46b48e1b04625f6c207414983b60edc106807714fe0fb4a2d94ee805b093c016833309ee1ac40a6402d829207541e88297049e13dc09b80712a7200b20a4c3d109ee0522212c045123d0f4612784f707a10a5e12784f707a201d4196424f849e101c27b829687df3d8c8f6845923710a5ec2882cd079a0b14243424faa6225fc1f741ad80c24c7a049c093047504761278424812743e408e90ce808f06b4214845921b9010e88390fd08523c4a016c09b008600b4023804501264244070829723a2410c8bf873b0a3a139a14bc41f12ca117c8c48297207900ce019833289270d6c16689ca87a3160c1e84149873226f419640338d5e11bc019826f04da09942498149027e134c28d805882931ef427590c7213e447c8748149220514f687990b91e1643ac86d81492121146ec3a823d00a6073a0a6c14d21d500ce23781850066102c287c521027d00ce27b826f04da073c02c84cd098206143c9946b00a61e9c0199875033e0e2429e446f88de09bc02c4493a52e494cbcb446f84da09bc0e7946b093e1abc029987509a6008c35682d307ca0dfc323444f86fe3d7c2a78f4487cb1abc004400b800210f417f835b02b209840058507139e15e4269805505010bce4f38560849f093c8b6843f22a5093e21e84470b69002e137800a82f70d6c0b892e28017002c000843d02f5002e1358049049e10e400589da85030d6c42685770561093e024924d29e208f40058001087a0bfc03f8587036205c418f85bf049e40c4884851b21f1093e22882f317d25f04655414581da0dfc4f38fb51fd23f74a5c90148003024c046809900020bac1408145070610e4948864d089e0b4c076837f13ce40020a2c281011a0004175809901260d6c1c1823d049a561421c94f10956056432680550816113c0aa84c112f6093cb2890df21c6423c87081451f19093e0158927049e0b5a1c1c39907ca141c27b84c106010a06000809905fe5a9c0b8960714a611bc1c1850705021ef2212c5a322b507ee04c817b85fe11f2000c26f03f6026417f800108f9018e052816c8003098c12e826b013202341ad82ff0a9a4c142dc806309f65a9c16980ed13ce54e4227837f2f2e3fa480c8fe3203600047ee4063813254e413585bb0b720264046930500c613da051cd1d1a8e05845e1406381260d6c0d882ff0b0a178c0b6893d2bde0d1c174808d0a1e00ac249826304ba09ac04c807f0326113c34c817b2f2e1e7c051960b124e0b5c00482ab084a018c68e8c1b09e712c46344063af06170403184f308be42d22e0d0ab21521ccc85644259f8e3edc98a8fc482f70bfc0d8835b0b0a17942f1849302da01fc0bd98932e061ef41e29279084a0e8416b86e30c92035c07d87e9245e273460d959d17f916ee04c809305fe0d6c0e4884d0aea16ec02a82b08b7f3034be08ce88b77026427b45b981320bfc1ad85070ae606c43f3406380c6509a0fdc2ff01320d6c103826f03f5168e8a6845f22b100f601e952287a70f4cba445838b06168c8c045b788be46fa2dad15108a2453207bc0f717f916ce223843f23dd16be22891988b532d740b08bfc8b4710fc8d3458387a2114422f917285731a1c15c42b182b2077c93d41d183a221ec442922f10120ac207bcd0501ee2e8a27cd75d175d09fe5ae9711180d06f61ad833303da27ca0dbc5070ae506ce19981ed115d01d6205818502b201d44d6833309f2102c0c2815900ea16bc3888515054a0b3c076984e80eb102c1cc81b30b460bfc09b82ff058a0d6c0d981b10b0609fc35d840b02b2061403a89db2a5e1e220bdc1b1037a0d6c022817b041606dcbfd814e836716a42058159030a16bc0d945b185aa1c422d7c9ad01320cca0d9c40b073216a417f8159036602640fd45a985fe071c0b885a90732102c97c977907323d6cc2745a985fe073c2058159030a04dc34189ad11da1b4a2d1c05325f113e61b884f88b430d6c297459fa2be453c21f91568b3b0dfc8eb91cd08a246aa1e8d17f234a111c8e4404f87a2013a047c08f009d16662cc804e8b2f4af40274581a926013a208c411009d15fe2bf804e83c7078c02741fb83f6013a2bdd8fd009d1296252804e88df11bc0274579a402013a249c493009d15cea47804e897b12f402742338466013a24dc49b009d07e60fc804e81d703ac02745158a2a013a2b8c775009d01f603e804e881b1034027416f82de013a092c125009d01ae035804e8ad7201402741eb83d6013a2b3c5d7009d074e0e9804e84030804027431d863a013a050c0a1009d03c6078804e84ff09fc02741af835e013a2afd5a1009d0946128804e8aab20ec02742b98572013a162c2c5009d14e6ab5804e822b0454027416d82da013a294c9af009d140e281804e8a33242402743018602013a130c261009d13f6423804e89df13bc02744fb92c2013a27cc931009d13d646b804e89e31ae402744e990e2013a270c95b009d1376671804e89a7255c02744d189d2013a25fc4dd009d12d66cf804e8837106c02744ad8cf2013a251d8d1009d) (q (ReplayFast.packedGroup 6 0xb160ef83b9026e075c2f583b3094e0b84184830704b616c434b41d389ee10720e3c35b024a0ac439680ed06fe279c2ba90110a963b9a0e0c5d501ce102a0dbc46713ce405209ec77f19cd00b6c03802c814733d468e83cf014500b60e0849b00aa00b40db8313027a071c1b781c900da0bac0e9819f098214bc131976483a70c4c0e081c7005a002ca2b81d3079a0b4c396859c838306dc01683131552070426682c4838f04f418981cf06da071c24d805503a600b40db8431079a067c25982818502105a259d527008f011c78790f908ae437a24dc36f059a0c4c29c81d324a6515c249d103221a114487441d386260dbc0e9438b801223f488141d384de494a0dbc1d304de074c09e8313036e515c16685730bb215fc10441d3862604f41b781ce805b13dc166831307b600b4554813d079a0b141b687690ae60124929411d896601c482c90b908f202d42bc85cd027e128c12e81d30a8d01c6038815908ba12cc0c9811d06b6081c2499397008a229448f801b182a42dc92c843f2dfd04762e6841928ae08bcb1e826f023901c6259845d032601c4249813f0936008a038c4b3049a13dc25981930b3e01c44529396814302840228517319a0eda147c38b051e02dc5d8438b851e3162073c38b01cd158e60392b517c5158642c8ece8ab70934249c33d0925058e28381bd02c50b1e39682c70969151eb3b88928a3f28146264495972a02dc620448786b65bc222ac48708aa36a47d044558a9e1152243cf831f5a15447d1447b8a3e121c8bd845f23790fbe23d83ee865f0cbc8dd85b722f90cbe2d98494807b0cbc01e4129a1b604a4875452d85fe197224ac5af23250ae6159849500a60ae2127c2bf05fe141412745278702002228ec201004d146e284873f0ad5139e34e86c526720902176d0db05da43b226bc96901a20e72150c2a10071111e7138e11088e118470b82d91ae911361498f4288871ab49724435950a41b21ebc04911cd0c76105820d07da5f62114c25d03a50866260819483a7295c6a24163867a04dc13c833d01250436795915708b24582074c10d2089013e02797790869013ebbc935501d25614027410d889a40fa084d1d921ca116478a40ff858212d202dc1e71e3100fe8ee91b108b23d6201cc03f03960d5ca7280530a6e133c260855b032a194401c810905fe1442006cf11001a016c870845721f5016e0f391148073014c08492593115003600682ad1e221184882400d81fe00e4006805b021a058c0e98e2b07a247520e9d2d3228a056471591eb23aa1304114911303a6549c20c85532109074e3548e2b0a9a0d6c2f58575210a0cc412088270ff222cc9dc8589209e51ac8fc4163821a03fc01c800d1c5662d4976800f30ea12f42608398821b00e4156919481ff00e40068e2b21a226f41ad80ff03a6004400792df0e261934219852f063900367658e930d0e003202dc0391e723d9c34386b100b659bc21b405b8d0e362c71598b525da003c21c84bd09823d4201cce2b00b63ce46c580391eba3d440868f6d28d63bbc10c8159098208a496991131e4e058c2a6835b0bd615d44ec8efc84331a4410c84370022003c4de87130b4104367a88d8b1c560434889829fb19e08a435d955d01fe4b7c00781d284530564260859a821b00e47ae8f511b1638ac39d810d02b213049698f2702c615341ad85eb0aea12e477e41638832549c2a98efc821b362c71587c71e3a262428984e71dde26f41ad80fe807304342b7803929ca0a7c2754039821a0cf4a788f1d0cea15bc77e856d2226158c1ad854d1b1638ac26b8ee325a600e47938241104a4bd411482e909723db49f183d6821b38ac4de83d11ea1016e868808900b503fe2b2884880b710a402d91cb01fe26f453f84cf201e03cc7d540ff8852016c8e58ebf1c560d6c07f82cd0a0e17ac2608547086e0044007871281ff2624969914102aa3eac1ad854d1d7e38ac0ac84c10bd6501c2ba911321020cc412088270ff24ee4079904b201e014c086832280b738ac27583d10a0a146c2a6833d0ada15bca78911320fa4244c5692d300b619d489b83310482209441392f50ff208a49dc816305d2411c07f84428a3738ac27583d10a0a4ed489b8a7f31f22334a36900520fa444c8ef82af06622c0425d8b14896f4ba425b844a8a0b0bfc189841325d212de32684b689d7038418982ff127d0f460e5835709820f440ca856309a74ba4225801b3081122e819829f20ca065c13590be8913122412644878a3e46e223dc47b1e9211447b4447b88ae10a48de444d88b23bb2224c3a90a09103e8e98f5908ae46c21e8c2cd06ae14ac0ca43259c42114470b423baa9211742698d5a812708ec049846108524332185c05d055b1ac4199425584aa0ab48f78461232507568868f1908c243620c6c18d237e45f42308f4a835f17942f181ae831b063422384591e7906be296938c832b16642f58209007f0e2c01f418d9ed611348cc405d8b56464c2d38f64805b065401698f9031a065401694d12812079c13d8683253255441998527050e26b43cc879f09161cec13d826504da017484881d505ea19fc3ad418d832a00b4c7c802d03ce06541e890db06163c2c2c88459219643b40d798510a6a554419986b321220cf487982870d32429433f818d064a2aba185c3130372614411890cb08f6) (ReplayFast.packedGroup 6 0x1a603482ad046102a60b7848909d60bb2047c24f05d9023601783ad0376128c142407986ae130c0ca404ba212439422c8f18805f00bc137802f0096004404c8075a8ae04a2025c04b005e00441fe963d04de0264248404b805e0264025406d870a5eba025c02f0022039c02584f702b2515c036865100ea076c14984a308ce0f9c0fc8051080a0e840c0802d05be130423e4075809613dc0368011005e515c01180e505a60bcc01780e505a64a440089457009610bc26794f10982097416a835d005e0dc41f8819300f206c40a2406d802200bc025945700da0f0407282d300ea279c7e584511fa101d639689e706fe4042036c06d00960b4c03a4079811e115203ac02f04ba0044a2b872d0f161b02036c011005e012c27b94570046039c1b883f1032601e404680a90156012421c88f5098201d4016845500da06c417582d30e5a05140ac829308ce0f9c0fc85eb00a2101408740ab805e004424840a9805e0dc4025808d00f2004427b945700460f8c1e08a6f01ca11f402488f50982097422a946900da2832046c02f0022515c02583710f161e1c1f1847d05ca012421c825d019a146a03cc4f70022008c03c808d01ca0f043c5408d809613dc058802f0022008c03c945706e211f402484390982133405480af27be00bc370825b0a36023416140a980220e3c1c3839b08121e1c3a2830080f30b54008802f28ae012c03c847d09820974047c02f009202c4008802f004e0dc403288ab00da12541f18a6f28d2283203cc02f1d76014407283c109460a4c01781b100960044a2b815901ce009c1048401080a0e8424a877f08f6012421c84c1005a14bc2a2850924c5012e137802f86e2012c0088027005e073c0e681052a4e0acc05384f7098251ac029815900ea01e40a783b903c2630c0cf82de80f300bc008804b039a549c05381cf0a620acc27b805300ea0564266841901ce04140c982d304e61cb403c8257025a0fbc149837f089e03b44f390010422404203ac69529e200b4a85404b8022009c017804b0566029c073827900ea101c2008405033e075c4d881cf039a014c082808f029e10ac055950b015102ae02981db08ce031c26840a9805e012c0538075080e073c0088027039a041402982b304f210140cf81d71362023c0a785310802039c05483d903be047c19d82728153064403c8272811f004401694f908760c6c059864f05be252425484670032064203ac02f00960acc13c80a700ea00b41b6959929f226c4c4940758ace01d41e084a308ce0f9c211816700a2023c16997d8811f00bc02582b304f2039c0538011004e10ec0a78651039e498c2014075805e012c15982790022009c16a82d301a64c041bf872d01da050a025c3710095014605482bb01d5012e0258011258e009c01781cf039a041403d80ef009a06441f384232b32053c0288272809b0f8c1a2838520dd012e00892c7004e00bc20381cf039a041403d80ef0096056413c8367026e0ed40c8842712a2053a025c011080e073403d92cb0cae19640778289039e04142028401258e00bc025813701ce067c0eb804d0322076c23389490bd6144401682c32a3a6212026c02f03260f041a280e50c920dfc4f381b71fc63b9c4fb8ff680970a2c0088407039a01ec965864d01de0a240a981cf08024b1c21e846d00a60dec1b380ab068a0394324837f13ce401a017c02f00960b4c0c9872d06fe43f40048f130422438a025c04d07fe0f04008804b004e1ddc0f6827905a603b416a809501a61c4410d94a302150136008878a80971abc008941d1346099429e402f8d6200441b8802f0399004617f808f002206f40d983330aea11ba008c08f04a20bfc00882cd005a0e642838477090603d4091873f083500461b8812504a216c416a808f024a0bfc04c81cf039a0944b5380110bc21434588804b009a5de410d810b05a61cb4370827512f20252026c04d1099012e02580d1009b2434141401180ea0bfc04c81cd02d6073c09281c106b60044069804b104201340f7401184a2023c17f807508ee048c3678099039e07340b5817702ea054c089812503825a9c1ad83f50f12032c32f85e903d612a400880ad029e0ee420096e081970fd406780cb02161c2c1f085eb317607fc2f6828f03c9033e16980ed043501d609282ff011e02640e781cd02a60944b53820100ea0ae423882d501a608dc08582e72dd9023e0478251019e000421e82ff06b60b340168507147a15e40d886fa819f023c000843d03f6002c04c824c811f0dc40e082ff06b6073c0e68175011e00b41dc812b019e056409282b10a7215d409c80a7071a0782067c0cf05fe023c01681d3039e103405394f9312604e4c6140cf85fe07340bb815304a25a9c21e80ab81b607f406e83371a8d023e055813b05fe07340bb81cf04a20d6c06f818707ea0ef428e84a5011e04cc20080ce81bf04140a7805300a2029c2ba81c681570bfc0e6817503820d6c166850713ca077c2f580ab012a0b4c06f858e838f0d6c13982d310c904ee17f81cd02ea073c08281c106b6220409281c702760a020e3c14f00a6024a09cc2ff039a05d40e781c12d4e04ac09c82d3038d04e617f81cf039a05d409c8177058a029ca7c843b0c9a0b4c96d8272858b0bfc0e081cd039e05d409581d304a205dc1ad8575088a0b14a7c82d330d1)))) (q (q (ReplayFast.packedGroup 6 0x4a062cf75085247f2009d2d3002610a48a384b923f5004e7b980131e5102b602e825500aa41b40c980c528d6014c056845d083e06740398f6b0aba364c7b9835b05fa0a7cb2d86711e3e3dd42c293cd001a160410a869d0e76354c6ab82770dca0ba43ae40ad81123d9202ec0ad087a017406f80c528d6014cc3a857900e6117406740df815a037c0d980db019f033c0f691f681bf02b483685510366036e00f813e815b41b406f80db1e9606740d9801f027e07b4056401f8022007a06dc0db001e4bba06fc0db001e4bbc8dd40db86161a1ca3e84cd06f60ab40d981ed015a1062068d2ed316a003c2709874819f15642a79082819b00dc25b945704a9032e346829303b617ac26a86da818f01ec9bb409f83b2133c1fc839d0786162c26540198032124a01bc13f05e243a200cc0c71c3643dc1ac80050b86031c0528055027e0bb42de804901360064065905f0a6e14d429584c90aae633404d806f27be436c852902d1f9a3e3c8788101006e027c157839e819700142e182cd0a5610dc87b8e1b0c9e0d64a9b40c7800a170c02a80a506ae079c721899109ed02d602b85cd0046051c4608c14814b11f40af81e705f101e661a92f1196901ce09f849f0045013e1dc84a308ce01cc5c9403d8b26354a01cc407045d004e2a984b8800b00e401e82bf000a02d40028039007a0afc0598005014a00e415f803d06260bfc027801306ae0614347933d098206bc2c0404f800a00e40528185057e00f41898569002763e4272400580260d5c05282bf066619640c280050626032c0ae8039267e1acc9f5801100aa13dc3d682b100f2076c1c8839b24ee0c12009c0cb057e0ccc35981ed27d602940c2803903760c4c17f8011018e083c11f987505260b5c0078013009e0fa415b40cb857e00440f382ff055a143a063c2bf018d029600887bd0149031e01e8068816b079c059d8f905d9029605282bf09ee02d401e82bf0156029417f80b5007200f415f8313066607b400286590d6611ac1ab81cb30ea023c0079634814b02d401c81bb036a00f415f8313016605641078293007e056c19994f12f2e0c7c05240b3816a00f415f83130166020c0ad40b3816a00e40dd81b5007a0afc189827b01d2078c05940b580720afcc7c40b3821a1dbc0888108811f13b410c4039807a023c13680390389023e01e82bf011e079c05981d5057e1412059c08f03ce00f415f80ab81563c62047c2bf011e00f60dc803c8157443422c90e8814b0c4c3b780a5223e079c8794039857e0bfc01c40a5802205b44a3886130ae5b0a01cc03903ce01a412793ed05d900e615f858d1c863c6487b803909fa11ac23098b522190236bae8b5c80eb491c5fe400181320002025cc1b04722f0a000c04b087a0004a2b404b805e015401e80110096067c0eb84f7001604fc046823500ca15fc192807504d60722046c04b09ee002c008813f007a07b40324075898217ac2c595b6809700f40b4804b03da01d2025c011007a05a4032813e807b0afc17f9457005e079c14b82ff057e00bc0f381c3037e0c4c99793c920be515c008813f29e2064c848803d06ba002201ec559205642dc01e90e4805f00bc02582930e35012e052804b00fe09e400884a501ee0f541e985a9180d012e04680ab016607b41899457009502ce008808d027e515c057d10321d2154483640ad88fe46ea055c08d28ae0044055813e814b08bc1898011011a04fc16c80a5265e0d74055c4350011029611782d9057e0a5a017c02f011b0bfc0008539087a2772017c099011a0da41a5808d013209140178369039208bc008813f094a01fc05a847d2c7a51ac2c081e905ae09741318a57072a1aac82a82a905ea02c4669817f171102360178011027e026424b402f802204fc252807f005e0f041db878b14f6035c00486210eca03ec1d487ef0ac100be04c857b013209bc189802f00970d7499782f8805f070c03f825d069202b2008c011005e0afc025808d00d209bc186408d811a02ac1d6802f0022029403f81b9094608a4056ca7b07ba02a643f8c12814b00bc1ab81cb009602ac15f8313002202942728a7f088e104c2698657032a136406c40a5805e012c05582bf009b0ccc358846a809702341d6802f057e0c4c0c9804d01ce072c1ab80a900960ccc9f5816f30ea4fb412f8659012a13040e297d9267e21142f5404b805e0c4c15f804d0d1e0ff404680ab00da02bc3b780a90396004420c8155014a3c6405684a331f20b5402584e3020e02dc55590e8815b00bc18982bf009a023405580a902aa0eb4059838900720714c7c80ed015902ce0178313057e013404680ab015205541d68011081241bc1c88039038a5094c7c80ac815f0ee40f040ad9e32138c0798524815300bc18980ab075a4cbca0a837f223501360178313057e53c4055808d075a0fc40c980a902b2083c3968293009a06fc11e8144809b013401782bf0a0a0234056404d8156064c0178313057e02a40ac820f05261414046801103720bb40f6987504be013400940ab875a00bc15f83130022079c05584b7015e06e4176987530fa5f64c2740af802200bc18982bf03ce02ac25b85cd015e4cbc1ae8556815f00440178313057e02340f380ab096e02b60f982ec815700bc0f382bf002201a416c802f057e079c03481b9002217340af81ed0aad) (q (ReplayFast.packedGroup 6 0x1840c587150672062498480ac806f006413c819f052600841ad8479014e1c540c480d88033006c1ad85c3003262d4a2b84b70125006601b819f06b6006c2e18293027e006413881ed00b201940309874806f0d6c00d85c3052604fc01b814d025261d434380612532019201bc35b013100861ad801b0042170c01b8076813312dc196407786b6006c2e187bd04da033201bc35b06f200dc0cf832d029900de11795cf07b50086010835906ae43da010c021003600dc1e692a91eb623b201bc02104f200dc1e583c70e2100de0108279033e006c1fc803718fe579c152950c806f0a94388402180420a4c1ad818b06c2006c01080770b9e0d6c149806126264dc44b48037013101de00d802100ee067c1ac83cc80ef5f1c4f7402180360d6c09f85db0b9e008413c84db00ee0d643de95d12f8e269437585952c260c5203bc021006f09e487b402181c200840cf835704d605ca010c01b21ee0d643de880311d9006e1358021006e0d64181801a806f008401b819f003600dc0cf8021015500de01b826d00420d6c14982b3026e01f40578427085a10ac10980090a7e02d453580b301da01dca1c854905de2322059c00906b604fc14980b313ce3f3c2a98fb6816b0d3c1ad8373006a291cb5e83d52d2a1d92059c07d0bbe17742ec8a6b250e1d2c1658533119226941e640af856601f41ad813f052629fc057845d00123f3c4f384bb072e41ea057c2b306b629fc03e8091097626ca01bc26d00420d6c01b82b3026e557421380e121d6417c0ce8f0a806f0d6c2e785d9006e557435d846d283a150201bc35b033e008401b80ab84f2029e0b980e0805f11dc156402184da0d6c01080ab014e109ca93802f0565008601080ab86ae0c0c059402185260d6c38a80610b9e02ac0cf82b300f622c49bb802109ae0624c2740ad801213fc4b7854f034640aa055c0a705260d6c0c58339027e1764055856b26ee01ec1c540a786b60a4c2e785d90a86031c05340ab85260d6c0c58339027e0e2c1ad829300c21a4421b846d045d026e1ad82930bb215cc0d28485035902661ad82930b9102465a2829301da1cb438e8a371fa9020e00f84a312d60e5c779836b018101ce08e90ba80df06143c985070196106a009c35b0f2600140ed81711b56582c009831d2ff608ca02ed75d0e3a03c466b870d18e601741ba800f14b5017638e800f2ab5013600285c2807f0f3c0b04035827a34fa017c19f006d00ae04b80910055004e1ad81850f2605c404c85150a5a582c18e871b06de0d1cc12945a801f035c25a400d8f16149a003c00f00260034003800101c205640178209065e0d6ca2b402fa1ee003c003801b0026003402a835705f2000407081592a7226dc9698149162a0a5457180dd0655006e1358006801f001c1358193002643dc0068007001e011448f82f8801f41b4863819720750036003802f000e09ac0038049013601bc239800d20da006c007854d09c208f4926803520da40b48b58e8b227d00d6820915d226647149f291be801f006c003800f001a41b484880352792170c28982592092049c8f34035801a08ba00dc0070092026c239800d0036156ca728b230169006e00681590abe001c024809b08e6003405a864b1645004e1378006801f098c003400d800e00bc0038473001a58f41ed815904120d6c0578418801b001cb1e906d000a4f241ab8473054216041eb800d0ab6038403980370916055c16a810a801b001c0248005013601bc9e4805520da003472184c103960d5c0028991043a0652006c05506ae001472189910b86153485980090972447a003d06d001a0014003800f00360a840098b45006a44349cf82ad03da1acc38e90512292470490193af1ee100d6003800d000a006c150801301c21b0c01a401b80360134886401b801a001c2c680831e31003e006800703960d5c002858d00aa0ccc01f818d0646082c02e8013221a020c6c984f708964b7c19e84990036003c60a84c524b1020e23084fc80bb443457180dd1ff21184774403f800e003419980050542004c07080358156390c1e84013830641b2003c00d000e1b0c01f80131eb241b4230918b119a47a401a966d23cd00d601a80050b86153496984b9227d00d6270844a8027001c361803f001a015483686990d6e1afc35d8f5908c2462c75c91e5227e47a4009821723ce0904338873b104a139c38c88668027193432c80050a6a584c3b585c3086606142cb84c729dd001e7ac800d20da477400393ed209203448d881ed23d222fc35993af227d001e006906d02b61ac496998b5119a0c8c89f854d23d2402c19880130482209c06e8006802700340ad88cd23d262d427092d3227e4bb48c58035000a41b40cd89eb048245ac375882504ce0ba497a832721210036006840f02fa004c8e991dd08523d62009d8b506b613840fb81590105003602a906d00ba09540098ec71eca47bc22c91bb015a47dc27b84c1099a133c969800d1f5e450c120882525ea089c0799127202611a425e8a7e815b3d9422c91bb1d8e0312009c05d002602b42ae842908ae46fa056c0ad04aa031602a829e815b364c2148ed0802702b402e825520da03142a980db06b6161c9e684690d1e05540068013249a003c9699305019e3dac79483190cde139a067c42922523ec48a3867b051a1eba009c0c50aa6) (ReplayFast.packedGroup 6 0x2d2200fc01b002a0fc4007801f007e221c902403f8032061c673803b84f21ef4107401f8032005403183f1001e0154044801f0b5a028478c8f0b03ce00bc04f8ce6803f022403183f1079e0d5490288590fde00ec05883f9073a0e8c1e1811306e61ff42c6805a8037005403183f1001e351c6b28b45242a13cc60d801d01ae006c67a8dbf10b21fbc00f808901f5007e09288ab00ad006e00c921509e6306c0318b450aaa0facb0a8ccf00ae14ec02f83931aa5005600c83f1001e615c00a801f0036351c5e1803f19ea0fac1e09615089a2d1409f815300964a7c650805f09d20e4c2c68d530e5608842208cce80bf11743a382f10a4243a40f390dc80972d145e1885510023f84b5c8819022631a417d8cce807f003c00d8d4702b22f0c1f8801f002a00fc0138b44807f00641e783f106aa280c4e2885510ae354c22984f50726059409f401d896a1cb41bf801c804f1ef4013401fb0ae006cb618c1a8037615c90e4015b0ae48746b2400f89560054070801100c6006c1e0800f1a422f1c01f8cf68037006c5e38d210472307a00dc4ab003626145d181171a39006e255804b2e7a09fa00ac015001f003c00d84ab00be005c281801f0f7a1c44481808b2229017e00c800f00360aac0c384ab004a1ef487b8e41041213dc2c6848d08ea123c24082f7221a43a478c84fd00ae1a7c02f86732eee234446792b92492040c121850121665a1c1248815139a02a200ac00f004a003c00d82cf00323594690800f003612ac3888c6b0de602ec258911521de3e5460f84f703ce623c38d84b501c600ac00a8a668037006c03696c92f9a30944ce808680db1c34650400f801e006c0368bc306fa3282036d7cd2e222df200dc4a10f3a328a007c06d0036359405e8c6b05a2348411c857d001e307a00dc06d0172045c421801a80db12ac5e18bc70dde0b3c38880d326023e5202dc08921763c1428b807080b3016c034402f80b200bc049406594fe549c10540618032104419e838302c500f63c9861c80730d840f8400180022962013c00509b9008681b83b10699007e28196c918990066010835b003e006401183bf0b9a3512010c35b0b9e007c20c86e300ae008c00c829312d61d9460981d107c200d4123857118c1007e1ad8019003e0a4c0108357007a00e44b5878b004e019483080a9087a11740fe8279027900e601c8365003100f601c801900220d6c1498365031500e60108357033e0d6c00c801f0022009401c803d272e052c4f8878b01061094032403d8032067c012835706b6007c008829300c2062c98483e3034a063c20481ad07760efc13c809507ba04c201cc357033e0d6c00c801f00220a4c01c80610316026c4f893948073067c00c806d06ae0d6c00f80110b9e176406080730842273c12e891f00ca36343c5402180420d6487b402180320d6c01c800927be007c01081570526265c60d40398042154c8754027803200441ad8293072e25aa010c01900220d6c14980210316417a010c01900220d6c14980210e2a009cc27802505aa12ba013c01900220d6c149871507c61d241b282e309be0b4c396894a80430084013801900223bcc0128039070a0b8cb99835b0032007c6a2836506b24e5a01cc03906b241b201cc01907c600e412e8342804f0b74785905f00320d6c14982632a4a0c5a010c01907c60d6c00882930bbe177403f80d5004200f438a8027309e0b7414c84ae807b0d6c00c801f06ca0302013c01901aa0d6c00f8011052601849ca8039031d00861ad8019003e022406a801106b20c0c4f8814b205a06841b290b88033008400c975d004d008601082931835009e149802117f9006600c829300420d6c0138b5c8043008414989e706fe557a01bc3a92d8500869238d1d0962006e1678c688033006400d835b027e5e2409a401980360d6c09f80192d3a245c4098edd00ed006600d801906b60a4c3bb802100fa0d240a988b105c60d141f4803c8043008406e801a804300dc0108fcb006e0d6c753813e804300dc010403d86fe279c1014037852603b4160803700320d6c14987150692035c00d835b2ac2557c38e8380806f1ddc06b9561003500861ac8fda80370a4c5fe801b00420a4c60d92f1243a2f5c1d59577183d008600d829317fa2b8c00c819f06b20f3460d92a91a3202c448a90eb21721fbc0d380fc80370a4c5fe8b5d0752142a00cc293069e006c0108019181a00dc5ae8bfd07aa271200cc0190b1a008400d834f06b604fc01e8077a48e2d1201ec3e12d1e608c9178b6d04d100de1498021069e2b8c5928ad101ba05e200cc26d006e00841e680770032006c1ad809111da1a4c01e92cb287201ec60a821324f2087a01ec077052600841a7835b027e1aec004803d0eca0e5c5238449015100f603b86b7006e00f41bf90f0807b00dc010807701220d8401e90eb0036052c1ad801911da1a4c167938700f24e6c50d8523164900f6149802100360d3c1ad813f168a00f41488c1a812301dc01b822f0032006c1ad813f067e02449d989e10c9a0262048c0770042006c1ad86930d22029c1b9859502961dc4b099293259650e403d825303320242053c35b05260d84188818b033226ca04cc0e1090e43b487590ef0d6e0a6c01e4077806e09ac13682b2806f09ac01b801904f203840cf82930042006c1ad813f014e))) (q (ReplayFast.packedGroup 6 0x10544068ca110020b44b5c8c68800f000460d80dd000a347414580e51fb500160018001000a2f0c01b8c1a800b000c00092470119000e00080630006005495480b1000a5b9457140058006001400080150f26076400383d52af64bc490e891512322f5c1d287d910ba48545f4856307f6498451440078006048400a40058006000400a92a901625b9460d40038006009468e4003800201d40008029003d000600180070002064c00282c700120f2400595d12552146427792152f861e9405f837f218243c436481e709ee04bc01582c880170024001800b001a2e8c1ea921d2af60ddc48a8833056a201a006c0070012000c0058005000200341e4800f00220a94278829d058e43c484c82cf00320b1c0f390fd03265c6c1f5805d00263c4c16481a30f4a40d2009c4f7049611e4242826b220e438c86990c106a65302008c2c70326032416780c306fe43c40f38279099e43f422e802f027e2acc4ff400f80320b1c0c9800f0172004438482cf06fe43c413c80891e262acc13182a3243d004627c8984801f0b1c7cb800d859e0dfa004c2c70006001c00582d70a3212d406b800901a64c047cb80f902a21fac40098590afa13e2004c01900060b5c25a80d70016001c28c80ff01c61c6c15582c7000a00040c284ab0012081c87890a502a21a94006800f1e1602140408243104a4ae400880f91f1e1fc4bad88e521961ce42314011816e148c626400f80320b5c25a80e30e36025c543826b06523e3c85c80b70a3d003600c8193011263e4785826f07ae15fa004c0190956000c16b84b501ae1c6c0a980070a320b1c00280010326079c13c808901f61fb43f7845310b2002478690fd035209bc0358263319a01240a88119023607d48669093016e08aa004c1930006076c22e841f027e58540308ce9093a280c5db4005858e446c1bf82cf0032001c0c28209041e0b1c88d837f0e364bcc28c8001000a09e42d240058032064c0448f1904de0f5c05240018016001c00180010a3200240068dab00090036592975d15a1001600c84b5000a098408a8a7f006602940248046801312d406b83ed01c20f046d584ad0012291c3b2857d00690006005800700061cb41bf911b0002003c07090f100c60f0427b80130f160024523800d0ec9003e396837f05ae06140ed921524f21c0c00890f103ce43f40078017005e434c03f845f087e0b6a00bc01907061304482400f86fe1cb487e813f08b6003c13e801721c6191c22883e5220d005e00c8064801f2edc6878cc5192a0ebc19a40018032000c396837f05ae0a1c0058007030a076c174822d2132000409f800f09560a9c93c801113a21d8402690f121fa023c22d822b21a5004613c8996801f0004396837f1c5e000c00580e100c60f04016878b08ca0024523800d909600d2000c007000204940708063002500061bf872d00060b5c116909905d20a1c88d80070f3243c427b81e709560a9c4e8870924f2443c33d82251036236437e86d7000205c43ce8b008003006418e820b000206cc21c98cd0125002e001800f168a001403183c1001a028c0b88dab02f6002c09281b306fe010a007c01900063474003800f002e0f143c9801131f600f4b0a83eb089a012c01c9716802f0e9c1d48c6917864854281806d1a8d004600c80031a3a001c00783d52fde0fdc1bf88550a320fb44008bc32e965efc6a38d5307261d9c4e88aa900de012a007c0031a3a001c66783a500222d141a0800f0a320dfcbf74011800634741d283c119ea00341a897ef1b560dfa007c0191786333c0018d1d03260d0408c800f19ea0dcc1e790272d2a052c6a3800d07260cf402d400f8032000c68e83a52c2a0fac226813f0096054c0d58d530726351c1ea8222800f000c00a80071a39000e00c8011002e128c078800f0036000c00e8021004609e41c9876f004e019c8794027864240b2011c0f1001e000cb0a802307ce017a010c019272a052c0228053072601a40448059005d007600c84a308ce005c1dc835f00a234dc2f38055013a13a415e84bf06c5000e00780f10946005c00881db0042000c00e40218032006c1c984110112018478c8f0b0046079c22e8f0c803b00440a5876f003a0c8481b810707be0ebc0108bb32fd21ffcbd38cf68043355c0188ce8803b1dbc008814b1712334c65580670c020082001c0f10036004400e800300aa0dac092804e803b006423383e7094603c400d815900220b4cb6f97d92db60fcc09280110946076cb0a80f1001e006c0308467002e007404481ed055a4fac0138f0d1e2608ec20f815106fe0b446ab96b718b9009e0088026803b004400e802785a62aca00ec01902b2081c02a8047012615d4a76400f81e2005c0088b4515a22d24b5b82d515ed001e01f8015001e34140ac8007004e2c92003c019002a003c68281590076007400a8d21001e341402082050f7a001a020c0190112064c5d181db041a054c025961500c209a424e80408097017c09f403f802a003c00b8d051a42007490a80d70fbe313200fc01500ea009400f803f248e307a01fc1412d6e077200fc01500ea0b44142401b801e351c00d9247180d006e00a800f1a0a351c00b82d5061d0056007801b002a5fe46a44015802a485400d801f2ff231ac2588c1e803f005490a801f00361554c0b401f80360054031801f2ff2) (q (ReplayFast.packedGroup 1 0x7c14583fd093e13ec29486e30d16592c38e956722362f8c36c967508860b4438782790149001e9238003800a000c0008d1d1786306c0038d65139a) (ReplayFast.packedGroup 0 0x1900020014001800717fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37001 : (runProg 6 (evenMask 217) (s37001,get4 s37001 0) p37001).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [12] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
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
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h40 h60 h63 h64 h72 h80 h84 h88 h103 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s37001 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3452,Z7141,(R u1 Z3 1)⟩,⟨(R (R Z748 u16 16) u47 47),Z4427,(R Z7847 u64 64),(R (R Z748 u16 16) u47 47)⟩,⟨(R u88 Z1641 88),(R (R Z5274 u60 60) u124 124),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u45 Z2339 45),Z6288,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u8 Z146 8),Z3675,Z7378,(R u8 Z146 8)⟩,⟨(R u93 Z1083 93),(R (R Z4610 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1855,(R Z5538 u120 120),Z1855,Z1855⟩,⟨(R u49 Z2532 49),Z6524,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3874,(R (R Z7472 u16 16) u80 80),(R u1 Z408 1)⟩,⟨Z1335,(R (R Z4976 u60 60) u124 124),Z1335,Z1335⟩,⟨(R u45 Z2084 45),Z5720,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2769,(R (R Z6779 u16 16) u80 80),Z2769,Z2769⟩⟩,⟨⟨Z556,Z4182,(R Z7742 u40 40),Z556⟩,⟨(R (R u29 Z1483 29) u61 61),Z5116,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2236,Z5996,Z2236,Z2236⟩,⟨(R Z3023 u60 60),Z6925,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3496,(R Z7172 u64 64),(R u65 Z28 65)⟩,⟨Z883,Z4462,Z883,Z883⟩,⟨Z1735,Z5424,Z1735,Z1735⟩,⟨(R (R (R Z2456 u40 40) u47 47) u64 64),(R (R Z6322 u16 16) u80 80),(R (R (R Z2456 u40 40) u47 47) u64 64),(R (R (R Z2456 u40 40) u47 47) u64 64)⟩⟩,⟨⟨(R u1 Z207 1),Z3722,(R (R Z7413 u16 16) u80 80),(R u1 Z207 1)⟩,⟨(R u88 Z1135 88),(R (R Z4682 u60 60) u124 124),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R (R Z5581 u60 60) u120 120) u124 124),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2579 49),Z6578,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z476,Z4050,(R (R (R Z7488 u16 16) u64 64) u80 80),Z476⟩,⟨Z1358,Z5007,Z1358,Z1358⟩,⟨Z2158,(R (R Z5750 u60 60) u124 124),Z2158,Z2158⟩,⟨(R u39 Z2797 39),Z6809,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z579,Z4231,(R Z7767 u64 64),Z579⟩,⟨(R u93 Z1499 93),(R Z5144 u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2260,Z6068,Z2260,Z2260⟩,⟨Z3197,Z7002,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3574,(R Z7264 u64 64),(R u1 Z45 1)⟩,⟨(R Z958 u20 20),Z4530,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u39 Z1784 39),(R (R Z5451 u60 60) u124 124),(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R Z2486 u80 80),(R (R (R Z6345 u16 16) u64 64) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z282,Z3763,(R (R Z7440 u16 16) u80 80),Z282⟩,⟨(R u88 Z1180 88),(R (R Z4724 u60 60) u124 124),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1951,Z5623,Z1951,Z1951⟩,⟨Z2626,Z6640,Z2626,Z2626⟩⟩,⟨⟨Z503,Z4095,Z7613,Z503⟩,⟨Z1406,(R (R Z5048 u60 60) u124 124),Z1406,Z1406⟩,⟨Z2183,(R Z5807 u120 120),Z2183,Z2183⟩,⟨(R u113 Z2927 113),Z6849,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z607,Z4327,(R Z7793 u64 64),Z607⟩,⟨(R u93 Z1531 93),(R (R Z5184 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2291 u124 124),Z6148,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R (R Z3314 u120 120) u127 127),Z7066,(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3632,(R (R Z7300 u16 16) u80 80),(R u1 Z99 1)⟩,⟨(R u88 (R u84 Z1026 84) 88),(R Z4574 u120 120),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1828,(R (R Z5496 u60 60) u124 124),Z1828,Z1828⟩,⟨(R u113 Z2516 113),Z6412,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u39 Z320 39),Z3829,(R (R Z7456 u16 16) u80 80),(R u39 Z320 39)⟩,⟨(R u93 Z1287 93),(R Z4933 u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1975,Z5661,Z1975,Z1975⟩,⟨Z2731,(R (R Z6716 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z535,Z4147,(R Z7706 u40 40),Z535⟩,⟨(R u84 Z1441 84),Z5088,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R Z2215 u47 47),(R Z5864 u120 120),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z2979,Z6866,Z2979,Z2979⟩⟩,⟨⟨Z671,Z4370,(R Z7809 u40 40),Z671⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5231 u120 120),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 Z2322 109),Z6216,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3351,Z7096,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3458,(R Z7150 u40 40),(R u1 Z10 1)⟩,⟨(R Z771 u80 80),Z4434,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1655 u80 80),Z5283,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 Z2359 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u8 Z159 8),Z3682,Z7395,(R u8 Z159 8)⟩,⟨Z1102,Z4616,Z1102,Z1102⟩,⟨Z1859,(R Z5547 u120 120),Z1859,Z1859⟩,⟨(R u113 Z2552 113),(R Z6540 u40 40),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3878,(R (R Z7476 u16 16) u80 80),(R u65 Z441 65)⟩,⟨Z1343,(R Z4987 u120 120),Z1343,Z1343⟩,⟨(R u109 Z2115 109),Z5732,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2780,(R (R Z6784 u16 16) u80 80),Z2780,Z2780⟩⟩,⟨⟨Z560,Z4202,(R Z7746 u40 40),Z560⟩,⟨(R u93 Z1487 93),(R (R Z5124 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2240,Z6008,Z2240,Z2240⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z6935 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3505,(R (R Z7192 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R Z907 u20 20),Z4475,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1751,Z5432,Z1751,Z1751⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R (R Z6328 u16 16) u80 80),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z3733,(R (R Z7417 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1146,(R Z4696 u120 120),Z1146,Z1146⟩,⟨(R Z1920 u103 103),Z5592,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2590 49),Z6592,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z486,Z4070,(R Z7556 u64 64),Z486⟩,⟨Z1365,(R Z5017 u120 120),Z1365,Z1365⟩,⟨Z2162,(R (R Z5776 u60 60) u124 124),Z2162,Z2162⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z6817 u64 64),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4240 u120 120),(R Z7771 u40 40),(R Z587 u16 16)⟩,⟨(R u29 Z1503 29),Z5158,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2269,Z6084,Z2269,Z2269⟩,⟨Z3206,(R Z7012 u40 40),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3585,(R (R Z7271 u40 40) u64 64),(R u65 Z65 65)⟩,⟨(R u84 Z967 84),(R Z4539 u120 120),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1811,Z5458,Z1811,Z1811⟩,⟨(R u49 Z2496 49),Z6360,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z292,Z3771,(R (R Z7444 u16 16) u80 80),Z292⟩,⟨Z1186,Z4912,Z1186,Z1186⟩,⟨Z1957,(R Z5639 u120 120),Z1957,Z1957⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6652 u64 64),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z507,(R (R Z4111 u60 60) u124 124),(R Z7629 u64 64),Z507⟩,⟨Z1410,(R (R Z5054 u60 60) u124 124),Z1410,Z1410⟩,⟨Z2187,(R (R Z5814 u60 60) u124 124),Z2187,Z2187⟩,⟨(R u113 Z2939 113),Z6854,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z614 u80 80),Z4342,(R Z7797 u40 40),(R Z614 u80 80)⟩,⟨(R u93 Z1535 93),Z5209,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2298 45),Z6164,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3320,(R (R Z7072 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3641,(R (R Z7304 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R u84 Z1031 84),(R (R Z4580 u60 60) u124 124),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1838,(R (R (R Z5503 u60 60) u120 120) u124 124),Z1838,Z1838⟩,⟨(R u113 Z2520 113),Z6428,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3841,(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R Z348 u72 72) u103 103)⟩,⟨Z1307,Z4954,Z1307,Z1307⟩,⟨(R u39 Z1996 39),(R (R Z5690 u60 60) u124 124),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2744,(R Z6747 u64 64),Z2744,Z2744⟩⟩,⟨⟨Z541,Z4155,(R Z7710 u40 40),Z541⟩,⟨(R u84 Z1447 84),Z5093,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2220,Z5902,Z2220,Z2220⟩,⟨Z2992,Z6872,Z2992,Z2992⟩⟩,⟨⟨(R Z695 u16 16),Z4395,(R (R Z7817 u40 40) u64 64),(R Z695 u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z5244 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2326 109),(R (R Z6233 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3392,Z7124,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3464,Z7154,(R u65 Z20 65)⟩,⟨Z776,Z4444,Z776,Z776⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5299 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2363 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3708,(R (R (R Z7403 u16 16) u40 40) u80 80),(R u84 Z177 84)⟩,⟨(R Z1117 u24 24),(R Z4659 u120 120),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1863,(R (R Z5556 u60 60) u124 124),Z1863,Z1863⟩,⟨(R u113 Z2556 113),Z6548,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z455,Z3882,(R (R Z7480 u16 16) u80 80),Z455⟩,⟨Z1349,Z4992,Z1349,Z1349⟩,⟨Z2133,Z5736,Z2133,Z2133⟩,⟨(R Z2784 u120 120),(R (R Z6788 u16 16) u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z564,Z4210,Z7752,Z564⟩,⟨(R u93 Z1491 93),Z5131,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2244,Z6024,Z2244,Z2244⟩,⟨(R Z3051 u127 127),(R (R Z6939 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3536,(R (R Z7196 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R u84 Z923 84),(R (R Z4504 u60 60) u124 124),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1756,Z5438,Z1756,Z1756⟩,⟨Z2472,(R (R Z6334 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨Z247,Z3739,(R (R Z7421 u16 16) u80 80),Z247⟩,⟨(R Z1169 u24 24),Z4703,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1941,Z5602,Z1941,Z1941⟩,⟨(R u113 Z2604 113),(R Z6606 u40 40),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z492,Z4078,(R Z7597 u40 40),Z492⟩,⟨Z1380,(R Z5025 u120 120),Z1380,Z1380⟩,⟨Z2171,(R Z5784 u120 120),Z2171,Z2171⟩,⟨(R (R Z2839 u103 103) u127 127),Z6839,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z593,Z4247,(R (R Z7775 u40 40) u64 64),Z593⟩,⟨(R u29 Z1507 29),Z5163,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2275,(R (R Z6110 u16 16) u80 80),Z2275,Z2275⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R Z7026 u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3613,(R Z7289 u64 64),(R u65 Z69 65)⟩,⟨(R u84 Z971 84),(R (R Z4544 u60 60) u124 124),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1815,(R (R Z5470 u60 60) u124 124),Z1815,Z1815⟩,⟨(R u113 Z2508 113),Z6376,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3794,(R (R Z7448 u16 16) u80 80),(R Z296 u72 72)⟩,⟨(R u88 Z1229 88),(R (R Z4918 u60 60) u124 124),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1964,(R Z5648 u120 120),Z1964,Z1964⟩,⟨(R u84 Z2670 84),(R Z6670 u64 64),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z511,Z4122,Z7690,Z511⟩,⟨Z1414,Z5062,Z1414,Z1414⟩,⟨Z2198,(R (R Z5844 u60 60) u124 124),Z2198,Z2198⟩,⟨Z2953,(R Z6858 u40 40),Z2953,Z2953⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4354 u120 120),(R Z7801 u40 40),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1555 29),Z5216,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2314 109),(R (R Z6176 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3327,(R (R Z7076 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3649,(R Z7324 u40 40),(R u65 Z118 65)⟩,⟨(R u84 Z1035 84),Z4594,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1847,(R (R Z5518 u60 60) u124 124),Z1847,Z1847⟩,⟨(R u49 Z2524 49),Z6444,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3850,(R (R (R Z7464 u16 16) u40 40) u80 80),(R Z352 u103 103)⟩,⟨Z1318,Z4960,Z1318,Z1318⟩,⟨(R (R (R u39 Z2001 39) u40 40) u47 47),(R Z5698 u120 120),(R (R (R u39 Z2001 39) u40 40) u47 47),(R (R (R u39 Z2001 39) u40 40) u47 47)⟩,⟨Z2749,(R Z6763 u64 64),Z2749,Z2749⟩⟩,⟨⟨Z545,Z4164,Z7730,Z545⟩,⟨(R u84 Z1456 84),(R (R Z5099 u60 60) u124 124),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2225,Z5968,Z2225,Z2225⟩,⟨(R Z2996 u124 124),(R Z6880 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4410 u60 60) u124 124),(R Z7826 u64 64),(R Z718 u80 80)⟩,⟨Z1606,(R (R Z5255 u60 60) u124 124),Z1606,Z1606⟩,⟨(R u45 Z2331 45),Z6244,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3399,(R Z7129 u40 40),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3489,Z7167,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4455 u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5305,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2412 109),(R (R Z6316 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u84 Z187 84),Z3716,(R (R Z7407 u16 16) u80 80),(R u84 Z187 84)⟩,⟨(R u88 Z1124 88),(R (R Z4664 u60 60) u124 124),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1868,(R (R Z5574 u60 60) u124 124),Z1868,Z1868⟩,⟨Z2575,Z6564,Z2575,Z2575⟩⟩,⟨⟨Z471,Z3886,(R (R Z7484 u16 16) u80 80),Z471⟩,⟨Z1354,Z5002,Z1354,Z1354⟩,⟨Z2151,(R Z5743 u120 120),Z2151,Z2151⟩,⟨(R u63 Z2789 63),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z569,Z4218,(R Z7758 u64 64),Z569⟩,⟨(R u93 Z1495 93),Z5139,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2251,(R (R Z6042 u16 16) u80 80),Z2251,Z2251⟩,⟨Z3158,(R (R Z6943 u16 16) u80 80),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3563,(R (R Z7200 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z936,Z4518,Z936,Z936⟩,⟨Z1762,Z5443,Z1762,Z1762⟩,⟨Z2482,(R (R Z6340 u16 16) u80 80),Z2482,Z2482⟩⟩,⟨⟨(R u8 Z262 8),Z3759,(R (R (R Z7436 u16 16) u40 40) u80 80),(R u8 Z262 8)⟩,⟨(R u88 Z1175 88),(R Z4715 u120 120),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R Z1947 u40 40),Z5611,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2614 113),(R (R Z6626 u40 40) u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z499,Z4083,(R Z7608 u40 40),Z499⟩,⟨Z1396,Z5040,Z1396,Z1396⟩,⟨Z2178,(R (R Z5799 u60 60) u124 124),Z2178,Z2178⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),Z6843,(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z600,Z4318,Z7780,Z600⟩,⟨(R u93 Z1527 93),Z5176,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2283,Z6128,Z2283,Z2283⟩,⟨Z3306,Z7055,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3617,(R (R Z7296 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R u88 (R u84 Z1016 84) 88),Z4555,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1821,Z5479,Z1821,Z1821⟩,⟨(R u113 Z2512 113),Z6396,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u39 (R u8 Z307 8) 39),Z3813,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u39 (R u8 Z307 8) 39)⟩,⟨(R u29 Z1255 29),Z4926,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1969,Z5656,Z1969,Z1969⟩,⟨(R u113 Z2708 113),Z6692,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z522,Z4136,Z7698,Z522⟩,⟨(R (R Z1437 u20 20) u60 60),Z5068,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2209,(R (R Z5854 u60 60) u124 124),Z2209,Z2209⟩,⟨Z2965,(R (R Z6862 u40 40) u64 64),Z2965,Z2965⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4360 u60 60) u124 124),(R Z7805 u40 40),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1565 29),Z5220,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2318 109),Z6200,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3335,(R (R Z7080 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3656,(R Z7369 u64 64),(R u65 Z128 65)⟩,⟨(R u93 Z1070 93),Z4603,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1851,Z5530,Z1851,Z1851⟩,⟨(R u49 Z2528 49),Z6508,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),Z3861,(R (R Z7468 u16 16) u80 80),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40)⟩,⟨Z1325,Z4964,Z1325,Z1325⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R Z5714 u60 60) u124 124),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2754,(R Z6771 u40 40),Z2754,Z2754⟩⟩,⟨⟨Z550,(R Z4176 u120 120),Z7738,Z550⟩,⟨(R u29 Z1471 29),Z5109,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2232,Z5976,Z2232,Z2232⟩,⟨(R u63 Z3011 63),Z6897,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z722,Z4416,Z7834,Z722⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5263,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2335 45),Z6272,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3427,(R Z7136 u64 64),Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3454,(R Z7144 u64 64),(R u1 Z5 1)⟩,⟨(R Z750 u47 47),Z4428,(R Z7851 u64 64),(R Z750 u47 47)⟩,⟨(R u88 Z1643 88),Z5279,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u109 Z2356 109),(R (R Z6293 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u8 Z148 8),Z3677,(R Z7382 u64 64),(R u8 Z148 8)⟩,⟨(R u93 Z1088 93),(R (R Z4611 u60 60) u124 124),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1856,(R (R Z5539 u60 60) u124 124),Z1856,Z1856⟩,⟨(R u113 Z2549 113),Z6528,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z429,Z3875,(R (R (R Z7473 u16 16) u64 64) u80 80),Z429⟩,⟨Z1336,Z4977,Z1336,Z1336⟩,⟨(R u45 Z2089 45),(R Z5721 u120 120),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2770,(R (R Z6780 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z557,Z4183,(R Z7743 u40 40),Z557⟩,⟨(R u93 Z1484 93),Z5118,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2237,(R Z5998 u40 40),Z2237,Z2237⟩,⟨Z3041,Z6930,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3498,(R (R Z7173 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z901,Z4463,Z901,Z901⟩,⟨Z1736,Z5426,Z1736,Z1736⟩,⟨(R (R (R Z2457 u16 16) u40 40) u47 47),(R (R Z6324 u16 16) u80 80),(R (R (R Z2457 u16 16) u40 40) u47 47),(R (R (R Z2457 u16 16) u40 40) u47 47)⟩⟩,⟨⟨(R u65 Z221 65),Z3724,(R (R Z7414 u16 16) u80 80),(R u65 Z221 65)⟩,⟨(R u88 Z1136 88),(R (R Z4683 u60 60) u124 124),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u109 Z1905 109),(R (R Z5584 u60 60) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2586 49),Z6580,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z477,Z4051,(R Z7530 u64 64),Z477⟩,⟨Z1359,(R Z5008 u120 120),Z1359,Z1359⟩,⟨Z2159,(R (R Z5758 u60 60) u124 124),Z2159,Z2159⟩,⟨(R u39 Z2803 39),(R Z6810 u40 40),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z580,Z4234,(R Z7768 u64 64),Z580⟩,⟨Z1500,(R (R Z5145 u60 60) u124 124),Z1500,Z1500⟩,⟨(R Z2263 u60 60),Z6074,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3198,Z7007,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3575,(R Z7265 u40 40),(R u65 Z62 65)⟩,⟨(R Z959 u20 20),Z4534,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1789,Z5452,Z1789,Z1789⟩,⟨(R Z2487 u80 80),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z283,Z3764,(R (R Z7441 u16 16) u80 80),Z283⟩,⟨(R u88 Z1181 88),Z4906,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1953,(R Z5634 u120 120),Z1953,Z1953⟩,⟨Z2628,Z6644,Z2628,Z2628⟩⟩,⟨⟨Z504,Z4104,(R Z7617 u64 64),Z504⟩,⟨Z1407,Z5049,Z1407,Z1407⟩,⟨Z2184,(R (R Z5808 u60 60) u124 124),Z2184,Z2184⟩,⟨(R u113 Z2928 113),Z6850,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z611,Z4328,Z7794,Z611⟩,⟨(R u93 Z1532 93),(R (R (R Z5187 u60 60) u120 120) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2292 u124 124),Z6152,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R Z7068 u16 16) u80 80),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3633,(R (R Z7301 u16 16) u80 80),(R u1 Z100 1)⟩,⟨(R u88 (R u84 Z1027 84) 88),(R Z4576 u120 120),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1832,(R Z5499 u120 120),Z1832,Z1832⟩,⟨(R u113 Z2517 113),Z6416,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z340,Z3830,(R (R Z7457 u16 16) u80 80),Z340⟩,⟨(R u93 Z1292 93),(R (R Z4934 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1989 39),Z5666,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2734,Z6726,Z2734,Z2734⟩⟩,⟨⟨Z536,Z4151,(R Z7707 u40 40),Z536⟩,⟨Z1442,Z5089,Z1442,Z1442⟩,⟨Z2217,(R (R Z5866 u60 60) u124 124),Z2217,Z2217⟩,⟨Z2989,Z6867,Z2989,Z2989⟩⟩,⟨⟨(R Z692 u16 16),Z4374,(R Z7813 u40 40),(R Z692 u16 16)⟩,⟨(R u93 Z1580 93),(R (R Z5232 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2323 109),Z6220,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3352,Z7103,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3460,(R (R Z7151 u40 40) u64 64),(R u1 Z11 1)⟩,⟨(R Z772 u80 80),Z4435,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1659,(R Z5294 u120 120),Z1659,Z1659⟩,⟨(R u109 Z2360 109),(R (R Z6300 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z165 u20 20),Z3684,(R (R Z7398 u16 16) u80 80),(R Z165 u20 20)⟩,⟨Z1112,Z4651,Z1112,Z1112⟩,⟨Z1860,(R (R Z5548 u60 60) u124 124),Z1860,Z1860⟩,⟨(R u113 Z2553 113),Z6542,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3879,(R (R Z7477 u16 16) u80 80),(R u65 Z446 65)⟩,⟨Z1345,(R (R Z4988 u60 60) u124 124),Z1345,Z1345⟩,⟨(R u109 Z2116 109),Z5733,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2781 u120 120),(R (R (R Z6785 u16 16) u40 40) u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z561,Z4203,(R (R Z7747 u40 40) u64 64),Z561⟩,⟨(R u93 Z1488 93),Z5125,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2241,Z6012,Z2241,Z2241⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z6936 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3506,(R (R Z7193 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z908,Z4487,Z908,Z908⟩,⟨Z1752,Z5434,Z1752,Z1752⟩,⟨Z2466,(R (R Z6330 u16 16) u80 80),Z2466,Z2466⟩⟩,⟨⟨(R u65 Z233 65),Z3735,(R (R Z7418 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1148,(R (R Z4698 u60 60) u124 124),Z1148,Z1148⟩,⟨Z1924,(R (R Z5595 u60 60) u124 124),Z1924,Z1924⟩,⟨(R u49 Z2591 49),Z6596,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z488,Z4071,(R Z7560 u64 64),Z488⟩,⟨Z1368,(R (R Z5018 u60 60) u124 124),Z1368,Z1368⟩,⟨Z2164,Z5777,Z2164,Z2164⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6831 u40 40),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4242 u60 60) u124 124),(R Z7772 u40 40),(R Z588 u16 16)⟩,⟨(R u29 Z1504 29),Z5159,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2270,Z6092,Z2270,Z2270⟩,⟨Z3207,Z7017,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3591,Z7273,(R u65 Z66 65)⟩,⟨(R u84 Z968 84),(R Z4540 u120 120),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1812 u103 103),Z5459,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2505 49),Z6364,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z293,Z3773,(R (R (R Z7445 u16 16) u40 40) u80 80),Z293⟩,⟨Z1187,Z4915,Z1187,Z1187⟩,⟨Z1961,(R (R Z5640 u60 60) u124 124),Z1961,Z1961⟩,⟨(R (R Z2653 u20 20) u60 60),Z6656,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z508,(R (R Z4112 u60 60) u124 124),Z7630,Z508⟩,⟨Z1411,Z5058,Z1411,Z1411⟩,⟨Z2188,(R Z5839 u120 120),Z2188,Z2188⟩,⟨Z2942,(R Z6855 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z615,Z4343,(R Z7798 u40 40),Z615⟩,⟨(R u93 Z1536 93),Z5210,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2299 45),(R Z6168 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3324,(R (R Z7073 u16 16) u80 80),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3642,(R (R Z7305 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z1032 84) 88),Z4582,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨(R Z1840 u40 40),(R (R Z5506 u60 60) u124 124),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2521 113),Z6432,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3847,(R (R (R Z7461 u16 16) u40 40) u80 80),(R (R Z349 u72 72) u103 103)⟩,⟨Z1309,Z4955,Z1309,Z1309⟩,⟨(R (R (R u39 Z1998 39) u40 40) u47 47),(R Z5694 u120 120),(R (R (R u39 Z1998 39) u40 40) u47 47),(R (R (R u39 Z1998 39) u40 40) u47 47)⟩,⟨Z2746,(R (R Z6749 u16 16) u80 80),Z2746,Z2746⟩⟩,⟨⟨Z542,Z4156,(R (R Z7711 u40 40) u64 64),Z542⟩,⟨(R u84 Z1450 84),Z5096,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2222,Z5956,Z2222,Z2222⟩,⟨(R Z2993 u124 124),(R Z6873 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z696,Z4402,Z7818,Z696⟩,⟨(R u93 Z1591 93),Z5247,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2328 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3393,Z7126,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3465,(R Z7157 u64 64),(R u65 Z21 65)⟩,⟨Z830,Z4451,Z830,Z830⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5300 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2364 109),(R (R Z6312 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u84 Z181 84),Z3710,(R (R Z7404 u16 16) u80 80),(R u84 Z181 84)⟩,⟨(R Z1118 u24 24),(R Z4660 u120 120),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1865,(R Z5568 u120 120),Z1865,Z1865⟩,⟨(R u113 Z2557 113),Z6552,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z459,Z3883,(R (R Z7481 u16 16) u80 80),Z459⟩,⟨Z1350,Z4993,Z1350,Z1350⟩,⟨Z2136,Z5738,Z2136,Z2136⟩,⟨Z2785,(R (R Z6789 u16 16) u80 80),Z2785,Z2785⟩⟩,⟨⟨Z565,Z4211,(R Z7753 u64 64),Z565⟩,⟨(R u93 Z1492 93),Z5133,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2246,(R Z6026 u64 64),Z2246,Z2246⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6940 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3540,(R (R Z7197 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R u84 Z924 84),Z4507,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1759,(R Z5439 u120 120),Z1759,Z1759⟩,⟨Z2473,(R (R Z6336 u16 16) u80 80),Z2473,Z2473⟩⟩,⟨⟨(R u8 Z249 8),Z3741,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u8 Z249 8)⟩,⟨(R Z1171 u24 24),(R (R (R Z4710 u60 60) u120 120) u124 124),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1943,(R Z5604 u120 120),Z1943,Z1943⟩,⟨(R u113 Z2605 113),(R Z6612 u40 40),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z496,Z4079,(R Z7604 u64 64),Z496⟩,⟨Z1383,(R (R Z5026 u60 60) u124 124),Z1383,Z1383⟩,⟨Z2173,(R (R Z5786 u60 60) u124 124),Z2173,Z2173⟩,⟨Z2841,(R Z6840 u40 40),Z2841,Z2841⟩⟩,⟨⟨Z594,Z4248,Z7776,Z594⟩,⟨(R u29 Z1508 29),Z5173,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2277,(R (R Z6112 u16 16) u80 80),Z2277,Z2277⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z7030 u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3614,(R Z7291 u64 64),(R u65 Z70 65)⟩,⟨Z979,Z4546,Z979,Z979⟩,⟨(R Z1817 u103 103),Z5475,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2509 113),Z6384,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3797,(R (R Z7449 u16 16) u80 80),(R Z297 u72 72)⟩,⟨(R u88 (R u84 Z1232 84) 88),Z4919,(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨Z1966,(R (R Z5650 u60 60) u124 124),Z1966,Z1966⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6672 u64 64),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z512,Z4123,Z7691,Z512⟩,⟨Z1416,Z5064,Z1416,Z1416⟩,⟨Z2199,(R (R (R Z5847 u60 60) u120 120) u124 124),Z2199,Z2199⟩,⟨Z2956,(R Z6859 u40 40),Z2956,Z2956⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4356 u120 120),(R (R Z7802 u40 40) u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1556 29),Z5217,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2315 109),Z6180,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3328,(R (R Z7077 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3651,(R Z7345 u40 40),(R u65 Z125 65)⟩,⟨(R u84 Z1039 84),Z4595,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1848,Z5521,Z1848,Z1848⟩,⟨(R u49 Z2525 49),Z6496,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3854,(R (R (R Z7465 u16 16) u40 40) u80 80),(R u8 Z354 8)⟩,⟨Z1321,Z4961,Z1321,Z1321⟩,⟨(R (R (R u39 Z2002 39) u40 40) u47 47),(R (R Z5699 u60 60) u124 124),(R (R (R u39 Z2002 39) u40 40) u47 47),(R (R (R u39 Z2002 39) u40 40) u47 47)⟩,⟨Z2750,(R (R Z6764 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨Z546,Z4170,(R Z7733 u40 40),Z546⟩,⟨(R Z1462 u124 124),Z5100,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2229,(R (R Z5969 u16 16) u80 80),Z2229,Z2229⟩,⟨Z2997,(R Z6882 u64 64),Z2997,Z2997⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4411 u60 60) u124 124),Z7830,(R Z719 u80 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5256,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2332 45),Z6252,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3410,Z7130,Z3410,Z3410⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3491,Z7168,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4458 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5307 u60 60) u120 120) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2421 109),(R (R (R Z6318 u16 16) u40 40) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z189 u72 72),Z3718,(R (R Z7408 u16 16) u80 80),(R Z189 u72 72)⟩,⟨(R u88 Z1125 88),Z4666,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1869,(R Z5577 u120 120),Z1869,Z1869⟩,⟨(R u49 Z2576 49),(R Z6568 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z472,Z3946,(R (R (R Z7485 u16 16) u64 64) u80 80),Z472⟩,⟨Z1355,Z5003,Z1355,Z1355⟩,⟨Z2152,(R (R Z5744 u60 60) u124 124),Z2152,Z2152⟩,⟨(R u39 Z2793 39),Z6799,(R u39 Z2793 39),(R u39 Z2793 39)⟩⟩,⟨⟨Z573,Z4219,(R Z7762 u64 64),Z573⟩,⟨(R u93 Z1496 93),Z5141,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2253,(R (R Z6044 u16 16) u80 80),Z2253,Z2253⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z6944 u16 16) u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3564,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u1 Z42 1)⟩,⟨Z953,Z4519,Z953,Z953⟩,⟨Z1763,Z5447,Z1763,Z1763⟩,⟨(R Z2483 u80 80),(R (R Z6341 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u8 Z263 8),Z3760,(R (R Z7437 u16 16) u80 80),(R u8 Z263 8)⟩,⟨(R u88 Z1177 88),(R Z4716 u120 120),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R Z1948 u40 40),(R (R Z5614 u60 60) u124 124),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2615 113),Z6630,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z500,Z4086,(R Z7609 u40 40),Z500⟩,⟨Z1400,(R (R Z5044 u60 60) u124 124),Z1400,Z1400⟩,⟨Z2179,Z5800,Z2179,Z2179⟩,⟨(R u49 Z2895 49),Z6845,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z601,Z4319,(R Z7781 u64 64),Z601⟩,⟨(R u93 Z1528 93),(R Z5179 u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2286,Z6136,Z2286,Z2286⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),Z7057,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3618,(R (R Z7297 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R u88 (R u84 Z1020 84) 88),Z4556,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1822,Z5488,Z1822,Z1822⟩,⟨(R u113 Z2513 113),(R Z6398 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3823,(R (R (R Z7453 u16 16) u40 40) u80 80),(R u8 Z308 8)⟩,⟨(R u29 Z1261 29),Z4928,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1971,Z5658,Z1971,Z1971⟩,⟨(R u113 Z2713 113),Z6696,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z525,Z4138,Z7699,Z525⟩,⟨(R (R Z1438 u20 20) u60 60),(R Z5069 u120 120),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R Z2210 u47 47),(R (R (R Z5857 u60 60) u120 120) u124 124),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z2968 u60 60),Z6863,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4362,(R Z7806 u40 40),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5223,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2319 109),(R Z6204 u40 40),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3337,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3671,(R Z7370 u40 40),(R u65 Z129 65)⟩,⟨(R u93 Z1076 93),Z4604,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1852,Z5533,Z1852,Z1852⟩,⟨(R u49 Z2529 49),Z6512,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),Z3866,(R (R Z7469 u16 16) u80 80),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40)⟩,⟨Z1327,Z4968,Z1327,Z1327⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5715,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2757,Z6772,Z2757,Z2757⟩⟩,⟨⟨Z551,(R (R Z4178 u60 60) u124 124),Z7739,Z551⟩,⟨(R u29 Z1473 29),(R Z5111 u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2233,Z5980,Z2233,Z2233⟩,⟨(R u63 Z3012 63),(R (R Z6902 u16 16) u80 80),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z724,Z4422,(R Z7841 u64 64),Z724⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5264 u120 120),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2336 45),Z6276,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3434,(R Z7137 u40 40),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3455,(R Z7147 u40 40),(R u1 Z7 1)⟩,⟨Z767,Z4430,Z767,Z767⟩,⟨(R u88 Z1647 88),(R Z5281 u120 120),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u109 Z2357 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u8 Z152 8),Z3679,Z7383,(R u8 Z152 8)⟩,⟨Z1091,(R (R Z4612 u60 60) u124 124),Z1091,Z1091⟩,⟨Z1857,Z5540,Z1857,Z1857⟩,⟨(R u113 Z2550 113),Z6534,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3876,(R (R Z7474 u16 16) u80 80),(R u65 Z434 65)⟩,⟨Z1337,Z4980,Z1337,Z1337⟩,⟨(R u45 Z2095 45),(R (R Z5722 u60 60) u124 124),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2777,(R (R Z6782 u16 16) u80 80),Z2777,Z2777⟩⟩,⟨⟨Z558,Z4194,(R Z7744 u40 40),Z558⟩,⟨(R u93 Z1485 93),Z5120,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2238,(R Z6000 u40 40),Z2238,Z2238⟩,⟨Z3045,(R (R Z6932 u16 16) u80 80),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3500,(R Z7187 u64 64),(R u65 Z30 65)⟩,⟨(R Z905 u20 20),Z4470,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1737,(R (R Z5428 u60 60) u124 124),Z1737,Z1737⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z6325 u16 16) u80 80),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z226 65),Z3725,(R (R (R Z7415 u16 16) u40 40) u80 80),(R u65 Z226 65)⟩,⟨(R u88 Z1137 88),(R (R Z4684 u60 60) u124 124),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u109 Z1906 109),Z5587,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2588 49),Z6584,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z478,Z4055,(R Z7538 u64 64),Z478⟩,⟨Z1360,(R (R Z5009 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2160,(R (R Z5771 u60 60) u124 124),Z2160,Z2160⟩,⟨(R u63 (R u39 Z2807 39) 63),Z6811,(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨Z581,(R Z4238 u120 120),(R Z7769 u40 40),Z581⟩,⟨(R u29 Z1501 29),Z5146,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2266 u60 60),Z6076,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3199,(R Z7009 u40 40),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3581,(R Z7266 u40 40),(R u65 Z63 65)⟩,⟨(R Z960 u20 20),Z4536,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1799,Z5455,Z1799,Z1799⟩,⟨(R u49 Z2490 49),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z290,Z3765,(R (R Z7442 u16 16) u80 80),Z290⟩,⟨(R u88 Z1183 88),Z4909,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1954,(R (R Z5635 u60 60) u124 124),Z1954,Z1954⟩,⟨(R (R Z2650 u20 20) u60 60),Z6648,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z505,(R Z4106 u120 120),Z7618,Z505⟩,⟨Z1408,(R (R (R Z5051 u60 60) u120 120) u124 124),Z1408,Z1408⟩,⟨Z2185,Z5809,Z2185,Z2185⟩,⟨(R u113 Z2933 113),Z6852,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z612 u80 80),Z4334,(R Z7795 u64 64),(R Z612 u80 80)⟩,⟨(R u93 Z1533 93),(R Z5188 u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2293 u124 124),Z6154,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R (R Z3316 u120 120) u124 124),(R (R Z7069 u16 16) u80 80),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3637,(R (R Z7302 u16 16) u80 80),(R u1 Z102 1)⟩,⟨(R u88 (R u84 Z1028 84) 88),(R (R Z4578 u60 60) u124 124),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1833,(R (R Z5500 u60 60) u124 124),Z1833,Z1833⟩,⟨(R u113 Z2518 113),(R Z6420 u40 40),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z343,Z3832,(R (R Z7458 u16 16) u80 80),Z343⟩,⟨(R u93 Z1293 93),Z4935,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1990 39),(R (R Z5669 u60 60) u124 124),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2736,(R (R Z6733 u16 16) u80 80),Z2736,Z2736⟩⟩,⟨⟨Z537,Z4152,(R Z7708 u40 40),Z537⟩,⟨(R u84 Z1444 84),Z5090,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2218,(R (R (R Z5869 u60 60) u120 120) u124 124),Z2218,Z2218⟩,⟨Z2990,(R Z6868 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R Z693 u16 16),Z4378,(R (R Z7814 u40 40) u64 64),(R Z693 u16 16)⟩,⟨(R u93 Z1581 93),Z5241,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2324 109),Z6224,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3357,Z7105,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3462,Z7152,(R u1 Z18 1)⟩,⟨(R Z773 u80 80),Z4442,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5295 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2361 109),(R (R Z6308 u16 16) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3688,(R (R Z7401 u16 16) u80 80),(R u84 Z175 84)⟩,⟨Z1114,Z4655,Z1114,Z1114⟩,⟨Z1861,Z5552,Z1861,Z1861⟩,⟨(R u113 Z2554 113),Z6544,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3880,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z447 65)⟩,⟨Z1346,Z4989,Z1346,Z1346⟩,⟨(R u109 Z2121 109),(R Z5734 u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2782 u120 120),(R (R Z6786 u16 16) u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z562,Z4206,Z7748,Z562⟩,⟨(R u93 Z1489 93),Z5127,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2242,Z6016,Z2242,Z2242⟩,⟨(R Z3049 u124 124),(R (R Z6937 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z3528,(R (R (R Z7194 u16 16) u40 40) u80 80),Z35⟩,⟨(R u84 Z920 84),(R (R Z4502 u60 60) u124 124),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1753,Z5436,Z1753,Z1753⟩,⟨Z2467,(R (R Z6332 u16 16) u80 80),Z2467,Z2467⟩⟩,⟨⟨(R u65 Z239 65),Z3737,(R (R Z7419 u16 16) u80 80),(R u65 Z239 65)⟩,⟨Z1165,(R (R Z4699 u60 60) u124 124),Z1165,Z1165⟩,⟨Z1930,Z5599,Z1930,Z1930⟩,⟨(R u113 Z2602 113),(R Z6600 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z489,Z4074,(R Z7580 u40 40),Z489⟩,⟨Z1369,Z5023,Z1369,Z1369⟩,⟨Z2165,(R (R Z5780 u60 60) u124 124),Z2165,Z2165⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6832,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4243 u60 60) u124 124),(R Z7773 u40 40),(R Z590 u16 16)⟩,⟨(R u29 Z1505 29),(R Z5161 u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2272,Z6096,Z2272,Z2272⟩,⟨Z3208,Z7020,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3595,(R Z7277 u64 64),(R u65 Z67 65)⟩,⟨(R u84 Z969 84),(R (R Z4542 u60 60) u124 124),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1813 u103 103),(R (R Z5461 u60 60) u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2506 113),Z6366,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3774,(R (R Z7446 u16 16) u80 80),(R Z294 u72 72)⟩,⟨Z1200,Z4916,Z1200,Z1200⟩,⟨Z1962,(R (R Z5644 u60 60) u124 124),Z1962,Z1962⟩,⟨(R (R Z2654 u20 20) u60 60),Z6664,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z509,Z4114,Z7688,Z509⟩,⟨Z1412,Z5060,Z1412,Z1412⟩,⟨Z2189,(R (R Z5840 u60 60) u124 124),Z2189,Z2189⟩,⟨Z2946,(R Z6856 u40 40),Z2946,Z2946⟩⟩,⟨⟨(R Z616 u80 80),Z4344,(R Z7799 u40 40),(R Z616 u80 80)⟩,⟨Z1553,Z5212,Z1553,Z1553⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6172,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3325,(R (R (R Z7074 u16 16) u40 40) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3644,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u65 Z116 65)⟩,⟨(R u88 (R u84 Z1033 84) 88),Z4583,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1845,Z5516,Z1845,Z1845⟩,⟨Z2522,Z6436,Z2522,Z2522⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3848,(R (R (R Z7462 u16 16) u40 40) u80 80),(R (R Z350 u72 72) u103 103)⟩,⟨Z1315,Z4957,Z1315,Z1315⟩,⟨(R (R (R u39 Z1999 39) u40 40) u47 47),(R (R Z5695 u60 60) u124 124),(R (R (R u39 Z1999 39) u40 40) u47 47),(R (R (R u39 Z1999 39) u40 40) u47 47)⟩,⟨Z2747,(R Z6756 u40 40),Z2747,Z2747⟩⟩,⟨⟨Z543,Z4162,Z7712,Z543⟩,⟨Z1451,Z5097,Z1451,Z1451⟩,⟨Z2223,Z5960,Z2223,Z2223⟩,⟨(R Z2994 u124 124),Z6875,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z714,(R Z4406 u120 120),Z7821,Z714⟩,⟨(R u93 Z1593 93),Z5253,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2329,(R (R Z6236 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3394,(R Z7127 u64 64),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3467,Z7159,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4452,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5303 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2365 109),(R (R Z6313 u16 16) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z182,Z3712,(R (R Z7405 u16 16) u80 80),Z182⟩,⟨(R Z1119 u24 24),(R (R Z4662 u60 60) u124 124),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1866,(R (R Z5569 u60 60) u124 124),Z1866,Z1866⟩,⟨(R u113 Z2558 113),Z6556,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z465,Z3884,(R (R (R Z7482 u16 16) u64 64) u80 80),Z465⟩,⟨Z1352,(R (R Z4999 u60 60) u124 124),Z1352,Z1352⟩,⟨Z2145,(R Z5739 u120 120),Z2145,Z2145⟩,⟨(R Z2786 u120 120),(R (R Z6790 u16 16) u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z567,Z4215,Z7754,Z567⟩,⟨(R u93 Z1493 93),(R (R Z5135 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2247,Z6032,Z2247,Z2247⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6941 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3542,(R (R Z7198 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z926,Z4514,Z926,Z926⟩,⟨Z1760,(R (R Z5440 u60 60) u124 124),Z1760,Z1760⟩,⟨Z2475,(R (R Z6337 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨(R u8 Z259 8),Z3756,(R (R Z7434 u16 16) u80 80),(R u8 Z259 8)⟩,⟨(R Z1172 u24 24),(R (R (R Z4711 u60 60) u120 120) u124 124),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z1945 u40 40),(R (R Z5605 u60 60) u124 124),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2612 113),(R Z6616 u40 40),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z497,Z4080,(R Z7605 u40 40),Z497⟩,⟨Z1389,Z5027,Z1389,Z1389⟩,⟨Z2176,Z5796,Z2176,Z2176⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),Z6841,(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z595,Z4314,Z7778,Z595⟩,⟨(R u29 Z1509 29),(R Z5174 u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2279,Z6116,Z2279,Z2279⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),Z7049,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3615,(R (R Z7293 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z980,Z4547,Z980,Z980⟩,⟨Z1818,Z5476,Z1818,Z1818⟩,⟨(R u113 Z2510 113),Z6388,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3799,(R (R Z7450 u16 16) u80 80),(R Z299 u72 72)⟩,⟨(R u88 (R u84 Z1238 84) 88),Z4922,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z1967,Z5653,Z1967,Z1967⟩,⟨(R u49 Z2682 49),Z6676,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z518,Z4130,(R Z7696 u64 64),Z518⟩,⟨Z1419,Z5066,Z1419,Z1419⟩,⟨Z2203,(R Z5848 u120 120),Z2203,Z2203⟩,⟨Z2963,(R Z6860 u40 40),Z2963,Z2963⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4358 u60 60) u124 124),(R Z7803 u40 40),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5218 u120 120),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2316 109),Z6184,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3331,(R (R Z7078 u16 16) u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3652,(R Z7354 u40 40),(R u65 Z126 65)⟩,⟨Z1042,Z4596,Z1042,Z1042⟩,⟨Z1849,Z5527,Z1849,Z1849⟩,⟨(R u49 Z2526 49),Z6500,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z3855,(R (R (R Z7466 u16 16) u40 40) u80 80),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1322,(R Z4962 u120 120),Z1322,Z1322⟩,⟨Z2067,(R (R (R Z5702 u60 60) u120 120) u124 124),Z2067,Z2067⟩,⟨Z2752,Z6766,Z2752,Z2752⟩⟩,⟨⟨Z547,(R Z4174 u120 120),Z7734,Z547⟩,⟨(R u29 Z1468 29),Z5103,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2230,(R (R Z5970 u16 16) u80 80),Z2230,Z2230⟩,⟨(R Z2998 u124 124),(R Z6883 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4412 u60 60) u124 124),(R Z7831 u64 64),(R Z720 u80 80)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5259,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2333 45),Z6256,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3417,Z7131,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3493,(R Z7169 u64 64),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4459 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1712,(R Z5308 u120 120),Z1712,Z1712⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R (R Z6320 u16 16) u40 40) u80 80),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩⟩,⟨⟨Z194,Z3719,(R (R Z7409 u16 16) u80 80),Z194⟩,⟨(R u88 Z1133 88),Z4667,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1870,(R (R Z5578 u60 60) u124 124),Z1870,Z1870⟩,⟨(R u49 Z2577 49),Z6574,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z474,(R (R Z3962 u60 60) u124 124),(R (R Z7486 u16 16) u80 80),Z474⟩,⟨Z1356,Z5005,Z1356,Z1356⟩,⟨Z2156,(R (R (R Z5747 u60 60) u120 120) u124 124),Z2156,Z2156⟩,⟨(R u63 (R u39 Z2795 39) 63),Z6801,(R u63 (R u39 Z2795 39) 63),(R u63 (R u39 Z2795 39) 63)⟩⟩,⟨⟨Z574,Z4220,Z7764,Z574⟩,⟨(R u93 Z1497 93),Z5142,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2255,Z6052,Z2255,Z2255⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3566,(R Z7249 u40 40),(R u1 Z43 1)⟩,⟨Z954,Z4520,Z954,Z954⟩,⟨Z1765,Z5449,Z1765,Z1765⟩,⟨(R Z2484 u80 80),(R (R Z6342 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z267,Z3761,(R (R Z7438 u16 16) u80 80),Z267⟩,⟨(R u88 Z1178 88),(R (R Z4722 u60 60) u124 124),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1949,(R Z5621 u120 120),Z1949,Z1949⟩,⟨(R u113 Z2616 113),Z6632,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z501,Z4087,(R Z7610 u40 40),Z501⟩,⟨Z1401,Z5045,Z1401,Z1401⟩,⟨Z2180,(R Z5803 u120 120),Z2180,Z2180⟩,⟨(R Z2916 u61 61),(R Z6847 u64 64),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z605,Z4322,Z7785,Z605⟩,⟨(R u93 Z1529 93),(R (R Z5180 u60 60) u124 124),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2289 u124 124),(R Z6140 u40 40),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R Z7060 u40 40),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,(R (R Z7298 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1021 84) 88),Z4563,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1826,(R (R Z5491 u60 60) u124 124),Z1826,Z1826⟩,⟨(R u113 Z2514 113),(R Z6400 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z3826,(R (R Z7454 u16 16) u80 80),(R u39 (R u8 Z309 8) 39)⟩,⟨(R u93 Z1281 93),Z4931,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1972,(R Z5659 u120 120),Z1972,Z1972⟩,⟨(R u113 Z2714 113),(R Z6700 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z530,Z4142,(R Z7704 u64 64),Z530⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5070 u60 60) u124 124),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R Z2211 u47 47),(R (R Z5860 u60 60) u124 124),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R Z2970 u60 60),Z6864,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4363,(R (R Z7807 u40 40) u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1567 29),Z5229,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2320 109),Z6208,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3339,Z7091,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3672,(R Z7372 u40 40),(R u65 Z130 65)⟩,⟨(R u93 Z1077 93),(R Z4607 u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1853,Z5535,Z1853,Z1853⟩,⟨(R u49 Z2530 49),Z6516,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),Z3868,(R (R Z7470 u16 16) u80 80),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40)⟩,⟨Z1328,Z4970,Z1328,Z1328⟩,⟨(R (R Z2082 u72 72) u120 120),Z5718,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2759,Z6774,Z2759,Z2759⟩⟩,⟨⟨Z554,(R (R Z4179 u60 60) u124 124),(R Z7740 u64 64),Z554⟩,⟨(R u29 Z1474 29),(R (R Z5112 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2234,Z5988,Z2234,Z2234⟩,⟨(R u63 Z3016 63),Z6907,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4425,(R Z7842 u64 64),(R (R Z746 u16 16) u47 47)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5265 u60 60) u124 124),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2337 45),Z6280,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3437,Z7138,Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3456,(R Z7148 u40 40),(R u1 Z9 1)⟩,⟨Z768,Z4431,Z768,Z768⟩,⟨(R u88 Z1650 88),(R (R Z5282 u60 60) u124 124),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u109 Z2358 109),(R (R Z6296 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u8 Z154 8),Z3680,(R Z7394 u64 64),(R u8 Z154 8)⟩,⟨Z1095,Z4615,Z1095,Z1095⟩,⟨Z1858,Z5545,Z1858,Z1858⟩,⟨(R u113 Z2551 113),Z6536,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3877,(R (R Z7475 u16 16) u80 80),(R u65 Z440 65)⟩,⟨Z1341,Z4982,Z1341,Z1341⟩,⟨(R u109 Z2110 109),Z5723,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2778,(R (R Z6783 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨Z559,Z4198,(R Z7745 u40 40),Z559⟩,⟨(R u93 Z1486 93),(R Z5123 u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2239,Z6004,Z2239,Z2239⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z6933 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3503,(R (R Z7191 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z906 u20 20),Z4474,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1749,Z5431,Z1749,Z1749⟩,⟨(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R (R Z6326 u16 16) u80 80),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z227 65),Z3729,(R (R Z7416 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z1140,Z4687,Z1140,Z1140⟩,⟨(R u109 Z1917 109),Z5588,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2589 49),Z6588,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z483,Z4062,(R Z7551 u64 64),Z483⟩,⟨Z1362,Z5010,Z1362,Z1362⟩,⟨Z2161,(R Z5775 u120 120),Z2161,Z2161⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6813,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z585,(R Z4239 u120 120),(R Z7770 u40 40),Z585⟩,⟨(R u29 Z1502 29),(R (R Z5154 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2267 u60 60),Z6080,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3205,(R Z7011 u40 40),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3582,(R Z7267 u40 40),(R u65 Z64 65)⟩,⟨Z962,(R Z4538 u120 120),Z962,Z962⟩,⟨Z1800,Z5457,Z1800,Z1800⟩,⟨(R u49 Z2492 49),Z6352,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z291,Z3767,(R (R (R Z7443 u16 16) u64 64) u80 80),Z291⟩,⟨(R u88 Z1184 88),Z4910,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1956,Z5636,Z1956,Z1956⟩,⟨(R Z2651 u20 20),(R Z6650 u64 64),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z506,(R (R Z4110 u60 60) u124 124),(R Z7622 u64 64),Z506⟩,⟨Z1409,(R Z5052 u120 120),Z1409,Z1409⟩,⟨Z2186,(R (R (R Z5811 u60 60) u120 120) u124 124),Z2186,Z2186⟩,⟨(R u113 Z2934 113),Z6853,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z613 u80 80),Z4336,(R Z7796 u64 64),(R Z613 u80 80)⟩,⟨(R u93 Z1534 93),(R (R Z5190 u60 60) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2294 u124 124),Z6156,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3318,(R (R Z7071 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3639,(R (R Z7303 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R u84 Z1030 84),(R (R Z4579 u60 60) u124 124),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1834,Z5501,Z1834,Z1834⟩,⟨(R u113 Z2519 113),Z6424,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3837,(R (R Z7459 u16 16) u80 80),(R Z347 u72 72)⟩,⟨Z1304,Z4953,Z1304,Z1304⟩,⟨(R u39 Z1993 39),(R (R Z5677 u60 60) u124 124),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2738,Z6744,Z2738,Z2738⟩⟩,⟨⟨Z539,Z4154,(R Z7709 u40 40),Z539⟩,⟨Z1445,Z5091,Z1445,Z1445⟩,⟨Z2219,Z5874,Z2219,Z2219⟩,⟨Z2991,Z6869,Z2991,Z2991⟩⟩,⟨⟨(R Z694 u16 16),Z4386,(R (R Z7816 u40 40) u64 64),(R Z694 u16 16)⟩,⟨(R u93 Z1582 93),Z5242,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2325 109),Z6228,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3359,(R Z7120 u40 40),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3463,Z7153,(R u65 Z19 65)⟩,⟨(R Z774 u80 80),Z4443,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5296,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2362 109),(R (R Z6309 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z176,Z3707,(R (R Z7402 u16 16) u80 80),Z176⟩,⟨(R Z1116 u24 24),Z4656,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1862,Z5554,Z1862,Z1862⟩,⟨(R u113 Z2555 113),Z6546,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3881,(R (R Z7479 u16 16) u80 80),(R u65 Z452 65)⟩,⟨Z1347,Z4991,Z1347,Z1347⟩,⟨(R u109 Z2122 109),(R (R Z5735 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2783 u120 120),(R (R Z6787 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z563,Z4207,Z7751,Z563⟩,⟨(R u93 Z1490 93),Z5129,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2243,Z6020,Z2243,Z2243⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R (R Z6938 u16 16) u40 40) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3531,(R (R Z7195 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u84 Z922 84),(R (R Z4503 u60 60) u124 124),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1755,Z5437,Z1755,Z1755⟩,⟨Z2469,(R (R Z6333 u16 16) u80 80),Z2469,Z2469⟩⟩,⟨⟨Z244,Z3738,(R (R Z7420 u16 16) u80 80),Z244⟩,⟨Z1167,(R (R Z4700 u60 60) u124 124),Z1167,Z1167⟩,⟨Z1931,Z5601,Z1931,Z1931⟩,⟨(R u113 Z2603 113),(R Z6602 u40 40),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z491,Z4075,(R Z7589 u40 40),Z491⟩,⟨Z1370,Z5024,Z1370,Z1370⟩,⟨Z2170,(R (R (R Z5783 u60 60) u120 120) u124 124),Z2170,Z2170⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z6838 u64 64),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4244 u60 60) u124 124),(R Z7774 u40 40),(R Z591 u16 16)⟩,⟨(R u29 Z1506 29),(R (R Z5162 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2273,Z6104,Z2273,Z2273⟩,⟨Z3209,(R Z7021 u64 64),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3596,Z7278,(R u65 Z68 65)⟩,⟨(R u84 Z970 84),(R (R Z4543 u60 60) u124 124),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1814 u103 103),Z5462,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2507 113),Z6368,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3793,(R (R Z7447 u16 16) u80 80),(R Z295 u72 72)⟩,⟨(R u88 (R u84 Z1228 84) 88),(R Z4917 u120 120),(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z1963,(R (R (R Z5647 u60 60) u120 120) u124 124),Z1963,Z1963⟩,⟨(R u84 Z2664 84),Z6668,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z510,Z4115,(R Z7689 u40 40),Z510⟩,⟨Z1413,Z5061,Z1413,Z1413⟩,⟨Z2197,(R Z5843 u120 120),Z2197,Z2197⟩,⟨Z2952,(R Z6857 u40 40),Z2952,Z2952⟩⟩,⟨⟨(R Z617 u80 80),Z4350,(R Z7800 u40 40),(R Z617 u80 80)⟩,⟨(R u29 Z1554 29),Z5213,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2313 109),(R (R Z6173 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3326,(R (R Z7075 u16 16) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3647,Z7323,(R u65 Z117 65)⟩,⟨(R u88 (R u84 Z1034 84) 88),Z4584,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1846,(R Z5517 u120 120),Z1846,Z1846⟩,⟨(R u49 Z2523 49),Z6440,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3849,(R (R (R Z7463 u16 16) u40 40) u80 80),(R (R Z351 u72 72) u103 103)⟩,⟨Z1316,Z4959,Z1316,Z1316⟩,⟨(R (R u39 Z2000 39) u40 40),Z5696,(R (R u39 Z2000 39) u40 40),(R (R u39 Z2000 39) u40 40)⟩,⟨Z2748,Z6759,Z2748,Z2748⟩⟩,⟨⟨Z544,Z4163,(R Z7726 u64 64),Z544⟩,⟨(R u84 Z1453 84),(R Z5098 u120 120),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2224,Z5964,Z2224,Z2224⟩,⟨(R Z2995 u124 124),(R Z6877 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z715,(R Z4408 u120 120),(R Z7822 u64 64),Z715⟩,⟨(R Z1604 u127 127),(R Z5254 u120 120),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u45 Z2330 45),Z6240,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3395,Z7128,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3488,Z7164,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4454 u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5304 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2409 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3715,(R (R Z7406 u16 16) u80 80),(R u84 Z183 84)⟩,⟨(R Z1121 u24 24),(R (R Z4663 u60 60) u124 124),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1867,(R Z5573 u120 120),Z1867,Z1867⟩,⟨Z2574,Z6560,Z2574,Z2574⟩⟩,⟨⟨Z466,Z3885,(R (R Z7483 u16 16) u80 80),Z466⟩,⟨Z1353,Z5000,Z1353,Z1353⟩,⟨Z2150,(R (R Z5740 u60 60) u124 124),Z2150,Z2150⟩,⟨Z2787,(R (R Z6791 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z568,Z4216,Z7757,Z568⟩,⟨(R u93 Z1494 93),Z5136,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2249,Z6036,Z2249,Z2249⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6942 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3543,(R (R Z7199 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z934,Z4515,Z934,Z934⟩,⟨Z1761,Z5441,Z1761,Z1761⟩,⟨Z2478,(R (R Z6338 u16 16) u80 80),Z2478,Z2478⟩⟩,⟨⟨(R u8 Z261 8),Z3758,(R (R Z7435 u16 16) u80 80),(R u8 Z261 8)⟩,⟨(R Z1173 u24 24),(R (R (R Z4712 u60 60) u120 120) u124 124),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z1946 u40 40),Z5606,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2613 113),(R Z6620 u40 40),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z498,Z4082,(R Z7607 u40 40),Z498⟩,⟨Z1394,(R (R Z5039 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2177,Z5797,Z2177,Z2177⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),Z6842,(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z599,Z4316,Z7779,Z599⟩,⟨(R u29 Z1510 29),(R (R Z5175 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2281,Z6120,Z2281,Z2281⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R (R Z7053 u16 16) u80 80),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩⟩,⟨⟨⟨Z88,Z3616,(R (R Z7294 u16 16) u80 80),Z88⟩,⟨Z988,Z4548,Z988,Z988⟩,⟨Z1820,(R (R Z5478 u60 60) u124 124),Z1820,Z1820⟩,⟨(R u113 Z2511 113),Z6392,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z300,Z3800,(R (R Z7451 u16 16) u80 80),Z300⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),Z4923,(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨Z1968,Z5654,Z1968,Z1968⟩,⟨(R u49 Z2687 49),Z6680,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z519,Z4134,(R Z7697 u40 40),Z519⟩,⟨Z1425,Z5067,Z1425,Z1425⟩,⟨Z2205,(R (R Z5850 u60 60) u124 124),Z2205,Z2205⟩,⟨Z2964,(R Z6861 u40 40),Z2964,Z2964⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4359 u60 60) u124 124),(R Z7804 u40 40),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1564 29),(R (R Z5219 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2317 109),Z6192,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3333,(R (R Z7079 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3653,(R Z7362 u40 40),(R u65 Z127 65)⟩,⟨(R u29 Z1044 29),Z4602,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1850,(R (R Z5529 u60 60) u124 124),Z1850,Z1850⟩,⟨(R u49 Z2527 49),(R Z6504 u40 40),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z3857,(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1323,(R (R Z4963 u60 60) u124 124),Z1323,Z1323⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R Z5705 u60 60) u124 124),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2753,Z6770,Z2753,Z2753⟩⟩,⟨⟨Z548,(R Z4175 u120 120),Z7735,Z548⟩,⟨(R u29 Z1470 29),Z5104,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2231,(R (R Z5972 u16 16) u80 80),Z2231,Z2231⟩,⟨Z2999,(R (R Z6886 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z721 u80 80),Z4415,(R Z7832 u64 64),(R Z721 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5261,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2334 45),Z6260,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3422,Z7133,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3495,(R Z7171 u64 64),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4460 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1723,(R (R Z5310 u60 60) u124 124),Z1723,Z1723⟩,⟨Z2435,(R (R Z6321 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R u1 Z195 1),Z3721,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u1 Z195 1)⟩,⟨(R u88 Z1134 88),(R Z4680 u120 120),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1871,Z5579,Z1871,Z1871⟩,⟨(R u49 Z2578 49),Z6576,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z475,(R (R Z3963 u60 60) u124 124),(R (R (R Z7487 u16 16) u64 64) u80 80),Z475⟩,⟨Z1357,Z5006,Z1357,Z1357⟩,⟨Z2157,(R Z5748 u120 120),Z2157,Z2157⟩,⟨(R u63 Z2796 63),(R Z6805 u64 64),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z575,Z4227,(R Z7765 u64 64),Z575⟩,⟨(R u93 Z1498 93),Z5143,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2257,Z6060,Z2257,Z2257⟩,⟨Z3195,(R Z6958 u64 64),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3570,(R Z7257 u40 40),(R u1 Z44 1)⟩,⟨(R Z957 u20 20),Z4527,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u39 Z1770 39),(R Z5450 u120 120),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R Z2485 u80 80),(R (R Z6344 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z281,Z3762,(R (R Z7439 u16 16) u80 80),Z281⟩,⟨(R u88 Z1179 88),(R (R Z4723 u60 60) u124 124),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R Z1950 u40 40),(R (R Z5622 u60 60) u124 124),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2617 113),Z6636,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z502,Z4094,(R (R Z7611 u40 40) u64 64),Z502⟩,⟨Z1404,(R Z5047 u120 120),Z1404,Z1404⟩,⟨Z2182,(R (R Z5804 u60 60) u124 124),Z2182,Z2182⟩,⟨(R u113 Z2921 113),(R Z6848 u40 40),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z606,Z4326,(R Z7786 u64 64),Z606⟩,⟨(R u93 Z1530 93),(R Z5183 u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2290,Z6144,Z2290,Z2290⟩,⟨(R (R Z3313 u124 124) u127 127),Z7064,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,(R (R (R Z7299 u16 16) u40 40) u80 80),(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1022 84) 88),Z4566,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1827,(R Z5495 u120 120),Z1827,Z1827⟩,⟨(R u113 Z2515 113),Z6408,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z3827,(R (R Z7455 u16 16) u80 80),(R u39 (R u8 Z310 8) 39)⟩,⟨(R u93 Z1286 93),Z4932,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1974,(R (R Z5660 u60 60) u124 124),Z1974,Z1974⟩,⟨(R u113 Z2726 113),Z6704,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z531,Z4146,(R Z7705 u40 40),Z531⟩,⟨Z1440,Z5071,Z1440,Z1440⟩,⟨(R Z2212 u47 47),(R (R (R Z5863 u60 60) u120 120) u124 124),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z2978,Z6865,Z2978,Z2978⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4364,(R Z7808 u40 40),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5230,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2321 109),Z6212,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3341,(R Z7094 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z141,Z3674,(R (R Z7376 u40 40) u64 64),Z141⟩,⟨(R u93 Z1082 93),(R Z4608 u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1854,Z5537,Z1854,Z1854⟩,⟨(R u49 Z2531 49),Z6520,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z406,Z3873,(R (R Z7471 u16 16) u80 80),Z406⟩,⟨Z1330,(R Z4975 u120 120),Z1330,Z1330⟩,⟨Z2083,Z5719,Z2083,Z2083⟩,⟨Z2768,(R Z6778 u64 64),Z2768,Z2768⟩⟩,⟨⟨Z555,(R (R Z4180 u60 60) u124 124),(R Z7741 u40 40),Z555⟩,⟨(R u29 Z1475 29),Z5113,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2235,Z5992,Z2235,Z2235⟩,⟨(R u63 Z3018 63),Z6923,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4426,(R Z7845 u64 64),(R (R Z747 u16 16) u47 47)⟩,⟨(R u88 Z1637 88),Z5266,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u45 Z2338 45),Z6284,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3451,Z7139,Z3451,Z3451⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37001 ok37001)
