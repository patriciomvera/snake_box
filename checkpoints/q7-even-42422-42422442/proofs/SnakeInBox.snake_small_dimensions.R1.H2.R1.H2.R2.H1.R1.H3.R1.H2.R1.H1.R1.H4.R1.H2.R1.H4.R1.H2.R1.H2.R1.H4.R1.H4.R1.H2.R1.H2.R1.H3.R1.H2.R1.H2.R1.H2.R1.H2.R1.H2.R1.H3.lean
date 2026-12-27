import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s10396 : Store4 := (node (node (node (node (node (lf 141841429446666) (lf 8389501005) (lf 1144030862041055262) (lf 141841429446666)) (node (lf 1368103) (lf 3449251) (lf 109959216431158) (lf 1368103)) (node (lf 127557309112516) (lf 13086556176) (lf 127557309112516) (lf 127557309112516)) (node (lf 1827027) (lf 963864884028997648) (lf 1827027) (lf 1827027))) (node (node (lf 13355835527) (lf 140203773485231) (lf 139646433230888) (lf 13355835527)) (node (lf 129753983303844) (lf 3490079) (lf 117655798022230) (lf 129753983303844)) (node (lf 8707854107422429315212) (lf 117653516083230) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 6510338135) (lf 1135017065582231568) (lf 6510338135) (lf 6510338135))) (node (node (lf 112159649513604) (lf 139104664576213) (lf 7896125292435443646508) (lf 112159649513604)) (node (lf 1458346) (lf 3490139) (lf 127552879132686) (lf 1458346)) (node (lf 6510223433) (lf 109964249792584) (lf 6510223433) (lf 6510223433)) (node (lf 1892547) (lf 139646433230864) (lf 1892547) (lf 1892547))) (node (node (lf 5435957261) (lf 16980541676) (lf 1135002771930906670) (lf 5435957261)) (node (lf 1614019) (lf 3375485) (lf 1704016) (lf 1614019)) (node (lf 1098999269653364932) (lf 109955994861584) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577847527) (lf 963865983540641822) (lf 16577847527) (lf 16577847527)))) (node (node (node (lf 1597573) (lf 139104127639725) (lf 8053850142) (lf 1597573)) (node (lf 1035923583015338118) (lf 3293449) (lf 139646433230902) (lf 1035923583015338118)) (node (lf 1679437) (lf 112163272884240) (lf 1679437) (lf 1679437)) (node (lf 6510321749) (lf 963865983540641808) (lf 6510321749) (lf 6510321749))) (node (node (lf 1006739467) (lf 139654017663150) (lf 94564442865708) (lf 1006739467)) (node (lf 96218677297294) (lf 3359031) (lf 139646433427552) (lf 96218677297294)) (node (lf 12322920488879407054862) (lf 138551552344094) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 8523604055) (lf 112158239719440) (lf 8523604055) (lf 8523604055))) (node (node (lf 1171471) (lf 134706416615636) (lf 7896161321232462676012) (lf 1171471)) (node (lf 8389107757) (lf 3408225) (lf 114358739402766) (lf 8389107757)) (node (lf 1712332) (lf 954875284275494988) (lf 1712332) (lf 1712332)) (node (lf 8929278100447367282850) (lf 6442778654) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5838921759) (lf 1720444884563640414) (lf 7896125293534955274286) (lf 5838921759)) (node (lf 11953940561512800755778) (lf 3506557) (lf 7674737355146901635140) (lf 11953940561512800755778)) (node (lf 135254830145734) (lf 6442696720) (lf 135254830145734) (lf 135254830145734)) (node (lf 8121032777) (lf 1144009971319816222) (lf 8121032777) (lf 8121032777)))) (node (node (node (lf 1597575) (lf 1135037413930598604) (lf 139646433427486) (lf 1597575)) (node (lf 1400875) (lf 3375389) (lf 9298122893429356281928) (lf 1400875)) (node (lf 114912724082829) (lf 13087211536) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389369941) (lf 117653515960336) (lf 8389369941) (lf 8389369941))) (node (node (lf 1140957195) (lf 202317388120144) (lf 900814488306368556) (lf 1140957195)) (node (lf 3691421747) (lf 3522875) (lf 1146892) (lf 3691421747)) (node (lf 5436448785) (lf 107213927415852) (lf 5436448785) (lf 5436448785)) (node (lf 17114587351) (lf 1135023662652096528) (lf 17114587351) (lf 17114587351))) (node (node (lf 3154370575) (lf 140204310421719) (lf 963864884700430380) (lf 3154370575)) (node (lf 8523341879) (lf 3309923) (lf 127554355527716) (lf 8523341879)) (node (lf 14430134419) (lf 112158239719491) (lf 14430134419) (lf 14430134419)) (node (lf 16443580645) (lf 900814488306286622) (lf 16443580645) (lf 16443580645))) (node (node (lf 1368227) (lf 14093884494345342271550) (lf 9298122879135705120814) (lf 1368227)) (node (lf 118210990497927) (lf 3408255) (lf 114362497499206) (lf 118210990497927)) (node (lf 6510256201) (lf 3489988624) (lf 6510256201) (lf 6510256201)) (node (lf 108807751456828358694338600) (lf 6442893342) (lf 108807751456828358694338600) (lf 108807751456828358694338600)))) (node (node (node (lf 1597587) (lf 1040495) (lf 6442876968) (lf 1597587)) (node (lf 11068532865973856059404) (lf 3522845) (lf 1144026463994642508) (lf 11068532865973856059404)) (node (lf 8707854109071898132676) (lf 107214061027358) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 14832804045) (lf 6442893328) (lf 14832804045) (lf 14832804045))) (node (node (lf 5167751181) (lf 2007157) (lf 94566053494828) (lf 5167751181)) (node (lf 7986405427) (lf 3457357) (lf 127552744914956) (lf 7986405427)) (node (lf 663569) (lf 138551552344118) (lf 663569) (lf 663569)) (node (lf 1925349) (lf 1135024762163740688) (lf 1925349) (lf 1925349))) (node (node (lf 11678113930) (lf 1693419988264583272) (lf 94566053838892) (lf 11678113930)) (node (lf 1597507) (lf 3457393) (lf 114362363281476) (lf 1597507)) (node (lf 1098999269653364932) (lf 116556286296131) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443547813) (lf 94564442800158) (lf 16443547813) (lf 16443547813))) (node (node (lf 29140078370853) (lf 3260675) (lf 1135024762163740724) (lf 29140078370853)) (node (lf 7047028807) (lf 3539327) (lf 7047028807) (lf 7047028807)) (node (lf 1558297154291384394) (lf 139646432772112) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 16040960235) (lf 1144024264971190302) (lf 16040960235) (lf 16040960235))))) (node (node (node (node (lf 1106053) (lf 8389500973) (lf 117654187327518) (lf 1106053)) (node (lf 126455515504802) (lf 3482023) (lf 112156629106742) (lf 126455515504802)) (node (lf 1663051) (lf 107213926793232) (lf 1663051) (lf 1663051)) (node (lf 1728715) (lf 94566053412880) (lf 1728715) (lf 1728715))) (node (node (lf 13356032135) (lf 140203773452463) (lf 918828887084269612) (lf 13356032135)) (node (lf 129753983303820) (lf 3391789) (lf 1135024762163822678) (lf 129753983303820)) (node (lf 8707854109071898083468) (lf 8053350430) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 794719) (lf 1144024264971190288) (lf 794719) (lf 794719))) (node (node (lf 918828891447050372) (lf 139104664461525) (lf 918828890037256236) (lf 918828891447050372)) (node (lf 499765) (lf 3539291) (lf 130851414065166) (lf 499765)) (node (lf 53331750363153) (lf 109959216431171) (lf 53331750363153) (lf 53331750363153)) (node (lf 1990891) (lf 138546787581968) (lf 1990891) (lf 1990891))) (node (node (lf 1225023080250851340) (lf 16980541660) (lf 963865983540707374) (lf 1225023080250851340)) (node (lf 1630403) (lf 3391869) (lf 1900648) (lf 1630403)) (node (lf 134155184283844) (lf 112155286552592) (lf 134155184283844) (lf 134155184283844)) (node (lf 16040911015) (lf 95663954444318) (lf 16040911015) (lf 16040911015)))) (node (node (node (lf 1138823) (lf 139104127590573) (lf 138546787385374) (lf 1138823)) (node (lf 2751782949) (lf 3408145) (lf 138546787582006) (lf 2751782949)) (node (lf 59928820162573) (lf 116561319460880) (lf 59928820162573) (lf 59928820162573)) (node (lf 6510321741) (lf 95663954444304) (lf 6510321741) (lf 6510321741))) (node (node (lf 9597722763) (lf 139654017630382) (lf 94566053478444) (lf 9597722763)) (node (lf 130853629149350) (lf 3424567) (lf 1144052852273938528) (lf 130853629149350)) (node (lf 12322920488879407022094) (lf 139646432993310) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 1040479) (lf 1135019264605519888) (lf 1040479) (lf 1040479))) (node (node (lf 25840603766799) (lf 2023543) (lf 954857687056285740) (lf 25840603766799)) (node (lf 1024061) (lf 3473761) (lf 127552879132686) (lf 1024061)) (node (lf 1712328) (lf 963882483530252364) (lf 1712328) (lf 1712328)) (node (lf 7315726437) (lf 138546786926622) (lf 7315726437) (lf 7315726437))) (node (node (lf 156136825651212) (lf 1720444884563640382) (lf 918829987938271278) (lf 156136825651212)) (node (lf 117111747322053) (lf 3539325) (lf 8707800059272789360708) (lf 117111747322053)) (node (lf 6510272597) (lf 8053309456) (lf 6510272597) (lf 6510272597)) (node (lf 8121032745) (lf 109955995041822) (lf 8121032745) (lf 8121032745)))) (node (node (node (lf 1204363) (lf 1135037413930598572) (lf 1144052852273938462) (lf 1204363)) (node (lf 11745468587) (lf 3391773) (lf 963882476886474828) (lf 11745468587)) (node (lf 121510062301325) (lf 138551552344080) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389369933) (lf 6442876944) (lf 8389369933) (lf 8389369933))) (node (node (lf 3020038157) (lf 16577896691) (lf 954857684640120876) (lf 3020038157)) (node (lf 133052920774802) (lf 3350935) (lf 107761535320076) (lf 133052920774802)) (node (lf 6510223433) (lf 963865983540641827) (lf 6510223433) (lf 6510223433)) (node (lf 1585320401457348688) (lf 1144030862041055248) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 95667109314694) (lf 140204310323415) (lf 963864886311043116) (lf 95667109314694)) (node (lf 4228243487) (lf 3309929) (lf 1343524) (lf 4228243487)) (node (lf 1744981) (lf 112163273244748) (lf 1744981) (lf 1744981)) (node (lf 15638241445) (lf 918828887084204062) (lf 15638241445) (lf 15638241445))) (node (node (lf 1400995) (lf 17114775790) (lf 95665565466670) (lf 1400995)) (node (lf 1646665) (lf 3441023) (lf 127557308317776) (lf 1646665)) (node (lf 8120967253) (lf 117653515862032) (lf 8120967253) (lf 8120967253)) (node (lf 15638249700) (lf 109957605818398) (lf 15638249700) (lf 15638249700)))) (node (node (node (lf 7158066364012550996100) (lf 8523735087) (lf 6442893352) (lf 7158066364012550996100)) (node (lf 130303739125925) (lf 3359007) (lf 963886874932985940) (lf 130303739125925)) (node (lf 8117504253868195217548) (lf 109955995164702) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980353237) (lf 8053506064) (lf 16980353237) (lf 16980353237))) (node (node (lf 112711552835723) (lf 68727329415221) (lf 900814491527741484) (lf 112711552835723)) (node (lf 11437512784544503578662) (lf 3359055) (lf 90169483231246) (lf 11437512784544503578662)) (node (lf 6510223437) (lf 918844288233209928) (lf 6510223437) (lf 6510223437)) (node (lf 1990885) (lf 1144031961552699408) (lf 1990885) (lf 1990885))) (node (node (lf 11678113926) (lf 2072701) (lf 1135001672419639340) (lf 11678113926)) (node (lf 565315) (lf 3482023) (lf 114362497499206) (lf 565315)) (node (lf 120960574963908) (lf 116561319755860) (lf 120960574963908) (lf 120960574963908)) (node (lf 7047274567) (lf 94566053412894) (lf 7047274567) (lf 7047274567))) (node (node (lf 94569074278532) (lf 3293443) (lf 138546787385396) (lf 94569074278532)) (node (lf 598085) (lf 116561319460899) (lf 598085) (lf 598085)) (node (lf 1827037) (lf 900814488306286608) (lf 1827037) (lf 1827037)) (node (lf 1941613) (lf 963882476215304222) (lf 1941613) (lf 1941613))))) (node (node (node (node (lf 1138821) (lf 7315497005) (lf 117655797940254) (lf 1138821)) (node (lf 1035923583015338118) (lf 3514795) (lf 8053850166) (lf 1035923583015338118)) (node (lf 630859) (lf 107214061027344) (lf 630859) (lf 630859)) (node (lf 122060556353738) (lf 1135001672419213328) (lf 122060556353738) (lf 122060556353738))) (node (node (lf 108862792384647) (lf 139654017663206) (lf 954857684640104492) (lf 108862792384647)) (node (lf 11142328842320922066958) (lf 3359023) (lf 1135024762164019286) (lf 11142328842320922066958)) (node (lf 7449747471) (lf 8053612574) (lf 7449747471) (lf 7449747471)) (node (lf 8523620447) (lf 954875276826345488) (lf 8523620447) (lf 8523620447))) (node (node (lf 112161729912970) (lf 1135041812513980628) (lf 9298077842039919706156) (lf 112161729912970)) (node (lf 8389107765) (lf 3318163) (lf 1163278) (lf 8389107765)) (node (lf 5436416017) (lf 109964249989192) (lf 5436416017) (lf 5436416017)) (node (lf 1925315) (lf 139646433427472) (lf 1925315) (lf 1925315))) (node (node (lf 696373) (lf 16980476124) (lf 95665565122606) (lf 696373)) (node (lf 1663171) (lf 3416479) (lf 1949806) (lf 1663171)) (node (lf 122060220809414) (lf 116553869934608) (lf 122060220809414) (lf 122060220809414)) (node (lf 16577781927) (lf 95665565057054) (lf 16577781927) (lf 16577781927)))) (node (node (node (lf 1204359) (lf 130307497500845) (lf 139646433230878) (lf 1204359)) (node (lf 7046766631) (lf 3457297) (lf 963880277863219272) (lf 7046766631)) (node (lf 59928551661581) (lf 6442999824) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389402717) (lf 95665565057040) (lf 8389402717) (lf 8389402717))) (node (node (lf 909820592747806859) (lf 202317522370640) (lf 1135001672419278892) (lf 909820592747806859)) (node (lf 130853629149326) (lf 3359035) (lf 78074720927756) (lf 130853629149326)) (node (lf 1712209) (lf 107213926793256) (lf 1712209) (lf 1712209)) (node (lf 778271) (lf 1144026463994478608) (lf 778271) (lf 778271))) (node (node (lf 2080514063) (lf 69827109511255) (lf 9298113870836938735660) (lf 2080514063)) (node (lf 4228309039) (lf 3490145) (lf 91270471270436) (lf 4228309039)) (node (lf 14430150867) (lf 112161125564492) (lf 14430150867) (lf 14430150867)) (node (lf 7315693637) (lf 139646432772126) (lf 7315693637) (lf 7315693637))) (node (node (lf 1288081174635470862) (lf 1720444884563509310) (lf 963865984212058158) (lf 1288081174635470862)) (node (lf 5839069255) (lf 3359103) (lf 134153572876356) (lf 5839069255)) (node (lf 6510272585) (lf 138546786844688) (lf 6510272585) (lf 6510272585)) (node (lf 7047028777) (lf 6442876958) (lf 7047028777) (lf 7047028777)))) (node (node (node (lf 1335435) (lf 1067481769849749676) (lf 94564442800168) (lf 1335435)) (node (lf 11611234443) (lf 3473693) (lf 9298122895628379537484) (lf 11611234443)) (node (lf 130306155323533) (lf 13086556190) (lf 130306155323533) (lf 130306155323533)) (node (lf 761933) (lf 8053489680) (lf 761933) (lf 761933))) (node (node (lf 5167521805) (lf 16443662515) (lf 963864884029079596) (lf 5167521805)) (node (lf 7852171315) (lf 3547567) (lf 8707800028486463782924) (lf 7852171315)) (node (lf 794705) (lf 1135014320159031342) (lf 794705) (lf 794705)) (node (lf 106994141370981130044981282) (lf 117654187327504) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9597698182) (lf 139654554599654) (lf 9298122878036193493036) (lf 9597698182)) (node (lf 8523341871) (lf 3285391) (lf 127554355527716) (lf 8523341871)) (node (lf 958549) (lf 963886881576763476) (lf 958549) (lf 958549)) (node (lf 16443613413) (lf 954857684640038942) (lf 16443613413) (lf 16443613413))) (node (node (lf 1466531) (lf 17114775774) (lf 6442893364) (lf 1466531)) (node (lf 4899528773) (lf 3473791) (lf 130855843250256) (lf 4899528773)) (node (lf 8120967241) (lf 6442778640) (lf 8120967241) (lf 8120967241)) (node (lf 15638249672) (lf 109959216431134) (lf 15638249672) (lf 15638249672)))) (node (node (node (lf 11074117765) (lf 909359) (lf 112156629106728) (lf 11074117765)) (node (lf 130303739125901) (lf 3408159) (lf 9298122900026426048596) (lf 130303739125901)) (node (lf 8707800064226900869260) (lf 112155286855710) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980353229) (lf 918844280247222288) (lf 16980353229) (lf 16980353229))) (node (node (lf 112711552835717) (lf 68727597867093) (lf 9371846803936382615596) (lf 112711552835717)) (node (lf 516139) (lf 3457359) (lf 91268994875406) (lf 516139)) (node (lf 53331750395921) (lf 954873085252239432) (lf 53331750395921) (lf 53331750395921)) (node (lf 1876163) (lf 8053850128) (lf 1876163) (lf 1876163))) (node (node (lf 1140973581) (lf 1711436585662906428) (lf 1144008871808598060) (lf 1140973581)) (node (lf 614467) (lf 3424633) (lf 127557308317776) (lf 614467)) (node (lf 134155184283858) (lf 94560953024528) (lf 134155184283858) (lf 134155184283858)) (node (lf 16040927463) (lf 1135001672419213342) (lf 16040927463) (lf 16040927463))) (node (node (lf 125355869642914) (lf 3326211) (lf 139646433230900) (lf 125355869642914)) (node (lf 663625) (lf 4496539664) (lf 663625) (lf 663625)) (node (lf 1810643) (lf 918828887084204048) (lf 1810643) (lf 1810643)) (node (lf 8389501035) (lf 112156629106718) (lf 8389501035) (lf 8389501035))))) (node (node (node (node (lf 1204357) (lf 68726792233005) (lf 1135024762163740702) (lf 1204357)) (node (lf 126455045701766) (lf 3383707) (lf 138546787385398) (lf 126455045701766)) (node (lf 13758980235) (lf 109964249595920) (lf 13758980235) (lf 13758980235)) (node (lf 1810525) (lf 1144008871808172048) (lf 1810525) (lf 1810525))) (node (node (lf 17717329960) (lf 131407344877742) (lf 963864884029063212) (lf 17717329960)) (node (lf 11142328850567594819598) (lf 3424565) (lf 138546787582048) (lf 11142328850567594819598)) (node (lf 7449665551) (lf 138546787147806) (lf 7449665551) (lf 7449665551)) (node (lf 6510338079) (lf 963882476215304208) (lf 6510338079) (lf 6510338079))) (node (node (lf 112161729912964) (lf 138554908754148) (lf 9371864818334892130348) (lf 112161729912964)) (node (lf 499757) (lf 3375457) (lf 8781587005880947834894) (lf 499757)) (node (lf 6510223377) (lf 1135017070347386952) (lf 6510223377) (lf 6510223377)) (node (lf 1990851) (lf 109955994943518) (lf 1990851) (lf 1990851))) (node (node (lf 18522734644) (lf 139104597410012) (lf 1135002771930923054) (lf 18522734644)) (node (lf 1728707) (lf 3441021) (lf 1998964) (lf 1728707)) (node (lf 135254360342726) (lf 117653515780112) (lf 135254360342726) (lf 135254360342726)) (node (lf 15503777959) (lf 1135002771930857502) (lf 15503777959) (lf 15503777959)))) (node (node (node (lf 1335431) (lf 139104127393965) (lf 138546787581982) (lf 1335431)) (node (lf 7046766629) (lf 3277077) (lf 963880279473832008) (lf 7046766629)) (node (lf 100344827939109294114947084) (lf 13087014928) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 794717) (lf 1144009971319816208) (lf 794717) (lf 794717))) (node (node (lf 1155085) (lf 202317522337872) (lf 1144008871808237612) (lf 1155085)) (node (lf 1466419) (lf 3506491) (lf 114358605185036) (lf 1466419)) (node (lf 6510223437) (lf 900827139401121836) (lf 6510223437) (lf 6510223437)) (node (lf 8523603999) (lf 116554675683344) (lf 8523603999) (lf 8523603999))) (node (node (lf 3154255887) (lf 69827109511223) (lf 9371900847131911159852) (lf 3154255887)) (node (lf 4228309023) (lf 3514795) (lf 114360215797796) (lf 4228309023)) (node (lf 16309199059) (lf 112163273048140) (lf 16309199059) (lf 16309199059)) (node (lf 15906709733) (lf 94561490010142) (lf 15906709733) (lf 15906709733))) (node (node (lf 1351843) (lf 1720444884026638398) (lf 963865985822670894) (lf 1351843)) (node (lf 6912925767) (lf 3383707) (lf 8707800060372300988486) (lf 6912925767)) (node (lf 8120967255) (lf 139646432690192) (lf 8120967255) (lf 8120967255)) (node (lf 66527500509225) (lf 8053489694) (lf 66527500509225) (lf 66527500509225)))) (node (node (node (lf 1597579) (lf 1957999) (lf 95663954444328) (lf 1597579)) (node (lf 15772000427) (lf 3490077) (lf 112158239883340) (lf 15772000427)) (node (lf 130305886822541) (lf 107213926793246) (lf 130305886822541) (lf 130305886822541)) (node (lf 1024093) (lf 116553870131216) (lf 1024093) (lf 1024093))) (node (node (lf 42334217707533) (lf 16577880243) (lf 94564442882092) (lf 42334217707533)) (node (lf 11363716799950764785700) (lf 3342661) (lf 114358605185036) (lf 11363716799950764785700)) (node (lf 6510223377) (lf 13087014964) (lf 6510223377) (lf 6510223377)) (node (lf 1892581) (lf 117655797940240) (lf 1892581) (lf 1892581))) (node (node (lf 95667109314694) (lf 8121131113) (lf 9371909854331165917228) (lf 95667109314694)) (node (lf 8523341855) (lf 3408241) (lf 127554489745446) (lf 8523341855)) (node (lf 7852433477) (lf 116561319559252) (lf 7852433477) (lf 7852433477)) (node (lf 15906676901) (lf 963864884028997662) (lf 15906676901) (lf 15906676901))) (node (node (lf 1351717) (lf 17114710238) (lf 117654187327540) (lf 1351717)) (node (lf 598087) (lf 3506559) (lf 598087) (lf 598087)) (node (lf 761931) (lf 8053391376) (lf 761931) (lf 761931)) (node (lf 15638233288) (lf 1135017065582231582) (lf 15638233288) (lf 15638233288)))) (node (node (node (lf 11208351879) (lf 8523735087) (lf 138546787385384) (lf 11208351879)) (node (lf 95119165653132) (lf 3473695) (lf 9372081013107238862932) (lf 95119165653132)) (node (lf 8707854109071898132620) (lf 116553870237726) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1826911) (lf 109959216431120) (lf 1826911) (lf 1826911))) (node (node (lf 94567463469188) (lf 68727597867061) (lf 7822338316140471222316) (lf 94567463469188)) (node (lf 1414164371881738282) (lf 3391835) (lf 114358739402766) (lf 1414164371881738282)) (node (lf 5436448785) (lf 963880284506996808) (lf 5436448785) (lf 5436448785)) (node (lf 1925351) (lf 138546787385360) (lf 1925351) (lf 1925351))) (node (node (lf 5435957263) (lf 1711436585126035516) (lf 1144008871808794668) (lf 5435957263)) (node (lf 680003) (lf 3449251) (lf 134154378182736) (lf 680003)) (node (lf 134154714497220) (lf 95660598870032) (lf 134154714497220) (lf 134154714497220)) (node (lf 16577798375) (lf 1144008871808172062) (lf 16577798375) (lf 16577798375))) (node (node (lf 125355399856260) (lf 3416479) (lf 1144052852273938484) (lf 125355399856260)) (node (lf 114362699792580) (lf 13086474256) (lf 114362699792580) (lf 114362699792580)) (node (lf 1810635) (lf 954857684640038928) (lf 1810635) (lf 1810635)) (node (lf 8389501029) (lf 963886874261880862) (lf 8389501029) (lf 8389501029))))))
set_option maxRecDepth 524288 in
private def p10396 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x99e06b8266818b14c417182b881730a5c06280b90582102216cc0cb032e0a4417082bf8a320b6412f42bd832e0af415f41238146028400e812280c31024030829e807f005c004803e89a3035c27e44cd833204840c18160897f148c22842d3890e0b4c14f840a895f0534056c0eb05a9007e05680ab003e00aa039c05500e50a7e0268139053e0d3a05cc297097e033c280829709fa02e402481f1012202b21a7c0cf026102e605c826c869b016422e41e3815a02a40f181da80c300cc22c405d80c2017402f84ae85ef0d341a7801a84e30bdc13843e380b20f8a22dc1e904610b4e019845a847b00cc22e408f811e0b4c268408f811a023c26641ab835608f2112c1c1038a0892297c5010a5d14c60658028897f085c13744ad841a010216dc02f05b50a0606581970a6101862568061097d077e0f9828103be09ca1f9c0d305d90b6e142851881070b6c041827285db086c1f982ed04dd064e0c9810b04bd008e041802302cd14fe258805d098902660fd80988a7704e429d453d827e124a29dc131009a0a7a29cc13900c5125e01484968a6f1404098417d82fa060c090426784de099c27e453184be0b8c28c44ff812e03021f9c1af0a610a7e27f829e81db0fcc07684028a6b034c03644838052120a25ac0eb096914ce28080b2897b01341ec4119833203ac08c8158840f03240c9820704be0ba414284bc8977002c29684ba810f007c0434531809601b2297c41701660f22296c04f009a0f8a239c47301661022295c14909c104c602681ad00d9041609881048853148c2144529811208e40af4527805e146208cc18302310ae610082b88a4b03ac0af45238452065c17182ee856b031c15a42c3835e0b0a290c0c7097909b60d7826c8a33032c28c451785a2145c27c44dd831604ee09d81b2897b065426e426d81ae09b2014c1950979000601480008a33065c035420f841e147225ec03500d512ee260808d0979022e25d808b0979144e008852083cf079c12f450f83c2089a27ec1af00d9019e0cb80cb04bd0006000806689f7013c1f044df8a1e084a26ec03900d5123e07380e302c90ad6097818b007201ac15a848e80e701cc03880a889af06940c78278896b05340ad448f83160412087c0d1021d120609b81a305f3063c17782f58a2206ca177c0c7006601aa0f2c1b104e9020e0f2808284df035c0d7826e85cb06c413b42b98326097a158c24f01620ac4136426780920bd203ec1d700f9076603e81d903ae099a087c1a505710416082810e85a306b406b82d0857f06bc15f42df810202ea16dc1e301050b4e04584d685a3086413742cf813e075c03f42cd83d608c2162c283045d09660a68164838707ac12c409d813a030403a81bb03850b0e06b84fd04d90af6178850303e908f613782bd025106460c8823d04b90b060d582bf81a20ae6127826c81d303a417342b585520a52108c1d900f9070e0e18210856708d403a428f80ea06ec03f412383b201fa08ec11d02fe048a144c18102b507760ee828882d3056c0c1811a820f123c0348480805b041c0164001851e000207cc1e102d1009e07c8026849b031c27d41a98352093214cc2b5053109ee167827a855f0b3c16641bf856606fa121c2c504850aa616d82b8851b0b6c14642a785be0a9a13cc2e504f109f617782a8836b0b440da4179858605e213dc2c102f109e615f8178817f0abc05f400184f20002121c27b000106fe13e8000816706b4121408380e2020a03fc06f00fd01f6037807c80eb01d40594089819606fa011c0230111021600d81c10109021e03881e5010d0ab60d2851883e30bbc15680be82c701c40f8415f82be05f40b14289839e07ca12ac1f9044d076e038808682d3095411081c882cf059c0c08168804f076c1698027058a0a220f8c0230a2501ee037801d00f5076e0ed81f0806f00dc25a425789be095c26e42b185f202fc15a82b085570b7c155402b8056015204ac073012a006a290c00f03911436006850c85bb024c054428183ba07ca074c28105b9036e06d80e8808f089c04980c0808b0114002804684d30664075811a8487034c028806c8483090c12081c8849b0934134451f812602b228ec19d04c9146e09a821909e908ce1318265046607540e44519836609bc28bc297058d143600980548537143414d45158a2a0a6a17ac21701590a1e143829a857b0bd415e451585de0b1a287c1c3048d0b560cc815a83cf143c0d9408980e2079c04442bb85de0aea147c2d5051d144e0f380868a230a4c16442a385ca0a8a143c287058e06ca287c5030591143617782e083ef067409041f5847e031412e40b7812602aa057c1f5036e07da03bc09f018201dc05780b685c70a1417442d9805e07ec284427f85c6080c13f82d704610a0e14182d88453031c11445078186141a285c07300ea0302284c0930145141e0cb823f04b913fe141828d00c50a4e172829284570394073818482bb08e40ae4229832e080c12f41bf832e097202dc229037e08aa02cc04d09fd002e02c800b00b50bd616d82f4854b0bbc1524505845a097c16b850385ca0b8a280c2ef053513fe0d6821901ae09bc27ec06d05db0bdc150c2cf05410a5e17782ec850b0a1414b44fb806601ac221c06305260b9414543a98752110c01a8382875300cc01c83a889f304d427bc1a30365) (ReplayFast.packedGroup 6 0x38c03984f0817b035410f804f035502e605c8305009a0c6205cc051009e0bfa053c12f02660cea037c099031e010403784f9058e140418980a7069e0ce2037c099031e02f405c812d042e14740fd806e817b052405cc0b1013208940438345017201041a3822b02e6066c19e40b98132021c1a281b102de0cfa05ac205056902ae0e281bd01ca038401f811b023a067410940a980820cd2009c0130591029e0208328813306f40e380e1066e01941ab815f048e0384073819b02b5023e09e81b2810f03cc0a5808680a706c40c2404180a60104043c0fb011d012e069804a80a702a4020c04100a60d5c032833680a7014c02081990169014e07080e702b50106029819709ee029c04c804101b2038416482930a0602ac28c808900ce00bc043823903f60adc26682fb061600c40df40a78082029c16482930a0614640868066814f014c0cb84f68133014c0cb80a70082038416480ab013102d600c80110012005c05e82f6813302641a440a78366067c1a980e301ce05bc0b2834a8083014c05a80cb032e039407080b90456067c0d982c90526140c053851900ce00bc0fd8121008206441858029069102e612d81bd038e038405c8041033209141ad815509d90106188800901c2005c0208353006a12ca05cc0e100a602d40cb80b901320b2427b40b982e605ec24780b8816b096c0de81c701c20cdc032824702be0d5a029c0b500a502f6062830e81730d540b7835a816b04b4058c0e101c603fa04cc5030a51014e1a08307026e0d040cb80e3013206cc029819f03420cf412c833e8133026416440ab8a06055c04440a781c2039c281808904720582029c153031a026402982c90366067c247409d805e0a0204cc50301c2022411c815502be0cf2047c0e301c203f407b84e881170324101818d04bd021e0e6810d01b5021610282030755020e0d780d50166087c15082708103086c156404b828e012c03b407f8192080c0364077834e063400740738992049c27a4071830605fc0ac406f89f208b414182ca80db06340f34061818e01aa02cc1a5034e0f32029c053067e05ac19e405382da05c41aa401f80e2021200ec04b0a6900561ae852106c5004e1498520801f06cc28a806c801b01e426940078132014c0e4400380ee016400a80030102004c049800f000e01bc13a827302f6088c110826304ca03040588072800f003c04980a1013e082c104801f0446030405881c9046e08d413a817b04c5000e00a805900ee001c03080130126030400e81e3001a000c147401d803a14240eb807f000b00140018054803b0074015807f001a06ec03a406f812601bc03d81e280df024c04380ab0106024c03785090182075c11b80d101f1020e015807b801a018e03180c08027020c25d4007802a016403b800704ea09cc0d8807b0126088c050809f01820774047816303b60034159809d022a045c080813909b6095c26c80f5020e03b2003c05900ee01ec049800f0142027c00f80c1046e034403180f90026001c256407b802a020c296800b011501860e981de80a7144c00b805280b3005402c8077016a0204047816300c2134c03d83d9086e12f40f5806909821144043816680f701dc03c807a80c30184242408183be07440e7826080f711d401980bc80e7075411a82410491018e11b807480b30164214847a80b30b4c03b8015020a116411f81eb09ce0b8c271401580b2103423e80c3002a01cc1078499027e00a401a8295051a0134031407380b2108423e845d047a01e403d401580b210342558015030e12a202cc059019a01cc10780a70126030c04040a7819a01cc10780a707c604fc03b821b01aa0bb420480c3005207ac1628294814f047c1fe4073819a01cc05384a7090e102c0618048814f029c1f880b905b1047e1f9846a819b0164066810580ee01e4019807a819b0d341ec40b5842201f4130407380b608642724015819e035c244400f802a003c03940b181a20302048c1990242024408f4099802a003c029409181d6052a03bc09900ee024c048820f083210740618195006a00a414a82a9020a07ec0914091813201dc20f82bf079101de04c8077041e106420e80c3032a00d4035852f052101de20f841708320264065824d0a3200bc05a823f0a0e0b841738501054e04c406680b103e2024403b413187e2034c09840b5881202d4239424d85220a64280824c84cf08d4123424d85d6141c23940b581a602d2062c0cb0189048e091826081a3071c00c80748177004c003804080b301641f64081810202ec14884970092120a05dc501052e099a040c0c307e210241fe80d10162093c0148291052e09f413580bb042e020405b41878a6e0b8204cc099082901261278048817b0a7c1f640a981e6052a024c0d1016206bc13682c305620bcc024809105560b7c054409988360f2401980c70a7602f40268139049a018c0c3828b04ca0a8c04c453b879200cc29d44df83aa137a20dc4150792107c0cb82ef052214041a7841a8a73035c09844fd81261424050801d03a601fa258c04d0a7101ee258807b09a512a623e85070951029e04982b905e20a7413340a5814e02f405242e383a2077a05fc01d00fd02d60658197053a0a84281825f011207ec05a80a3012202fa160c0ad030609a215fc41b05720a741a742b98196065c1498503057d)) (q (ReplayFast.packedGroup 6 0xb2404e817c804b1464033802f012100460c780108047032c021402181de01da00dc44505de0eaa00cc20706d9005e01a8039070d00260d184dc800f0264002c0050036001c0c78017026a00240288018803706c413b827503c200ec0dc809704aa00b405f80a08033002400c80d701a60e3a00cc00f00130d7c004836e802f0d7c28b838e800f001c002c01700320084002802b00bd006604981670a1a018a00bc09305ba078c0b1807b02cd001e005801b041e14fc00b802f007a0444089812d0296008c012800702a2014c257818f0031006e00d82e50016052409b84c90a3601d202dc04f009a0f9200dc00b00b605240d8827500ba02ec00d403b80b6143c0f2402d84aa00b4113401981560b24149851900d600ec00c8460804b03c40124075809a013c1f4405f81260b3c2844047810e13e201dc47f00ca127a00bc4e100be1312003c0070076005a016c0970145006e128802d00ea13fc00d402d836e06ec0dc8075008d003e0d3800e800f005c003802c81330034000820f01aa14aa020c173089100060008041001a128c240845480d7030c03540418002128c00681470132063c04d809308f2030c20381a7094a06cc16482cb05260a0c0358065005e1274284809f03f60834020823104ce07a4292849081370004251800d031e051c23880d1080d0266000800d092a101c23c8035010a0a5414684b0812307ec0be40018002003404884bf094211dc04982b9018a141c03282d709260ba424d82850a3200bc284809f03f6083402082670a4a12340a2845a812300340488137001a02640d3852307ad02660c681b3059202f417c850303ea109a048c00d0572026203bc0d901b501560088515069d012e0a182f880030334000846d08ee100c2508507053602ca00ec055003900060068001001a04dc06e80c9005e032c0c683e1080a068c008821d013605cc16381fb07fe0aec0484001828e06340d380b1009605cc0d9833308c60b2406782930a0601dc283800081bb013427d40d1834e0a1c00e40cd801a03340628492819b034402580cc81ab051c29e403f81aa0f5a000c03f0001036e01f81b481b300fc12140d58a72115a068c0c508d1033606283fa8193110c28c409985920262048c091020604a205ec52308a502e60968070803304dc00c40b1809611ba006c367035a003405c80b1041e0ed41b980bd071205241db813503d613cc0ef81cf09f902f600680b9076a083c1d3808709b902e60d683b50772063400680a9071204d427c80b7059207ec1498519005e1422054c0d3026a014403b406d8406032409a806c801b02a41c083b5034e004c00683a681530e041dc83b500fb08a417482af015100361c083910a3a01f4006837281630ed400f83ba8027004c26e403f817202c4193803f01a20c94066816f0336023c19040b9816203440c780d5019a0c940a681750636068c05c82c9015a02f206ac0d501620c8206ac0cb01a2063c06f80dd034205bc0b5816d02f209ec05c829905d20b2428c825f036600bc096810b06b20d441608342807f02c401f832a816303440d380d1031e02e416480d5036500fe068818f01be03740d284d705e20a7416481b30162036c06c819b01a2037c06e84d7059203841928175063612d418e803f05f9038619280d102de0c8206cc0e101b603440d2818f01be037426b82c9036609ec17480d905320c941938175019614640448193063608e4292831c81c303440d2818f01be037426b82c903660a7417880b081b703440d2818f01be037426b82c903660a7417880b101990366068818f01be03740d2817881ab04d4068c0030619033618f8173064902f609d831c8067066c01940b184de0494268409d8526149a038c0eb016208e408c807103f602741344019803205dc05e40c18a22021205cc0dd01be09e205bc0cb00d902c60cc808905d20b6c0b440ab836606940d3841102e6100201fc18b007d02a60c684f8814f051c17c40338a1600ca047c50b011d006e285801a802f142c00b409b826a06342824099831a004204ac1810159023e0d88033806609da043c533058d0216061802881030324101814100d901ce1de83c1049e0e62037c08506fa08041c240578a72015628a8010806700cc13a401b84a6094400d401d834e0072021c50302ba0972020c09b018100ce0f0826503f200ca000c0010a31001e00380948067001c119401b800e072200bc0070035004609b84f6800f005c0088055000e01bc019851f0172026409a8305043a131c0a48041041e0c4a00fc18f0a2d00660a3800981aa0202003c0190022002400b80070086007a003c06f006602dc02b81c1038a071c0de806f006602dc003821d0172130a02bc033013202a40a3820f0292015a021c03300de004400b80550a3d00fe0d2808e806f08640d440338132063c01f8037025a026407280e100660c0c17f8311060201040d3831303d606cc16482cb05260a0c2908231061207ec0fb4033806e04b404c8033062a01cc0214033813200cc0f58481066101ce0d382f4806707040de81f3007e004400b84b900aa00cc265804d062d010e177832c806f02ac04c80b1014e0384039804309d6038c27780b101ea00da021c1c5037a085201bc33b065e002400b8043006e0c1a039c0b1010e0cbc102833a80af005c008805700de) (ReplayFast.packedGroup 5 0x2b4218401b802601040c780190342017c1638297002e05bc00d40178332005c1e8803301d60a2200cc013003205d402e401b8706015c22f401982ea0f6a00bc3df006e0f6a009c019034e004c00b80c7031e04d417c81b300de0b241498503007a097c00d40178082066c0098019031e069c0a4813505f206cc16382c9052e0a4c03082d1002e023c022800c803f1494056814f048d004e00f8013008203ac00c818f034e029c09a81b30592010c017808709be149200fc0190082004c01a801f004900d604a8032804b009400c81a7014e004c02080eb031e04d427c82c905960a4c1418061005e021c0fd82cd06f1009600c81a7014e01040cc818f0a2e0f14047803b0019008e012802280270064020803509020e7c0c781a700260e7428b83a3009a01b4025404d8332023c0b7800c809712041d0403b80d2014a01ac0350032069c04040358032069c025803502ea0f0a01ac041033600640d3804b015e076401a814b026a133c279807900a100d60578371072a07bc0a0814b09e500660208035007601340d08001090212bc00c404d814e0db400c80b900fd00d6020803b009a00cc0c0819f006a029c0568362809b010401d80630346004c053836302de12bc006403b807601340ba83f70a460d82026c36b0a46103a01dc041033600ec09a80330296067c03a80af03b201340f484f28077022c03e8059028207b401d841300ce0db2045c08d06c101f6020819b015e0764026817500c710440d28074809b0fac1e3804d07e9016602c83cb01020f1a026c1eb00f21352020c06301160f541bf81a7028e010402681b305921094226850303ea112a020c08b00c60dfc0a383d5034e10940c780c303660b1c1648293005210fc0ce844b00fa113c047804080fb0a5c0458063021e10ca03dc07d00f5022e0328063011501de28b838680c712040488077031e069c00983a50a2e0ecc031819d011e003403483968123120403281730729023603383f8811710940b9842a803300641b14045808a12dc0b783a8810f05f416a407d870e04f4223407b831e0e1c223842f018206ca00bc017075901de240836480eb029c1b5405d80ba0e0a02fc1b302de051c1c1404d831a06242264041809a010402f4067834a029a031c07d0761017e026845280bb063c02a8438809b05ac0b7844a801f04dc026800e80a710e4240839a80a307a41bb40438526063c28c8061070900f6084806f0526140c2908067070900d60848045025e052425b8035016a0d7201dc27f011500e601182c8805b063c0234027814a08bc116812b03960234013402180420874095402b831a051c05b81b303f6))) (q (q (ReplayFast.packedGroup 4 0xa4c28c8031058e0aec05b81ff03fa00740b7823b00b60c8c010400f81520014007800080230024002800100220f9c0348466802300240028001034204d4008804f031e06cc16382cb054a0aec141821d02de009a008c02d06d9003e0b7836a8013004c0048011001e069c00c84dd05920a4c01e85310029006600980110012003c0d3818f06fa1114211814703660b24149850300d6141c1d44015810a10b2007c3dd07a603141ae40098082066c0088013001e023c00a8441084e00340608008802b00440a481350089003e00a80130022069c03d80d7031e003c03b40158022004c1e783d301860024164829300520052008c01700220004012801b0032063c0208013095e01542184011804a005c0c780410332004c01580eb00220b241498503003e008c216401f81d601ac017801f0a4a0754043402b8032004c0b7843a804b006c0d380170032063c020819900260e141bd807101d604b40d982c90526140c011401b802e00640c780410332004c1ae83dd07a212bc0758071000204b40d081b3005600e200bc019031e01040cc8013002e006c012808f001a003c0678434804b006c0d3818f00ee04dc01281b3058e1404257803e804b015c21e401b87ae12bc1e84017808200640c780130342017c1638297002e01a400d80330302) (ReplayFast.packedGroup 3 0x403940038002000a00bc0010731005600083ae802700041b4401180020e4a007c00106e9002e00083bc801300041df400780020f02002c00107160f0404183688003000400281350a5500060008009000e0684005818f026a06cc164816f0572103a005c009000e063c0d0800b028e06cc164806900020024003816f0572122a005c06902de0e6a000c001000e0022000c001031e002c09a81490992003c023816f00b60daa007c00b099205bc02d838c80030004002c20f002d0006004800f000a00040b783e500d21192007c0090022003c00280010026063400e816f07dd004e0d0818d028e06cc16485030112)) (q (ReplayFast.packedGroup 1 0x140008008800b00340058013002e004411f82bd000e06c413a800f0496141c07481c28003066c047800700020124002400d801a004c03480168003) (ReplayFast.packedGroup 0 0x6005c0068013001600440618065002a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10396 : (runProg 5 (evenMask 217) (s10396,get4 s10396 0) p10396).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h56 h64 h72 h76 h80 h92 h96 h103 h108 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u92 (R u80 (R u76 Z597 76) 80) 92)
  have u74 := (R u92 (R u80 (R u76 Z603 76) 80) 92)
  have u68 := (R u92 (R u80 (R u76 Z608 76) 80) 92)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u76 Z809 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z822 76) 80) 96)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u96 (R u92 (R u76 Z1445 76) 92) 96)
  have u90 := (R u96 (R u92 (R u76 Z1451 76) 92) 96)
  have u84 := (R u96 (R u92 (R u76 Z1456 76) 92) 96)
  have u124 := (R u96 (R u92 (R u76 Z1458 76) 92) 96)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u96 (R u92 (R u80 Z1638 80) 92) 96)
  have u94 := (R u96 (R u92 (R u80 Z1644 80) 92) 96)
  have u88 := (R u96 (R u92 (R u80 Z1649 80) 92) 96)
  have u128 := (R u96 (R u92 (R u80 Z1651 80) 92) 96)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R (R (R (R Z6489 u24 24) u64 64) u88 88) u128 128)
  have u77 := (R (R (R (R Z6490 u24 24) u64 64) u88 88) u128 128)
  have u61 := (R (R (R (R Z6491 u24 24) u64 64) u88 88) u128 128)
  have u125 := (R (R (R (R Z6492 u24 24) u64 64) u88 88) u128 128)
  have u4 := (R (R (R (R (R Z6828 u24 24) u64 64) u68 68) u88 88) u128 128)
  have u10 := (R (R (R (R (R Z7237 u24 24) u64 64) u74 74) u88 88) u128 128)
  have u11 := (R (R (R (R (R Z7342 u24 24) u64 64) u75 75) u88 88) u128 128)
  have u44 := (R (R (R (R (R Z7672 u24 24) u64 64) u88 88) u108 108) u128 128)
  have u2 := (R u10 (R u4 (R u1 Z37 1) 4) 10)
  have u3 := (R u11 (R u4 (R u1 Z90 1) 4) 11)
  have u9 := (R u11 (R u10 (R u1 Z408 1) 10) 11)
  have good : Claims4 f s10396 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R u56 Z2748 56),(R Z5297 u79 79),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z936,Z3333,(R (R Z5669 u91 91) u124 124),Z936⟩,⟨(R (R Z1870 u68 68) u108 108),(R (R Z3988 u72 72) u84 84),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u109 Z2318 109),(R Z4807 u72 72),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u65 Z127 65),Z2828,(R (R Z5411 u84 84) u112 112),(R u65 Z127 65)⟩,⟨(R (R Z1143 u88 88) u94 94),Z3465,(R (R Z5854 u112 112) u124 124),(R (R Z1143 u88 88) u94 94)⟩,⟨Z1975,(R Z4231 u79 79),Z1975,Z1975⟩,⟨(R u45 Z2383 45),(R Z4866 u72 72),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z2978,Z5475,(R (R Z295 u72 72) u78 78)⟩,⟨(R (R (R (R u93 (R Z1499 u77 77) 93) u94 94) u95 95) u125 125),Z3739,(R (R Z7112 u24 24) u88 88),(R (R (R (R u93 (R Z1499 u77 77) 93) u94 94) u95 95) u125 125)⟩,⟨(R u56 Z2047 56),(R Z4572 u112 112),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u113 Z2513 113),(R (R Z4897 u72 72) u112 112),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u4 Z366 4),(R (R (R Z3206 u94 94) u125 125) u128 128),(R Z5519 u90 90),(R u4 Z366 4)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z3873,(R (R (R (R Z7666 u24 24) u64 64) u88 88) u128 128),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2187 u74 74),(R (R Z4774 u72 72) u79 79),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u113 Z2612 113),(R Z5229 u79 79),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z2769,(R (R (R Z5304 u79 79) u112 112) u124 124),(R u65 Z23 65)⟩,⟨(R Z988 u91 91),Z3357,(R (R Z5701 u91 91) u112 112),(R Z988 u91 91)⟩,⟨Z1924,(R Z4016 u72 72),Z1924,Z1924⟩,⟨(R u45 Z2330 45),(R Z4820 u72 72),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z2837 u103 103) u120 120),(R (R Z5438 u90 90) u112 112),(R u1 Z195 1)⟩,⟨(R (R Z1195 u88 88) u95 95),Z3572,(R (R Z5867 u112 112) u124 124),(R (R Z1195 u88 88) u95 95)⟩,⟨(R u39 Z2001 39),(R Z4248 u79 79),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u45 Z2394 45),(R (R Z4873 u72 72) u124 124),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z300,(R (R Z2996 u90 90) u124 124),Z5488,Z300⟩,⟨(R u29 Z1509 29),Z3759,(R (R Z7151 u64 64) u128 128),(R u29 Z1509 29)⟩,⟨(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120),Z4596,(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120)⟩,⟨(R u113 Z2521 113),(R (R (R Z5203 u79 79) u84 84) u112 112),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u11 Z531 11),(R (R Z3232 u61 61) u64 64),Z5553,(R u11 Z531 11)⟩,⟨(R Z1735 u2 2),Z3878,Z7733,(R Z1735 u2 2)⟩,⟨(R (R Z2240 u75 75) u108 108),(R (R (R Z4779 u72 72) u79 79) u112 112),(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨(R u56 Z2645 56),(R Z5234 u79 79),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z2781 u120 120),(R (R Z5311 u79 79) u124 124),(R u65 Z27 65)⟩,⟨Z1042,Z3451,Z5777,Z1042⟩,⟨Z1954,(R (R Z4040 u72 72) u124 124),Z1954,Z1954⟩,⟨(R u45 Z2335 45),(R (R Z4832 u72 72) u90 90),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u14 Z249 14),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R Z5444 u91 91),(R u14 Z249 14)⟩,⟨(R u29 Z1255 29),Z3596,(R (R (R (R Z6981 u24 24) u64 64) u88 88) u128 128),(R u29 Z1255 29)⟩,⟨(R u39 Z2034 39),(R Z4360 u124 124),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u109 Z2420 109),(R Z4887 u72 72),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u39 Z320 39),Z3037,(R Z5494 u112 112),(R u39 Z320 39)⟩,⟨(R u29 Z1566 29),Z3773,(R (R Z7506 u24 24) u88 88),(R u29 Z1566 29)⟩,⟨(R u109 Z2122 109),(R Z4611 u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2550 113),(R Z5212 u79 79),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z3237 u61 61),Z5575,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1800,Z3882,(R (R Z7775 u64 64) u128 128),Z1800⟩,⟨(R u44 Z2253 44),(R (R (R Z4786 u72 72) u84 84) u90 90),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z2652,(R (R (R Z5253 u79 79) u91 91) u112 112),Z2652,Z2652⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u56 (R u39 Z2795 39) 56),(R (R (R Z5347 u84 84) u90 90) u112 112),(R u65 Z32 65)⟩,⟨(R Z1119 u24 24),Z3458,(R Z5810 u112 112),(R Z1119 u24 24)⟩,⟨Z1971,(R Z4200 u79 79),Z1971,Z1971⟩,⟨(R u109 Z2360 109),(R (R (R Z4844 u72 72) u91 91) u112 112),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u14 Z267 14),Z2946,(R (R Z5451 u91 91) u124 124),(R u14 Z267 14)⟩,⟨(R u11 Z1376 11),Z3675,(R (R Z7026 u64 64) u128 128),(R u11 Z1376 11)⟩,⟨(R u56 (R u39 Z2040 39) 56),(R Z4508 u91 91),(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R u113 Z2507 113),(R Z4892 u72 72),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R Z3074 u28 28) u64 64),(R (R Z5500 u112 112) u124 124),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1659,Z3829,(R (R Z7644 u24 24) u88 88),Z1659⟩,⟨(R Z2183 u108 108),(R Z4663 u124 124),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2557 113),(R (R Z5217 u79 79) u112 112),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z894,Z3323,(R Z5641 u90 90),Z894⟩,⟨(R u4 Z1828 4),Z3886,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z4798 u72 72) u84 84),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨(R u113 Z2708 113),(R Z5276 u79 79),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u56 Z2749 56),(R (R Z5298 u79 79) u112 112),(R u65 Z19 65)⟩,⟨(R (R Z984 u84 84) u91 91),Z3335,(R (R Z5675 u91 91) u112 112),(R (R Z984 u84 84) u91 91)⟩,⟨Z1871,(R Z3992 u72 72),Z1871,Z1871⟩,⟨(R u109 Z2322 109),(R (R Z4810 u72 72) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z130 65),Z2831,(R Z5434 u90 90),(R u65 Z130 65)⟩,⟨(R (R Z1145 u88 88) u94 94),Z3528,(R Z5855 u112 112),(R (R Z1145 u88 88) u94 94)⟩,⟨Z1976,(R (R Z4241 u79 79) u124 124),Z1976,Z1976⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z4867 u72 72),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨(R Z296 u72 72),Z2989,(R Z5478 u124 124),(R Z296 u72 72)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z3741,(R (R Z7114 u24 24) u88 88),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2048,(R Z4579 u124 124),Z2048,Z2048⟩,⟨(R u113 Z2515 113),(R (R Z4901 u72 72) u124 124),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R (R Z3207 u94 94) u125 125) u128 128),(R Z5526 u91 91),(R (R Z377 u16 16) u24 24)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3874,(R (R (R (R Z7677 u24 24) u64 64) u88 88) u128 128),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2188 u74 74) u108 108),(R (R Z4775 u72 72) u79 79),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨(R u113 Z2614 113),(R (R Z5230 u79 79) u112 112),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z2778,(R (R Z5305 u79 79) u112 112),(R u65 Z24 65)⟩,⟨(R u4 Z992 4),Z3393,(R (R Z5705 u91 91) u124 124),(R u4 Z992 4)⟩,⟨Z1940,(R Z4024 u72 72),Z1940,Z1940⟩,⟨(R u45 Z2331 45),(R (R Z4821 u72 72) u112 112),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z2838 u103 103) u120 120),(R (R Z5440 u90 90) u124 124),(R u65 Z221 65)⟩,⟨(R (R Z1196 u88 88) u95 95),Z3575,(R Z5868 u112 112),(R (R Z1196 u88 88) u95 95)⟩,⟨(R u39 Z2002 39),(R Z4251 u79 79),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z4874 u72 72),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z308,Z2999,(R Z5491 u124 124),Z308⟩,⟨(R u29 (R u14 Z1510 14) 29),Z3761,(R (R Z7162 u64 64) u128 128),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120),Z4600,(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120)⟩,⟨(R u49 Z2523 49),(R (R Z5206 u79 79) u84 84),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z3233 u61 61) u64 64),(R Z5554 u112 112),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1749,Z3879,Z7743,Z1749⟩,⟨(R u44 Z2243 44),(R (R (R Z4781 u72 72) u79 79) u124 124),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u56 Z2646 56),(R (R Z5237 u79 79) u90 90),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z2782 u120 120),(R Z5312 u79 79),(R u65 Z28 65)⟩,⟨(R u93 Z1070 93),Z3452,(R Z5802 u112 112),(R u93 Z1070 93)⟩,⟨Z1965,(R Z4044 u72 72),Z1965,Z1965⟩,⟨(R u45 Z2337 45),(R (R (R Z4833 u72 72) u90 90) u112 112),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u14 Z261 14),(R u113 Z2921 113),(R Z5447 u91 91),(R u14 Z261 14)⟩,⟨(R (R Z1304 u90 90) u91 91),Z3613,(R (R Z7000 u64 64) u128 128),(R (R Z1304 u90 90) u91 91)⟩,⟨(R u39 Z2035 39),Z4397,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z4888 u72 72),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3042,(R Z5496 u124 124),(R (R Z347 u72 72) u79 79)⟩,⟨(R u29 Z1567 29),Z3799,(R (R (R (R Z7511 u24 24) u64 64) u88 88) u128 128),(R u29 Z1567 29)⟩,⟨Z2136,(R Z4612 u124 124),Z2136,Z2136⟩,⟨(R u113 Z2552 113),(R Z5213 u79 79),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z3259 u95 95) u125 125) u128 128),(R (R Z5578 u112 112) u124 124),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1818,Z3883,(R (R Z7807 u64 64) u128 128),Z1818⟩,⟨(R u44 Z2254 44),(R (R Z4793 u72 72) u84 84),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z5272 u79 79) u112 112),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u56 Z2796 56),(R (R (R Z5358 u84 84) u91 91) u112 112),(R u65 Z34 65)⟩,⟨Z1128,Z3460,(R Z5838 u112 112),Z1128⟩,⟨Z1972,(R Z4215 u79 79),Z1972,Z1972⟩,⟨(R u109 Z2361 109),(R (R (R Z4846 u72 72) u91 91) u124 124),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z283,Z2953,(R Z5470 u124 124),Z283⟩,⟨(R Z1382 u28 28),Z3680,(R (R Z7083 u24 24) u88 88),(R Z1382 u28 28)⟩,⟨(R u56 Z2044 56),Z4556,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u113 Z2508 113),(R Z4893 u72 72),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3158,(R Z5501 u112 112),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z3830,(R (R Z7652 u24 24) u88 88),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2184 u74 74) u108 108),(R Z4664 u124 124),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨(R u49 Z2578 49),(R (R Z5219 u79 79) u124 124),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z930 u84 84) u90 90),Z3325,(R (R Z5645 u90 90) u112 112),(R (R Z930 u84 84) u90 90)⟩,⟨(R u44 (R u4 Z1833 4) 44),Z3946,(R u44 (R u4 Z1833 4) 44),(R u44 (R u4 Z1833 4) 44)⟩,⟨(R u109 Z2313 109),(R Z4803 u72 72),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2734,(R Z5279 u79 79),Z2734,Z2734⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u56 Z2750 56),(R (R Z5300 u79 79) u124 124),(R u65 Z20 65)⟩,⟨(R Z985 u84 84),Z3337,(R (R (R Z5699 u91 91) u112 112) u124 124),(R Z985 u84 84)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z3996 u72 72),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R Z4811 u72 72),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩⟩,⟨⟨(R (R Z139 u68 68) u75 75),(R (R Z2834 u103 103) u120 120),(R Z5436 u90 90),(R (R Z139 u68 68) u75 75)⟩,⟨(R Z1171 u24 24),Z3536,(R Z5860 u124 124),(R Z1171 u24 24)⟩,⟨(R u39 Z1987 39),(R (R Z4243 u79 79) u124 124),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u45 Z2385 45),(R Z4869 u72 72),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z2993 u124 124),Z5479,(R (R Z297 u72 72) u78 78)⟩,⟨(R u29 Z1507 29),Z3756,(R (R (R (R Z7117 u24 24) u64 64) u88 88) u128 128),(R u29 Z1507 29)⟩,⟨(R u56 Z2049 56),(R Z4580 u124 124),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u113 Z2516 113),(R (R Z4902 u72 72) u124 124),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u14 (R u10 Z478 10) 14),(R (R (R Z3208 u94 94) u125 125) u128 128),(R (R Z5529 u91 91) u124 124),(R u14 (R u10 Z478 10) 14)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z3875,(R (R (R (R Z7684 u24 24) u64 64) u88 88) u128 128),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2237 u75 75) u108 108),(R (R Z4777 u72 72) u79 79),(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨(R u113 Z2616 113),(R (R Z5232 u79 79) u124 124),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2779,(R (R Z5306 u79 79) u112 112),(R u65 Z25 65)⟩,⟨(R u4 Z999 4),Z3395,(R Z5774 u112 112),(R u4 Z999 4)⟩,⟨Z1943,(R (R Z4031 u72 72) u112 112),Z1943,Z1943⟩,⟨(R u45 Z2332 45),(R (R Z4823 u72 72) u124 124),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R Z244 u77 77),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R Z5441 u90 90),(R Z244 u77 77)⟩,⟨(R (R Z1198 u88 88) u95 95),Z3589,(R (R Z6889 u24 24) u88 88),(R (R Z1198 u88 88) u95 95)⟩,⟨Z2030,(R Z4256 u84 84),Z2030,Z2030⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z4875 u72 72),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨(R u39 Z309 39),Z3005,Z5492,(R u39 Z309 39)⟩,⟨(R u29 Z1564 29),Z3762,(R (R Z7489 u24 24) u88 88),(R u29 Z1564 29)⟩,⟨(R u109 Z2110 109),(R Z4602 u112 112),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u49 Z2528 49),(R (R Z5207 u79 79) u84 84),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z3234 u61 61) u64 64),(R Z5572 u112 112),(R (R Z748 u13 13) u16 16)⟩,⟨(R u39 Z1770 39),Z3880,(R (R Z7767 u64 64) u128 128),(R u39 Z1770 39)⟩,⟨(R u44 Z2247 44),(R (R Z4782 u72 72) u79 79),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u56 Z2647 56),(R (R (R Z5242 u79 79) u90 90) u112 112),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z2783 u120 120),(R (R Z5322 u84 84) u112 112),(R u65 Z29 65)⟩,⟨(R u93 Z1076 93),Z3455,Z5805,(R u93 Z1076 93)⟩,⟨Z1966,(R (R Z4192 u79 79) u84 84),Z1966,Z1966⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R (R Z4835 u72 72) u90 90) u124 124),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨(R u14 Z262 14),(R u113 Z2928 113),(R Z5448 u91 91),(R u14 Z262 14)⟩,⟨(R u10 Z1317 10),Z3620,Z7011,(R u10 Z1317 10)⟩,⟨(R u56 (R u39 Z2038 39) 56),Z4416,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u49 Z2505 49),(R (R Z4889 u72 72) u112 112),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R Z3047 u91 91) u124 124),Z5497,(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u29 Z1568 29),Z3823,(R (R Z7556 u64 64) u128 128),(R u29 Z1568 29)⟩,⟨(R u44 (R u10 Z2152 10) 44),Z4652,(R u44 (R u10 Z2152 10) 44),(R u44 (R u10 Z2152 10) 44)⟩,⟨(R u113 Z2553 113),(R Z5215 u79 79),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z3260 u95 95) u125 125) u128 128),(R (R (R Z5593 u90 90) u91 91) u112 112),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u4 Z1822 4),Z3884,(R (R Z7814 u64 64) u128 128),(R u4 Z1822 4)⟩,⟨(R u44 Z2259 44),(R (R (R Z4794 u72 72) u84 84) u112 112),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R Z5274 u79 79) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u56 (R u39 Z2797 39) 56),(R (R Z5385 u84 84) u112 112),(R u65 Z67 65)⟩,⟨Z1131,Z3462,Z5841,Z1131⟩,⟨Z1973,(R Z4219 u79 79),Z1973,Z1973⟩,⟨(R u109 Z2363 109),(R Z4859 u72 72),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z292,Z2958,Z5472,Z292⟩,⟨(R u29 Z1474 29),Z3684,(R (R Z7095 u24 24) u88 88),(R u29 Z1474 29)⟩,⟨Z2045,Z4564,Z2045,Z2045⟩,⟨(R u113 Z2509 113),(R (R (R Z4895 u72 72) u112 112) u124 124),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u4 Z354 4),(R (R Z3181 u61 61) u64 64),(R Z5502 u112 112),(R u4 Z354 4)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z3860,(R (R Z7661 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2185 u74 74) u108 108),(R (R Z4769 u72 72) u79 79),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨(R u113 Z2602 113),(R Z5220 u79 79),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z931 u84 84) u90 90),Z3327,(R (R Z5646 u90 90) u112 112),(R (R Z931 u84 84) u90 90)⟩,⟨(R u44 (R u4 Z1836 4) 44),(R (R Z3983 u72 72) u79 79),(R u44 (R u4 Z1836 4) 44),(R u44 (R u4 Z1836 4) 44)⟩,⟨(R u109 Z2314 109),(R Z4804 u72 72),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u56 Z2736 56),(R (R Z5280 u79 79) u112 112),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2754,(R Z5301 u79 79),(R u65 Z21 65)⟩,⟨(R (R Z986 u84 84) u91 91),Z3341,(R (R Z5700 u91 91) u112 112),(R (R Z986 u84 84) u91 91)⟩,⟨(R u109 Z1906 109),(R Z4012 u72 72),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2329,(R Z4812 u72 72),Z2329,Z2329⟩⟩,⟨⟨(R (R u4 (R (R Z165 u2 2) u3 3) 4) u12 12),(R (R Z2836 u103 103) u120 120),(R Z5437 u90 90),(R (R u4 (R (R Z165 u2 2) u3 3) 4) u12 12)⟩,⟨(R Z1173 u24 24),Z3566,(R (R Z5866 u112 112) u124 124),(R Z1173 u24 24)⟩,⟨(R u39 Z1996 39),(R Z4247 u79 79),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u45 Z2386 45),(R Z4870 u72 72),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R (R Z2994 u90 90) u124 124),Z5480,(R (R Z299 u72 72) u78 78)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z3758,Z7148,(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u56 Z2050 56),Z4584,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u113 Z2518 113),(R (R Z5198 u79 79) u84 84),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R u10 (R (R Z483 u2 2) u9 9) 10) u12 12),(R (R Z3209 u94 94) u125 125),(R Z5530 u91 91),(R (R u10 (R (R Z483 u2 2) u9 9) 10) u12 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z3876,(R (R (R (R Z7686 u24 24) u64 64) u88 88) u128 128),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2239 u75 75) u108 108),(R (R Z4778 u72 72) u79 79),(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨(R u113 Z2617 113),(R Z5233 u79 79),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2780,(R (R Z5310 u79 79) u124 124),(R u65 Z26 65)⟩,⟨(R u4 Z1005 4),Z3417,(R Z5776 u124 124),(R u4 Z1005 4)⟩,⟨Z1948,(R (R Z4032 u72 72) u112 112),Z1948,Z1948⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z4825 u72 72),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨Z247,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R Z5442 u90 90),Z247⟩,⟨Z1254,Z3595,(R (R Z6974 u24 24) u88 88),Z1254⟩,⟨(R u39 Z2032 39),Z4332,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u45 Z2398 45),(R (R Z4884 u72 72) u112 112),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u39 Z310 39),Z3006,Z5493,(R u39 Z310 39)⟩,⟨(R u29 Z1565 29),Z3763,(R (R Z7504 u24 24) u88 88),(R u29 Z1565 29)⟩,⟨(R u109 Z2115 109),(R Z4604 u112 112),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2549 113),(R (R Z5209 u79 79) u90 90),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z3235 u61 61) u64 64),(R Z5574 u124 124),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u39 Z1782 39),Z3881,Z7771,(R u39 Z1782 39)⟩,⟨(R u44 Z2248 44),(R (R Z4783 u72 72) u79 79),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z2648,(R (R (R Z5244 u79 79) u90 90) u124 124),Z2648,Z2648⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2787,(R (R Z5335 u84 84) u112 112),(R u65 Z30 65)⟩,⟨(R u93 Z1077 93),Z3456,(R (R Z5808 u112 112) u124 124),(R u93 Z1077 93)⟩,⟨Z1969,(R Z4196 u79 79),Z1969,Z1969⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z4842 u72 72) u91 91),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩⟩,⟨⟨Z263,(R u113 Z2934 113),(R (R Z5449 u91 91) u112 112),Z263⟩,⟨(R Z1329 u28 28),Z3641,(R (R Z7015 u64 64) u128 128),(R Z1329 u28 28)⟩,⟨(R u39 Z2039 39),(R (R Z4452 u90 90) u112 112),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u113 Z2506 113),(R (R Z4891 u72 72) u124 124),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R u44 Z3066 44),Z5498,(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1569 29),Z3827,(R (R Z7572 u24 24) u88 88),(R u29 Z1569 29)⟩,⟨(R u10 Z2156 10),(R Z4656 u112 112),(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨(R u113 Z2555 113),(R Z5216 u79 79),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z883,(R (R (R Z3261 u95 95) u125 125) u128 128),(R (R Z5638 u90 90) u112 112),Z883⟩,⟨(R u44 (R u4 Z1827 4) 44),Z3885,(R u44 (R u4 Z1827 4) 44),(R u44 (R u4 Z1827 4) 44)⟩,⟨(R u45 Z2299 45),(R (R (R Z4796 u72 72) u84 84) u124 124),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R Z5275 u79 79),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u39 Z2807 39),(R (R Z5410 u84 84) u112 112),(R u65 Z126 65)⟩,⟨(R (R Z1142 u88 88) u94 94),Z3464,Z5852,(R (R Z1142 u88 88) u94 94)⟩,⟨Z1974,(R Z4227 u79 79),Z1974,Z1974⟩,⟨Z2382,(R (R Z4865 u72 72) u124 124),Z2382,Z2382⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z2959,Z5474,(R (R Z294 u72 72) u78 78)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z3735,(R (R Z7110 u24 24) u88 88),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u56 Z2046 56),Z4568,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u113 Z2511 113),(R (R Z4896 u72 72) u112 112),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u4 Z360 4),(R (R Z3182 u61 61) u64 64),(R Z5507 u124 124),(R u4 Z360 4)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z3861,(R (R Z7664 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2186 u74 74) u108 108),(R (R Z4770 u72 72) u79 79),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨(R u113 Z2603 113),(R Z5221 u79 79),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z933 u84 84) u90 90),Z3331,(R Z5652 u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨(R (R Z1866 u68 68) u108 108),(R (R Z3984 u72 72) u79 79),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u109 Z2315 109),(R Z4806 u72 72),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u56 Z2745 56),(R Z5292 u79 79),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10396 ok10396)
