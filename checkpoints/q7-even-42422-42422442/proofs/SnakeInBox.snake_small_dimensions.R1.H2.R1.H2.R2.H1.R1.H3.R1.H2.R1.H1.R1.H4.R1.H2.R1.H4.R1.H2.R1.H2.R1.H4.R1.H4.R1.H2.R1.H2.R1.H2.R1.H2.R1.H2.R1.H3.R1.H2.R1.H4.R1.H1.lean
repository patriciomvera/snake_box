import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s27839 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162391) (lf 57349) (lf 57349)) (node (lf 3825606693) (lf 1080976071694614604) (lf 3825606693) (lf 3825606693)) (node (lf 1153027620231151792) (lf 1130500273425743892) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 876645) (lf 8707745990788493377558) (lf 876645) (lf 876645))) (node (node (lf 1677795333) (lf 3391821) (lf 1677795333) (lf 1677795333)) (node (lf 7010555477762724118670) (lf 1080963973643681808) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128106595131529) (lf 1130533262130511942) (lf 128106595131529) (lf 128106595131529)) (node (lf 9224444023324234301610) (lf 1071984265669754916) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013723795) (lf 83567380201488) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025317) (lf 9298023787849274884120) (lf 134702591025317) (lf 134702591025317)) (node (lf 44535388905489) (lf 7674674271766769500168) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507192074449) (lf 1044953873154506808) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 84122774184073) (lf 1008913530458210348) (lf 84122774184073) (lf 84122774184073)) (node (lf 499763) (lf 8855301945472603127860) (lf 499763) (lf 499763)) (node (lf 9076798002144061571222) (lf 7305649321597894688782) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2089211) (lf 1153052362329145452) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1597579) (lf 3522857) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 1144046257687216240) (lf 26941055082509) (lf 26941055082509)) (node (lf 11953940561512599404548) (lf 1130534359360454692) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1925283) (lf 9002758795676143108132) (lf 1925283) (lf 1925283))) (node (node (lf 11476770955) (lf 3490139) (lf 11476770955) (lf 11476770955)) (node (lf 62125695688721) (lf 1008918473160097808) (lf 62125695688721) (lf 62125695688721)) (node (lf 1663115) (lf 140754334449752) (lf 1663115) (lf 1663115)) (node (lf 139104396091621) (lf 9076590809066900946982) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1253525) (lf 117658683621392) (lf 1253525) (lf 1253525)) (node (lf 93696104730989123407855654) (lf 8855446045267516456984) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101206729) (lf 8707754990291166740488) (lf 15101206729) (lf 15101206729)) (node (lf 9445818464106941382832) (lf 9002902928456405270596) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12617678988) (lf 878307492533633076) (lf 12617678988) (lf 12617678988)) (node (lf 2056363) (lf 7527172407557188288576) (lf 2056363) (lf 2056363)) (node (lf 123709622509769) (lf 1044936278149627918) (lf 123709622509769) (lf 123709622509769)) (lf 2089087))) (node (node (node (lf 13221568645) (lf 3522871) (lf 13221568645) (lf 13221568645)) (node (lf 103915728511117) (lf 810742494416699408) (lf 103915728511117) (lf 103915728511117)) (node (lf 15503777927) (lf 828759096714264624) (lf 15503777927) (lf 15503777927)) (node (lf 16443547845) (lf 7674674287159932289060) (lf 16443547845) (lf 16443547845))) (node (node (lf 918828891447050372) (lf 3309935) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105564995961004) (lf 7379472332187444281368) (lf 105564995961004) (lf 105564995961004)) (node (lf 112713566560397) (lf 7674485120582419595272) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 7674674293757002055728) (lf 1957999) (lf 1957999))) (node (node (lf 100615582834823) (lf 783715955561054232) (lf 100615582834823) (lf 100615582834823)) (node (lf 135801968320663) (lf 7379562415175108132908) (lf 135801968320663) (lf 135801968320663)) (node (lf 14161584277) (lf 1153051256106614792) (lf 14161584277) (lf 14161584277)) (node (lf 2023543) (lf 7969930297422576746566) (lf 2023543) (lf 2023543))) (node (node (lf 6510092305) (lf 963870386754863158) (lf 6510092305) (lf 6510092305)) (node (lf 16980091053) (lf 8265105225299742343240) (lf 16980091053) (lf 16980091053)) (node (lf 1728715) (lf 1044925283435839508) (lf 1728715) (lf 1728715)) (lf 141304358904001))) (node (node (node (lf 4764917767) (lf 3227973) (lf 4764917767) (lf 4764917767)) (node (lf 61026049777679) (lf 1080959575597105168) (lf 61026049777679) (lf 61026049777679)) (node (lf 12101460473106039095304) (lf 1130533261190987832) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16040911015) (lf 1044943976207532068) (lf 16040911015) (lf 16040911015))) (node (node (lf 1140957193) (lf 3219847) (lf 1140957193) (lf 1140957193)) (node (lf 31339638579237) (lf 7527082313574408159256) (lf 31339638579237) (lf 31339638579237)) (node (lf 16040845521) (lf 1044925282630533128) (lf 16040845521) (lf 16040845521)) (node (lf 17114718383) (lf 9076770958549554233392) (lf 17114718383) (lf 17114718383))) (node (node (lf 1677910025) (lf 1134990677303123992) (lf 1677910025) (lf 1677910025)) (node (lf 4362543157) (lf 8855301942174068244526) (lf 4362543157) (lf 4362543157)) (node (lf 65426915254295) (lf 7674638245168773726220) (lf 65426915254295) (lf 65426915254295)) (node (lf 1144050111280234678) (lf 140753059315792) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1368103) (lf 1135012670153392192) (lf 1368103) (lf 1368103)) (node (lf 12819292335) (lf 1130534357481406472) (lf 12819292335) (lf 12819292335)) (node (lf 1827031) (lf 1044925283570057238) (lf 1827031) (lf 1827031)) (lf 3326211)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359007) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1333096279248781348) (lf 1135019264605519939) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 581699) (lf 140754333892628) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 1062977065475473430) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 79791760533807327459983364) (lf 3178833) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8781505959783715618958) (lf 963875879145439248) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128107668906121) (lf 140754334302278) (lf 128107668906121) (lf 128107668906121)) (node (lf 68727060930605) (lf 8781713118765142343716) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10182836929063844724740) (lf 98966985670672) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002857885867424759972) (lf 8855337958876459368472) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53331750363153) (lf 9076626821371245559816) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507191877809) (lf 1108013064030961720) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 119309428007063) (lf 1135001672419401772) (lf 119309428007063) (lf 119309428007063)) (node (lf 516139) (lf 9298077846437966217268) (lf 516139) (lf 516139)) (node (lf 1777753) (lf 8707601871202370748430) (lf 1777753) (lf 1777753)) (node (lf 14020088513050675347548) (lf 1153056760509939822) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1089541) (lf 3457325) (lf 1089541) (lf 1089541)) (node (lf 90671650296583557193433100) (lf 783709901133381648) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1630279) (lf 1130500274633703462) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 7231916400593078714404) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 3514795) (lf 1155085) (lf 1155085)) (node (lf 35737416605713) (lf 1008923970718318608) (lf 35737416605713) (lf 35737416605713)) (node (lf 59928820162629) (lf 138005219967094) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091565) (lf 9076626837863919976486) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 12147925125) (lf 123158389325840) (lf 12147925125) (lf 12147925125)) (node (lf 135802102669491) (lf 9372026936926361485336) (lf 135802102669491) (lf 135802102669491)) (node (lf 132505178579145) (lf 1044949471886704648) (lf 132505178579145) (lf 132505178579145)) (node (lf 16577896691) (lf 1044949475913236548) (lf 16577896691) (lf 16577896691))) (node (node (lf 12617678988) (lf 963869287243235380) (lf 12617678988) (lf 12617678988)) (node (lf 8389140541) (lf 7896125303430559924288) (lf 8389140541) (lf 8389140541)) (node (lf 15101272217) (lf 1062977064938602510) (lf 15101272217) (lf 15101272217)) (lf 141304358953199))) (node (node (node (lf 11074183301) (lf 3473723) (lf 11074183301) (lf 11074183301)) (node (lf 130303739076749) (lf 918828887084204048) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933166964805) (lf 1130517867491098672) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986864231) (lf 8781478931584518651940) (lf 7986864231) (lf 7986864231))) (node (node (lf 11745222795) (lf 3441009) (lf 11745222795) (lf 11745222795)) (node (lf 131954281685166) (lf 9297933715856727310360) (lf 131954281685166) (lf 131954281685166)) (node (lf 130305886822541) (lf 6789068426640514777096) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203907735787) (lf 9002839867066505691184) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 118209782145159) (lf 864780748853870616) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076626847213796245654) (lf 8855301941074556616748) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16443449493) (lf 7674485122781442850828) (lf 16443449493) (lf 16443449493)) (node (lf 7986798679) (lf 1153035867104346182) (lf 7986798679) (lf 7986798679))) (node (node (lf 1351843) (lf 900825483422752832) (lf 1351843) (lf 1351843)) (node (lf 4362592303) (lf 1130484879457419272) (lf 4362592303) (lf 4362592303)) (node (lf 6510321741) (lf 8707691946493453205524) (lf 6510321741) (lf 6510321741)) (lf 141304224555201))) (node (node (node (lf 11208302727) (lf 3162439) (lf 11208302727) (lf 11208302727)) (node (lf 91277957943850287122137102) (lf 900818886352863248) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 110514274869385) (lf 140754334187576) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789404873) (lf 7969930278730879074340) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5435957261) (lf 3441021) (lf 5435957261) (lf 5435957261)) (node (lf 64325255864341) (lf 9297969744653746339864) (lf 64325255864341) (lf 64325255864341)) (node (lf 14966907023) (lf 6789149491433807593480) (lf 14966907023) (lf 14966907023)) (node (lf 62129856946225) (lf 9076861030542101807152) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 48929945346057) (lf 1144021517937393688) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362543129) (lf 8855355985369596788782) (lf 4362543129) (lf 4362543129)) (node (lf 103367511432038939215151126) (lf 9076861010750892507148) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986913337) (lf 1099005866923688024) (lf 7986913337) (lf 7986913337))) (node (node (lf 100617059360903) (lf 1144019866924638272) (lf 100617059360903) (lf 100617059360903)) (node (lf 4362592313) (lf 1130494775330652172) (lf 4362592313) (lf 4362592313)) (node (lf 6510288977) (lf 9076536757075279380502) (lf 6510288977) (lf 6510288977)) (lf 3178761)))) (node (node (node (node (lf 1335429) (lf 3227943) (lf 1335429) (lf 1335429)) (node (lf 3154485291) (lf 1135024762163740739) (lf 3154485291) (lf 3154485291)) (node (lf 1630403) (lf 140754333909014) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 6789149506826970382372) (lf 1876163) (lf 1876163))) (node (node (lf 900803497552822404) (lf 3359063) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 35737416622125) (lf 1144019866924613648) (lf 35737416622125) (lf 35737416622125)) (node (lf 8560262138234951729288) (lf 1130534362313244752) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 110016824881924623630630988) (lf 9076897052742051069988) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1243022086067363844) (lf 105557613084688) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 9002857885867424645268) (lf 8265060162915189489688) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12396644407632368042000) (lf 7969876220142187741192) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 141303419347153) (lf 1153051259327840312) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 119309428007049) (lf 819750800632234030) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548467) (lf 8265006136212335362102) (lf 1548467) (lf 1548467)) (node (lf 5973401625) (lf 1153011674090078222) (lf 5973401625) (lf 5973401625)) (lf 114852565098911132447113276))) (node (node (node (lf 4630585349) (lf 3309873) (lf 4630585349) (lf 4630585349)) (node (lf 90673421238057828838834188) (lf 900803493189845008) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 98531217821732469624815622) (lf 1130517866820010022) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6778560549) (lf 1044931881579446308) (lf 6778560549) (lf 6778560549))) (node (node (lf 9887797105876965343236) (lf 3342691) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7583834161) (lf 1080987063388209168) (lf 7583834161) (lf 7583834161)) (node (lf 100344827939109294114947140) (lf 140754334613612) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307497500845) (lf 1062977066549215270) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1237015) (lf 138549404860432) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 8855220876281263800364) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761491) (lf 1044953869933281288) (lf 1761491) (lf 1761491)) (node (lf 9224480056519836713138) (lf 1044953873959813188) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 532505) (lf 1008913530995081268) (lf 532505) (lf 532505)) (node (lf 12953559221) (lf 8265105220901695832128) (lf 12953559221) (lf 12953559221)) (node (lf 778333) (lf 6789077440436839301140) (lf 778333) (lf 778333)) (lf 9445881521099734106302))) (node (node (node (lf 1006706695) (lf 3375425) (lf 1006706695) (lf 1006706695)) (node (lf 8707709976289488486540) (lf 1135001672419213328) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933166964745) (lf 1130534360165761072) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986798631) (lf 7305793448880598712356) (lf 7986798631) (lf 7986798631))) (node (node (lf 1140973581) (lf 3375481) (lf 1140973581) (lf 1140973581)) (node (lf 7717953587) (lf 7527055291976643887128) (lf 7717953587) (lf 7717953587)) (node (lf 1062962225558880396) (lf 6789077433839769534472) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175194343) (lf 1153029268558086192) (lf 16175194343) (lf 16175194343))) (node (node (lf 7896026202252887867526) (lf 918817891968114712) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3825655861) (lf 8855401020266358947884) (lf 3825655861) (lf 3825655861)) (node (lf 134154915823764) (lf 6789140486433576091660) (lf 134154915823764) (lf 134154915823764)) (node (lf 140204310421687) (lf 1062977068696698950) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 3557138469) (lf 918841539252813888) (lf 3557138469) (lf 3557138469)) (node (lf 516151) (lf 1130500272620437512) (lf 516151) (lf 516151)) (node (lf 8523620447) (lf 1153051256911921172) (lf 8523620447) (lf 8523620447)) (lf 1157564759124213952))) (node (node (node (lf 13355835527) (lf 3293511) (lf 13355835527) (lf 13355835527)) (node (lf 105015240155303) (lf 1080962874132037648) (lf 105015240155303) (lf 105015240155303)) (node (lf 128107668906183) (lf 138004280148036) (lf 128107668906183) (lf 128107668906183)) (node (lf 128108541542600) (lf 9002947946860493013028) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 44533509398537) (lf 3359103) (lf 44533509398537) (lf 44533509398537)) (node (lf 93091568007182266614972436) (lf 8264961083723387158552) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 999913480043151502) (lf 9002758780282980319240) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1657386792662171696) (lf 1153055656837546032) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 5972893717) (lf 810742495423397932) (lf 5972893717) (lf 5972893717)) (node (lf 106115288719513) (lf 7084369478396991160372) (lf 106115288719513) (lf 106115288719513)) (node (lf 119311441649815) (lf 6124994650483552600078) (lf 119311441649815) (lf 119311441649815)) (node (lf 206716105818168) (lf 1153055659521900632) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 1035923583015338118) (lf 963880277192015939) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 141300197744825) (lf 1130517865075179532) (lf 141300197744825) (lf 141300197744825)) (node (lf 141302345490641) (lf 9076545764274534137878) (lf 141302345490641) (lf 141302345490641)) (lf 3195149)))) (node (node (node (node (lf 1335431) (lf 3375401) (lf 1335431) (lf 1335431)) (node (lf 15772016811) (lf 1135030262339436640) (lf 15772016811) (lf 15772016811)) (node (lf 11953940561512800755778) (lf 1130511269615927332) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1892547) (lf 7969741127546529169444) (lf 1892547) (lf 1892547))) (node (node (lf 109961364447364) (lf 3277145) (lf 109961364447364) (lf 109961364447364)) (node (lf 3288719377) (lf 1080973869248479248) (lf 3288719377) (lf 3288719377)) (node (lf 1679563) (lf 138004280311896) (lf 1679563) (lf 1679563)) (node (lf 132507057873069) (lf 7674638259462424887334) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12147925139) (lf 109964249595920) (lf 12147925139) (lf 12147925139)) (node (lf 65424767508503) (lf 8265105198911463276568) (lf 65424767508503) (lf 65424767508503)) (node (lf 101553901350691461164236816) (lf 1153029265873731592) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 141303419314353) (lf 7674737355146901635140) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 7969822186296669536392) (lf 1144009973803499566) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1564843) (lf 8265060179407863906358) (lf 1564843) (lf 1564843)) (node (lf 12691792317210438467608) (lf 8707655914397899292686) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 9445872513900345131196))) (node (node (node (lf 4630814725) (lf 3473717) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577771) (lf 1080947480969019408) (lf 130304007577771) (lf 130304007577771)) (node (lf 127008023060679) (lf 1130534359494672422) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241445) (lf 9076590807967389319204) (lf 15638241445) (lf 15638241445))) (node (node (lf 13758472331) (lf 3309933) (lf 13758472331) (lf 13758472331)) (node (lf 106114751783085) (lf 1144046255204073488) (lf 106114751783085) (lf 106114751783085)) (node (lf 100344827939109294114897932) (lf 6493884492663606050824) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8855504637150434525356) (lf 1153052357631524902) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5838921751) (lf 139646432993296) (lf 5838921751) (lf 5838921751)) (node (lf 135801968418983) (lf 9297969755648862617644) (lf 135801968418983) (lf 135801968418983)) (node (lf 14430134419) (lf 1099005861554978824) (lf 14430134419) (lf 14430134419)) (node (lf 16443662517) (lf 1108013064836268100) (lf 16443662517) (lf 16443662517))) (node (node (lf 794689) (lf 1144013272338382900) (lf 794689) (lf 794689)) (node (lf 12685058221) (lf 9298167925027583557696) (lf 12685058221) (lf 12685058221)) (node (lf 12765696389844770111562) (lf 6789140490831622602772) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 141304359002353))) (node (node (node (lf 1543626759) (lf 3522881) (lf 1543626759) (lf 1543626759)) (node (lf 26941189316623) (lf 900815587817930768) (lf 26941189316623) (lf 26941189316623)) (node (lf 48933703852041) (lf 1130512370469748792) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638257863) (lf 9002893903664964468772) (lf 15638257863) (lf 15638257863))) (node (node (lf 26939175854089) (lf 3473785) (lf 26939175854089) (lf 26939175854089)) (node (lf 12282388627) (lf 9297942723055982067736) (lf 12282388627) (lf 12282388627)) (node (lf 14027415695) (lf 6493992579054663139336) (lf 14027415695) (lf 14027415695)) (node (lf 17114718443) (lf 9002947953457562779696) (lf 17114718443) (lf 17114718443))) (node (node (lf 1677910037) (lf 1008913529116033048) (lf 1677910037) (lf 1677910037)) (node (lf 3825655833) (lf 8264952088618760306734) (lf 3825655833) (lf 3825655833)) (node (lf 48934106587207) (lf 7969732107153134878732) (lf 48934106587207) (lf 48934106587207)) (node (lf 140204310192311) (lf 1044953874765119568) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1026919682631049378) (lf 1008911876090257472) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1040447) (lf 1130517864806744072) (lf 1040447) (lf 1040447)) (node (lf 1040479) (lf 7231862349700968775702) (lf 1040479) (lf 1040479)) (lf 3162371))) (node (node (node (lf 7305658333200028598407) (lf 3457353) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131403519221903) (lf 900819985864507408) (lf 131403519221903) (lf 131403519221903)) (node (lf 128107132035269) (lf 140754334285892) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976939) (lf 8707836070477622345764) (lf 7449976939) (lf 7449976939))) (node (node (lf 3422740499) (lf 3473791) (lf 3422740499) (lf 3422740499)) (node (lf 134702322573461) (lf 7527136356769936703512) (lf 134702322573461) (lf 134702322573461)) (node (lf 1071978770662473870) (lf 1044931879700398088) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507192107241) (lf 1044943977549709368) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5972893705) (lf 864785690951942188) (lf 5972893705) (lf 5972893705)) (node (lf 101717040857240) (lf 7379562419573154644020) (lf 101717040857240) (lf 101717040857240)) (node (lf 135804653068487) (lf 6125057700878335901710) (lf 135804653068487) (lf 135804653068487)) (node (lf 206715971371064) (lf 140753462165614) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 2617548809) (lf 1135017070347386952) (lf 2617548809) (lf 2617548809)) (node (lf 141300197728433) (lf 138004279705614) (lf 141300197728433) (lf 141300197728433)) (node (lf 140752589668568) (lf 1153018271696814102) (lf 140752589668568) (lf 140752589668568)) (lf 3162383))))) (node (node (node (node (node (lf 90117) (lf 3227927) (lf 90117) (lf 90117)) (node (lf 3288637449) (lf 1080976068271767619) (lf 3288637449) (lf 3288637449)) (node (lf 1153027620231119024) (lf 1130512368053829652) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 827459) (lf 8707800033984021921814) (lf 827459) (lf 827459))) (node (node (lf 40133852274697) (lf 3440973) (lf 40133852274697) (lf 40133852274697)) (node (lf 8781505959783715651750) (lf 1135007169977434128) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128107668971721) (lf 1130534361642156102) (lf 128107668971721) (lf 128107668971721)) (node (lf 1941613) (lf 1099005863434027044) (lf 1941613) (lf 1941613))) (node (node (lf 14161207443) (lf 107212584452112) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025301) (lf 9371810764144247308312) (lf 134702591025301) (lf 134702591025301)) (node (lf 62128917192781) (lf 7969822176946659196936) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192074417) (lf 8781623057767711047736) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 101715094462613) (lf 1080958479508570156) (lf 101715094462613) (lf 101715094462613)) (node (lf 499755) (lf 9298023803242437673012) (lf 499755) (lf 499755)) (node (lf 9076770979996205891734) (lf 7674584203072756809742) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056435) (lf 9076897092324469669996) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1335443) (lf 3375405) (lf 1335443) (lf 1335443)) (node (lf 59926672416805) (lf 1144046255204073539) (lf 59926672416805) (lf 59926672416805)) (node (lf 13758963909) (lf 1130537657895387172) (lf 13758963909) (lf 13758963909)) (node (lf 1990851) (lf 9076545771971115532324) (lf 1990851) (lf 1990851))) (node (node (lf 13624254603) (lf 3318163) (lf 13624254603) (lf 13624254603)) (node (lf 4362477613) (lf 1080976068271767568) (lf 4362477613) (lf 4362477613)) (node (lf 1679437) (lf 138004548878444) (lf 1679437) (lf 1679437)) (node (lf 132507057823949) (lf 1153018272770555942) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 99516071190661) (lf 123151745048592) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407855638) (lf 9298167903037351002136) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16174948553) (lf 9076689871766028861448) (lf 16174948553) (lf 16174948553)) (node (lf 9445818463007429755056) (lf 9076689904751377694788) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1212556) (lf 900827139937992756) (lf 1212556) (lf 1212556)) (node (lf 1126004373065187498) (lf 8265042170506912530496) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 123709622509721) (lf 1153022669206519822) (lf 123709622509721) (lf 123709622509721)) (lf 14093884496544902529086))) (node (node (node (lf 10000375941) (lf 3359035) (lf 10000375941) (lf 10000375941)) (node (lf 130304812916909) (lf 819749693805658128) (lf 130304812916909) (lf 130304812916909)) (node (lf 8486466154191170060422) (lf 1130504673351368752) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547813) (lf 7969822192339821985828) (lf 16443547813) (lf 16443547813))) (node (node (lf 1171471) (lf 3342703) (lf 1171471) (lf 1171471)) (node (lf 1080969475564880044) (lf 7895981166252251250712) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 130306155323589) (lf 1044913188002447368) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826572574767) (lf 7969822198936891752496) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118207768879239) (lf 810737553325326360) (lf 118207768879239) (lf 118207768879239)) (node (lf 7010591510958326464662) (lf 7527136367765052981292) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16443400341) (lf 1153056753664835592) (lf 16443400341) (lf 16443400341)) (node (lf 7986896983) (lf 1044949476047454278) (lf 7986896983) (lf 7986896983))) (node (node (lf 1297089473536000016) (lf 1008906383028650038) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 2072765) (lf 8855446073854818779212) (lf 2072765) (lf 2072765)) (node (lf 2056403) (lf 8707655917696434176020) (lf 2056403) (lf 2056403)) (lf 141304358772929))) (node (node (node (lf 4765048839) (lf 3260741) (lf 4765048839) (lf 4765048839)) (node (lf 91277957943850287122169894) (lf 1135002771930857488) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912455614661) (lf 1130534360702631992) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781959) (lf 9002902910864219226148) (lf 16577781959) (lf 16577781959))) (node (node (lf 26939175837705) (lf 3375485) (lf 26939175837705) (lf 26939175837705)) (node (lf 64324987412517) (lf 7896017195049270280216) (lf 64324987412517) (lf 64324987412517)) (node (lf 16040730767) (lf 8781388844198808289288) (lf 16040730767) (lf 16040730767)) (node (lf 9372026984762366017710) (lf 1153040263674527792) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3825410071) (lf 1135014318682636312) (lf 3825410071) (lf 3825410071)) (node (lf 466997) (lf 9298023799943902789678) (lf 466997) (lf 466997)) (node (lf 65426780905495) (lf 7969786150348663422988) (lf 65426780905495) (lf 65426780905495)) (node (lf 1112522164304265398) (lf 9076861048134287851600) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 3691372583) (lf 1135012667535679552) (lf 3691372583) (lf 3691372583)) (node (lf 17114325175) (lf 1130538755527983112) (lf 17114325175) (lf 17114325175)) (node (lf 17114587351) (lf 8707601875600417259542) (lf 17114587351) (lf 17114587351)) (lf 3449251)))) (node (node (node (node (lf 1106053) (lf 3490079) (lf 1106053) (lf 1106053)) (node (lf 1333096278577676296) (lf 1144026463994478659) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 614467) (lf 738672810515529750) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 9076861016248450646038) (lf 1892581) (lf 1892581))) (node (node (lf 110511187370119) (lf 3211601) (lf 110511187370119) (lf 110511187370119)) (node (lf 8781505959233624260750) (lf 1008911876090232848) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8560262142083443769540) (lf 1130522267685158992) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129722466349) (lf 9003074047650059616292) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1243006692703223812) (lf 98960543219728) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 9002857885867424759956) (lf 9298059816646293913624) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 62127843385361) (lf 1153022668803866632) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303419347177) (lf 140753059119160) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 101715094446217) (lf 1144008874291871788) (lf 101715094446217) (lf 101715094446217)) (node (lf 417835) (lf 8855446060660679245876) (lf 417835) (lf 417835)) (node (lf 6510288983) (lf 8781388847497343172622) (lf 6510288983) (lf 6510288983)) (lf 14020088513050675347516))) (node (node (node (lf 872488965) (lf 3522861) (lf 872488965) (lf 872488965)) (node (lf 90673421238059478307651620) (lf 810731499300257808) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12027736550504451858498) (lf 1130504672680280102) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7852630117) (lf 7305703376888051138596) (lf 7852630117) (lf 7852630117))) (node (node (lf 24740152582155) (lf 3162467) (lf 24740152582155) (lf 24740152582155)) (node (lf 62126769446957) (lf 1080981565829988368) (lf 62126769446957) (lf 62126769446957)) (node (lf 44535388872717) (lf 17181925608) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057627309) (lf 1153022670817132582) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1220741) (lf 131952334995472) (lf 1220741) (lf 1220741)) (node (lf 105015777091751) (lf 9372080980121890029592) (lf 105015777091751) (lf 105015777091751)) (node (lf 132506252353741) (lf 8707800026287440527368) (lf 132506252353741) (lf 132506252353741)) (node (lf 16443662515) (lf 8707800059272789360708) (lf 16443662515) (lf 16443662515))) (node (node (lf 188431) (lf 963869282075697204) (lf 188431) (lf 188431)) (node (lf 4094074925) (lf 8265060184905422045248) (lf 4094074925) (lf 4094074925)) (node (lf 14564270233) (lf 9076861011850404134926) (lf 14564270233) (lf 14564270233)) (lf 141304358953183))) (node (node (node (lf 13221666949) (lf 3506491) (lf 13221666949) (lf 13221666949)) (node (lf 6936768500368374268044) (lf 963864884028997648) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 40136939708425) (lf 1130522265537675312) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927751) (lf 9002839860469435924516) (lf 7449927751) (lf 7449927751))) (node (node (lf 11745222791) (lf 3457393) (lf 11745222791) (lf 11745222791)) (node (lf 131954281685164) (lf 6641611576436974796824) (lf 131954281685164) (lf 131954281685164)) (node (lf 1062963875027697860) (lf 7969660047360073564168) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16175194347) (lf 9076626843361478115376) (lf 16175194347) (lf 16175194347))) (node (node (lf 819738705199775878) (lf 864774695835664408) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9076653869361651826838) (lf 9298023798844391161900) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16443285653) (lf 8707502790911056789516) (lf 16443285653) (lf 16443285653)) (node (lf 7986667575) (lf 1044953874094030918) (lf 7986667575) (lf 7986667575))) (node (node (lf 1368227) (lf 900827140743299136) (lf 1368227) (lf 1368227)) (node (lf 532543) (lf 1130485978969063432) (lf 532543) (lf 532543)) (node (lf 8389402717) (lf 8707754996888236507156) (lf 8389402717) (lf 8389402717)) (lf 141303419248833))) (node (node (node (lf 13355786375) (lf 3211591) (lf 13355786375) (lf 13355786375)) (node (lf 97318524510375) (lf 918833285130780688) (lf 97318524510375) (lf 97318524510375)) (node (lf 119311039013063) (lf 1130512371275055172) (lf 119311039013063) (lf 119311039013063)) (node (lf 1080992019110461640) (lf 1044949473765752868) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 44533509398541) (lf 3473789) (lf 44533509398541) (lf 44533509398541)) (node (lf 93089501971846011145191444) (lf 9371756720948718764056) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16040648847) (lf 7674593206973476683784) (lf 16040648847) (lf 16040648847)) (node (lf 62129856716849) (lf 1153051258790969392) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 48932092846103) (lf 783720904101576748) (lf 48932092846103) (lf 48932092846103)) (node (lf 466969) (lf 8855446057362144362542) (lf 466969) (lf 466969)) (node (lf 119311441748167) (lf 1153051256375050252) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986683961) (lf 1108013066178445400) (lf 7986683961) (lf 7986683961))) (node (node (lf 127005875364007) (lf 1144021520621748288) (lf 127005875364007) (lf 127005875364007)) (node (lf 4362543153) (lf 1130500272888872972) (lf 4362543153) (lf 4362543153)) (node (lf 12986944728738600517712) (lf 1153011674626949142) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3211529)))) (node (node (node (node (lf 1597573) (lf 3260711) (lf 1597573) (lf 1597573)) (node (lf 11745468587) (lf 1144031961552699459) (lf 11745468587) (lf 11745468587)) (node (lf 1663171) (lf 1130494776941264932) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 7231871364596804927524) (lf 1876131) (lf 1876131))) (node (node (lf 109960357789828) (lf 3424599) (lf 109960357789828) (lf 109960357789828)) (node (lf 26941189365777) (lf 918844280247222288) (lf 26941189365777) (lf 26941189365777)) (node (lf 8560262142083443769480) (lf 1130537660848177232) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 110016382146554406048989228) (lf 1153056755543883812) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10268876947) (lf 107215269134352) (lf 10268876947) (lf 10268876947)) (node (lf 1499191) (lf 8855355973274968883224) (lf 1499191) (lf 1499191)) (node (lf 12396716465226405969936) (lf 1044942874816839688) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 141303419347121) (lf 1153052358839484472) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 828746454143238280) (lf 864786796906020910) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548459) (lf 8855301946572114755638) (lf 1548459) (lf 1548459)) (node (lf 6510288969) (lf 6494001589552452780046) (lf 6510288969) (lf 6510288969)) (lf 141304224719085))) (node (node (node (lf 1409392645) (lf 3375413) (lf 1409392645) (lf 1409392645)) (node (lf 90673421238059478307602444) (lf 918817891967762448) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12027736550504384708614) (lf 1130522264866586662) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906709733) (lf 8707655926492527198244) (lf 15906709733) (lf 15906709733))) (node (node (lf 81000834017446539126980612) (lf 3178861) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7583703057) (lf 1135030259721961488) (lf 7583703057) (lf 7583703057)) (node (lf 100344237589254090412032012) (lf 140754334679156) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127393965) (lf 1099005863568244774) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3691192343) (lf 138546787147792) (lf 3691192343) (lf 3691192343)) (node (lf 135802102669479) (lf 7084360466799689891884) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990867) (lf 8707836055084459556872) (lf 1990867) (lf 1990867)) (node (lf 2007157) (lf 8707836088069808390212) (lf 2007157) (lf 2007157))) (node (node (lf 794649) (lf 1080962877555081268) (lf 794649) (lf 794649)) (node (lf 12953559213) (lf 8855401031261475225664) (lf 12953559213) (lf 12953559213)) (node (lf 761939) (lf 7969669061156398088212) (lf 761939) (lf 761939)) (lf 9445881521099733975230))) (node (node (node (lf 1543577607) (lf 3408193) (lf 1543577607) (lf 1543577607)) (node (lf 8707709974640019669132) (lf 1144008871808172048) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933703852101) (lf 1130537658700693552) (lf 48933703852101) (lf 48933703852101)) (node (lf 6912794663) (lf 7674728330355460833316) (lf 6912794663) (lf 6912794663))) (node (node (lf 26939175854093) (lf 3408249) (lf 26939175854093) (lf 26939175854093)) (node (lf 12282405043) (lf 7895990173451506008088) (lf 12282405043) (lf 12282405043)) (node (lf 1062963875027648652) (lf 7969669054559328321544) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 17114734831) (lf 1153030368069730352) (lf 17114734831) (lf 17114734831))) (node (node (lf 963870386017198214) (lf 963853888912908312) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 31339772813337) (lf 8855446056262632734764) (lf 31339772813337) (lf 31339772813337)) (node (lf 134154513055892) (lf 7231862344203410636812) (lf 134154513055892) (lf 134154513055892)) (node (lf 135805995245751) (lf 140753059233862) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 99517413499013) (lf 963875884313002048) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523341879) (lf 1130504670667014152) (lf 8523341879) (lf 8523341879)) (node (lf 794719) (lf 6125057705276382412822) (lf 794719) (lf 794719)) (lf 9482770506746634698944))) (node (node (node (lf 11208417415) (lf 3342663) (lf 11208417415) (lf 11208417415)) (node (lf 97318524477583) (lf 1135006070465789968) (lf 97318524477583) (lf 97318524477583)) (node (lf 119310502125705) (lf 1130533261996294212) (lf 119310502125705) (lf 119310502125705)) (node (lf 131957033582792) (lf 9076734923155465437220) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 5436219409) (lf 3383707) (lf 5436219409) (lf 5436219409)) (node (lf 93091568025198314593222676) (lf 8855256894083166552088) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1071971074081079438) (lf 6789194527430081380360) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 13577312605488510795824) (lf 1153056756349190192) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 31337759285257) (lf 878300894926897196) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288703129) (lf 7896026217641687826484) (lf 106115288703129) (lf 106115288703129)) (node (lf 135804250415255) (lf 6493929531958414721038) (lf 135804250415255) (lf 135804250415255)) (node (lf 1693418338862694456) (lf 1153056759033544792) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1035927981061849222) (lf 1080973869248479299) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 141300197744817) (lf 138004279689228) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345441489) (lf 6789194535126662774806) (lf 141302345441489) (lf 141302345441489)) (lf 3244301)))) (node (node (node (node (lf 1597575) (lf 3408169) (lf 1597575) (lf 1597575)) (node (lf 8633859947400709554314) (lf 1144037461594194016) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 11953832472922519257092) (lf 1130517866685792292) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1892515) (lf 1044926384021225508) (lf 1892515) (lf 1892515))) (node (node (lf 1138699) (lf 3342681) (lf 1138699) (lf 1138699)) (node (lf 7583703087) (lf 1135017065582231568) (lf 7583703087) (lf 7583703087)) (node (lf 15772262603) (lf 1130533263338471512) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639757) (lf 7969786164642314584102) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1220755) (lf 112161125400592) (lf 1220755) (lf 1220755)) (node (lf 65424633258023) (lf 8855401009271242670104) (lf 65424633258023) (lf 65424633258023)) (node (lf 14027432137) (lf 7674737322161552801800) (lf 14027432137) (lf 14027432137)) (node (lf 132506789224625) (lf 7969885260326791331908) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 972878684850667656) (lf 819754099167117364) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 2056383) (lf 8265105215404137693238) (lf 2056383) (lf 2056383)) (node (lf 15101272279) (lf 8781442890692871716878) (lf 15101272279) (lf 15101272279)) (lf 1153060609606975676))) (node (node (node (lf 9463472261) (lf 3359031) (lf 9463472261) (lf 9463472261)) (node (lf 103915728511141) (lf 1134990677302771728) (lf 103915728511141) (lf 103915728511141)) (node (lf 118210990497927) (lf 1130537658029604902) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443613413) (lf 1153018272636338212) (lf 16443613413) (lf 16443613413))) (node (node (lf 11610988677) (lf 3211631) (lf 11610988677) (lf 11610988677)) (node (lf 132503030849709) (lf 1144052852273938448) (lf 132503030849709) (lf 132503030849709)) (node (lf 114912724082885) (lf 7674476113383164837896) (lf 114912724082885) (lf 114912724082885)) (node (lf 9298240007368015970476) (lf 9076897053841562697766) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 84023517546404981246148614) (lf 139651063988240) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135801968418967) (lf 7084369473998944649260) (lf 135801968418967) (lf 135801968418967)) (node (lf 14564352197) (lf 1108013060809736200) (lf 14564352197) (lf 14564352197)) (node (lf 16980549861) (lf 140753059217476) (lf 16980549861) (lf 16980549861))) (node (node (lf 4362280977) (lf 1144013269854871604) (lf 4362280977) (lf 4362280977)) (node (lf 1548469) (lf 9371954901322555981888) (lf 1548469) (lf 1548469)) (node (lf 1827027) (lf 7231862348601457147924) (lf 1827027) (lf 1827027)) (lf 141304359002337))) (node (node (node (lf 2617368583) (lf 3547567) (lf 2617368583) (lf 2617368583)) (node (lf 61026184060967) (lf 918829986595848208) (lf 61026184060967) (lf 61026184060967)) (node (lf 12101460473106039095364) (lf 1130517868027969592) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15638257831) (lf 9076680879959936892964) (lf 15638257831) (lf 15638257831))) (node (node (lf 44531361898505) (lf 3506553) (lf 44531361898505) (lf 44531361898505)) (node (lf 16308953267) (lf 6715425574329711493144) (lf 16308953267) (lf 16308953267)) (node (lf 14966988999) (lf 6789140484234552836104) (lf 14966988999) (lf 14966988999)) (node (lf 16040943791) (lf 1153035865627951152) (lf 16040943791) (lf 16040943791))) (node (node (lf 13745439023113) (lf 1080953530968047640) (lf 13745439023113) (lf 13745439023113)) (node (lf 466999) (lf 8264961095818015064110) (lf 466999) (lf 466999)) (node (lf 52232775721031) (lf 1044925282898968588) (lf 52232775721031) (lf 52232775721031)) (node (lf 135805189939383) (lf 8707836094666878156880) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1026915284114751620) (lf 1008913531800387648) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953575607) (lf 1130522262853320712) (lf 12953575607) (lf 12953575607)) (node (lf 15101321431) (lf 7305649325995941199894) (lf 15101321431) (lf 15101321431)) (lf 3187075))) (node (node (node (lf 1122313) (lf 3490121) (lf 1122313) (lf 1122313)) (node (lf 96218744414351) (lf 918834384642424848) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912455598217) (lf 1130517868967493702) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040960235) (lf 9076770951952484466724) (lf 16040960235) (lf 16040960235))) (node (node (lf 10134659219) (lf 3506559) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447589) (lf 7896071238244798824472) (lf 103916265447589) (lf 103916265447589)) (node (lf 1712209) (lf 8707655911099364409352) (lf 1712209) (lf 1712209)) (node (lf 141303419363565) (lf 1153030368606601272) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 5973155865) (lf 878307491996762156) (lf 5973155865) (lf 5973155865)) (node (lf 105565532897432) (lf 7527136372163099492404) (lf 105565532897432) (lf 105565532897432)) (node (lf 135804116066455) (lf 6493992582353198022670) (lf 135804116066455) (lf 135804116066455)) (node (lf 1024123) (lf 1108019664321953908) (lf 1024123) (lf 1024123))) (node (node (lf 3825606695) (lf 1144024264971190339) (lf 3825606695) (lf 3825606695)) (node (lf 141300197695665) (lf 1130534357884059662) (lf 141300197695665) (lf 141300197695665)) (node (lf 140752589668560) (lf 7674674279463350894614) (lf 140752589668560) (lf 140752589668560)) (lf 3244303))))) (node (node (node (node (node (lf 155653) (lf 3277079) (lf 155653) (lf 155653)) (node (lf 3825508361) (lf 1080976073842098252) (lf 3825508361) (lf 3825508361)) (node (lf 1153027620096901296) (lf 1130522263658627092) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 827427) (lf 1044953870872805398) (lf 827427) (lf 827427))) (node (node (lf 4899086345) (lf 3457357) (lf 4899086345) (lf 4899086345)) (node (lf 8781442908838841073806) (lf 900825483422728208) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119311039013001) (lf 1130537660177088582) (lf 119311039013001) (lf 119311039013001)) (node (lf 68726792478765) (lf 1108013062688784420) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 945853788350218387) (lf 94568939094032) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 134702322458773) (lf 7527172385566955733016) (lf 134702322458773) (lf 134702322458773)) (node (lf 53331750395921) (lf 1044936277746974728) (lf 53331750395921) (lf 53331750395921)) (node (lf 141303419363537) (lf 1062977067757174840) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 101715094462601) (lf 1080958476085649452) (lf 101715094462601) (lf 101715094462601)) (node (lf 1007677) (lf 9371810779537410097204) (lf 1007677) (lf 1007677)) (node (lf 9076798002144061472918) (lf 7969732108252646506510) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056427) (lf 1153055660864077932) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1597587) (lf 3391789) (lf 1597587) (lf 1597587)) (node (lf 59926672416781) (lf 1144052852273938499) (lf 59926672416781) (lf 59926672416781)) (node (lf 13758931077) (lf 1130538757407031332) (lf 13758931077) (lf 13758931077)) (node (lf 1990819) (lf 1153012775078117412) (lf 1990819) (lf 1990819))) (node (node (lf 13624270987) (lf 3408225) (lf 13624270987) (lf 13624270987)) (node (lf 3288702993) (lf 1135019264605519888) (lf 3288702993) (lf 3288702993)) (node (lf 44535388921925) (lf 138004683096174) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057823917) (lf 7969822193439333613606) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10268876933) (lf 123156241842192) (lf 10268876933) (lf 10268876933)) (node (lf 101717107957927) (lf 9371954879332323426328) (lf 101717107957927) (lf 101717107957927)) (node (lf 16175079633) (lf 1153030365385375752) (lf 16175079633) (lf 16175079633)) (node (lf 1990771) (lf 1153030369411907652) (lf 1990771) (lf 1990771))) (node (node (lf 1540244) (lf 918833290969448500) (lf 1540244) (lf 1540244)) (node (lf 4362575925) (lf 8855337980866691924032) (lf 4362575925) (lf 4362575925)) (node (lf 119311441666201) (lf 1044949472289357838) (lf 119311441666201) (lf 119311441666201)) (lf 14093884496544902398014))) (node (node (node (lf 11074117765) (lf 3391803) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577741) (lf 864785690750451728) (lf 130304007577741) (lf 130304007577741)) (node (lf 1646665) (lf 1130511270421233712) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 1044936279626022948) (lf 15369543845) (lf 15369543845))) (node (node (lf 3154255887) (lf 3375473) (lf 3154255887) (lf 3154255887)) (node (lf 131953275027628) (lf 8264916047727113371672) (lf 131953275027628) (lf 131953275027628)) (node (lf 114912724033677) (lf 8707502788712033533960) (lf 114912724033677) (lf 114912724033677)) (node (lf 13503584177088541573222) (lf 1044936280431329328) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 118209782161559) (lf 810731500307120152) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651925158) (lf 7896071249239915102252) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16443449541) (lf 6051171644292049518604) (lf 16443449541) (lf 16443449541)) (node (lf 8523800663) (lf 8707800060372300988486) (lf 8523800663) (lf 8523800663))) (node (node (lf 303139) (lf 1080963977066709046) (lf 303139) (lf 303139)) (node (lf 1564735) (lf 9298167931624653324364) (lf 1564735) (lf 1564735)) (node (lf 2056395) (lf 7674674278363839266836) (lf 2056395) (lf 2056395)) (lf 141304224686305))) (node (node (node (lf 9597689991) (lf 3293509) (lf 9597689991) (lf 9597689991)) (node (lf 91277957880799342247591950) (lf 819754091852234768) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 119310502125765) (lf 1130537659237564472) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577781927) (lf 9076689887159191650340) (lf 16577781927) (lf 16577781927))) (node (node (lf 44531361882121) (lf 3391869) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339638464533) (lf 8264952076524132401176) (lf 31339638464533) (lf 31339638464533)) (node (lf 16040681671) (lf 9002749773083725561864) (lf 16040681671) (lf 16040681671)) (node (lf 1974385) (lf 1099005864239333424) (lf 1974385) (lf 1974385))) (node (node (lf 5972893719) (lf 1144003925751349272) (lf 5972893719) (lf 5972893719)) (node (lf 3825639449) (lf 7527172397661583638574) (lf 3825639449) (lf 3825639449)) (node (lf 103367511432038939215151174) (lf 8707800028486463782924) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1144050110474928310) (lf 1153051260938453072) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 6912598055) (lf 1135014321366990912) (lf 6912598055) (lf 6912598055)) (node (lf 17114325167) (lf 140754333794312) (lf 17114325167) (lf 17114325167)) (node (lf 2089183) (lf 8781388851895389683734) (lf 2089183) (lf 2089183)) (lf 3482023)))) (node (node (node (node (lf 1138821) (lf 3244321) (lf 1138821) (lf 1138821)) (node (lf 1333096279248764936) (lf 1144026468625399884) (lf 1333096279248764936) (lf 1333096279248764936)) (node (lf 680003) (lf 1130493676490096662) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 1153056754604359702) (lf 1925349) (lf 1925349))) (node (node (lf 110511187370117) (lf 3244369) (lf 110511187370117) (lf 110511187370117)) (node (lf 1450033) (lf 1080969471201902608) (lf 1450033) (lf 1450033)) (node (lf 7969930299079227113608) (lf 138004280246352) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 68726792429613) (lf 9076861023945032040484) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1243022086067363858) (lf 100066497314832) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 9002839869819446395028) (lf 9371846792941266337816) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 62128917192721) (lf 7305793433487435923464) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057856721) (lf 9003074058645175894072) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 119307280490633) (lf 1144008871808360492) (lf 119307280490633) (lf 119307280490633)) (node (lf 11585104751533025017898) (lf 9298167918430513791028) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 5973401673) (lf 9002749776382260445198) (lf 5973401673) (lf 5973401673)) (lf 14020088513050675216444))) (node (node (node (lf 1409359877) (lf 3359023) (lf 1409359877) (lf 1409359877)) (node (lf 90673421184014633310388236) (lf 819738698689216528) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12027664485213765386246) (lf 1130511269750145062) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7315693637) (lf 7674638258362913259556) (lf 7315693637) (lf 7315693637))) (node (node (lf 42334217707533) (lf 3195235) (lf 42334217707533) (lf 42334217707533)) (node (lf 62125695672337) (lf 1135024762163740688) (lf 62125695672337) (lf 62125695672337)) (node (lf 59928820162573) (lf 1130537662727225452) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127590605) (lf 1044949473899970598) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1482901) (lf 131948912074768) (lf 1482901) (lf 1482901)) (node (lf 105015777091735) (lf 7084333445201925619756) (lf 105015777091735) (lf 105015777091735)) (node (lf 132506252353737) (lf 9076734907762302648328) (lf 132506252353737) (lf 132506252353737)) (node (lf 16577880275) (lf 9076734940747651481668) (lf 16577880275) (lf 16577880275))) (node (node (lf 1288081174635397134) (lf 963877534721294388) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 8389107765) (lf 8855355995265201438784) (lf 8389107765) (lf 8389107765)) (node (lf 123709622395033) (lf 1153051256509267982) (lf 123709622395033) (lf 123709622395033)) (lf 141304358887615))) (node (node (node (lf 13221798021) (lf 3522875) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488486564) (lf 1008900880973791248) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933703852103) (lf 138004279984176) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449927719) (lf 9076626836764408348708) (lf 7449927719) (lf 7449927719))) (node (node (lf 95667109314694) (lf 3482023) (lf 95667109314694) (lf 95667109314694)) (node (lf 1466419) (lf 7084333434206809341976) (lf 1466419) (lf 1466419)) (node (lf 936861435992506508) (lf 8707529810309797806088) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132507192090799) (lf 1153022671488221232) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 963853893275631750) (lf 878307490654584856) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9076653868811560468630) (lf 8265060173910305767468) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134154915823812) (lf 6051207673089068548108) (lf 134154915823812) (lf 134154915823812)) (node (lf 69826975031351) (lf 8707836089169320017990) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1400995) (lf 918839888039215168) (lf 1400995) (lf 1400995)) (node (lf 8523358271) (lf 1130493675550572552) (lf 8523358271) (lf 8523358271)) (node (lf 8389369933) (lf 1044953870738587668) (lf 8389369933) (lf 8389369933)) (lf 1157564759124345056))) (node (node (node (lf 10134610055) (lf 3227975) (lf 10134610055) (lf 10134610055)) (node (lf 97318524510351) (lf 963869282075574288) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107132035271) (lf 1130517868833275972) (lf 128107132035271) (lf 128107132035271)) (node (lf 131957033582820) (lf 8707800041680603316260) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 3288473609) (lf 3506557) (lf 3288473609) (lf 3288473609)) (node (lf 93091568025198314593337380) (lf 7084369463003828371480) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16040845455) (lf 7969741112153366380552) (lf 16040845455) (lf 16040845455)) (node (lf 62129722499121) (lf 9076870037741356564528) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1677893641) (lf 783720897659125804) (lf 1677893641) (lf 1677893641)) (node (lf 106115288719541) (lf 9298167915131978907694) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610110881991) (lf 6051198666989325418510) (lf 122610110881991) (lf 122610110881991)) (node (lf 7852466233) (lf 9076861052532334362712) (lf 7852466233) (lf 7852466233))) (node (node (lf 819750800901554310) (lf 918844288233209928) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 11806208975238779568176) (lf 1130511268005314572) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 123710025179345) (lf 6494001593950499291158) (lf 123710025179345) (lf 123710025179345)) (lf 3227913)))) (node (node (node (node (lf 1138823) (lf 3309863) (lf 1138823) (lf 1138823)) (node (lf 15772000427) (lf 1080987066810892384) (lf 15772000427) (lf 15772000427)) (node (lf 1728707) (lf 1130500274499485732) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 7305658340891777351716) (lf 1925351) (lf 1925351))) (node (node (lf 900803497552822404) (lf 3490135) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 62125695688749) (lf 963880277192015888) (lf 62125695688749) (lf 62125695688749)) (node (lf 8560262142083443753096) (lf 1130538760359821392) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 139104396091627) (lf 6789194543922755797030) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 99516071190675) (lf 109955994902544) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339772698647) (lf 9298077831044803428376) (lf 31339772698647) (lf 31339772698647)) (node (lf 12396716473473078755344) (lf 8707745983091911983112) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 132507057660081) (lf 1153055657374416952) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 972861642219094152) (lf 1008901984982138926) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 2056381) (lf 9298023804341949300790) (lf 2056381) (lf 2056381)) (node (lf 6510288921) (lf 1153012773601722382) (lf 6510288921) (lf 6510288921)) (lf 141304224719037))) (node (node (node (lf 4630618117) (lf 3391797) (lf 4630618117) (lf 4630618117)) (node (lf 97318390292645) (lf 963853888912556048) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430052551) (lf 138004279902246) (lf 14430052551) (lf 14430052551)) (node (lf 16443580645) (lf 8781442902787499622436) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887797121270329483268) (lf 3195245) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 62126769446929) (lf 1144037459110920208) (lf 62126769446929) (lf 62126769446929)) (node (lf 100344827885064449117683724) (lf 140754334695542) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9298240007368016167116) (lf 140753058971686) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5838675991) (lf 138551552344080) (lf 5838675991) (lf 5838675991)) (node (lf 135802102669463) (lf 7527082324569524437036) (lf 135802102669463) (lf 135802102669463)) (node (lf 1728659) (lf 1153040260990173192) (lf 1728659) (lf 1728659)) (node (lf 8389566517) (lf 1153040265016705092) (lf 8389566517) (lf 8389566517))) (node (node (lf 532497) (lf 1080962874132160564) (lf 532497) (lf 532497)) (node (lf 1581245) (lf 9298122889031309770816) (lf 1581245) (lf 1581245)) (node (lf 761931) (lf 8707538824106122330132) (lf 761931) (lf 761931)) (lf 9445881521099197104318))) (node (node (node (lf 2617319431) (lf 3440961) (lf 2617319431) (lf 2617319431)) (node (lf 8707709976289488437388) (lf 810743593928343568) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535120437257) (lf 1130538758212337712) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927463) (lf 7969876235535350530084) (lf 16040927463) (lf 16040927463))) (node (node (lf 44531361898509) (lf 3424633) (lf 44531361898509) (lf 44531361898509)) (node (lf 12148170899) (lf 8264925054926368129048) (lf 12148170899) (lf 12148170899)) (node (lf 14027415751) (lf 1044917586049024008) (lf 14027415751) (lf 14027415751)) (node (lf 140203907735727) (lf 1044949474571059248) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 963870385950048390) (lf 1008895936929988632) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3825655861) (lf 9298167914032467279916) (lf 3825655861) (lf 3825655861)) (node (lf 134154915709076) (lf 7305649320498383061004) (lf 134154915709076) (lf 134154915709076)) (node (lf 140204310323415) (lf 9076861042636729712710) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 125906229502117) (lf 963875879145463872) (lf 125906229502117) (lf 125906229502117)) (node (lf 516143) (lf 1130511267736879112) (lf 516143) (lf 516143)) (node (lf 8523604055) (lf 6493992586751244533782) (lf 8523604055) (lf 8523604055)) (lf 1157564758318907584))) (node (node (node (lf 13355901063) (lf 3408201) (lf 13355901063) (lf 13355901063)) (node (lf 131403519221927) (lf 1144013269854748688) (lf 131403519221927) (lf 131403519221927)) (node (lf 128106595147913) (lf 1130534361507938372) (lf 128106595147913) (lf 128106595147913)) (node (lf 131957033566408) (lf 1153035864822644772) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 1204243) (lf 3408255) (lf 1204243) (lf 1204243)) (node (lf 101716973740197) (lf 9371765728147973521432) (lf 101716973740197) (lf 101716973740197)) (node (lf 1071978771065159822) (lf 7674638242969750470664) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1657386792661942320) (lf 1044942878038065208) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 48929945329673) (lf 819749701120606252) (lf 48929945329673) (lf 48929945329673)) (node (lf 105565532897460) (lf 8264961099116549947444) (lf 105565532897460) (lf 105565532897460)) (node (lf 135804116164807) (lf 8781325797102559870990) (lf 135804116164807) (lf 135804116164807)) (node (lf 1693418338862694456) (lf 1108015266275442796) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 3288653861) (lf 1080973874818842696) (lf 3288653861) (lf 3288653861)) (node (lf 106115557171377) (lf 140754333827084) (lf 106115557171377) (lf 106115557171377)) (node (lf 1153045214564909264) (lf 8781442895090918227990) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3260685)))) (node (node (node (node (lf 1204363) (lf 3424553) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 1135039058432458864) (lf 1417261) (lf 1417261)) (node (lf 97926681079912863791333380) (lf 138004279885860) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 8707610890496253411364) (lf 1990891) (lf 1990891))) (node (node (lf 1006739467) (lf 3359067) (lf 1006739467) (lf 1006739467)) (node (lf 35737416622097) (lf 1144024264971190288) (lf 35737416622097) (lf 35737416622097)) (node (lf 13758980235) (lf 1130537661385048152) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639725) (lf 1044931881713664038) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10268876933) (lf 112155286855696) (lf 10268876933) (lf 10268876933)) (node (lf 65424633159703) (lf 9298122867041077215256) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101206733) (lf 7969885227341442498568) (lf 15101206733) (lf 15101206733)) (node (lf 141303419117745) (lf 1044943978355015748) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 972878684850651272) (lf 864790095440904244) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1466539) (lf 9298167919530025418806) (lf 1466539) (lf 1466539)) (node (lf 14564384969) (lf 9076590795872761413646) (lf 14564384969) (lf 14564384969)) (lf 1153060609606910140))) (node (node (node (lf 10000343173) (lf 3408183) (lf 10000343173) (lf 10000343173)) (node (lf 97318390243469) (lf 1143997876691730448) (lf 97318390243469) (lf 97318390243469)) (node (lf 15503909063) (lf 1130538757541249062) (lf 15503909063) (lf 15503909063)) (node (lf 15906676933) (lf 7231952429390097743908) (lf 15906676933) (lf 15906676933))) (node (node (lf 13758472325) (lf 3244399) (lf 13758472325) (lf 13758472325)) (node (lf 132504104607919) (lf 6641602569237720039448) (lf 132504104607919) (lf 132504104607919)) (node (lf 130306155323595) (lf 8707493781512778776584) (lf 130306155323595) (lf 130306155323595)) (node (lf 9298226494919463764140) (lf 7231952435987167510576) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 100615582834835) (lf 774708756306296856) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015642742935) (lf 7527091331768779194412) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564352149) (lf 140753058725896) (lf 14564352149) (lf 14564352149)) (node (lf 16980549813) (lf 9076861041537218084932) (lf 16980549813) (lf 16980549813))) (node (node (lf 6509764625) (lf 1144021519816441908) (lf 6509764625) (lf 6509764625)) (node (lf 16980091061) (lf 9298239982621621616704) (lf 16980091061) (lf 16980091061)) (node (lf 1827019) (lf 7674584206371291693076) (lf 1827019) (lf 1827019)) (lf 141304359002305))) (node (node (node (lf 4764852231) (lf 3178821) (lf 4764852231) (lf 4764852231)) (node (lf 61026184060943) (lf 963865983540641808) (lf 61026184060943) (lf 61026184060943)) (node (lf 12101424440460528091144) (lf 1130522266074546232) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16577847527) (lf 7674737337554715590692) (lf 16577847527) (lf 16577847527))) (node (node (lf 5435957263) (lf 3539321) (lf 5435957263) (lf 5435957263)) (node (lf 8929043885775664726162) (lf 7084360455804573614104) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16040730823) (lf 7674584199774221926408) (lf 16040730823) (lf 16040730823)) (node (lf 17114718439) (lf 1044953872617635888) (lf 17114718439) (lf 17114718439))) (node (node (lf 31337759301653) (lf 1080947480969371672) (lf 31337759301653) (lf 31337759301653)) (node (lf 3825655833) (lf 7896071250339426730030) (lf 3825655833) (lf 3825655833)) (node (lf 65426915254343) (lf 8707601870102859120652) (lf 65426915254343) (lf 65426915254343)) (node (lf 1144050111280365782) (lf 1062977069367787600) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1026919682161262724) (lf 1080969474624847936) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953575599) (lf 138004279656456) (lf 12953575599) (lf 12953575599)) (node (lf 1843423) (lf 7674584207470803320854) (lf 1843423) (lf 1843423)) (lf 3260675))) (node (node (node (lf 1140924423) (lf 3539273) (lf 1140924423) (lf 1140924423)) (node (lf 131404458746023) (lf 963870381587218448) (lf 131404458746023) (lf 131404458746023)) (node (lf 128107668906181) (lf 1130522267014070342) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726091) (lf 1153040262869221412) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013707411) (lf 3539327) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447573) (lf 8265006119719660945432) (lf 103916265447573) (lf 103916265447573)) (node (lf 53331750395977) (lf 9002803816279254106120) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192107217) (lf 1044949475107930168) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 48932092846089) (lf 918828887084392492) (lf 48932092846089) (lf 48932092846089)) (node (lf 105565532881048) (lf 7896071253637961613364) (lf 105565532881048) (lf 105565532881048)) (node (lf 9076798002144061571270) (lf 6789140487533087719438) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1040507) (lf 140753999036534) (lf 1040507) (lf 1040507))) (node (node (lf 3288653833) (lf 1144024269602144328) (lf 3288653833) (lf 3288653833)) (node (lf 869299194305118384) (lf 140754333843470) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 140752589619408) (lf 1044936278686498838) (lf 140752589619408) (lf 140752589619408)) (lf 3195157))))) (node (node (node (node (node (lf 286739) (lf 3522841) (lf 286739) (lf 286739)) (node (lf 3825606665) (lf 1135019267223158860) (lf 3825606665) (lf 3825606665)) (node (lf 565315) (lf 138004279754772) (lf 565315) (lf 565315)) (node (lf 876647) (lf 9076770944255903072278) (lf 876647) (lf 876647))) (node (node (lf 4899151881) (lf 3490125) (lf 4899151881) (lf 4899151881)) (node (lf 8781505959783715651726) (lf 918839882200645648) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128107132035209) (lf 1130538759688732742) (lf 128107132035209) (lf 128107132035209)) (node (lf 68727060930637) (lf 140753058955300) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1220629) (lf 95668450738192) (lf 1220629) (lf 1220629)) (node (lf 6936804533563976614036) (lf 8265042148516679974936) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 62127843418129) (lf 8707691939896383438856) (lf 62127843418129) (lf 62127843418129)) (node (lf 141303419363505) (lf 1099005864776204344) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 119307280507017) (lf 1135001675037114412) (lf 119307280507017) (lf 119307280507017)) (node (lf 516147) (lf 8855355988668131672116) (lf 516147) (lf 516147)) (node (lf 9076798001593970114710) (lf 1044925283033186318) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 1153056760375722092) (lf 2072701) (lf 2072701)))) (node (node (node (lf 7158066364012550996100) (lf 3440941) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403915789) (lf 774702701744422928) (lf 59926403915789) (lf 59926403915789)) (node (lf 8412634141899923931268) (lf 140754334023716) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8929278100447367282850) (lf 6789194542823244169252) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 909820592747806859) (lf 3490145) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 7583703085) (lf 1144026463994478608) (lf 7583703085) (lf 7583703085)) (node (lf 51132727140421) (lf 138005085749364) (lf 51132727140421) (lf 51132727140421)) (node (lf 139104396091597) (lf 1044936279760240678) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 12147957909) (lf 123151745310736) (lf 12147957909) (lf 12147957909)) (node (lf 101717107957911) (lf 9298239960631389061144) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709085556937) (lf 7969930263337716285448) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986913395) (lf 7969930296323065118788) (lf 7986913395) (lf 7986913395))) (node (node (lf 1540236) (lf 918833285130903604) (lf 1540236) (lf 1540236)) (node (lf 4362575917) (lf 9298059838636526469184) (lf 4362575917) (lf 4362575917)) (node (lf 15101272265) (lf 1044953870335934478) (lf 15101272265) (lf 15101272265)) (lf 14093884496544365527102))) (node (node (node (lf 13221601413) (lf 3440955) (lf 13221601413) (lf 13221601413)) (node (lf 103915460010125) (lf 900814488306286608) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535120453701) (lf 1130512369932877872) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 8707691955289546227748) (lf 1892455) (lf 1892455))) (node (node (lf 9961448974183116652550) (lf 3408241) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1080969475564880044) (lf 8855211858086892765208) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 130306155323533) (lf 5534689829625983565832) (lf 130306155323533) (lf 130306155323533)) (node (lf 13503521126143666995246) (lf 8781478938181588418608) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 118209782145171) (lf 819744752580083736) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925142) (lf 8265006130714777223212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564237461) (lf 6493893502061884063756) (lf 14564237461) (lf 14564237461)) (node (lf 8523800631) (lf 9076734941847163109446) (lf 8523800631) (lf 8523800631))) (node (node (lf 319523) (lf 1144014371850010678) (lf 319523) (lf 319523)) (node (lf 4362592311) (lf 9298240000213807661152) (lf 4362592311) (lf 4362592311)) (node (lf 137453853360330) (lf 7969822183543728963604) (lf 137453853360330) (lf 137453853360330)) (lf 141304224686273))) (node (node (node (lf 10134560903) (lf 3342661) (lf 10134560903) (lf 10134560903)) (node (lf 91277957943850287122169870) (lf 864790088797028368) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128106595147973) (lf 1130538758749208632) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 1153030367264423972) (lf 15503777959) (lf 15503777959))) (node (node (lf 3288473613) (lf 3416479) (lf 3288473613) (lf 3288473613)) (node (lf 64325255864357) (lf 8855247886883911794712) (lf 64325255864357) (lf 64325255864357)) (node (lf 13624729743) (lf 6494001586253917896712) (lf 13624729743) (lf 13624729743)) (node (lf 62129856946257) (lf 140753059053616) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 31337759301641) (lf 1143997876692082712) (lf 31337759301641) (lf 31337759301641)) (node (lf 532537) (lf 8265060175009817395246) (lf 532537) (lf 532537)) (node (lf 103366625961301253300994070) (lf 8707836057283482812428) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986913369) (lf 1062977069904658520) (lf 7986913369) (lf 7986913369))) (node (node (lf 88859811120685952352403462) (lf 1144019869408149568) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1581121) (lf 1130484879725854732) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 9002749780780306956310) (lf 1843297) (lf 1843297)) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 1080981565829988419) (lf 1400875) (lf 1400875)) (node (lf 1614019) (lf 138004279771158) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 6494001601647080685604) (lf 1990885) (lf 1990885))) (node (node (lf 83572078723204) (lf 3342673) (lf 83572078723204) (lf 83572078723204)) (node (lf 3288719405) (lf 1135012667535654928) (lf 3288719405) (lf 3288719405)) (node (lf 8560226109437932765320) (lf 1130533262801600592) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68726792233005) (lf 1153051257985663012) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10182836929063844724740) (lf 105564055535632) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002857884217955877012) (lf 7896125281440327368728) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12396716473473078755400) (lf 7674728314962298044424) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507057856689) (lf 9076861034940148318264) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 119309428007061) (lf 810743601377476654) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564861) (lf 9298239976024551850036) (lf 1564861) (lf 1564861)) (node (lf 48934106505241) (lf 9076536752677232869390) (lf 48934106505241) (lf 48934106505241)) (lf 14020088513050138345532))) (node (node (node (lf 2483101701) (lf 3457327) (lf 2483101701) (lf 2483101701)) (node (lf 90673421238059478307651596) (lf 864774695634010128) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12027736542807803314182) (lf 1130512369261789222) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852564549) (lf 7969786163542802956324) (lf 7852564549) (lf 7852564549))) (node (node (lf 9887652990688889487364) (lf 3309923) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4362477585) (lf 1144031961552699408) (lf 4362477585) (lf 4362477585)) (node (lf 59928551661581) (lf 1130538762238869612) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590573) (lf 1044953871946547238) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12147925125) (lf 131954482479120) (lf 12147925125) (lf 12147925125)) (node (lf 135802505339063) (lf 7895990184446622285868) (lf 135802505339063) (lf 135802505339063)) (node (lf 1080987069898653896) (lf 1153035862943596552) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16577880243) (lf 1153035866970128452) (lf 16577880243) (lf 16577880243))) (node (node (lf 204817) (lf 1008905283517022260) (lf 204817) (lf 204817)) (node (lf 8389107757) (lf 9298077853035035983936) (lf 8389107757) (lf 8389107757)) (node (lf 1008925627905540248) (lf 1153052356020912142) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 9445881521099734106334))) (node (node (node (lf 1105927) (lf 3350935) (lf 1105927) (lf 1105927)) (node (lf 8707655931444491223180) (lf 1080958476085461008) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535120453641) (lf 1130533260654116912) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798663) (lf 1153022670682914852) (lf 7986798663) (lf 7986798663))) (node (node (lf 9346855575561) (lf 3252619) (lf 9346855575561) (lf 9346855575561)) (node (lf 3691421747) (lf 7379481339386699038744) (lf 3691421747) (lf 3691421747)) (node (lf 1062963875027697804) (lf 6051207670890045292552) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 140203907735783) (lf 1044942877501194288) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 963870386017198226) (lf 900827138058944536) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1515577) (lf 9371864818334892130348) (lf 1515577) (lf 1515577)) (node (lf 118761350267028) (lf 6493992581253686394892) (lf 118761350267028) (lf 118761350267028)) (node (lf 140204310421719) (lf 1153040265150922822) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1466531) (lf 918839882200670272) (lf 1466531) (lf 1466531)) (node (lf 4228309039) (lf 1130494775062216712) (lf 4228309039) (lf 4228309039)) (node (lf 6510338135) (lf 9076861015148939018260) (lf 6510338135) (lf 6510338135)) (lf 1157564759124345024))) (node (node (node (lf 11208351879) (lf 3260743) (lf 11208351879) (lf 11208351879)) (node (lf 131403519221931) (lf 1008905279020367888) (lf 131403519221931) (lf 131403519221931)) (node (lf 114912455614601) (lf 1130522266879852612) (lf 114912455614601) (lf 114912455614601)) (node (lf 1080992019110461640) (lf 8781587017975575740452) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5435957257) (lf 3539325) (lf 5435957257) (lf 5435957257)) (node (lf 93091568025198314593337364) (lf 7379517368183718068248) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1071978771065159878) (lf 1044926382142177288) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1657386792662171728) (lf 1153052358302613552) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 3825410069) (lf 810742501865848876) (lf 3825410069) (lf 3825410069)) (node (lf 101717107974297) (lf 9371954891426951331886) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804250415303) (lf 6051207674188580175886) (lf 135804250415303) (lf 135804250415303)) (node (lf 206716105818200) (lf 1153051261475323992) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 1035927981531652258) (lf 963880282359513160) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 106115691389105) (lf 1130512367516958732) (lf 106115691389105) (lf 106115691389105)) (node (lf 141302345490649) (lf 8781397859094644441110) (lf 141302345490649) (lf 141302345490649)) (lf 3326217)))) (node (node (node (node (lf 1204359) (lf 3326247) (lf 1204359) (lf 1204359)) (node (lf 11745452171) (lf 1080987068958376032) (lf 11745452171) (lf 11745452171)) (node (lf 1613893) (lf 1130504672546062372) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 7674593222366639472676) (lf 1990887) (lf 1990887))) (node (node (lf 109961364447366) (lf 3178841) (lf 109961364447366) (lf 109961364447366)) (node (lf 4362477615) (lf 1008916274136809488) (lf 4362477615) (lf 4362477615)) (node (lf 1663051) (lf 140754334384208) (lf 1663051) (lf 1663051)) (node (lf 132507057873101) (lf 7305703377987562766374) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10268876947) (lf 109962102112272) (lf 10268876947) (lf 10268876947)) (node (lf 65424767508519) (lf 9371864807339775852568) (lf 65424767508519) (lf 65424767508519)) (node (lf 12396716473473078722576) (lf 9076680864566774104072) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 141303419314385) (lf 1153056756886061112) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 972878684850667668) (lf 1135002774548742190) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564851) (lf 7896107283534492270646) (lf 1564851) (lf 1564851)) (node (lf 5973286937) (lf 7674638246268285353998) (lf 5973286937) (lf 5973286937)) (lf 141304224653501))) (node (node (node (lf 4630683653) (lf 3424565) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292621) (lf 1008889885857349648) (lf 97318390292621) (lf 97318390292621)) (node (lf 15503794375) (lf 1130533259983028262) (lf 15503794375) (lf 15503794375)) (node (lf 15638241477) (lf 9002803831672416895012) (lf 15638241477) (lf 15638241477))) (node (node (lf 11610988683) (lf 3244397) (lf 11610988683) (lf 11610988683)) (node (lf 91882494649641645491191824) (lf 1135039055815114768) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 100344827939109294114947084) (lf 5239505895649074839560) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298240007368016167084) (lf 9076861025044543668262) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 47832447000599) (lf 139648916504592) (lf 47832447000599) (lf 47832447000599)) (node (lf 100617327796375) (lf 8855247897879028072492) (lf 100617327796375) (lf 100617327796375)) (node (lf 16309215443) (lf 1062977064535949320) (lf 16309215443) (lf 16309215443)) (node (lf 16980549875) (lf 1062977068562481220) (lf 16980549875) (lf 16980549875))) (node (node (lf 794641) (lf 1135006070465912884) (lf 794641) (lf 794641)) (node (lf 16980123837) (lf 8855446067257749012544) (lf 16980123837) (lf 16980123837)) (node (lf 778315) (lf 6493992585651732906004) (lf 778315) (lf 778315)) (lf 9408965512754617893054))) (node (node (node (lf 4764803079) (lf 3473729) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 864786790262095888) (lf 1433647) (lf 1433647)) (node (lf 48933166948361) (lf 140754334122032) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577798375) (lf 1044942876695887908) (lf 16577798375) (lf 16577798375))) (node (node (lf 1140973577) (lf 3449251) (lf 1140973577) (lf 1140973577)) (node (lf 16308936883) (lf 8855220865286147522584) (lf 16308936883) (lf 16308936883)) (node (lf 16040730827) (lf 8707538817509052563464) (lf 16040730827) (lf 16040730827)) (node (lf 16175194287) (lf 8707800048277673082928) (lf 16175194287) (lf 16175194287))) (node (node (lf 1253401) (lf 1008889885857701912) (lf 1253401) (lf 1253401)) (node (lf 4362543159) (lf 7084360467899201519662) (lf 4362543159) (lf 4362543159)) (node (lf 1761367) (lf 7674584201973245181964) (lf 1761367) (lf 1761367)) (node (lf 140204310323383) (lf 1153051260267364422) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 810742502000967812) (lf 1008911880586788928) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8523341871) (lf 1130512367248523272) (lf 8523341871) (lf 8523341871)) (node (lf 778327) (lf 6789140491931134230550) (lf 778327) (lf 778327)) (lf 1157563658807279808))) (node (node (node (lf 13356032135) (lf 3424585) (lf 13356032135) (lf 13356032135)) (node (lf 105015240155279) (lf 864791188308672528) (lf 105015240155279) (lf 105015240155279)) (node (lf 119311039013061) (lf 1130537660042870852) (lf 119311039013061) (lf 119311039013061)) (node (lf 1925227) (lf 1044953871812329508) (lf 1925227) (lf 1925227))) (node (node (lf 1543675923) (lf 3441023) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740181) (lf 7379562404179991855128) (lf 101716973740181) (lf 101716973740181)) (node (lf 1071978771065127054) (lf 7969786148149640167432) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1657386792527724592) (lf 1153029269094957112) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 3825410057) (lf 864785697394393132) (lf 3825410057) (lf 3825410057)) (node (lf 864792845495992472) (lf 8855256909476329340980) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 118211661586583) (lf 9076473702282449567758) (lf 118211661586583) (lf 118211661586583)) (node (lf 206716105588792) (lf 140753327947884) (lf 206716105588792) (lf 206716105588792))) (node (node (lf 3825524773) (lf 1135017065582231619) (lf 3825524773) (lf 3825524773)) (node (lf 141300197728441) (lf 1130512367651176462) (lf 141300197728441) (lf 141300197728441)) (node (lf 123709958062288) (lf 9076590800270807924758) (lf 123709958062288) (lf 123709958062288)) (lf 3326221)))) (node (node (node (node (lf 1335435) (lf 3457321) (lf 1335435) (lf 1335435)) (node (lf 26941055131685) (lf 1135039055815114819) (lf 26941055131685) (lf 26941055131685)) (node (lf 11953940559313576148996) (lf 1130533259848810532) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925315) (lf 8781397866791225835556) (lf 1925315) (lf 1925315))) (node (node (lf 9597722763) (lf 3473755) (lf 9597722763) (lf 9597722763)) (node (lf 62126769446959) (lf 963882476215304208) (lf 62126769446959) (lf 62126769446959)) (node (lf 1925323) (lf 1130538760896692312) (lf 1925323) (lf 1925323)) (node (lf 130307900154029) (lf 9002803832771928522790) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12147957909) (lf 112163272884240) (lf 12147957909) (lf 12147957909)) (node (lf 93694038668630720082395158) (lf 9371909843336049639448) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16174948557) (lf 1044943974328483848) (lf 16174948557) (lf 16174948557)) (node (lf 8892402629997261095088) (lf 8707755023276515573828) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12684796045) (lf 864790088998453300) (lf 12684796045) (lf 12684796045)) (node (lf 2056371) (lf 9371954895824997842998) (lf 2056371) (lf 2056371)) (node (lf 14564384921) (lf 1153018271159943182) (lf 14564384921) (lf 14564384921)) (lf 1139548161054703804))) (node (node (node (lf 11074084997) (lf 3424567) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577765) (lf 783720896249823248) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430036103) (lf 140754334040102) (lf 14430036103) (lf 14430036103)) (node (lf 15906676901) (lf 7305739405685070168100) (lf 15906676901) (lf 15906676901))) (node (node (lf 13758734477) (lf 3285391) (lf 13758734477) (lf 13758734477)) (node (lf 132504104607917) (lf 7084324427007554584600) (lf 132504104607917) (lf 132504104607917)) (node (lf 114912724082829) (lf 6493893499862860808200) (lf 114912724082829) (lf 114912724082829)) (node (lf 9298240007367613317292) (lf 7305739412282139934768) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 118207768879251) (lf 774702703288090648) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802505322663) (lf 9371765739143089799212) (lf 135802505322663) (lf 135802505322663)) (node (lf 16443400389) (lf 9076861008551869251592) (lf 16443400389) (lf 16443400389)) (node (lf 1135041812513980596) (lf 1153051260133146692) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 6510092313) (lf 864791194952532022) (lf 6510092313) (lf 6510092313)) (node (lf 1548461) (lf 8855355999663247949896) (lf 1548461) (lf 1548461)) (node (lf 2056415) (lf 7969732111551181389844) (lf 2056415) (lf 2056415)) (lf 141304358904033))) (node (node (node (lf 2617434119) (lf 3195205) (lf 2617434119) (lf 2617434119)) (node (lf 61026049810471) (lf 1008901980485435408) (lf 61026049810471) (lf 61026049810471)) (node (lf 12101460469257547055112) (lf 138004280049720) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16040911047) (lf 7969885242734605287460) (lf 16040911047) (lf 16040911047))) (node (node (lf 44533509398543) (lf 3187075) (lf 44533509398543) (lf 44533509398543)) (node (lf 1482805) (lf 7379508360984463310872) (lf 1482805) (lf 1482805)) (node (lf 14027382927) (lf 7969732104954111623176) (lf 14027382927) (lf 14027382927)) (node (lf 16040911023) (lf 8707836077074692112432) (lf 16040911023) (lf 16040911023))) (node (node (lf 48929945346069) (lf 1134996726496591896) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362543157) (lf 8265006131814288850990) (lf 4362543157) (lf 4362543157)) (node (lf 48934106488855) (lf 9076536751577721241612) (lf 48934106488855) (lf 48934106488855)) (node (lf 1144050111280365750) (lf 1108013065641574480) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 8412526040113556504708) (lf 1080969471201927232) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114341567) (lf 1130533257969762312) (lf 17114341567) (lf 17114341567)) (node (lf 17114603743) (lf 7969732112650693017622) (lf 17114603743) (lf 17114603743)) (lf 3318163))) (node (node (node (lf 1140924421) (lf 3375437) (lf 1140924421) (lf 1140924421)) (node (lf 131403384938639) (lf 1008906378532012048) (lf 131403384938639) (lf 131403384938639)) (node (lf 119310502109321) (lf 138004280164422) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726059) (lf 1062977066414997540) (lf 15906726059) (lf 15906726059))) (node (node (lf 14161191059) (lf 89620398407696) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 8855301930079440338968) (lf 101716973625493) (lf 101716973625493)) (node (lf 62127843418185) (lf 1153018270757289992) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419363561) (lf 1153035866164822072) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 84628054252196339615170568) (lf 1008900885470511148) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 516157) (lf 8265006135112823734324) (lf 516157) (lf 516157)) (node (lf 8191327264458147414166) (lf 7231862345302922264590) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2072827) (lf 9076870070726705397868) (lf 2072827) (lf 2072827))) (node (node (lf 3825524745) (lf 963882476215304259) (lf 3825524745) (lf 3825524745)) (node (lf 1153027620231151800) (lf 1130494775867523092) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 843877) (lf 9076626829067826954262) (lf 843877) (lf 843877)) (lf 3277077))))))
set_option maxRecDepth 524288 in
private def p27839 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x72c32d81f121da09cc12b8e6f1b06192c217886910da237c46787e90ff6031c00181770111448e319866ca24318cc88a511f8ed639ca88ec67b0d71446e233866aa2330ccc0f950098aae157c6ee81832011445e385866ca22b19b4889c70b1ce9444631b8670a217101c885510f8e0619ca834d06910bd443601890d2a21700c420f47958f2a1cfa884c5570eb9441e32d87190cd9441632d9024a2071ea473a51018a8e43fe20f8e52a1fb072c0f950fb8cb6072c1a081f2a1f300c40168dbd0a8e394a87bc6ff1ce943d62ab8762a1e719e473750f18fde213c4399072a1df1024327855d086143b613a901ca1d73774874c1ab1b05439e0c88098a1cb090411b83a2a1c73f8443550e184c239ba868c1e721a2205a86fc84f10e543760328d8300ce06ac6ee50db87f639d286cc61d0dc5435e19a8e72a1ab09dc84550d3880e18bc20f50d1909e21cc83845858eda39c22c1c5830b761612867c59f2045433686490cba19604ea017c02f0056355a865d0bd10dd432632785630861413e0c3904e8697198c035844286930d241cb834aa18f00ec84350c58c6a19c2861c8cf0ff543062b88442a17f002c0a650bd917e2012188c48901310c361888391061942ee2f084350af942e62ed85f69fbf01dc7ef50b78242154285ac525216717742fd50b18a4e1afa7f4c3e51fd142be23c86370cd542b68558b83075e2cca855c3a9074a0e9c59c41538076023c00a80c0829f054c00b814ea153072402281d6a14f0dac1b38adca14b126427846bf8b4e17da35dc6bf0c1a1aea851c395071e1eec3da50a18ef6173405690370d1e08bc84fc8eb10532334414482b91de3edc42d882a83bf19140ef45418a82171a84ec7290e7d426e39486410e7d42660d781b515fd425e0d781b5129142561f08342a12703ec0a6410182020e8a848c60b0c1a1b8a847c1af036e2b52846c5bf09e13eae133877d1f55422e04f80cca11317842e35087813e03023b2c7810efe1f423b0c7610c2e1d92842c1af1589420e08d81a491fb06bc0db8b2089730f7425c484d91fa0e3442d884ca1030c8c47b883f91ae20fa83fc54b034941f60db81af036a2bf283dc75f0eba0d042bf5079866a15fa3d6c7ad20ef0f7437147318a661cc283ac0190c4d41ce3299071881210ba837c40900c610c2836c2d30745330e06e8cc29e031da43b38f00a0d7072c33086268fbf20543ef8871086541a647087eaa0cf14ec2e35065a0a22222831c86911be1fa2830c2130501417e03284f0a0bb189c3c1872d0b8d416e32a866ca0b3169c3eb505787920fb246ac8e90ee61f8e3f188d4a0ab0ea43c55053880e1072215c4090855414646f88688f171dec3c5504f80ce02426d8c16d02c205dc6d8504d80ca01ac27847898ef61e22825ca35027228b2824c77b075a1e2a823c63b0df61e4c822c6b520873e4c35b50418932133281fc239074540f62ee85f6a077108c26650398f02178c3ac87b28e6f1cec39b8626a06f0ebc347878e8f3b1e041ef85df0f861ecc32e83b70f3a19ec81845b58bbe40da25cc21305720a1a25ac4b50b6a12e27cfc5cd0d0e3e7a81bc7810f8640d61ef87b4a067127c3c285e50db21ed41cc8680a0631dfc3cd879d0e5218ec3134405839200fc321830103b9100e202838f0805026604c800b012d40be0338096a05b028c25f80c09f930ae47e4502b8af6406a814c3e50f6d409e31c866ea04b072c8124ffb88223fea812c33103e51ec61f187b0a04714c42c050218e3611b4339501f8ade110a29fc53f0b8d40760e5865b03e1406e1a08ffca0331c6480bc6350cd940563949013866a1d8a808c2db0745403e208846d0cb2110a806c2d30689402e42f841ea01303ec0a847b78f021eda803c5310b8d401647087fc89b7135426d85770b8d400e322804d084d400645188649fff1c6c1644ffd8e521d8a7fdc57108d6110a138c27104d60e8a44cc8bf11313fe624c851d09993fde26f84dd050d3fd633281f29fe703ec0a54ff18a4e17da7f7c3bf1f193fb6095811b004d049608b8125004d3fae10982869fd31e042f286e10f691fce43088cf0fe53f9e1db84009fcb218c3ffc8bf0ffd22de46788b69fc71dfc3ce4fe191c2217a7efc66703e53f7645b88cf10c122464798890904b239c412489591522252449c7e311253f6e1da81a69fb318247cacf9510b91ec63c087b09faf0f0c0d34fd58e6a0eb43c64fd383a238c27e8c8cb0de53f3e41b88d711d13f36109828291e3195c33546758c6a1cfc30b866a8ce719cc3058674919723c447988c48fcb1f944654fcb9f36238a7e4c3b307f93f1e1b98f989f8b0e741454fc3839a073c1d141018202009a7e0c21304a13efe24e85c69f7b065417b819a9f5f3ebc1f6483591ce20d27ddc413082a171a48bc919122e009a7dccf9d0ded3ede344822e9f6b0b4c7d9c21307720e8a7d8c77b06c21cd41f6878b1f5f23944294fad8776047c0d248ab836a2a6242cc2cf06451f9e3f388588fb71f6c45586089f573e9c3d34fa984ce3e9e47c882f919a20ba7d2c267118a20b6479882c9f4703ec0134fa18a6215427cfc6f30f1e3e7646388e591ce2392404c8f31011202e454880a9f3723cc4784f9987620ff27cbc3b904993e5646f88aa9f2702fc7c8c3bf034d3e3e1e18f8d824206927c5c49f09dd) (q (ReplayFast.packedGroup 6 0x44ec72984070cb2071c7d9825704ee09e4737864d21e6079c189837506f61d8c884857b1f7902061618e1703fa38b40ff8e4100fa01ec60d8e5d01ae360c04f80811ce61b146ee87431cea1c641fd8673226e0b2c164848d0c32186c080c241046e09dc02381009f6744c416447439cba39cc3628ddd031244bc72e8e730d8a37743298409038e306c1898327065a4394845825704da079c1d1880f102e0fd4470884f059622b4439870f08621d0c73646c58ca610240e3831d219221c4451881503ce095c84540819cba07f471681ff1c8201ec32b89151cda3ecc73486c5226e1c643818081057a422a040c1ff1c820cd432b81fd1c5a306c84582770102442289bc66d0ce618dc2465109983643948a046c58cae194c20481c71bba44242af843110d621c447088a3115a217c46090f322161d7c72986c50c6e19b27d9c9151cda195c0fe8e2d03fe390460d91091f660fd41fd83ef211609e4136913c9f6707f471681ff1c82306c89b8375211609dc7d99141a2620b2a89ec3a301031cbc3af80810ec53ece32b82bb1f6619cc39785a50ec5442660d831306520cbc872910907ea0e8c136908aa213195c3298409038e442289bc1ff1c820dec189837d05a6194c20481fd1c5a071c60d8657122a0cbc73690e522130b04165825703ce203c40b88e1109e22b443988c321e610c43629108a26b03846ab512da26219ca860c659082211c4860512984e64072161c2c3203a09cc88dc0d71b0544562648426898313042e351138c6e446a82cc5750b8d407e208865708e2407a302d0ed1cde10be3259070858703b471640818bc61ed2017ce6b010218a41618e1703fa38b40178659227619b4729870f0c5a39b2017c42f1ce60b0c70b81fd1c5a07fc72080550bfe3974302870f005e07f471681ff1c821814387867308fa394c3178e711cea0fec82c46059ce6015430285ff1cda18ac3168e711ca6151473490ef10e221a445188df102a1fa488990f5a26243d2889ce7300aa0c4c18e91351bba02240168dbd0606060c1bc50f583ce095c73a83fb059110be1618e1703fa38b40ff8e4100aa18a430185ff1836195c48a866d0ce239b438c87030c5618b47388e530e5211f42338e691cba44dc7fe875f0aae178c81a843106ea0dec434830302ae237c6de87e9005a0222161c6290396196c0f9866d0ce20c4c87a8e73085e39048128ddd0586394c31690ffa22639b2161c47d08ce39a41618e5c885f447c7348471085d43d632d81cb03e624541998e6d1c8218b4217913b1ca541a63178e70867f015c877433986720cfc1d14081810239aa81fc32d074505a60b4805320d10b0e0b4864f2249020604086330586196488a42c3810224547398e5d00ae193c89086150cb6385c0ff81fd1c8238b4387903f005f39a4877887110d2228c46f88150fd200bc86d837506f6055c044802d024e36f2017ce69038e0c4c0f3825721b60b0c122802f227940fe0fe8e2d03fe390481f913521e940fe387867308fa394c87c81c71ce6193c02b84090c66306c18990f521fe095c1f081e7101e205c470884f10be21cc20e90c90946377435c8327048640fa87fd0ff1ce9441e47088ad0c1143fe0ab8c1b07f60b0c1be824304720b4c1d1832d225141663c99058922b18cc32b866d0e1e38b410381fd1c82385c19990fc8103020432c89151cd2441c739912d1c2e43fc3368635227f1d9c738512d81022454883913b1ca639a432c911f1c8240948968ddca20f44ec72980311cd2441c70b80552216217c47087eb227b05e404451078cb2072c88381f2a27719642339110a25b05a40298407006202243f5900b91c2402a883ce6906660d047208ddd02fa014c88386370c6a394c73890698062434c8348088a20f39041038e2d220e39d248ac0810cb210447368471088619c433990c50ade184c31b8e711ce6394c3938407122a07c470b90ff83fa40268988e2c922b1b9412b86d71cde19e432486c71176238445689150c111fee43886c711462302040ce5d00ae39b42178e410ff6385c80486550cae39bc33c912d010243fc89cc1791cd144d60ab912ea1ff39b432a8e6f0cf2195c7398653038e1024839886b11c222b442f860921fe1c9c2a28e70a25b39cc32981c700ae102487a8e6921de21ac43488e111be22b43f4860901121c9c018802d1ce2394c2a58dbca1eb015c87c9126a01339b48968e6902f21fec70b81fd1c5a015c89a87fb1c2e194c89b81c700ae102487a8089005a36f4804843110d621c447088a3115a2304879875f0d8a00c433686371ca51b163d086e50e0639bc33c86c4a1eb10243f587ef11c2213c456887321e643d4218513782f20c4c02b91251bba0cd489ace7321de21a446f87e9011200c47298637226719b4898c7191ce9449602b84090abe10c4434886f11be22fc3f48805224944be86d837aa25b43e43fd8e1700ae44bc31b8e53226244b2897c7fb1c2e015c897913190be2384895512f8ce211f472990f9225b102420f512b90d641ca894c1611bb9449e8788088a1e7183c392866d0c121c0c87947439ce61c0c73786790e8618223fdc0570812072c32d902503e6377418983331ce643242b1886910de237c45f87e9100a1fec7348169224b0224002813a8ff7015c87c8161011110be72e8057081207fc1038e171c5a) (ReplayFast.packedGroup 6 0x43c404481fd01c238b46ab8f951ce6158c864831d21953e560c78dbd01ee194c0e38409219a167c32b8ffd0ec639c430786710cda11f43878e531cda18bc8798f95083d43366de81570ca6071c60d831306e23ef4160825703ce4424407500b80e601bc8754915a28210ba0b4c16900d2385c720913d00d2122480547fb85864402216c5ff20e11076204842c82d305a403982b79c2e39040ff8cdc82d3390466e8ddd03fe385c03790e8812f18dc31a8e5302d239c2017ce6b005e337404b865908ea44d48628099012639c40ab81850316010401d8ddd1b7a394c6ab90cd1fca207a085d0c5122903e60c680ab807a024204bc2b7005e33747358e5d081202ac20e8311012e023c7348481001e00a401d8e531aae03e4882810b1c2e018c32987fb086238b443588e110be433420d841f1ce2128c25786291cda1c3c33686150d6a1e4c73a40f9805e337473582b701561074047803d1b7a025c2408e53062239a46ee815f01f11076735802f19ba0adc0558157030a064486a80930902107286ac02f19ba39ac15b80ab030a06440ab8041083b03e472940ab9c8202ac04b808f0912107473447fb8076039c6ab40ab9cba02ac24487fb1c8239a486a91148ff7390472e80ab091239a488a8e411bba3974734865b039607c412b87fa815739040558ddd030e39a4049841d8076355c073912a8157024c01e8dbd01ee00ec6ab80411ca600a403084090ce61b9407380d11c5a360c3878703225239b47378e17095e18b433c81c7083a219442e88a311be22e43ec86930156002215bc02f19ba39ac8a182b6a28b072c7ef513f9ce6431489f51438cb211d489a90c52276450c0c8818b0aa944d6720865908ea19c431a8e71122a435e3b68e68922b39c4720901f12294336014804121a6394a178c3eb054e2bec7e48ac2856f00bc66e8e6b056e055c17884891cd2023c01e81711b790bc60ab8098856f39ac0178cdd056e397489a8489090239a472980f9030a023c007803d021628d4298854e8217155c2ae90d702a103e6734802f19ba39742048ddd00c2157c07c8653086221ac47087fd0216023c014803d05e236f2085c55f08120184218886b11c21ff40c58dbd01ee00dc08540f99cba39a46ee855f00c239ac0178cdd0812385c07c81cb0cb607cc0c58313066636f473980f7219920e631a86ff20b5207e01a82f181ee042a07cce5d1cd237742af80611cd600bc1a784091c2e072c32d81f306260ccc7398583219221bc1058767117e207c7388805119a04ec41c80f901ee0bc46de830315c5437e32981c706260cd40f38e73102e437c8775135a26a024a8a1c095226b00f401d81a2a21323843fe810a856f390415b8629221212242408e691ca618b489a8e6ca283031c861886ca26b1dac73a8e730e16446a884c6710cb6402a15bce41056e44246ee5115a26a385a884d109222a385c244913d9cd244d60fd912b9c5a1db43b58e751ce239cc890c719223f18d488dc6570cd944562448e6921ab072c32d90d503e544462e085bd0af9442633991091c2e07ec80451098396196c0f98671068218d473990698ed239c215bd0691aae390472e840900c20adc70b8653201612242408e691ca6157c01a843110d6238442f841d21a612bc73881fb1cda18d4716870f0cda195c88f500b8ce644c4418ce171c821b360fd8e2c856f397403090691aae39040e5865b03e20adc72e87431ca612247348d57006a43a420480610abe09fc737864b0862402c43546058cda189c10c86cd050d0ade3a18e53006a196c0e581f104ae102433986710dca18cc73684af083a219442e88a311be20c443486051c5a08941f582b6a1b729e446083eb150941a67208e5d081200ec8348e170126023c24484811cd2394c86d8ddd030236f401b841f21ef217c47080632255436e3298063038e102418a855f086221c4451881503ce095c0d5908b1b0541a672081cb0cb607cc7d984891cd241a46ee90d58682447a834ce5d1f661224734865b039607c412b8e410ff7157c03084090eda39c473a86350cda1b9438586ff1cda39bc32586790ff610c27d9c03b012524563b48e7291830f6c1a1839107f9200687b8e6e8e87196c362c481222101f646f8800805f39ac03e802e82030cd40a8407d820201f432c913b1ca618b48908e6c8c0717042be4601881e011c88a42c38a8e15248348e528203397402b807d00f6306c0768e2d0586385c0ff8e4101ae03846c18d57013e1d0c3008e730d8a3ecc6ee86190c3639d438c83fb0ce60b241658101091918067348e5d00ae18a430185ff0c02306c32b89150cda39b437287190e0618ac7378e710e5223046ee83350ebe1d8c2f190d50f691d0e0ff8e411cba015c60d87431ce61b146ee8189225e422c1f0832704da0e8c7ecc3f507760df27d9c62922651d0e31487429183157c21888711146422c46082570d8d1d0e32b89150ce239b423e862d1ca50bf617e82f70745020624c84f480fb01f489a407f8cf21a4a03ec07f0586385c0e381ff03fa390471680810cb244ec729807d1ce6194406b8d830e86436c7d947439ce609e47379133080e18d43198e711cda1c9c86986791fb101f6040913b1ca60b0c70b81fd1c5a07fc720807d00f62454736910b10ca228c45788150e86446a7dec329065e43923a1d0db203e))) (q (q (ReplayFast.packedGroup 6 0x15f245dc095116b003c0a64255830a40ba127c24f07260952456c09d018d0d2e23984110ade0d2a300c63d0c0121f61f08fb48cef01a433b4817909e205a438c325074520c624c84ce8f5319743d44821808211fc827481583960d047fa481384ae031a402c331029d200e24c84ee83e7072c0f981f1064a09c233bc1cb0ced1f7e20487de883f101c20f47a98f521d72363c1cb0d8d200606480268fbf157c21846cd83960d047ef46c786623f7a33bc6652231042e33e85c680f31b84814402f81ee057c09d40079cd600bc2228673201200bc222810b000e337403c806b1cd616146de913b1ca6101c32c86770322200443880948cef39ac017844500f21964085800719ba01ac2c290c5227615522c2c18b0155001e40280068af315e482c457b8ec6183c33844e980ea4302230c53d0b8d0ade27485c68417104403a857b0885001e03c8e6b0cb200bc2228e1700ee042c0e581f3066610a4003834f0416208442d887d227e1182003c02f010e01e403b8e6b0cb2042c8128ddd00a611148628e71039607cc1998e730e4e0c4c0f882570822110c2ab913b0ce619c472986e50dae18a431984071cde39b432486790d8e22ec45e88e1119e22b440180068217042c7348e410d9a1612085ce6b00f2042c03586768217042c15b46cd80f200bc2228e6b0cb24312085c079005e1114735865900ee390433886351ce2435c735802f088a01e432c810a8cef390432c802f088a407c33b40078c12001c09d45638e0619ba03cc079009e39742048e6b10263374033806900ca377470b8d83038e194c36686550cae39bc73982610ac60c743ef46cd805e39ac4098cdd0d9a39743628e53089239a4188c19106211b3603c881319ba01a470b80671bba390418a86cd1cba01e44098cdd00d2385c32981c700ca360c027802f088a39ac33986e50e061c3c7378e6d04c219e446181e6902739ac418865b1c2e201640a81fd1c591fee47088b48fbf1f7c0f344f78e0610ca279c4990b8d10ce27985bd09ed01e672e8409005e11147358079102639a422884490ff633747298e1700821b140318653012a195c0ab8185031639cc6ee8dbd0aba03dc18e813b100a22fc4378432902720544094865818e1fe646f87f8902b39ac01784452259204e204802f088a39ac7168815032219cc07c80950dca36f400780410076394c6ab88010c8e196c32a86571c2e39bc73981c704b6204c0318ddd10ca079c40788e1116a43fc451c2250c5a12bc03f48658626052a409c1c700c203dc18e856303ce204c45f880502b204ea400c02f088a39ac33986e50ce218a43198e6d044a12bc60d8865114622e43498679100120567168e6b19ba205432d81fd1c2d205640a8cdc80f300bc2228e6b225a01e2461c6c7102e213c46148319cba2056735802f0896394c31b881480f301e44184c1b8c6e394c3148037084121c601d8d5690d31efc42fc5df0bf5210e2f28fba8ff700bc7358451089233743a18e5280f339ac0178445225a390473587fb00f243aa3fdc7fb1ce6210c31a9068908739ac32d802f102b111433847fd91e6210c1c647fba1f639aa33bce73218a41a203cce2d1cd6196c0e58e41005e111403c87430ce207c48628e530c6609ec7388e6d0cee00f401d8dbd061a355c12782e9095e08942698b348cef00bc161c4450125025e29a810480f339041038cdc805f39ac017807900e2360c0358cdd00ea377403b8e170cb20b0c73481fd1c5a44cc06b8096858711c40fe912d1c590b0632c911280f300bc86e807882d30f7c3e08400821f03dc0af8037021d01e6735802f19ba0b0489c8e6b005e05a466e900b1c2e39747ca807903fa38b4160806d009e006400a816d1b7a152473882c3225d0cbe30a866c8587337487c8653038e102460d8313065a0cd41938e730e4e0cbc1fa83a305861fec0d3886521ca228c45788150c12079c33b825704350cbe32981c721a2360c12b82611cde1c0c16442c180f201b46c18f952016385c66e8169009e0b040fe8e2d01ae0cbc43488df0fd239a466e8e5d011200c472986371cea0fec38c837b20b6438486f432f9cd23974877842f1ce639bc32b8703226d0b0672e90f921e2067e06b808880f333746ee81612016377472e8e170ca6071c0b48409009e01e4734855f086221c44518815219607f466e4079a016377472e8e170ca6071c66e81690812013c86a80ed1c5a01e473990c9063a21c4451881521e901e666e90d501da38b40708d5721f2402c03c8ddd1f2a397470b865302d21024027819f0aae10c443588e110be0b043fd8dbc85831024218886f117e201443588e10ffa03dc09d831302120b7c1bc419f8cae3e540b48019002a306c7ec819f21d20cbc1948fbd0746032c16082c504360fec387861d20661d72874c019002a0de41bd876305ee0fbc30e90e5074609b410d4fd99fb2069286accdd21f2402c72e8e17009e449a866c7290eb93e560ab8e5d19ba05a40278f9500da06240a181410306360c7348dbd01ae00b404487ef109e21cc877842f1ce639bc88187609f2b39748058e170ca6071c66e81690812013c6ee8f951cd2157c21888711146205486680ed219738b48658e73063a43d2866ccdd1cba194c7348157224a0c740fe8e731c5a432e32b9131226d3e566ee8157081243e40c78dbd01ee) (ReplayFast.packedGroup 6 0x37a207ac0f51bc11f6681a851281eb1f64479903701ea3a0673b84731cc11f666f088f30b123a0487d8417091601ac2228007220a386c02d81c7114e1f62882c8f31d0243ec20b8007030a060406e833b800e17a42c4848b1fea198c722876d06c60d9c7418e870e521d8c81e833b151629bc1fc83069d033a046f0501f8bd2001a740ce8101eb386c02e840911e611140e38e5d01ea21ca740c8f3088a061470d8ff500ba10a480f8e5d10e6205c722876d06b63a0c74381e721ea098474050fba1f623ca6ecc1ab1bb143ee73084691cad39f672e90650a2136fe381905a816302c403390d08163229c0478d59007a02c46df409b81ba06046df80370162356473e8719083612a487d8e79013609140638257058902c601b80dd013a12ac05850e18cae448a6a6cd4d0bd212ac2884deb911e37640b2855f1469223e033888e9aab37ac45347f39aaa12ac04e80d50fe537ae0338dda9bcf0d248708a7c8fe7355401a80b10fe6106a6e0c3fb0e0e0b223f0c3fb059503d603388a71ab602740a6909301ea370401987e08a33223428c48b59bca37ac87a8de68387140c54f40af813a00cc05781c3043a0f9c16547d98fb2356a447c8b5011d1fde28880b10fee223a3ecc035080e027425587d910ba106a3ecc7d901ea0532881ce2521ea10ca880c5950b1628d287fc72d0ec543ee25184a90182091473c50f9a0ca144a87ac7290f5143ce37285168ac338bc2b08e38a1e30e3c1a648f391e6026286dc041214318dc213501f8ca63982801c6570ce1375e035809497830ed41fe48f39782375c801901f11e6428401d90d7032235f46b780071af20c548788d7b11be436a878d0f11b0d375e5e09003214200ec80f8dd71bc1376e0d58dda9baf435c0d581911bae43c68878432a0e70ed40d24bc1a00641cc6c0901f1ade36142af88f31781437e01b90d2a0e723cc80f90729baf375c6e981fb1ba9432e6ef855d1bd1428e218886f11321662839c007207a03748655003a03e428a7ecc7451c9923ce0039073203e23cc0c690a31fb2400a860c6ff0cd5428e03588d7214541ce83990f12182361a86bc0690125433632b90cca0e741cc860901f00d6235c6f04e759cea3912850d0d721413f662198fd90caa43768628552a143428486e8d87000e23cc86f50e3a1c610c2878c06b11ae361a875c54f0b82133286ec007214223cc86e50e980d239c2870c55f0ac2399281ac88d10c123ce479806b11ae40d473b50df9b0a407c6b790b91b02157c5e0c0070bd240f45e050dd800e3edc80f903d2195435e0c681a2a1ab109c3208550a1a306ac6ef50cb952e06ac2f48dde9feb3fd472250c98e3219ca85cc06b11ad428685c806b2142430621986550d8942e685088d7008218dc21384330caa19ac37c8830a14737846c350a1a0e6361a83dc49d014d41ce80f8de183563782834c1ab1bad10b62169052a03f407c45d504780ce053280fc067203e235c82350599c2a38fc0fd8e2a9177019c45d50479f6a010401e818720733f642a7501f9f6a003c033814d000e3ed40078041007640e40c39037207a3edc80f503980ce40d40a69037830e39da6a8ce3d09563542801d0031cc140d62298e56a0673f8420f502f894213d2812d0251cb9409e32f8442a04b419428b501f8bd22a5a805c185012940263758e80a007111c72b4ffb8c7a109a7fac76b1d093f7e3768e7e9fb316ec2e084f09fab0f841a24f9f9f3e38ba7e4c3bb034d3ede06e80e91a893ed603380929f3f157471c4f958dfe19ca73ace3103f6386a739c4331ce309d4737c66103e139b631a855491e723cc72f84471ca923ce229844d1ca10426189814e801304243ff800891cf18cc33548e18cce110a46fc0dd01e635ea46bc6590885233e332907a919b1dec7cf481f82e2207a45fc3af214122c633d9046915f0ebc7db48a9881e22fa453c03b011d158e32a856291471ba445148a18812432244fc77b206d1e763ce85b48f231dec3c84419880e106220dc40708351086203842083cf071c0f34431881210c23d1c77d0f451e963be87a490b71dec7ea478d8ef61e323c7c77b0f1d1e9e3be87a69083216c420480790b6201a424c8a91091221e45488a690f722a4443484f915221ea3f0c84f0fc11fde42787f68fdf213c3f74885919a221243cc8cd10f121de46b8876906f235c41b481d91ae20723eec8e70fb922064738880909723cc425483b91e620ea446c8cf11192036467880c8fe323843f847d991be1f62304c8b10c11227645786088b73227c2dc484b913a16e2424c8a10b710e36425838c908f211c1c6484590920e323eec845071900263ee80088fb31f6400447e18fc20022735c61d0d6d10be02e842e9cd3166c85c433f88a20cfa0efc1c903bd1cc63c187309cbb018c8394e538bbe428a720c3dd1f9138b63c090349c2f01cc8124ddd80ea3fea6dec65b204d086e0e6821a8f5f1e043d747b38f021eca3dac7810f6907c60e581f083df072c0f741dd839207720ecc1c903b1076e0e481da83db072c0f646818f0a1a023cdc77f0f351e663bf87988887104422142dd839e0b720ebc1c903ad1e7e3bf879e884f103c213481580e6205203cc5e500f1082e331820a9b0701cc8824d5780de44a266ec3e32071306e2079002918701740318d78917f131421348bd8a62)) (q (ReplayFast.packedGroup 6 0x361c36682f116351b3637f8d90838723cc04d81c2894b026c02d88f3094a20546c78d871b061dac6be410991e6026c252809b021235bc0578d81000e16242f4855f1a9918161b883fc8213026c0578d8100b6001c0c388151b0a04246c740af91e6026c057442d8a26222c4448fe120a210b22acc2d3060d146610c8626894f16ec2e084f48137016c28c867701360174003806911e6111436684891b06156487684a70c0a21b4838841d0e92432c2af8e7a8c0b360c06e888d0fe61812366c05b0a32026c03485590cc243f41988de08c0b06ac6ef85ff830a201228cc09b00b623cc2ff84890a321d0440a85590d824344834876d035622d228cc8f3088a016c04d85ff09121204302865b000e037402e881909ee146472a8e7b1c5e39e432784a90dda43e4838451989ee17a43668e4d1c4e38f472390ef09521bb428c886c8d9b1db43b58e911d2618d437f866c8bff016c3fb85ff1c8a38c443986cd1d0921ce479847f1cae001c06e809b00ba1114327876920e23a0c743886d111a20644588fdf1cfe12a428948198ab2026a3fbce771fea1b3640a8de08ca3419483846058852156a2ffc09b0852016c2adc0691ce5156621484328677185435a41098aba17a46a6409b91e6042402d809b000e17a419d8e610cb601a487e81f107c20a340e5855b0ab21db43b58e631cce399431a90cd0e5219b43e086050f7e276a2adc3eb0ab338fc6c18dda8677016c479847506761b1c6f0433b9fea1b346f0409b91e6026c084c1091cc2122472f410988e611d473b409b800e0374479809b1c5603d623a8e308137001c479805b0b1201a404d88a70bd203d473084810ab2376a07ac44508ea11a46ad8e57013a00d425587f68137016c0348e71086623cc23a84691bc206040c2833a80b7001c04d88df00b623cc252800711e6111402d8d79013635ec0578d8101ea17a481240f58dda1bac6c38d8909ee362a02dc05b00ba001c04d88f3088a037407a8e0f1c3612242408e191c2617a40848517111622247f0905120e210bc2ff8e1f09ee10642548e1c8213001c37686eb1c3a13dc70f40f5800e026c06e805b00ba03d447984450ca6397443988170ab61224240865104b20424868805d1cba21cc40b865304b221b4084888d0fe71fcc2f485168fe71bb437587f3035613dc6f147f383563792328ce5d10e6205c06e8e2f1c5217a473e84a91c66129c329805d0212098427b8e348ab723cc222805b1cba21cc40b865300ba03d42ad8259021237822adc09b1c61016e479805b1c2a11d470d405b91e6016c23a8ddb11e603d402d848908ea12040338559a12640e202dc8f31d02016c6f044a78356375202dc4a700b6001c04d80dd01ea23cc22285e91c6209640a7800706260cd474286510ece079c7418e871022223428b8fdf11624022084c10903cd129e04d8e7481eb23cc00380dd01ea129c24484751c3238542f48d4d0abe15746e98e23030a38443b691031c41129e70d80f591e603d40c8818b094e11d4240903889ef195431986f90cd9129e07a81851bc103d6003809b01ba23cc2228e75091211d424090591cba03d4436888d094e17a471781fb1c85129e0038e7d1a9a145c25486e5094e07ec3758e471c9218cc82d44a79f3e438471940f59c5207ec71e409b813623cc07a84a59b0a070e2448d8681eb026c6bc88f3000e16242f480b11b02230c07a8d7d038612946b7855f02ca2c642fe83fb15f606d451a44a58bd2111403388a71a8a3edc6c384811afe12ac73e41c38ca611140ab81851ade157c85140f58eda1dac6c38d8d1b1e44846c840b191e602be23a8d86813702bc00388f301ea122404d8e190bd2037423a8e15111e35342af8dd2815f001c47980f50912026c70c85e901ba11d470a8d4d0abe15746e98e23030a195c708876d1c424064712409b91e603d42408489088a001c3f98e5d10d61fc404d80af01623952057c09b11e6111400387f301ea120423a8489111e02bc06e888f11e61204244844500f612946f540af800e3974436888d1aa213dc0e1409b91e6111400387f31cba21b4861886b0fe23f8402d80f50902122404680af1caa026c86840af91e6111400387f301ea1204244807b015e06146ec80dd094b0d3c14680070bd2001c73e84a7094a083440c8d4d0abe156c2ac8c0b1095353681e8aa8815f23cc22280070fe63974436888d01ea120423a84891aa213dc05781c38386037427b8d5320d2001c72e8873102e194c02d876d203e39f4254835b03ce095c13082c5116a09146f38e8f1d1643d474441c3800e3edc6a6855f155640f482081c3155102be479844508ea001c72e886d111a13dc2408d5102ae12240c080af000e037472e886b1fc2354c6aa8db91c9a00dc32b841f0c5219b26aac0071aa61db46aa85e906b640f453f4d559cba21cc40b865300b60c4c0f3825704c20b2416283db076609141ff85e91cfa12a47448e8d21ea3a2a6a9c76b0ece392c219863520b5354671e80dd0bd21db43b585171cb2396c406c6e5223d02be72e886d111a203443587f11f6e02bc2f48e7d0a2e12ac2548d510dca35743b586332236357a057cdbb1aa617a487980ae8fe723cc07a848108ea11140038e51206a35543f9503591e611d42448e5f206a38fc0c28ddaa06b1db43b58e631cca448473348b5916a) (ReplayFast.packedGroup 6 0x196c338423b888a002469f867304761c6c7aa844f1ec5059e0048d3f03f2080c7ba8eb71dd2196c0b38f550477002469f913b20423cf422a8f6282cf002469f844f08963d8c79e871b215d02ce0048d3f01663dd40b38e8d03f2081475b8f0f1b0608d60b08e0a82cf002469f8caf0c7207740ed83b902ce382c12a8eb703fe07f47878ee9046a08ea12ac07304a908ee0b38e0b02ae32bc17a83a307de0cb41bd4167801234fc0b3815b1e1e0bfc6e740b3801234fc01582771eaa08ec6d58051019e02243f587e90fe21fe47ba80091a7e033c04e805101663a340fc8eb700ee204c80e40b38cb2002469f802b195e18e40ed821d0166128c4478f3d09563d8c236866f0e363ba40fe8eb700ee0952447c467084d08ee0048d3f00563dd4447823b1dd23d8c6ab80e51d6e07e402a81ff1d1a022478786390fd607747f083011f0644ec8698f3c885f199c0f84277801234fc4398f63085e36ac7ba823b801234fc657888f1dd2355c75b81f903fe3a34787863903ba076c11d823505ea0e8c13b83ef1ffd223e0048d3f195e07f41018eb71d1a01bc12a442f8056033c21748738c96015c01580e501cf039c838442f80a210ba123c0091a7e091c74681f91d6e080c7748f75040a3c3c6ab8dab1b06223a40fc00902c234fa123c0091a7e21cc78782471d6e07f440f4873801234fc103881f9dd23dd411e8748848f3dfc65782471dd2207c7ba8f630c72196c33685230ce1091e123823d03b642a4305860d05ea07cc138801503de086c19583a2903f002469f8caf01e23dd431c82551b060774027807700de382c17f8f551b56373c227802d02b610be21780e7a0c60222004c0e7103e0022123c2fb048d0026073800921ce3c3a3efc485013100260048ee90fbe080474647df9eea00247748caf0fbe07ec75b48198c8607723fbc1271f411fce033900a8fbf00fc03482548e9318e40ed46cd8c5e00dc3ef455b8a62422213dc54f0b7617da073c0e700ce00247748caf04f63a3401f88b51e1e07ec2ad427b83ea08047ba8eb71b063c3a123c24703ad039e70586cd01ce35a401d8e0b1eda002477480650126023c222827b1d6e017c3f98f550abe194c218886b1fc207ec787818b1b9e07d47468f75080a12047c190df1e7909ee03280e71ad200ec047809f039609ec7aa84110cce451401381f107c20b641a3818b012d09ee032809b1efe039c6b4803b0126111404f8e0b1eda002465780610abe192c218886b1fc23dd424082550cb63cf474681f10c6200e4829827b09460304269c3bf049909f632a90c081cf3db44478dab09a6019405480091dd2024c020803f1e7a3a34127822104fa039c52344d389a61fcc7aa44d39eda382c3a484290abe160c7ba80a90902121c79e8f6309a612ac54f47498012039c774455b9eea3adc12ac65b0c7202be87e81f103ba21f40ed40598c8a0772004c2551d6e01a43a4855b11e63cf40048f6d08923dd48108f54801302bc6d58749088a095475b80690ab6024c01d8d69013a00fc74681c511e63cf4203809902ae00a440c8dcf21ce061c7878e0b05ca016407b80088e93095475b90e91efe01a40578dab0e923d5402e842f10da430c4398d69013a302c7b180d50fed302e12a8eb700d223cc79e88191b9e21cc6b48033015e36ac8748f7f0e923d54217886b1fc2107c7ba86290cb6121c38d866e91e7010423d809290e7095475b80690076024c2ad84871ee9156e3a480af04aa156c75b474984aa3adc03487491ad200ec3f980928e93206405481a284ab21cc40c8dcf1eea1d2403382f11e7a00dc12a848708ea3d8c7aa8e5d10d63f8420f841b0c5218c42558e8d1ad200fc461c23d03b509563a480670126095401f8f0f03ee3a323a4c7491c1522d60338185011d22c601f81d6911f06ac7054873888a3dd48648f86903f12247ba4819807a1d24705880580ce060404747f7818e095c80e8f748fe711d47ba4749815e1b360d58daa894b01ac23a8092815f01940578f3d05e23dd213fc107034502be0328749088a02bc78786cd1d6e12940478191030a3db4705827f10d63dd423a8f550ca605aa13fc0af1e1e0194252808f030a382c0c88f6d0316373c3a484451fc2401413f881f1ad112963668eb70e921114014803f1d1a18c42528f748fbf43dc20f46cd9aae3dd2057c7f31d1a3dd4032803f011e1d242228417091211d424386391eda3d547b181db03ba08f416f8d6909a612ac0578dcf0302382c2c180e90abe2a7a057c03502ae02bc36688628e93019404c8093005200fc01e803b1d1a373c6b486310e921f7c78787f383ee3dd46ab8eb68fbf064412a8f6d1c16207c7f2841e8e930194049803f1d1a02647ba8d571d6e07dc78781911eda09f6229844904fa3d8a366c7ff0221129623a841f21ee3d52178c0410902024a13fc0370836107c2518631218e08f4746427d89be3d520e1c039083d02c63eb87cd07e21eda057c0370835026e13f8e6e80b7026c02d80b11b01016e057805b000e10a421990e911bd05ae03087de8213199480d40af8136016c4798445015e360408484a51ade01840e18d850abe05ac33b8d8f114221bc85e843300d2198487e8313005e35b401e808e82d7026c0578d81094a35bc0e18d850abe016c0848d7d02d610cc6be80690cc243a40f88d7b04fa)))) (q (q (q (ReplayFast.packedGroup 6 0x84414a822e9f6f07441764fa38d1e17343c84f9f87863f8a7ccc5cd113d3e2624c84ca9f0f20dc4134f75904a20d47ba4f838716087c1764f81870e0bba7bfc44108653dd6117838b05dd3db62a485fc9ecb1f1485a4f6387da21447cd8e3c9aff0eec6bf46a583d2425234cc6a50d32189a7aac3cd1e7b175471e460587b61812787cd530ad13ba648b86f30b6e369c4634edb91d61f9470e4eb7859e0d5470f4e938d862332746c5d11ab53a2e15f81689ca30f042ef87bb07c63f8c3d987b50d3a39426e7c3c11b9d3a261af82b107d93a0636187a69cf716f42674e738bfa17dc2ef87ce909321244764e6f9f5e1e32733c5d91ab539966a884b09cc7177c3dd85f89cc33e440d28043016e044c0134e5f859e387a0f0c1e10641387e1d68e1e9caf190421341ef8cc207ba271c7470f4a35b43b8423789c608dc72b8fef15ed396e2ee8e598a4a17da72bcfef1b1939561d486871f61394632e90309c97177c2fb4e4985b2025a71fc1f91d39373e3e28dce9c7b1d143d24e2391c6216a70fc2ef106e23a43c64e1d85661bda70ac3df07661ef42008e139fae09147f14dc18a0e37026b4c3b3057235a2705c5310afd37ae21e86269bcf0b3c3a381e3064220fc47b8d5a9bcb16a42fb4de38b4640f2271c4e307663e326efc06f004d376636189169153183c4544dd38bba17e26d6c5071199138e1d982371ba62c246ec82b914622b3c0db83d5018a2c1c7c98fdb034a2c141228de3161a176436184e30f921e9c58588f50b9a23946ef44e394622c2458285071fc62c2c3438f651f02138c6d64de387661e041ef85df0f8643943d983ff0e5e03f417b8fbd05b9376611b8dd91bc32c1c0db8a309bb308dc6e983b31b022c342ec83d916123e4c5828a310a0e37643e48b0b0b9a377c4718f9b0f4e356c36086c315de2b3c1ed8e4104260a0c339832507460acc6264ddf90b6376e6bf8ade9bb328c46c08b0d08020f7456786c3018a0a846cf8eef09c63b6a6e9c237146206dc6c78b069b9f1aa47f14db991da221c2f5431f8e8e0c8a11bc157077e06cc0d881af152e2a147c98f910bba2a4c0d2831f051a091411b82bf05722a6452c8db9153a1e041ef87c30f660e8c1ff832905ee0de26dcc3d50bb21b0c6dc85fb1fc613ec54d8dc18d0e245e7e887a6863f06bc0d98a971f2202dc1df81a5008606c454285dd1b022a746c78a99063e1b043618a590972032c8418916863f360454e85d907b206947c98a931b7217ec2fc8401080613ec1ee83db069e296453c8133063e2a6c6dfc5490f3536ee3a38e0c863f17641ec85cd0d0e1e9c47a88f711f223ec472883f0fca202c3c786f3035a0e0412c831e9b731f243d38a9b11ea1734472885b1b5735fc5344da7910212da6c7c7cb216936360da81b11461362e84f822a908b0b3c0f18845105e098a6c4cfcf05dd361e47a8d8591ca216a6c0c3df0f8610026bfc12d034935f63a38f889af33f2c3c64d6f8ee635b63f188f69ad30f742004d5f820e41ca6aec74d0f49356e1e987470f4935562ed859b0bf1354e44a88fa9aa321ec4764d4d8c8607626a2c8e91a7f1f8c3bc4caf9b4e06ac70242158496085435a4c0b8aa2153448ac04b1ff522d631d873f1153187435a488f87b60db47cc48658092075a40fc3d9035a1e940988741068d204e31c81d88fe30f6c1b883fe8fd318e401f81da8e5711d485c466f80da3e8a318c0fd05b91836322847702cd026e037809a856f1ff4411822e84831c0433740298c8a01340ed40099eea002469f82411d6e00a40fc8e8c848f11c43394029805218e41238dbf1dd1091e0048d3f048207f475b4241801234fc01482411dd2091c7ba8203056d04ee024813a8adb18c40e143058e560b7215bce8d0c72416a13bc0490c860c140ee424780523dd437f8f86848300a412087031ee9090601482750cc207bc0048d3f0482183437185e507c61ecc7ba86391d1a08146e08f0e84833dd482d802884770c040ee42358ada15ac2e341f38c6e11e40b3c0471151056e27382b6827718e407bc2ff03b9039e31a866a81671c6c339409d89361a0203ec63708fa19c2014cf7f001234fc65780b3001600a47ba816700fa35a402380451e7a3a340fc8203040a18c475b8ee91e1e196c6ab81f31b0636ac1fa82411c16014440f809d1ec6036c11d409d8e360b2a03ecf750052002c0048d3f013a3ba40fe82070406038c75b8f0f1d1a196c6c1804d009218e487e8e0b1e7a373c189805302b603dc04487e90fda01f4446813b0aae039c7b1900f1eaa157c7b684830ce1039e0048d3f01c61bac2558512813b3dd4014800b001234fc11a8eb703f23a3402680490c723cf46e7809d1eaa091c0738f6302da21ca073c2351d6e18e404e8f550c9a002469f80550e3609547b6817501cd09562418672848f00240708d3e813b002469f809d01ca033c7b184df1b55027612380091a7e015404e8088848f002469f815b02ea382c2748f6c813b19643f487ed0ff2223404e8dab09be3d8c25585130dca19b204ec0091a7e015404e8261018d08d60048d3f1aae40746d5825700a2027406789151eaa08d404488650fd108d60048d3f046a002469f8d8309d23c3c0be8f6c8477022481987ea81673dfc1238d6901663dd40b3c1671d1a18e422280091a7e08ec77481fd1d6e) (ReplayFast.packedGroup 6 0x108c265516f856a0aa45a9516d884616ac2aa42f585ea0e8a8b5c7510c4d1b4634786d0974b16ac5d25169877e02fc128516790524222461c0451185459634385071f7237828b1c5c10995458605f81a89bc31a1c6f0515f8052076c01f84948da302b411746cb8d961b4431351558bc213d2560c3d71581138e1e984e29f070eac7c14e8187ae3a0288ac29d2229448e02b912295ef14c457b500b86c6402a709c3c11c2521ce2278872a2a717648aa4d5d87a635728a5c5dd22a545062ee914aa21b01ac8a04fb188ae44327d1c3af1f4504262b98108914301844504faf87523ec2182cfaf20910be617c830494f30edc53c50db8902436a470c07711c1077e02681dea0134024114515d98361804125515b834e434c0605159834a069c04f8feca2af04ac0d4515587b21e926aec5d51ab9454e24c851d09e945463318575088539861df8e60a29f1f04716514d8fae3fa28a5c51d0be90c6e7cd87a306361ff28a4c29f20ad3f9e3e38fe6a28f0f34361829f122d3c3e2d985b1079a1d1478787a49bbf0a0c143809f1bbd450e8a184f48d671acc7f15143a11601c427750e3a1c6107a1c2c3850b710c1607e8304a28311bc7d9513f8e56178423a90db0a6213ca89ec4990ab544e63c991378be61f32852c51b214944d62c385fb0b5d41d600d90748653182c194446388c644ce2618c1aa253011489451318c66445a897c3fb0f9d44960269124a25b01242aa47e18e261f82895c145032d239e387865b11cd44a631f824903b5449e06684f8a24b08fc26345638ac613e2891c44b20e1448638d825483db112c11b407380e60cc40f6423b8476077417f8550885f01dc217511d882213ba88cc6eb0a2529865309115148a0a54546511585220a7c5274a61947e29841558a56865f18cc19786b8a227196c336510f8c3a1af2884c485046d441631e84770986109a881c447046d43ee30a86bca1f3116411b50e58c864392879c041007a153a876c7d920a540062b78346917322e4210d0010841439618081d88d471a5c3518626a1c318f431d854ca1b320fc42a50d39fae010c54950d18a6216742a750cb842e0a1a860c40f0826132a21cc6690872122a6c6c0bd035108ce2e085bd0b0108b6119838304592bde2cf8ba48103147c0404a859e5234a42258f4286531bf488e4237865208dc6c648498ef62122194c329046e2bdc0d78a84a17323dc3f18776a1570f0c3cd4237865208dc85581b9036a2a5a844c3a705224222855cba3036e2a12144c837159d0a1614483990509428e05490958242068a52cc3bb14b1227e2e48db9113d4226108822e9ec71a9c2654e3d8f7e2de636a8b78909321243c74ba78e821eca5d2c1210a9d2e860a1819a846f16a411b8121033a065c0d1803b1f692de61f287b4846f3eb411b4b41823e2a4a11bcf8f046d2a6e2ef87bb0bf52a4e1e181a4915702a480f4237869e22ac194823716822de45d3900b174a1cd41d78a931f46418c5d04a9383a21cd41d788e911d620dc4148acf05da041c1c581a3015208a41528a8491570d3c11b81b5215642244558a9a948f17647b148ab836a08dc52383cb11560a8c1f648ab836a29a442988e510a23e6c0da83cb0e6a216c7d185b111562a4c295901b1cd22a7471e8a94a11308dc0da83cb069e0ca454d8a470dca42ac2d48e7309f60aac34483ed20d3215c3f286f684ff02a413f50638a5616a481e48bf907620ca29cc211052622fa082c539020941660e883631bb60fec7225039832e40de01e8092a06b14742fb50338bba16a42fc5025876e3f8a194cb07065140868a284329b5338240d58da8a00b1b0c7b6c3d90bb21e9a6d5c5df0bf12c1e1da8f8c95df20dc1764acf875607441b182f2814f12840534a59823e0682263c63f03b50ca611b8b07065206cc0d78a9714b2131a53cc7c91fc529661da8a470d1240843e48a9a898f08dc5838329035e06cc54b8fdb076a069457785d907b2291c52c84c715360ebc28e8a7911c63e6c3d28745207a166c54a4a798f161cd46d544c78f921e6c7f184c71ed92966523804301522a4c84380c10146028452c8acf153529662ec83d9075e17343c788e311d63e6c41487e50f4e356c7e886c114f229642ee84f507b60a1c27d828d0ded3f4e30b90d89bc317343c74ddb854e3f4a426c77d0e8e0b3c42687a4961b07a41bc4aef876a2a5c7ed81a500862a743c087c30bbe401442f4adf8e6a387a194c3291bc12b0614a8dd886532b041da81a506522c2c567c7c90f36207e2a48dd286533f6c05483b5034a0ebc3448a31055a2b7c47588291fa222bc567820f07ba207c58687810f86177c1d183ff0f660bdc194872f0c612b7e3c587351bb5207e1ee85d9055a1a241d788e311d620247cd88290fca356c1198aef03a2387456f80dd06da0b4c40f4d6d87620ffa584c7731ada1e92583cb07204a363c5845025960e06bc6c78a9890bf1f0c42f4b07a04a2c1c0d78a96a04b06dc0d98a30a0431a0c3448fe31535407e1d582cf06a207441758f8704653bae71d8eeb203b18fc0ec4fcf9f9e0bb280dc52b10d140663e58d54a0171a241d787350f1623a447588371052402a2dbc4b70b6e17aa805c2a703a208ac804c38b05d940162fc902d08c13ffe36187a29feb23ac3f286f09fcb0f7415e84009fbf08cc7c382f29fa3)) (q (ReplayFast.packedGroup 6 0x6d413242e1823a482a132d16f168e1a247d68b7f059607447754263815a41f20f7c0ad036a2eda056c0ad076635a40f7834f04c62db41eb92190bb21fc41b98b9d1bce2e32131c1ef015a35a4909826305c23e4c6b5837316d609941d68a5916b62d62132c35916b609926b5d21716ce1b0c15085070b9a1a1c7748dad0de603441c18fa484c70dc490b8b6b0d860f5c7c9826316cd2e662ec891696cf06bc5884265a2ca2d9a0f7c0ad1ad20ecc909840307fe0a341ed81ef16da4614361826483df0ecc1ff83db078a100c1468d69160e07ba5adc6c303c6099252ccb7516b62e6452c85cd0d0e02a47744265818a3db47d3826486b32d6c7498b9883df485c90a86c303c63e4c0f783591622098e2ec8dc083df3c4c0f78eaa815b2c1c90990852432098c1a7921d242a02b40d7874d9afe2b92056d08524321a2416f82cf03a247c40d7874d163244f435d8b111d1e02b48548d6a8e9b04e43a6521d86da402c90dc1af15c9098e1d783b507fe100c1ed83dd051a48541319216a43306bc5915217835e2b5290ac1af15e1098e361877d0d1208441318823118a3f4407486f2a4272c1c47e5161877e45825a6c3bf1699455e1df80bb22ad476e6a6901d2152077c43291da96a718ec5a9521181523f5a8cac6892329483e1308ea29eeb3f5c54980a9020e3dd2906c6891f5d482e05e81a284bf0eb412f5209802a467a82ec66320b91f7610883ab0fb9481e2e6885aa32b1cd43c551698d5645a25e3c2cf06a646525aac48501f11e461d6879096a7156c89e849f0d7114be2f0852f22a92d36090916085c720943ee82e3045516ce2d98bc516aa1a2c5e345b38b661a1c5a645b38b662d4a359c3c10d6548161e083a2a40718fc35a5201803e006406651ff87c617948ff86d90f6d47fe2f286270e5a1b743db51fd9f96399a5cfd1fd173e2dfa8fec36106aa2e428fdc46f012147e635487c72049097e167825ea3ef0eb46f04aef8d56147c3914137826e1d3212fc77d0e8e097a423caef108d47d634187330f3d463e1f1918e9abb19643134b9f86ae2dd25b7cf9b1d010b865cf8b5b07a62dba114c38b05c208a23a6c3d30e9a42046ae51f38c7207728f8ccb1203a309a789c6c31e2509a678a91ed1e150996134838904c9433e7e58f3c864705142f090ce82bf0b3c47a88f7106a20fc3f182ef0646057c3b951ef9b0e399a02cc04d00b147b631a873e9d27141c74951eb808a20628f4c46f0afd479e20a840f0a9920b639e882c877b0ef465c83fea3cb1ef47f451e387ba0af47f351e182aa0652297c4f9086a14ba8efc3a7045d20b61de882d0f3d005600a800b0181477601d90d6a3b713442e08552978712d46a88f988aeb1b842ba40818dae02022d9c68f178515a62d98568a0f7085c05c907aa2df45bc5a382ad176d40868108284a3b3167429891d78846153a420c84111b91d8e3328762a3ab07340e58282a197200486551d3893e156a8e8c3af055a1a2445791cfa13e1e2a8e1c3072386076a8e6c63f0d6d1b6e36d86df0c4d472e298859d084615328e4d13d0d75471e30a86b6a1970a1486581e9004d46de2509176997346dc85540d581aa32e406780db1ac1471629885530aa216743004d539aa615926f5c4f50866127c6f547fd9f32427c3fe51c3860e190c18551c18bca1b4c24c851f228546ee3a08586942f1284060482d861218fc50b47fd815a1a3c116421b84360e8a194c67b06521b8a1e7d1bb0f1d098e1eb882d04c5097e1e78f9b1076097c3fe518187be46028dfc21104513ea636183d71f523a028dec6c304cd46ee2d887a68da30ebc7d1909f0da12e7e1e783d7173d46e62e1854ea3031f048c051a58caa46928dbc303152546d620a840f0aa53ba628382a107ae1b0c77451b3855e0acc5db4e3f9c6238fc67c46a582821a923d1c3cf0f4533fe67f8ea303f238ea8d8c35b06d62bc28d7c6610dc52dae14c82b316d546b610381fd1d4d351e21b8432896f141c25b4cbf91c63e6c6ae4cb9997e351c0728d9681ab32fc65c80d519e946ae24c84f8a353310c61481ff17a1469e82d866d234b195c3db51a3886a46862f084ee9aef1d846bb519f807602428cec4870ce5466e1eb8f3ca333125c25b519787be0ffa8cac1330645464e2f083e30eb23ffa8c2d185173946461d4878ca31f1d643db4fff8da61eda3d1c7471ffd097e12f87a29eff1b7c01388011efd46367dd9030a30f0ef48c351818da646028c5c5e5010146263538fe2a30f1cf43cf518583c62db2088c5e50da6450a086c43508650016088800502190c6e2e084d084c70c6c131518380ca024a8c0c5e50f693ed60ce8fb5032d0c862cf8531216d0836042820c84bf0e2c12f83209003032c40041e1850620ec0f0517f824e0c1a8bcd08b0016421a7eec12d060d04a67ee86928233046409480268aeb179424c857509dd14661ce83930a3145b609c8b1897372bc409a8b9a942f0c24185804903b526064bf89810c4d285650a8a170c4d2d363448b4c85ab0b54013516b824e45b2396c75722d5126e1419179050d086e24d849d043515d63c090290b8e198c39685750ec545f60238494a2ef06948bb81a68a333f0c28c83a2a2f701143a4517980de43f28bbc043018145d60d381a50086421a7f5c3e51fd545ce307860b0ec54476209911ca2e3) (ReplayFast.packedGroup 6 0x101c03a8ddd0ae21b1c813864709be30d46528bf9038e015413081890626079c4078811220e430c33c8ca322522fcc06788ac831306240a7521d888a317c8008ddd0cce486a800cc5f07360e7c800921b83fe30d2800d145200223827dec7850f0610447de40d98a8e036290cc7830f0219943ae456f8f061e04331856f0eb9441602683a1072a44125b3c7830efe0c045b351058c1a441412852178e8a32d26aec7850f0610446ae51cd808a08f48434be78e2a4732016c41120b900ae015802d17cd48562579052a39b1e143bf823f2399484e63c844b17c9482e1ca839b0efe1e041fe87cea3fb47f45ed8c7d089631ba8fed1fd17aa114463551fd8892115c5eb51f188e608da8f5c7850f06072420786450c4d106631584a908314726321854ca36731fc638844b17b943861db90e09ab3088c6ac4f4f9e9e2adc3478aa29e9f1a2c3448aa483430ed40d04001888e12a431690710002414a792ca4f05462a3269ac8e109aa156a692c30123d5346668c8d251e4a115c7a74d199a3234d42258f349a3311242288d18a35b07dc751519780ca02428c8c4670415463611e8028a2f708f48bd506f8ca641ba8c2c64b0fb545be2578227166945b62ed8e0aa2ab460c27c4799876e1e62182c3a505561a2418250e18f921e6a7d0c59b1f41042e87086b50f0a042a89cc3b70f921002887c5212079235646a9190a2170aac1f650fb876e1f1c8c44895912a236a36ec6dd0bca13ba34dc36104c9027634d809c8d5b1ab439d879ea1db0f6479e508587b206b20ecc1d703b2002c30590fca0131c4489c46d987a21b626efd1d51bbd21361d5900890930ea442443d387a62132216c44708593f7e0fa8eac9c37386c67b4e998ae23f7a301c5e10c0533d667a81f91d3132ee2a384ca81b3151418540d381aa036406980df19753fd62df85c509e932de2f0857e81d703c40758cb6917f16ec45f4fdf80ea110a7dec6670c4d3e9e25091549eeb07e47564ef99dea112c77c4eeb9e0634c26f3cde70aa5007600e800f018133ae0fa820319d507060e48eea837b07040de4f139c7e313417a47319e2631322cac5bf0b8a13ba2c9c5930b2a28c216bc2d70e613c5648f84fd12313c4e5ee820718bd39de08c81a4997339dc65c4f039e62112c7a54eeb839a09326b2c22304423592757cfd7013e456a749c6350c720c2244fc5d1113d381e3a58e069d1f06cc51e4cf79c5e3a6c0fc8cf69cef46b467781fb1a093916307910e9c4712a431690ec9c37386c67681f519bd386e10181fd1c31379e60d830c9b831264265913b09dd36b630986210d791ce630590fa8e631ce439846038c0613ba6b5c06b007e024a17dc03f23050bd617d82f499c333846b581f7040a33ba6b5cea703f23412670ce451c3607fc6704d639cee34c40fc8eae99733a7467c81ff1d892e367f0910a908b14c42ad84d50afd208e422882296b30eec16acfc305aa0e8a411c823165a0a9452b4845855e21125a9cd63044e38ba523cec31d4a096c7814a3f8bce41f40d981b9145d22fe2e084f8908b0a5c1518a3e90470a641478a44837b06f44a646d98bae04e40d6456989fe1bda132c3cd148d083e4118fd0826f04dc7f485e51c5a1b6436e820e84bf22fc177420f87be1ecc71686c10f0202b453789251562297c14d83b5231a2e3455983d50ef60eb41328a7f108a083c1d1908304bd09965598a6f07be1ecc3a08cdd0ea22aa42eb873504ca1dc41b888d111a628dc44888e5026a1644134c56910b509965378ab30e6a09a209bc0ad14de02b455a80ad16a604dc6b48a7f07a632e452f413796a635ac0568a7f015a04dc5838a36826f02b41a88a4d054e07441da8b5904ca0b3c0568a4d15661a2409b8c271d1e47245544b5387b60ed420080ad16a635ac15c8a5f0d860a340568f931c262a8455986870b9a1cd47fa878896a735ac1ed8b53171b0ed41a783fe96a702b41ec8a4d054e0eac5c68ab30efe42ac7cf87330d063dd45a988f51e7a2aa26b5c0ad156132e62ec8b9d86a2379a5cdc1d1054e38ea5ccc7370f352dbe6a68f1490472dbc4114b8d94de402c5264b6d978e0b3c3ee883c96d73a045adcfcb1bc102b66bf80ad077e2d6a056c0ad16b60f0c83e8b6b16da074405682cb236638ec77581d705c216ca5b6c1b5168d2dae0da8b7e96b72dac056cd7f01592d66854886503410c961d18325050102b60568b59160e0de2056c0ad076a0f7c20080ad0bca1e041da83df0f663fa41628b5b16b12dae7c6907c94b329645cd4b678c861cfa5adcfbd034d2d6605683b5232d137690084dd0c4d2966099916c915702ec08e81a08fe30cd41bb47a3807e023a26ed0750042033215bc5e509ba38b212fc72f05b902b6056825f036a2eea12fcb07015a06bc59240ad815a0f0c7c6907d160e097a133c3ab056d097e90980ad076e097c3598d691f3e384c3418401242e0f145b3850705421b0c5cc425fa426097c156908484bf02b49098267069e42ac7cf8a931fae32e43998683020e02a4842921b03a2097a133c3b708060ffc14683c507b60f7490b92150d863e7c7098683210a08443d188f9105e1f9413380dd0de509967cf8a931fae1a0c08388aa84bf0eac7ef41ef84be388a056c0ad03de098e0da8bb883df07bc7f7826283df02b40f7826504c50d668fe8f9884cb))) (q (q (ReplayFast.packedGroup 6 0xc31c865520ea189c009874903ba017482d83a1072a1b9438186ff04a2037c2548c5700022ff404d81d5018e2f9206fc703189e107c04d8c3703fa2f7c063cfad114d01763c2877f0df21ad2001c0b1000612a4255805d1945000e35e80b1006e1334214802b000612b465180c705fe313404d86ed186a2efc0fd848b091e317c03281910f45031e2568ca30c5a00ac13a8c35083e47344118bf2800705cc001805da2522fca001c6e50d7a02c401b8429005608f43838ca3189a00045fc809b186a07f40fd8bdd18be01943d181f105f50006316805d01be144c216888b1112000c3fd8fe120a21fe400080c70c0e0a3c349423d82e600dc2668723085217142df8bf3008a08f484384f082e71af40588037085200ac2e285bf0fbe05cc6518c350c5a208e87b80348fbf1af437d8caa895b1e143bf9202816300dc26684290f0a1dfc6388639095a02c463944ad98e200dc63684290f0a17142df8781095a1b9437386ed18ea3114374c6550dc609e427844ad895a1af621480370b2912b635e868318e218e401b8c6d099a1e141d08783072a072432a86270026076c3748bed04a212b43818a048dd331c431c81c90f061e1432a86270026077404d8c2d20ea230c62281fd17aa3eb43d146bd806e107e21482ff8b8a423213bc7850efe18fc11f86bc83e306442454173813613c20aec6550b290426835859480131e0465190cd001100d601a921481631ad437c8594806f00dc2c48823006e1624024c5c30a9900de0588dc119523264638803705fe00ac3c1839b0f020e7c024860b0eba1d7c2ab8573181e0d0c084910917b904269118109194a1c2413a410980620184317802b0c96438a024c0b11b8232a417f8c9918e200dc3c285c50f060724084804903b60574332862720ea47cc0f88bdd24462f9c4618e710576328c2688bf3194a1ba42578a0482bb317c61a81ff22f62f72084c733244900de17f80b11b8200ac1cd8781073e31c464c8c5f194e32a413b8c07006e1f7c651862d083e21748288109186a07fc8378bdd0aae0572084c6430f0600ac3c281c90cca486408486270b3e16740b9894e8fbf1e048048caa82bb1d8490f8342821309dc321802b0f0a1e0c0e4848517c62f24084866524322f2c313859d0b3e05744a742ff9b822d9c65380b11b820bfc65446cd836e28ea242c02b22110cce3c187810cca0ccc3af42ff890a370401582ff18e2301c86f885d20a21b343328e5d18691b363c187810eba1d7c2ab833320de30d217fcdc100561e0c3c080f705fe063c43286290c1618fc1bc875d0666155c3ef8c7117ba328c61a803120de07f44358c4d1fc208f482984af17e51216058842900561e0c2df87810b8631bc64f8b67193a121460280f70c161d7483c875e890b10a43c185c30f0216fc46786cd186502c66e08c99016237042428bdd23fa48848d78dc1244e03dc314802b115a303c5c688a0915b03dc30582ff10ca063c70b8c3506fa0afc4565227a4422d9c912c5c30aa548866e08c99244247f25c6cb8d10d548866e092230e3a4882911c02b22121cc2910cdc1195546be6e08c7088c7118c61a42758f0a1e0413a91aea43f00fc242904e81ef012407b51fd9b82326489b8caaa3e712140c680948dd31a0c2e2877f0dd2313411e8bf309a2038412a517b890a063404c51378efe1e0489b4dc18162120c2e1854d104709dc8dc4255926a1a1c48f41d5987e07f462b40b1846e00ae22280b103aa00ac12a8c1b23fa208c6e0860d24253f1e3c2877f0e1a1ad26e0cdc1089e112c6364dc197b2111c5ea482383aa111412a8c1b016200ac8fe8bd718d6115463d87f58c1a322212ac02b088a16fc12a802923d6195433980b50d5607cc6e04255805607540588395073647f4266871b04aa1fd4200860d8be618323fac77f0f02322438b87ce84ab00ac26681d5016247f43fa852b04a91fd60ea802b099a183490942418caa090238dc4cd0b8a2f9c8bd84d08c1b1dfc3c0860c899b171426691290995183638b87cc816b171405a8029099a1c3426840b5874217141ca86ab099e1c6c128402b83aa02c422291b317ba31fc014805918361144227821d05be128c64c8c8d0c1a151c5f98c0700560016070816d016a00143ff87f4902f1dfc3c087cc901f28fc83e8a3703622a2a0eac1d5007e47cc90f806500ce203a2b1c817183507560ea84450131075690f806500ce0754407921f00ca02c422285c50b7e18e42b141d5a43e01942df8067016217140ea880f0caa13e20eac39b0742487c03280690502006c3c287830392189c31c81d5189a3f1c411521f807e0b0a90ecc7f18e2111c6464189889a31fa058c445016235ac30440b1831220442228c711836430c0588816a18720440e4864520bb3ef4813cc35115b07f462648178b8a44948c684ce816320440c48c710b7e10440e487850b8a191482e8ca91f7a30d402c80b11932205c3b38ca6902f0c04231c1ff18bd02c6408818918e21914222816723d6197c231802907420e5412881c90b7e10443c285c520ba01641cf85470a8a0c2c2df877f195617cc38e80b08c1320445ee41e7838e1c9c18e8609102e079a0c4c811088a06246b58bdc9023072431c8d5c8313115c22a8445191a326490e818909be203e5fc83138356303a0c4c56f19522d9c65387270c5e) (ReplayFast.packedGroup 6 0x195c0ff8c330ed630f2019cca718be00263b68c98800b00140008059072a0e7c06c4005800600048f58029000a44140638c8c800b0014000847d2242158a002c00100b200a48c6864501ee000c16f821d191a301c5f98477090a00cc60d8bdd09460012001c035000219142e1800908fe000c202805c800700d400080090902000c6519125189a037c27d8645081e1e143c18c5f03f6042461a4009806a037c00184fb000247ac02c8029009a306c2b1807f09f617142df8009024e00fa004c3950b7e0e7c2e1830b0a8a025432b86730afa1aac0048c610ed6326a04acc5f189a32640fd8c350cca1dac654407f89f6000401a80df0c8a01342e285bf0b86101407b8551032200fe82f8094806b000c0008035007e01fc40890c3224a328a03fc00123d6320463f91250cb6311c0fe8c2e807f00d43048bd6806b000c00091eb006a44945ef803f18c207fc651865b186d00fe0018001224a13ec2b1807f08fa328a01ac42909f61e14000840f0f061914084800123d602c401a8bd10dd62f7432a8be0806b02c401a86eb0136000401f91ea806b00d405886e5000600ac62784ad094630a4372877f0f02315c73e85e70f9902c6001800123d600ac058803501e2313c6268c29225219545f58c5110e646a472e813b10da300444681750a26312c25180ce81e300048f580b101e200fe32a803e81e300d402b8003000247ac323802b03fa30d461b8c392252081c5f49071185621cc436813b111a2ffc88c8175094630cc067c47d183502c621484fb02ba2f7201ac00301e20394627912917d5000e00180cf17ba0004014868307420e54058825109f600d406f800123d617142df84f10dbe01948454035806a037e00084691ad5033e00084fb23d6031e408815c8163000402c918d1f91026e62881fd1871000e001807b0d0613ec00091eb0162430c0638493013502c6001800109f601fc2b191eb0c8a07240588811018f195401a40b180f6124c7de84628137000432285c50b86306c2b184cf0e62349402e407f8002191402685c30475017607b8550800700043bf8781000611f402e85a70f9a32aa02ec00100ba1914207878303921b2a02ec0010006119401ac4fb0b29000e03d868309f600048f580590c8a00ac1d085c5072a0e6c1cf81c91836158c65d85450616000c4088fbd0cbe1c7c01a8f12800713ec0018594806b03c43768a988007000400191eb00561e0432a865d01de2a5454e87451951000e01582370002108c2ce8c1a8003000c27d8001013610bc03b805d0392000404d8fbd0c5201fc4088035000600ac6388c4d006212a482980f10dda1f6204dc03500022044813807f0002204401a8003005631c461a80310c5a12a48298861111a026c0ff8c5f0efe1e0428885130bce1b9465583fb0fa5026e0008811006a000c27d84cd01b603945fc91cd17e501fe0008811006a000c27d84cd0392328c31f827720b900fe0fe8c348003000463f8035000231ac018800309f6133401581c90c72026c640862d0952414c43088b7007e087403f8c8301621b9482d407f8dce01fa01fc00118d6000c04d8c81095200d4018802b0c5a414c42e8639080e1e143c181c910261d2400986270cb604a46178c8503fe0c0462c4035800613ec2668001039200fc31c881118d600d404d8c8109521654058c7850f0619543138a050dfe322204dc0011022000c27d84cd095a1c2c6444035800200fc4088035188e000c27d84cd0dca1bb42568c80806b00fc000881117ae1fa410e8c6b0c72000c27d84cd00561e142e285bf0f02072413b88c319022fbc31684a9006a218445b809b0dca1b9c3748c8281371e143c1807f190619543818a050c4d00fe0008c7f007e104400184fb099a00ac3c283a10f060e6c2e181c9194631c45ee91290c7e09dc5f98fbd0c4e31342558c350cbe3294141825b16ca11cc0fd8c5f16ce153201fc41100561e143c185c3039200fc5ee8ca50cbe189c32191f10a990176738804984e63fd201fcbdd007e000c37386790d0600ac638862d0952026c626804903b6230c10e805d17e50126321804908e635aa04dc6c1000613ec266802b0b860a3438f8bbf08e64724015800309f613345df828d0d820e6c0e48fbd22be30d47e6825b16d1000e00080030162031c04d8c7e818f18e44088bd7090e09040638c828163000c05880010056037c6358c7f080e18b431c80cf02762d9c6018c8521be21740948c890e2e19b2094c6470caa195c32d8c83190e30bc33c8727038e1f6a067c00118b21fd463e80cf0cae1dac64340cf8002316405881c90f061e1431c8627000231ac10381ff188e30bc38d8d5711862fdc5f784af019e247a06fc003102231c406f81d518be07fc61a866702522044217827317f201440e48fbd0c86329c62f8031005605f47d888670fde067a0eac0df00062044655877f0f0205ce38e912e825332642358ddd2001037e0018811189a07f401b8c34818f00fc36085c50b7e4552058c0010162320463f8be7188e18fc7e3870d233a2f5c0fe8c2f0a3636f2058c1c91022328c31f8be71f7a313461a81fd01372f742378d6a806f0e841cd8ff7085d000e0008c7b10223232000c0370002000c646405d825200d2001c0370852165400080370c72416c37f8c96800302c401b84cd00561e143c181c90d7a)) (q (ReplayFast.packedGroup 6 0x2c40ba86c1000602bc0de809482eb033c090832a812b17442078415123e244c2e483cd0f4e06fc47d8903110e17ac2c48095174a2462058cb07095d02be06384cf1e2a141428489ec8007000c01280b1081e10540d98ba512d1000e0dc80250162031c506817513fa13f405780030e0e1c0c7b040af804a1044207847f0dfe3cbc7a4844b1a5d000e01280b113fa27ac00181b312d1000e01280b1018e283427e809502ea064420186ff02fa1864308801b0026000c0038c8d1dfa02bc0fd8eac82fb13f476a4175895a05d401287090e0a12bc1b9840282eb12bc01286fd0e0a3e7c30886230e7e033e20784150242154a063c0cf004a104c20780c702ea132c37d8f6082eb147c01240cf8826103c27d84cb004a1aac34184fb019e02c40ba81b7127505d60ba817d11ea23942e5878f075a0ebc4b98fad095d05f63608f6c82eb06dc49a402588d6009209dd0ab0a922a4a012c025027605d40be818f0b5210120c7cb07095905f60be82c30bba02d62578404804b186430f86e3027605d4208801b0026104c2078025031e17742788279048202d42d6808f091d02d600d8013046e0954502892f0a020b747b08091016a064490542558c3e184435a8325123e095427f8f5c864b006c009809305bb11fc280850b1409090630886190b4e19aa0f8c0010499063e26684050482009409d87cd1ec1009630c861f0dc60b0c2ee840509da1dfc012862300420f0c54991770426063c3ea83dd0572390419283a305fa0b720c7cd69095904ee0ba84e1031e148428e82c30be618643088411081e07c47dd813b0cd646ca0c7c40509c2186430f86e302ea13e41ee84af076a144c1ff818f0349144e16187cc89f312b420244e380020e841ca82b9049905d601a840502ea133e2578415081e2e92256c1b90959133630c86110cd9057615c815c84830904497850514090906281824089870ea46f044af836e06cc48144ad836e244a23fc411081e2a12063c413081e1c0437c84ca816306e423f84110036104c01085e50da613e405880c7229e147c4e589d1012a17242c480cd1fd2174c3dc8d7f0bd627944d08d85114912163538f9e88ff13ec058c411082617940584469818a367a202c40513b62c1c23444739afe1cfa235c781108511a64ac81af125110162028d7f1361101623482df0c22188c2078415125206ec4ac8121080911a61e18f8d03622562231c3c31f3e4624231446583a20a8c71344638d52456a216cef91a09107e3549024880b1cfc2a9434587861cfa195c6110c4635fc549873e83530f0c0d4430b9bc21a1c475888509690c0671b8e2103fa339217fc35509c50bee1d48e6e85871dfc7dd427785a60db4128c3db06850906286891e83873eec1cf83950002479c0e18241236a000461384111912103c0c6818f242631a417382370b4a0942120c30f031e0c220e1d1e7081e10542a9812d038609442ce8241134509463c089bd0c32188c3ae92171359070e0008c27081e31e4317841119121e0430c80250036188c1738c6904a211142ce81c30eba217465a9051114230440a883311cba30fa128c77f04821cd44fc424188223224207801b00260244909423d8826105465985c6819f104c2078f62806b05d411e852d006a033c2fe423d806a1864308910f0cd508ee28e903c83e327b44fa861f0c22104c20a89f90d6a1a1c65885c683bb06d44a641db8bbe1eec2fa41d581a2035c65e419f998a03846a5417d8c3e184482190c0806b0254208840f006a14840bac095046d05761ee90608277006c0098092812b0254009801b058504a61d98e8a81bf08846b34095881e104406f80f1088a1864308866b081e104406f809501e21c5c68c40f19e06114422b8f1c81bf025406f81290e2e03c46984129881e104468c41098bc6171a078c411081e036668f84491a25025604a80d881bf184430c844501be19ac69840df8c221864222841101e2112406f40f1881e111430c86110cd6344a06fc66b1a3d0366208840f01b2344468e84471a4d0366208840f01b2113c22a8f1a81b310442078f2708963d02067c6ff0bba447204ac0950822103c0678d0d089a343a067c4530892346a04ac4570129031e20884130a4602c205ac5ef1f7502c636984ee81371e042ef8fba812b1044207845908a23c6203fc03b22f9017624380b2809b0cac438403f80d2161201ac48b046d00ce1da8fe480570ebc34485cb0f1d00261da9158800b43542a740039dfa080476a4001800a000c0048c8b000247ac02c803318b60c046498767005500ce3b5802b992a195c64640098002191401483a1072a00fc0048c1b2266059c128802b195602d43394009800200240198059060200d201fc00100b2002418080330a3a306c01ac47908f647ac62f876b19522f74332921a806700cc28e8034806700040028029006600d60028001183611e464c403387420e5426284c304a23284015c77f0f021c743e6400980020014004864501ee170c2a84009800200ac23c8c5f000200ac23c80050012329a015c0050066000402c8395073e0c2c0939133013200148f586470056204432a86570cb600d45e98c5918c231746318c671856102433c833f038e21ac632862b0e4e441a01ac39f0736195c32d8345006a16fc2e1857d179e2f8c5eb8bdb062e15745cb40358cb6) (ReplayFast.packedGroup 6 0xdc030806f0002310c60a820517a101be000806f17a608045e6406f8002080c1038c1680c300e4017803707360e541fe8061005e00dc1cd839507fa0c9c3bf87810fa218340378e690e5501be37f860d0b2901862df877f0f021f3c3b287170bed017e31980498e161ada01cc0370072000460e8c5f0402313201cc001183a00dc62f8039040a2f7201cc099072a0124017803700720e5402f87071fea460c01e81a480bf16fc11b802f006e00e46468001183a317c1ca839f00be31c40308c990bee065c2f4854b0612329c1738b8b0a1629ba030c395031a069202fcc0f191a000460e8c5f072a0e6c1cf841708a6487464c834b031a32a41a38307180e0c641728b770a16299201cc71d007201ac89b8395009240e201cc71d226e0e5401c80498302069201ccc9918fe000460e8c5f072a16fc1cd839f0b86303c2bf8197046e157c01e844921ae31c41a18c350a960c541848ca705ce2dca01bc02f0072012401b8c7f00be2f7403080650132064464c8237089223cc638406197f2017c5ee8061030a0c4a030c05f01322f7201bc049005e1dfc3c08173007201240008c1d189a00dc01f405f8efe1e0402f81731899017e00082031839012611b80390092000460e8c3500be439c0fc8bdc80bf323464c845308b206246388bdd00d60104049404980be00e40178049189a1c1c13a40498072017c6268595009210ba02fc05f0b8a16fc826805f072a16140d2405f8072000460e820317b900fe0fa8c348073000c01780010f0a0e843c18395007e072c32d83330c4e19cc89890c50c5218dc37f87170e32093402f8039046e01bc03e8061000230641018bd480fb000c2e284cb0f061e140e586270c520ccc03e8c8f192632543938c910002001c0e284070cf219243ed88b311462fc410190c717b101f622a845300fa326c8738bde80fb01bc00084a900c22f3411180f3149101862e185850aa500e60008c49182a31446278c4518a631540e280390cf212a4203864900c1017e01786730e2e1bfc7fa403f805e170c01f86591f2a017c38b860d215e039c2a6405f8cb2170c209856f09d2196400083a1072a44ec8649131218a19c4126862900fa02cc6108c13183e30946068c191846096c326867900be101c0f340b38b8a132c1cf839b069a1e040fa8c31187a30dc616822309522d3c3a38b3c80fb00046148c49189e30546288c55188a314c0e3864d0cf212a401c840700c31c9c210889c80bb00046148c1503f22f4201fc02f0ce61bfc38b8594805f017401f802f237101760178cab0002309c23f8be50406315c890840e805f32ac23580b30002309c2df85c30c6e400c017807d0cb630fc0fc81f517ca315c4108191224244d2017c00308d6322465580b30c6e400c65a864f007e30240008c270f0a1e0c2df85c3194215f42ae805d00c227bc4378627217a196c61f81f900c62f9402087f318220c74017405d994232ac2358c890002309c228844d04a62f9464b8c3f03ea017462b4061a0de10c461f80611b06304223fd0e7016511ae655803f0b86196486285530b8601f42a8441581f24372209d13b218a1532059cc690002309c059820517c902ce6348001184e02cc1008c5684a7000c0e587850f0611246558c790cb618dc31340b3816631a40008c27074217141ca839f007e32ac0fb8c09060e30fc17291dd00d2239c5fa88f31962094c268916f18f1104601e806703020242201c60b0eb902ce6348001184e02cc0fb8c3e816743a465585c50b7e355c27a403f8002309c01f8c69040a07dc5f28c3f007a435a01fc0030002309c3c28783007e315c2018be503f232ac61f81cb0cb6189c31b80b3081f31e464b840588aa08da201c18b013100fe0008c27040607d45f2803f187d0f8e28e84990bba1b848148575229613bc3ab87590196110a1a2c5310b361532195c54120810c9e3bf87810f9d0c960e8822c85bb36c4664815919a10b0e00790be83bb06741938194819f0e9474440039afe000c30886231f1a0d1406740038006077448981b11205077600181dd035e25320eec0030376077212ac2b50ded09062ef87ae847b0f8c3da422785420f5c6ec422186da40320f8c5d11d01070e6cf920f1ddd06fe1ee82b91f99000e5838002831f3a841308eec82fb060c2aa40b58f7a38b2001c003016905d673a8175040207d475341759d8a07dc74e40b190b6162c6dc40af832206142c1409b876a181201ac1ed1a55008611382211dad004e3458ac08007000c2088413006a004c2f785f309dd006e1d081f08027187c30890b50026063c8224013876a06947ed80350026008400d8d690182152486085ed02e9006e00184110036104c01085dd224d00960038ceb19e9000e0128003080a363c0578003080a026c0e189eb037e3eec00083a1072a05f401286c101621c1c37d824d218225ec4e88f6d037b3f2c7cc40b1815e070c0018405037e3eec01a8411081e31e46448c97088e02c2057c1c3000610140df8fbb015e009429681bd1395070e0d880af03ba240a0dfc0030bba10120dec0250822006c009840f0e0202448d9418f8bba0b0a0bec003080a00d4012817d07861f146df81a482fb02bc4f281b112c502be00180af080905d60e1823c818f080c0fa8cee8163169c4e540af8b5200d204ace111c4e07f466d4003818e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38ba171c6f91c69088e1ed862507be186c3af83dd13220a3c4e381cb0032008c0e4822303f207dc1718cff1d9a3bcc77383730e8a43140a589c108ea12242c142e387b60f744c8861b0c26072c0e483f102ea33cc33688390ce21c5c24487cb1d82291c2f489c2844718941ef83db0c361d7c30981cb03923a8c75083f102ea3a5433882050ed6339c2448e9a831f0e3c0e781c906120fc477840cd80920f741ed86130c4a07240c780cd0f0e1cfc11189751336264414781d11c6d088e02483dd07be0b8c4dc822313150b8e3098625019a1e1c39f804907be0f6c30d875f031e0f740e482e312d6263c0e887471d210b8e30986250f0e1cfc0e581e30e8e3aea066c04907ba0f6c1ef80cd1372262c4e382239332072c0e4828f03c6074470740cd831e01241ee8b07019a25ac1118996819b2c1c011804907b600640a583dd003e03341ef83c50c3618943af82e3121a06bc4a342e383960b8c062831f052606bc49e431f9b26367418e8d7285c71df4484890511fe1d1c5b6422387b60f744c8898f059e0f144a0813306a6088c41e831e84470f6c1ee899106a60b3c1d5883505de087e0838a928387270c0d98946835b1b040e1825d04b636520c7c73300920f741ed83df078a1324870818f131625bc4ba896b12fe17445ce418f8e661324024838f0f3e1324312804907be0f6c30d875f0d061ccc1c7879b07be0f6c1ee873321c2088c1e286210c36072c3e383f10f5a063c4dc89c7144226641d582cf06aa0a542e982111d963a547638c41071a098418e880b0359063e3be85d1031e27144cd8991052a3a041d5821105c623d20c7c5d103921d1c74688f9105e087c0e5898f1366084414a818f2379087e3a383ab06aa0f4c765821f1c99088e50d89c3132a088c4d744c9960e16540d7862a84470eac2ec821107a501262b1877f009216f4313863904462c1c0d9895e8447158c02486130c4a1dfc39f85bd072a10043c082230e6a26e42b180490c2618943bf873f0b7a0e5420087810c4e1f3411187350c72172c1d7802f0b8a170c0e484c90cde1a4c60f44c99b5a1c44264903a8cdf1cd401785c50cde1a4e34789a50d0314a48b8466f8396313c0fa8c368993072c0e686831b5a1bec3c784c90506238c2a6898f1f3616748cd89a884471dfc31081c91846314c1118cad00be329a31cc6130c4a1dfc39f81c9135e18bc0e88c228c4f158c1ca84010b7a012430985630efe171431087cb005e1adc31c86270a3a45c231cc6130c4a1dfc39f8cad189e18e4156862a8b7b072402486130c4a158c3bf873f0b7a308c62981cb03ea30ea02ec1cb039230fc61381f518ad01262b1839507fa1a041b9836d0ac601243c08965138e262c30d86130cda072c0e6801900460174147899905061bfc0a581331821012631287810c361d7c309866d0396072402e8049187e07d461340498efe188430981cb039a072437f8049050619bc6108c13184a096c3a389908cdf072c0fa8c3d186e1d1c111897480bb072c337805c8d03158c33dcc4d007f072c0e4803f183919be0088019011d197e30d86130cd9189e3138a1d0d16281a313c68f0d122802180c3010c4e3a7c0fc8cfc8cbb0724741464d83923a1a324ccf303f23a52322ca190d1225fa321c1cd039e0ecc1d1463993661cd450e462f935e1cd450c462b92621cd44844627840607d4678462382de331a0b8c62302e205e40bd8cc88c47188c681816f1995188e0bb816d1b8d186630c862302c205b46d946238c32332c0ac8cd28c3f06bc495461982e205e40b28cc6871323ac47788290fce477c1c483ec8c230efc060460d8c42184c7c983bf0d6a0702304c2a9056a260a0eac1cb039e3f520cfc1d5033d09460e581cf04a1181e008801f1b9e462406046058efe0f0c7e144738c261894302877f08e518163098011039a00640e7801f08260e8c1e1909c8b7b25bc39a89868b2b250c39a895e8aeb0f8c2d6823a8adf0f6c2b1c3b51f850b9634a82e50f6a16f47f183930d010b961c78fe281d70b943d840e38daa1eda06ac73d0fed034e06a80d301d633040718d488aa72ad43a38a7e84973d3c5248a4f0d0e294200dc0010742006c12586fb04e915062f084352149086609c83550e960f4442c409d84320272284ca810a1206d45c94519874a1a6a284cb070a11144e37084b88a132bcc0d78a80816702cc3d944f98bba14742fd44f18eaa1d3c03e44ed878604ac6c644e1886a32da053c213016e032405344cf8dc23faa266c5312175132e2ef87b301661ed2257c73506c2235218cc319062a3a8218bcdf7062e37b2256c0ad1249022e046808b004d000e04f8043000502ce32e8fe30cf602ca23fc67b0cbe01f2235c5db117910be38b86728007000c3374421800639da16ac00305a9104e0018b58881f000c5cc4119800604621cdc00323fd0d2e00190ca868f000c36d4343800637aa199c00310010c9e0018f7e8627000c28c42e580061cb213ac0031bbd094e0018e60840f000c34c4125800604920f3c0030d4507160018fec8313000c728417380061cda079c0030f3902ce001903080fb000c31340278006009a037c409230901863e680ac8013000c00440398f061dfc2e1873f0c82153a01bc03700722cd43438b3680731a3c3448b86806f2e2459c868b171d00be01c802f2192) (ReplayFast.packedGroup 6 0xb5648489310c0a0e042e684ad12090756132892b040624c4128890f051a18843098011039a006400f838f072a0efc35b8905058e1a24209890903aa24341e38fae83ab2424487893103aa3ebc1f484730c563c32128c2651256080c1a883f907e6094448482d50572241c1e4869b126d0f26310861b03961e8437186c31f861af463181f718710b5649589310c42184c35b89050d1207443658fc284a30fcc1fc892b040624c43108613039600440e68019003e094435b89050d120b543658c6103ee30da128c3f307f224ac310861b0022073400c801f0572241c34d89370dc61b0c1288c6305a9094648381cf03920c1c49586210c361e8436186e30792078c0fb81ff121a338c37482508793072c00881cd0032007c61c82d486a3099449581cb06a20ec41ff867b07b60f7c1ee890d126e241c36181e31d710d4648482650c36184c33683631e15099613282bf120a0ed46bf890903a20d441f783fb0d263f0a1a8c265057e241415e89071afe24240e883b506a224342b783db07fe1c643544351839607240f183511c21099614682030792241c498890f0752184c31283670ae606c418b88ff1f5a24dc39f8265064224821e4c203121e0f2449883a9051a184c3128573036223fc7d689090e7e18141b085cd20ae246c428832120363e6c49090ed126d181649889090c5616561b082fa883f14c42cd858084070f0c20f82030ae5107e3028595034d080e302801f083d02560e581c9012a080c3244723805244b238fc1251fe50cf63a28f3d0b2242e219bc33d066e0e8a30ec61d0d711c762ee84f28e3714cc27947098d1e2f0a383ca930446152473147058bc614c42608af68e070aec7e046fd86ca1cd46a283d08df30f0c3cf46eb884e12ec8334151801e002c0a84021804235821a5c3e10695080e146820281ab167c06a441988a61062172c7b905c91ba601e880488d7166c23540e387ca038a110c3db04411b6e31a909c87331764842431387320c4a365c001183d1af60008c208d53000460e46a780023052349c001184d057e1aa815e869747541a543438bc20d0a210c3bb08410f461d5919487030aac9064229870208a2193c61b064d0bd600082f487430f445e3431387420c4a270c5e301670edc1ef80b2816b14c42ce84e081671ef405980b48c1b1ee48c444cb842645a20d6c7bb0995006e14686930036189c302401b835a1a4c30683bf0022008c14686a7160e1aa400d8d688d53241c0d789408d4f3fbc84b890f036223fa30fc5cd1d6d006e1ee801b0c3d1836349828d0c1906b60d686928c4f0f0431341ad835a0a5c14c890e835b0a341d981c10d4e1aa4355828d0d36095c0e586bd053224c449b891b121a17343659201035a1be432646cb8f96249474688f511ca35fc42d89088d7b0a342b783db08021c2c01f46a7851a1a8e302860c835b0a340d68daf04b23ae234dc1cd039e1e041ef83a28d331dfc902469587ca0e8a349c28d00921824482467b8c42186c1ef90768cdf19b4326c1cb0c9a3b9c0fa8eb48407072c0e4809503ea080c67446438c86012231cc6210c361b8c30986250ebe19b431c87471ef918e64c886c31ef11816066892b0efe188430d86250c0a18e42b783df07ba243449b89070dc61b0c33789250f921d7c6be466f819a3e3c0d988fe8c73033448783c303623e3447f44ad9f26246a066c4ad019a15ca313c6a903810c260e581cd061112b600f84ad083f1f1c87d83b7083e45da256c0cd0c0a06dc1ee92010c42186c1ef86e30c2618944ca84ad142a286c06283f305421b0c6cd461f87ba190a304c2af054a25da066c0cd1f1e0f9c84b45a18b42443a066c3c31f1a03343e49096819b0f0c7c680cd212e0f0c30286210c36007c7ed83dd07be384c2ca92010dc6452c8ad40cda156033440f90728c0f187c4ad40cd87863f5c2ca80cd07863e344a4861b0c4a04ec6aa8e6313a61d744f385910e8a3b82066c0cd0b873fbc84b45bd8396073c3a087470e8a26fc4e9814507c20d322cac7c50c0d161654990ab0a9217e22b9c573037206dc487457393ae06d4492456386ce0992184c3e5061113260e091310cf50f163ae834c871b0f147e143738a4a39a218fc7cf1aa90c7627f8236863316a411d43178bbe38f2184c6d50505088e3dd90aa831f1d043b8414b8ae616ba066c0cd0c122414155892a819b243c4ee82ad12ed01260c780cd00920f741ed83df071e186c00c80230c4a073c0e4875f0446262c4cc828f0612052c1b9917e8613072c18b837306322592111c62500920f7c1ed861b0ebe063c06683dd0032008c111837302960c240e581c90e8e0c744a081331bd207d46f8431d83960a3c0f1893d026637c2184c74706110c660f181331bd90c260e58ea11bee078c09989408447189402483df07b6186c3af818f04460c2218bc31f06320c5c6f94319863a0c6474a431f9d960c646fb43098e8e0d6c7654223809218941ef83db0c361d7c0c781cb03921d1c1ad8ea903ea39320c7c0cd00920f6c0c789748387072c0e48e3b235a3b320c7c3db07ba264414783df138e0e3c30d81cb003218940e781c90ebe0c7c1118309061e063c1f8837319fe3bcc2c287670e8a070c77185a113810c7e1ed862507be186c3af8613039607247078e391c760fc40ba8e270ce207fc3b58cd90912)) (q (ReplayFast.packedGroup 6 0x9561e4840704aa231c44083ce84ab0f2412a893887d30a0c11b43cfa42212d21cbc40708160e5a1e4c283063906261f28188872f0ea42e68396878b0f341ddc40d08121d1479e85d51aa50e6e203840b0a0e0e5e3438e651bc10d1e3e285fc86873e3c4a54333886a44448d14309817202f4035801a835b06b42a8864121a10c062e6868710910bc63e185f88507169c8874281881a102409a856684a70ec483642078bca3ffa022c21307220b641268703008a006a08fcf3b08963d4a04ec49907861ab4276877f0b8e1c6c08f809d0a6a007c079907b2356110400d405d884616ac0908ba500ba43ac29a8533011e02e404586690929081637a88cb1ed9080e1ab835d06aa2b72100c07111ad00866b2802083f70e9c88541f78b96361c74641f587863aba0a8c1510fe5079e0f38d0303f2390a0f3c1f703fe337a0eace19040a3a920e7c01b016e069a0e6c3971f89072e46288c71f3623941e741c98bba1474401401180221c7a059c0110165071600884e08007004400140eb802203aa045c01101150706008847e835b00442784189802206b2004c011001105d60088d5c82e70044210416b8022103a08cc011023100b6008802c824b00441cd411f80220d1a080c011068503ce0088332819b0044103409580220492047c01103cd01f600881c4809300440c4403f8022094a013c01102e5008e00880f2803f004403e401b804e0046008801b040200666bf837c802307540e581c902ea007c30d86130cda1c2c00d81cd00220d9c1b1836b1286008c4a440118036004400c81d5011e0252011cf970091006e01181f503aa072c0e4801b02ea004400c8625007e03347d691ed023e02547138e95094a0bc4049848902023af42228ec30ca615b442e905102d637cc0c08554823f0d9c011403f9f5a3e3c01181f503aa072c0e4801b02ea189448491ed06be18ac764402383aa072c0e4801b02ea189401f890f019a278401183bf077625dc30481c08047006c00881cf0046047c0ea81cb0392006c0ba803f121e03344f0802312ee182431281c1933a47b40e883e91c6d008e0ea81cb0392006c0ba8023038100fe0ea81cb0392006c0ba801f00920ecc351870b0381008e00f861b0c26445a00dcfad03960804011801f03ea006c15389dd051e264c101803f03aa0c244f385d9079226740e8861b0c26073431281cf06ea16f41f087a51f860a0c14088fb0df6030c405839902620d343ae87950cba0fa44f081210b3e07ea101c201003e075437f837507c24752100c01f03aa186c02483b309920802011c01f0c2618947c7873f0046075430d81cd039227844ce820322620fa471b81d109a625da101c0231f1e278430986250e7e0fa40ea8ee48403007c0ea83f10c85008e090802283f7186c0e58625039e15443cf8531071e0f1202ec6810b82475a012c1d11099008e0e481cb03aa008c00f8e3f0cbe1c5c012861b0c2619c43128a930e7e0c042d590b700ba16ec2f485f70c5d008e011818b03220f9c00f801906ea07ec3eb87cf0bbe068c2fb8fb30a4e080a0fdc18503160f9c00f81fb0f7e15ca0fdc3e7003e186c0e580190c4a073c3e881a3034a0e3c1a6875d1bc614b47d9402383162a4a00fc01f03aa186c309866e803f075400f86270092008c066890e8047008c0fac2a3003501760ea81cb039233da00fc1d5003e012410e801b0045007e0e581c90046007c02e81fb0402389202ec1cb0392393c0fa8eaa803f008c00f81d50c36184c00d864d05460a3c33683091325007e1a7802303aa186c309801b0c9a0174151828f0ce227844f38993003e16f48a988f511ee23943f18f990ee22734399916b07d1007e00881cd0032007c1bd837d07c2104a0e1c52d0bf904060ea81cb039238ac74b81f71d7d008e0e581d5039233fc0e1864d1d4638ec30d86130032008c33886c5088a122423a8ed11dc63b4c2b680630ca62174828816b086243bc6fc85571de6061408043ef87ae3eaa1f4c73513390f261e583d913cd047e08f91c2871b39fc75881f91a6d0e2638c870f1f3d09fe0e882f284a30f44128827f07110e1e1b190a684cb0ebc7cc868f1b15078e369918a83ab007c0f18265057e07541fc83f30e263f0c2e2802f0d0245da0eac1d503c6099415e8387036e363c4ca438784ca07540f186250c26188415e861b09ba03141da81cb039236546c88bfd03ee3f0c1f78da284cb15cc132909703a909962d4826486a335e4876426584760484101c011003e069430881a283c707540f18203036a2772101c1e3160e181a0f1c1e30406170c0ea425186c20ea47d79049070e3622101c2cb03c70ed40f181d504061884309825105721adc1328fc30c42186c3098625036e06bc322898112aa3eb436581d1135d09960f18fc3005e16fc29086be84a3078c0ea86210c36184c31284dd04a206dc132869b0c42186c37180c5035e3f0c0178bfb0d86259416ac5ad221d099606286250c26188430d84dd0d363f0c3718a1b0d862fea128c1af160e25020f1c6250c26188430d83dd09ba0f7c1ed83f303aa18e40e589c7133203140f18d9483ab09940ea8251121e0fbc1fa83fb1f86186c309866d195509461328203051a0f2c4958d7f05a90756132892b04060a3412881d5039e07247ee890f0c261894484873f0c560b541b08c650719) (ReplayFast.packedGroup 6 0x53c09987611b75030e5838aaf0bb20f6451a8d7f14da0eb40618a4b0e6a107c53e8d5b0e8e057a20fc3b508e60f6c20087cb20162aaa061cd7f14da0eb42399073020e0ed45578f93153e17341b287350f1a387c47188e9059e20247cd87e314fa107c061839902ca1de223fca9300063f5a239caa908e611fa022c0cd008911ce5548b0708e511fe0dc8a8888e706cc51a445f9f963a3222ec3b51b01116e47283d08897075c6a6872288731f2c01943bd8f920ef2096c12d20e5107e1ed8f6d0d8210043e58aab200a402c52e84b91495104e11d8a9e85cb1b24172440f886a126428d91a0873717941cd440d8a3645c2205c5310a8212648eb8003207510261e2866c880f050c7eb83e9817202f400d43c58c6a18cc37c43bb887e32da02ec52900b90cce3d287a70e821b0419940ed877603b2180c53107890946250807c81db03b418080ed04a20fa21f9c0a91fb50fc63a38343874220fc1a143e9960e255a047d13d0932147c3c1802f0d02023c2ce842308710f8e0d491c50df10f3e3ac918f09ca161a1e2c59d0aa10eee0db81b912220ed40d98f8d12010e6e3d987b70da61f5a180c9d9036a249a059c5e501650a063a2839a84a303b40d7892682cf01f40d140ed82ce0a0c14089c901da2754180894b0b1e09444f48d7f0e0e267c4f183bb0792277a1ddc3650e6a0eb437e877912f2234c7c988e51bc2273a180c167050209444f485df01da275414189c91fde3eb42d48f8f12f2267c6d585f713c61efc27d89df0b1a0c041e888e510e90a0612883bb05062c1c6bf83c50f921f0c512896713f626ec2c683650e6a175c14088950ef10f166e9813b216641cc2a385491afe101c20485ed070a26ec512873518ee3c8426a8460870b17b48398781070a16d21ddd07304a203b450987810bbe16d43e1885f1b560e1626b846084a303b41418407070a0eec4f88b071afe254c20989ab06ca0f145088735080e1024043845f04a21de21e2cfdb0f9229e409d86011e690eee14183bb046d0c7e09d831e87770f641dd439b86ca1dca1c2c0ed02ce27542ea840d08120a0c4e4858d0e8a1594449834391ee454a18fc5dd03750c2e2c682368603101c204845a81db166c076425589f639a2076c5db0506101c204823b0bf217dc27d8255037608dc0768a091afe2c1c4d3895106ca1cd42cb877908b6094642788da81db3f6c05487c309f6101c206840b063e1dec2e684b310fe03b4180825081db102c20385cd096622141418237081a1a1c185838501da176449c431f960e24cc0d7896084ab059c48881af0476059c4e785db12963eb44cf8e5913be0c7c4f185cd04a90c7e0b3834284ab0eb41cd40ed8a02101c204840b0962220c4408877118e1174076856884a31f2c3e18a2283771f242fc416784a20fa412a83e702ce1b941e28a0b079a0eec4ff831f04aa0f1448e8f8f037625421e2c167050600bc372825107ce177411d84f909321f3c2308a9282cf0f8c128825502ce288c8318a0a82cf0fa41e2878704aa0a0c1e685a9077640f41e7852b13fe0c8457b90950c82059a1e7c25107ce1f3c1e743e387d2094412a81b112a225744b3852b079a39a41dd8952879f355450743c5879e0f141f98a1e878b09441f4852b078a1f1451283cd08950f16295825107d217ec2ed8485144a0f1450843cf84aa280c7b28a0884a309541e782510e0e2822128c3cf04aa0fc41e78255083e25f46bf89a70e6a0ea41f1840f0d12094220fc3cf04aa3fbc4a881bb1239103e1e78255056a24721f8c3c914050f8e1e7825506d20d844a88fad134d0f3e1e7858904750f3e1f183cf04750f8e11d83e306d20d846bf85a912890f3e1f483cf080e10242d483f115361eec35984fb081e116c155887711921bd437b86c10d06394c7f143e387520f2c7c983e9079e177c2038409083e1cd41f187770e8211cc42b88790fca116c285847f05561a2437886c10f6e0e3c0d2812d121511fe6bf897088e70f2c7c981fb036225c47d6893e87c73e4c1e7828311ba1f9c8a481fb07c625b220fc3a9080e10243bc88d311b2237447288790fce415422d86ed07d90f3e28e901b0bbe17dc2d483ce878b16341e243978bb6107a1a3c02f0b8d095612a8397068e11cc72584fb080e102c4968e63143e17340dd895d1f5a26d442d88eb110a12c4259868f01523e444c24421884e0d121a3c39704aa10841a38a230f8a11fc2fe434784aa0a0c1e6847f068e27cc1dd8e69141d0d1e23f8421072e0d1a23fc52504aa10841f9c92d1f1e0fca210c25508420f3c239c525072e40f2210c39704aa108472d8a22884309541e690950152108450f8525050627dc225ce6914220eee2c683ba88430e5c2e6877d080e103420585d90b72221425984fb2079104e2c6859712a50fce0dd895c872f0fcc1cb85a90362259a207c1b1127d0fce1e485a904aa0f3e0d8895c87931efc85a43978b3616242d481b107910c062ec884a84ab09542ec8301072e06d40d88f8f12010f261e28952860310342058300872f06d4499425587920e5c12a83cf07e306c44b043cf84aa0f241cb83cb1f5a26dc1b08fef13121a2c155906903f5095638383c907d20f2c2518283080e102412a86830d161be48c3898d0e7626ec8ab83a506c224e421382b507da215c43c845b0b1a165c5098af712cd))) (q (q (ReplayFast.packedGroup 6 0x79c676458f9f9e1e42266c4cd0b2515d6298857d00ea408a277c4990a3e13ba2b9c0411ff515be3c082130d2902fe05f916086570efc0d240bf817e126419543cf8bc60f3a14ec29d056a2b5a101c52d040615ba0a3c149028e006a2b7c36906c22b6a296c20315da0d945b8452783ee3e4227cc4f915ed0c06868909b060113e672b832089c71ac434f801e89371d6c3a9907480b3016440c854c823f047c69e41a9807a06a221cc8bf196d0cce0a184f883ef02dc21c41f180d647ea0e7c59d0665038e1df8f9303e2084c7f78a3f07ba35a4720834f036e15b40d980e303ee073c51d42fd961a03cc0ae41f78b9228fc2f387870f9a1e046bf83a320e6159c166849a81c706cc0db8fef1f2615b42e481f1147e39041ee8213077e038c8fc8d7f1d1e28ec2b381f710b628b4471837f1f363db436081bf009b01340f580cd09c5073e3bf8a9321a61a6407e82fd039e2c34065815c8937041c56f40e38576084c2f183e50daa038c8c78755093513e609f801a83e335fc0db852d0ae63e4c2b685270ace15bc0f88503083f06cc51c41f19f2615b42e484f915263f5c70a80b70ba63a3c1eb81b3147207c42f088fb110e17ac2c48593086a01f47058131029228b41678355083d13e67c9856d0b9213e474787810bc606cc51d8a3910b61a1c47588850a623e442e380a9233113e60d98a3b09f228e22b9c1b3145115be0db8527025247e429685671f2615b41df81b3147614c48419157039e28f42e4885b11c63e6c0fb85e1145a052421f91bb22a515b60d98a328acf06cc5154565827e044c0cb452d960e149a045c5a5011514a61b18d448117006c0458ba08a4f0efc7c68a3e89f30eb45ad81f0883f1d1c8408e8c863f1174583831e882745dc05083a305f218c437c860f0c390c7e074845d063e1f1c06181b7216a107a18fc0e908ba030c209831f09c306dc05644138f92104a22ec0c3036a03a406181af1f1e2bea21bc4370db910e605d801a877b38748fa8770845b1abc34e801e81d303a4061845d045a13e41de8439018603a411684e089f30abc1528b44845b3fbc11644e185660a945a8433986721cbc3b140e9845a2c1c074434b857600fc26e80170dae1494065834b204103a607484e1176912c63078e6a894f16b47f840e9845a2c1c27080e887df02a442640e987de08b422e80e9096208ec27c85ad094e1f3a1f7cba9045a117406183ef09da2eca278c52b1cf512c606181b5062e2ecc1f7857517510fbe7d684b116f903a6270845d01d208b45ae80c307de418c5d444ed8bba14946f244e1836a030a074c22d08ba030c7f782c7036a3eb45ae8bb316fa13845a287350422474405480e90a3a08ec0d185491db113867d68bb316fa2ea4258c3ad22c9117625883e708b912c606181b5096113761df88aa88bb117425844cba13e22ba264c3e91fb512c606181b7176112b63e08b7888bb2c1c11643ef8a723fbc5a2422d845a12c458e422d818606d4116437f8f064042076c0ed220d08b622e80c309622bec1bf83ef045a1f2c15e84cb099108b658d8fdb20e6072c7c980a901722c7c56183d90bb21a2415684ad11c623ac7cd88290f4e08b436081c9229601c40e8811915c512b61e884ac87df0dfc2588afb08ba10e42588b1b0186117457d837f161e3f6c83981cb00862c7c1f78ac309a70ebc239c2ad22c90fbe2ec83d9076a2c6c58785070d0e0f7415c821307de3e6c3d386c1210609d21f7c8c51c390dfe258845d15f62b4c06181cb018a2c7c2ec837f1b1e2c6a1bfc2a10d860dfc1f78b0f042211ca265c52b0dae45040e484710e41132629585dd099112de34384b689931b5c0408721040207221c1c6c306ff1a1c28382a1119a1bcc1c1837f1f4912ce83984b3005e177424c8461047512d624c86c1228512ce2ee90b0894f177404086d701961264295802f0b8e14d425383e9084a3fe2253c4a70a6a03ca258c1af018512b66bf8ae2894b0aec26540bd817a059a242cb0d02b911ce7c98ac288bb030c209c413083f06bc58c4413836e030a1dec299054a2cba1c2c0871a09057e39a859482671b0c10240c382663e3c09980c3051a2ab41c28aaf077a057c54481b907962aa47d683c91f2629b45558e55153d0ef65568385155e04cc525815f151206e41e58aa91f5a0f241de8a6c870b04cc7f7838514950ef61c08aaa870b04cc0af8a8903722aa47d68a6d07b2030c1468faf0d1e0c6454f415f960e04ce51a81b103662a2455481cb155e04cc55687c9070a057c53e438581861f247098a4b21c21ccc53c868320e6041c7ed80a9051a0f6c1de8a6d06bb2b3c7c3832483971f0c42f83851b5504ce51a81b11512030c3d081cb14fa053c3b0813306ba1d1c70683fb1bfd072e51a841315560f640d88a8901860a3420f83fb1afe29b41d6900b149639040e5441f87b60ed4061828d07fe0db453683ad2016292c15c81cb9f26297454f86c30d0e072c378441383662aa40d88d8f1511030e0618f8f083d030e20f8fef08e62ab420f8413155e030c54483c915560f2c7d68a6d0702292a209c4131fde107a209ca4b155a107c2398fad14da030c54483cd08ba12147d7868f0825121652580c305462a2222ec41f0b5211ca20fc0c3151206c451a40c388e61174583847301862ab43e4913907b629f45578a3502bf) (ReplayFast.packedGroup 6 0x17643bf83bf034a3e4405d80b7015240f42c486bf099a451c09882131cd211740b490830a923c3c19386f92096159c116416988ba43b423088f5092e369a024c3bf0342062414e87bb1f3e1a0c11187331cc616240248a2d153614840b48236838b13fc37741698ad20d5c69f88c881fb141c113406180c2068407e8169157e134c5174169856a1e1c2ca81b507963ebc1a7406181fa013403080eb02d2068684c8a3882d305a47eb83c322ee028c3bf81f503422afc51782ad0d160f642ec8507122e1b042ee81c509e906860b482b5079a3f5c1e1917701461dfc0da8a270d1606840e2c521046e15a44628f9b1e7a156c22e41a18efe3f5c1e19177014617745498461207905a61e1816916060624566416982620624099c1b5147904c60da8a28825305241a6406180c203f657c80a1836a28ca030c0eb03ea3f5c05080a90f42095c163806101fa2bfc55f8a2f0d861a2c28380c51b36365c1948d9881fb17640da8a39144e1a2c1d3820e81d72c040da8a3a814307d412b82c700c202845818a2f0f7611a2050c1b50e0e28f2030c0610bfa2bfa030c29f052a2afa026c5b100c22c4451b80a1164603ac5628129164a17340268af11cce23d4472885b0e9901361da80eb158a04a459282bf0b9a0f6c44783fd15ca0eb439a885b06a2238c58c88091f3614c48a98f6d0e821b0407e8ad5042606fc0f4804c81fb03141cc81310bc2161c21f84071fb503ae07e82bd0a722b52050c5b1076a28dc030877f23c61f1c8fc81f51fae2a4c56a846321562b1405483d50422031405080a3052603ac57885c305f20e8c1ef8b250e8e16e452c8d7681d71f1c7cf868323f22b143bf83b507b603ac12983a3164a2b94166877d04cd03f61d7868f02662b9439a80fd1f4623a4475883710520d8c0e88acf1f060682099c3b1111e05a41ac8af081fb1cd47d188e9106e0ebc07e838b06c63eda07ecfa311d620a41d7868f0389018658885b10a5e28dc0568b2102662b5407e80610013002428940fd9c82084c1ee86991fae434c54980fd05ee0bf40fb4133946e141c15081330b922c8a068c5cd0d0e0e0c0688ee88b9317248b24133946e0a843de8133164917261d6874c8a5f2c4459085b1158a28dc05685c900c22c845888ac50d1616c451b80ad0b922c942ec8507055a0f6448b86c103ea3f5c86980c1014614bc70e8b19118a17467cd90ec8b930ab43de8b23075e45922d8d07d146d167610084f48b0b1d1458e45818b3611722bdc6570af5085e1c9821722ed0d661ac8b2485ff28ac51685d905fd15b63e485dd0b09089e11385b11dd10ad615582b5144d159e1f0837e8a073ca47ac84571a51039e1e0866b01ce1abc3cf44cd89fe141c518429d899a2b3414e8a28899b0a7c1508a2e895b47dc6bf8aca87e717645148b6b075a0d3e6bf8a2a864b0efc2b7416ba2ae01f4724801a81d73e7c35082e5078603ac367816a85e70a3c8df41a98352298213fc36514cd08c610b82f2845308a43ee422f854e0c92009c0130a0507160e8822a82131a2c5de406d86ca0eac13f4013845e004c0e28a3e8027004c117806d0bce453411780e3076a14c47ed917701460422117ca3f045e0edc0718606845f01b40db81b301c616742c98a390b0228ec2e9802b11c63e6c8a987410b121332036c1b70366004c071859d147e0f7415e91e3045e2f0451d8581069e01b434783af1f32223c47488eb0ace20dc414823085e70f84836404580020112117c5e30959004e2818a3f0026071407182f3036616743668211075e1a3c8c085c1052a00ac475882907e608ba009c0130a0706dc2b6401385e6004c2c043d784220a54281802a802717440d983d701c6167400985c18bce23f420f45b78b92221c43d85b68a0723ac41483f3115d004e281801287af0f5c179c1b305db06dc514423183a21cd417682f3071606860838231015206822cec1b7144d0f5e51f83d70f8e118c3028fd687af038c0d986cd07ae16060db8e8e87af0f5c2e88a3f076a06dc5138f9911c63e6c7b691530d821d042f085310b3a073c2c0857d22ea45dc01784db1f4d01b6516806d144d16762f0859d034a45dc01784a108c11656343868b15910f8e3bf855b094216fc21e843f004e0f8a0e7c523039d164e28185051471138e0258592896f1264271440b8b3a102a22fc5cd096d05460c28150886b1e0438241a9835217aa0e0cfd30381101e1df8594879f17041e7413f827e101a129c3db04a506b63c1871a821b019445340a58bc22112008c4350bc2464c008406d88be3e62008c6d3021a468c7c580a50b8210d42f080b50b3a01b400881ad0af90f8e03e83e28c0f3f5c8bb8605814616e22fec291158d17ae2f58b61055a2cb22f5c2a105262d222e9ca3b147a289c44f8a3283530ad488a82a9166100ee6eb803b0351170e7eb8a93002a3fca0e0d09103810116109804486930d2400345bf8f0a474a2decc1b22ba09320fec1fd1d6914de29b858286933f7c76a41e987b60dfa022c1e9008a0e8a16dc1eb069100260658008808b0b6c0f580448b731dfc2ad41098f0204222dac5e3231d0c6e18d854c8b2b420c0fb43498eb60d2229bc5370ebd024629890f303ce02422c9cffb0a961e7a0f3c06700d6382a0eac59303ce0752271c51b09c645c219dc60b0675085610a824e8b27)) (q (ReplayFast.packedGroup 6 0x6b428d8437096d02c60d9829501c603a45838d7f23021b347c98209036e172c2e780b114550a56015918105da00ac36681b7144e0f5c20f41cd841a0732143c5e108721b7c14a425785763f32117c51f000d07be85481ee845b1544271854c844b3fbc015411183a2044200dc36f003506f61d881bc8023148c008420da4320832104c209009107ee2c481fa809b0e94026420d873a0ce20f1c4770dd50086010800680572c1c01541d78b3e06720d3c1d120b23a1a09ec3630ef1026e15e809a822f07441b18e4e81bf037c5a982251ab1037e73c80df1dbd017e43288b1033900ae0dc805f037200ac0eb8f8f027a045c2f48121034602a4384841715ee08b208bc02b0372075c7c7813d1f3223a43f188ed0d1e35fc2f38117046e04847c681a30b560e3c05485b70a0a299c39a81a70fa23dbc7b88e450c761cfa0d3c1a70735075e0db8a86822f3e64476868f09fa045a0d3c7410edd04f60db8a8e82131a3c0844117a14616da03fc5e300fe1e042cf832115ee401c212909b093a045a088c2a506c6083203fc3c30c1900ae01581b900bf06dc522402b9afe00ac0dc84990a3e06dc53383ab1f1e2a3c2e5808f212a117439a83511522044402f81e2805706e40db8a8d1f1e2a3c015807f14ad00ae0dc81b7151a3e3c547802b11d620a43448d7f14ce179c17082cb03ae2e6c11787d301521b8417081a3034e044c1c7839301e60b2c143407fa146095a02fc6d30bca13bc03882670a3e3fa403c80f30cc6109422190411f1216ac03f869700bd025e09e8096822b0864420811485ef0d7c232411586aa1d2c08a41d59c360fec0ea42678a6a099a173c0471cad0b668a282d921f9006e16986a50462006a16cc6650b050a8e8e5830323b109e62a08279081d036606c8eea8543113c7a541fd9a7a07f4773427785a60ec413882768413164c1048a32853b122433942958a6e15fa141c62d0cf222e434842698272381a133c7810bca13ca12bc211052a132c015425189321032119c29b0de904be09785588437171410d40b5a27a00bc28d840b016908b62c5845c841314342828b1283cb1cd43b988d111a622444728268824742a409140ed81da0794104422ba39e08aa0fcc1f91d05089e0fd8d3084470e44878400f801e002c0aa42219a0e05b46e441f99d6607e469c420f9e0a3ac40ff8d3683f7140c22984591a2507de025842683df21940d141e98d5e1cec37c4117866608ca04bc2d9022e025a0efc657226104ae1b1812a837b0db41698e930cda444c32b822083430b4c41641898bb20f4a0a4c59101a104ae76288131c4d048e0ef901d09a104562c687768113111404440fd84a21182068c7451ade466a05dc36103f502861e5807d874e02ea026c3612291006e08a8123003501260268049014240640e5807d162e28cc58990731fb6010c05085a1046e142c734802f0ab603f426c902d09ae12e4568407d814239a427d8d550f9235fc2cd9073020e3f6c02180a903961684017855b014a125c25084d9205a135c03e84b9029206240d0812b0b9a034456b8ae715e60d540f740d181a2117c6a884ac83432bac5958af50e6a187a0c4ca39031228f2095cb2715b203f636182a1040902866c7856d01d2028458a81cb1afe2c5c570873503d20a0c58240a18ada03a40508b2703962ca42e68d7f038a2b9a050c56d034206f47ed80a90d0e03a46bf85cd03ee03f4839812b076a420c1ec820f159602840798407090a3902107c0e923ee174447141f79456071639a83ad06a106f66bf8ae901d2161487688f70fc60d8c3bb85890b1a443c58541a1839635fc51e8b2b15d61a1c2e685071db6216a0c4c3f3147503c63e485fa8143433c0784049809a0124050837315f20f24581818908ba373c58085cd07b23cf447a88e510b635fc56e418988ba0f245818af9157e3d94580816987b203ae0de8f3c8143012402680eb014103c62e68f9910b62af2075c5251eca396c43480eb0b1217340998e691afe11743a284af036a28aa073c2970ac5018634780611f3102ee151836707d901868b388ea8093013403081a1017601245818af9145e141c1df81a51f2202a42ee80e716021f3c2e68687216617e4290802f1aaa05a2073c5dd009202ec58181a115f228bc28383bf034a3e443bf8283046e138c6bf840715ba03c40c4845d1aaa0f8c235859b012202943f880e7029214b42164189a1da1d142c6813191ee1f8c1b1877681e30efc0d28f91207a39a42c4854908ba1be4876874503d2092447b80070fc60b9c3bb40bb80922be451783bf1f2202ec0d08707160235fc8418add075a4594146829d0dc203c2024c0a1036a0f2c02481a101d60ea46f085dd11c63e6c0988a3d0f9e3cf42c085f8826306843438f910752378447587e5077e02ec1418237038a15a4360828d053a420c078c0f31fd501262ee81b5009228f41df81310d063f8c3cf873320fe062429085f3046e07a422e80e703ee0f8c04880d981e203620fbc3e301223baa073c5dd078a039c478827d087a15f42c1847f117d07a687687450b1a23dc3f1876e83130efc0d28549207904c60da81a1009228f41df81a51f2204c4290823709c6062422e8d7f080e166c1a2853107761ccc0a482fe831343b43a2858d11ee23e43f187e50eee0fac2b44131836a17740d08049147a) (ReplayFast.packedGroup 6 0x1847c785df0b523fbc034803f036a1cd41e5807d043220f447290350496412203ec73506c214241828a42807f01a40308f8f0b5239cc27d80171fde175c01f807d06aa1d2c09c81e50b1a052203ec50916760ab43448fb907a100fe53b8a8d148a00fc10c40699f1e005c0348fef036a0f2c5418ab714a2086486c80ba80d301847c78017172a04540a4403f88b620f200bc061002e3e3c0844017807e06d400b803f00c201342ab807d0b523fbc6d58b49059601a415281d10ffa2eb203ec04d1fd2005c01f8061075a01342ab85a91fde0b2c034900b16860acc8b240699f1a0e4c84a809707c20b8403482750ea21ea200bc017036a00fa00bc0611f1e01345de80171696177c1f081210b5217dc16581ef1bb6469c8d290af1cd900fe0308f8f007e029c05680b107960d8439a83811e4a01f40e88853104a20d41f7909481630f2c52783610e6a0ac40678faf10aa092c3f185a9031e01a2056c061015a16a46d540ad80c23e3c01f80a7156e294415585df009a0f8416581ef1bb6074433991a52262129c7a78e32814f2a3c546900b148900fe02680178aae0efc01f84dd0ade005c058406180c22c1c0a04061960e0182050c8170f9a034454940818e8a0f6458440618012020403080a701422e7c05681b5001229fc02e874b0bae04e454b858d03c902b600480610102029c0508b9f036a00241d6804d154229fc39a85cd059e0f1c3a581a90f1a0bec55a88e3051a3fbc10b83e50daa0782050c0610e6a029c0508081036a002402683cb094a293403e88550fc6017454b858d0279028605081b50101028600480a7010201841d68aa10e6a1734004878d11de1f9c026804501422932053c08100c2029c00487870fae02b455883cb07023e4c52640a780121e1c3eb80ad15622a8426188e31f3600243c3804d229a0f2c79e8ab4810300245458061075a1e1c0268735014e02045dd8745017a2d1c0628bab22a623dc40e805d02222e8a062c5cd038902f600484a503662eaa040c00900c21e1c05387351516013405e8b4706c60a940e880c501022eaa062c3ad0b9a1a3c368838b0b1d02f602685570179029e3eb80cc80c3029c0048f8f04c50136583804d1f5a01845ab81b514a90186583815f009a018406280e7036a3eb45c283d51fde2ccc07581be81cf3eb40268a6714ea0ea407340c580c2057c02681b7036a3eb45c28b830bae03140988b33052608447b28fa9170104c67d68dcf02622e020dbcfad009a3e3c539406180c206d40db806102be3eb402681b9037f0c645bd41b99f5a3fbc29c8b32836f01847d68f8f009a06d45c1406182be177c7d68f8f009a29cc5338fef14820184535901b14e21a2484a82910152422441288c70dee1bc427d84b480c33eb40268a731fde29048518060835332fc3c6415f960e01346bf814180122dfc00481b514dd04de03283e881a33f5c1e18412814f00247c78ab2809b029c0da8137009a029c06883cb0b523fbc72d83e7035214647d78ab90d12294a09bc0d1014e06d40048a5f156a14641488fef1499034606881b5014d034606883c9014e0f2c06883e7009a1e1c2d48fef047606a41258fae81a3029c0da804d014e0f2c0688009009a029c52f8fef212a293405491c100c22a82068c00907ce1e1c3eb80ad14be2ac414f838102be29342e68b4d1541029e06884ed014d01a684a8f8d0242025c1f48141032a01a411140d1960e00245af83d51516029c02683ad0ef61cd40db8bbb1e7a0d4447a85cd175642547f7805d01522d1c5d182930b1a04dc06841b78012013439a8b5f1516029c7f78b47052608443688bab23824252053cb07014e01345b08fef20162cb2053cb07014d06ce2e6835082930b5411b41098f9e40ca053c109018a029c02687870b523fbc84a81a9058e08ec35d9179029236645a4868f1759052616381a90f0e1aec8bc8d990d121a1c5a1410982122c1c52b4109960e01341d68a8d1fde42540d48a450152084441583d0814f00240268787014e02b458387d6814f00245838a8a809b05240268f8f14c5013605381b50366042402680a707922aec28c82911fde29420d9c1091eca0132084c009014e3e3c084404d809a3e3c05381b514c501360268149836a029a026c0a71f1e052484a8ab7074a0134429882501523fbc2d48a511fa208ec7a74149801204260da8ab2814f2c1c0538319021104de4128228814f00240538f8f09da2ee2098c2d5200a1b0c47c82370fca142c119410980123e3c5dc40f3801204da066c009015a2a2a053cfef03520b1c7c78a8f16c61aec5d78b4b212a031408491791b3100260dc81b70011004e14088d111a63e6c41a8f810f49002600480a7019a004c06140cd960e35fc2ab91010e8a06cc87681311455029e1128a3e801306dc0048a91160e3a3a022c3bf014e1b5c15d821307c20dfc12b81eb008a033412640e386ca0522009c0b5002503262ad831e817b0efc0df8324816303cc03c86e1039900ae15a8a3905522b1a009c01301c600aa040c5e504ce453404080c901e6032c05e4009801228fc7f780b0837f0f9436a8257041a01e2058c02b147e002600480b101c60ecc03c86e1037e08342b74009801206cc0158d7f036e28aa004c0b123ca06cc0589181001200ac2e086cd036e00ac8058a26816302cc05841ad8932)))) (q (q (q (ReplayFast.packedGroup 6 0x37615e81bd023102860c9818f057a0ae4549801702260c7c0a282db081237f405081ab1b4102867eb827303ea04dc6704065857a0194045cb070189019615e84e10f7a0fe40a9806500120334067874722a623dc47c88fb0fc61f9440583bd01ba142c36c823704f20c7a032c2b9057a064c0a984e10f7a0f745498b410142005c08e8fd7022602e418f813f07d2022c11b86730a1602146828efd221a0634032828682a706141b1835b168204420a4c1af00350466118855905a6046413b827100ce338200dc1c302a6067c00d836b0159006e0a98193031e05241db877f00360d8c082419f8386054c15c80bb057a04f40c9818f014e067c1fc8149102e402c1b58105003602b20a4c35b0291067e15e819307ba35b40794153857a35fc0a983f901e5054e15c80bb1afe041415e813d039a054c0c9818f057202ec6bf810503a2391c15e83dd07fe02ec0e8813d0f7a1e4c04b9059065e18cc339866d2396195c7ec831e82a70ae405d82bd027a063c34181530d12067c053401b803615620cfc3b71fc604f48c3810520b209443394193857a0fec6bf80f2831f0af415c83dd0002063c1fd83f521ca138409e8193203a18fc26382f5001609b4137879b0351064e3cc80a71afe02ec8058104831f0af415c8d7f203a35340c984e107f2067c3cf91db031d067e0c982b91afe22c440990a9203a083c139819e83270ae46bf8d4d203a0af40d98192839b402c05341b3817604f434480a7076e1e7a0c9cd7f020a0ae46a688b110ca204c80e8001041e076413581931e2237441748f8483270a341fc81b3066e064c05641c5835e00220d4c3dd096206a4189828b04a643f20e1c143160e423a0dfc7c91aa906a630591c683130b746d8862282a7092c53c813101761a2c09e407f873e0004183404d952643ec1da87c70f36152c03f8fe31fae054c1bc854907b63f9c1c48715092a013203fc7c7002e3f5c03f831e803b0074053810515263f5c08380a90312050c8f1813d035202ec7f783791c8106a61d5814906aa0b3c15381d1203e0bac34188351f3e1be446987bd0e6606a43b84189803a029c08281bf017608441d58149031202cc04b41bf803a029c08281491fde385405681c3012d007600e8b07015900760828149037e07141ef87c10039071604b81050292070e0d48342837f04f40a4810506a60eb4167873520e6041c1778e5f106e1734474813107a23e4c05d401d9abe1cd41a983ad0f0e0b3c177801d106603a441d85e3174e0e820dccd450f1106ce0d983fb1b8605b467d40e3815a025c0828143014e1cd407141b3844205dc0b78ccc821304f405386870261039e08480e703660d840dbcd7f01d506ce6bf80108213039c034810881cf0da41b28d7f01cd047e336905b1a8d036606c8236813f047c11b409580ca027c04a919e809311547114009801201220d4c0090aa5063e00485b2830b00248d8416980122b120afc009124505260048a7e8287002452f41418012144209ec009156104e60048bc48263002455041218012166208ac0090a2d04460048b748213002457e4105801229ba075c00915c9039e0048b7e81a3002458c40cf80122bc2066c009164903160048b20817b002459140bb80122932058c0090a2902be004850e815b002451b40a780122aca04bc0091569023626d846a80fb023403e8ae6811b06bc538407d80fa2c1c5c0407d836a29c2034cfad006d018614d82971519017e035844280bb139c11a404d80d208da01bc011002e0c7c2d18e5b002e0c7c008804d006e3e3c2d185db0bf21f3c2d18531212a43cc21a84f8807300e47b48f070ed63dea01ccf011ed61db4784403785aa004600b831f002201347c781210642167c57b80390db6120489f80af006d013600b831f00ba005c18f85a5024206740ca814506e9004600b831f1f1e0044026805f030a06440c583210a623e3484a8af721e60e44320909b084e0414184858280bf013400b831f00bb048419090950b3e2bdc17382e1032a068c05c8332809b3e3c00b831f0b4a048429883012175004600b831f012e004401bc1210a6242542cf90f309f215940cb814307d100460048017063e16947f7805f009a01847c7807d00220484180805d22563c5c01b81b50aa501867c78017063e1d943eb87d10bc6025c04685310b3e0182046c017063e1694046856501160c8484a8af7014614fa04bc017063e04840eb407f8c0a118a03ec2cb00fa06d40048a6f05ee293203ec009168e2dfc6ed8bb680d3089c0fd850308aa3cc2030d0f300fe13e2008c01700220c7a012c009106a2094537802514990136004836706c62dfa01bc00916fe2ee45d58b91177617348f740179afe2c1c0308319002e01840268037062e01a403e8f8f079606d45398a7514d603ac520407d80d201340308037062e005c5bd8b33170a01f40b48b8280fb01847b2803680d30134030834b006f3fbc00b80691f1e01f40da803714e629ac5388a4114d2130c1558f9d0ad101f68568a6717062dec5c08473166501a616a8060807f16b40e14017960e005a00ec2cf06aa097c10c401780c213b403e8069007e005c00e87450e9614241e583811fde2cfa00ec0610aae005c03e876100d21e1c3e781210b523fbc84a8e730bf23dcc2dd858d0a9e08dc262847b003a00548f0407d802e) (ReplayFast.packedGroup 6 0x18a40c981a710c1000e0958e2b025e04e42d6804908fa38a427d80ef038605840bb816d1baa389c6db8d830006383c6bd8653020a12a47198633023d070e018812f00ae022400487ed0946069e4468140827303bc00e4049825638ac097847d1c5203bc3728049027238cc32582e282731b94097811520ca448a095c65908e21a9c095872b227e01ac2b58414825704ac003847119b2101489d8e28816301c4058412b848e047638b8e3a81c7057c71880e31c5100de050900b0142087416f811d027204ac01b837c8273047410e82ca823b028409c821d05be071409c81a70b52169c0048673009a026408e83fb1a79069e16f80a1043a112c0e181a6838b071422581a7221e19ca0e2c2a7043a0b7c2d485a7001219cc02681a7116233e20e1c673221e04e205cc3e700d202e208ec36b0ce604720dec143036b0134698416582ca06d412e82591bdd06d66b8825b1ae905966f68df504c235ca054c1d51c7e05e40b280c7199d006e00d8d8f0039006e6c78b0720e60afc0de81b5020e06bc0b481d100360eb47ed80a905e6209c39a8288837b35fc58381af01d506d60da90fb160e06bc05e41b5960e07120d9c443008906b6035843281b3124406c41a98c6e09f20c8c88d015d062e0c58068802300440c88e5a807f1efc01f4061814e018452b401183520dc41b78010830b061480141a99afe2c1c1ba418b831641ca0a0c445028104862228120822b111408a4195888a106a0c9c44520a50626222843082e31114215416b888a1072057c445015d057e22b8236810b021411b41538a0208da0a1c597046d04ee28582368263114411b412f889e08da094c44d046d045e2248236821317940d64105889e04ba024c0310091018614c806081ff121c217407f872a01fa079c7bf048103b60ac816f1bf5038e31b81f681bb114c11b40d781ba369406b8d2881bb03bc6614083810608da064c4b3001102ee25f9006816700ac57f40b18cb2017602e8442815b0da413f40a7855e0acc14c8b60813706740b88008812f03fc081808f832a0622043c673008901b603584d50ab6110a026c087046d011624780dd046d00766bf801c80671ccc2ea87450b222c2200ec01d004b00dc407401d803a00cc0a180c9012e011405d8105009a029c39a821107561df41ea80b3031e0f6c1da815f06c60744147884704ca08ac16682d102621a0c34686850436147c4188123000e02a405880251116206c076404d808a02ec059818f0f8e42ac399804d022d011606480330166063c0828b0723f2029c071831f008a216c2e6808f02610116019814311c63e6c06480970166063c8fc8b0701c60c7c08280a7075a02b42ec83d5016a073c09882370b9a165c0a940338166063c00e8033008a02ea019c0b3031e0af400e83db1782041401987c7014e1cd41d687c1012e026c05683b51fb641cc0218107002601b418f8833106e3e6c47491531eda3e8c3a086c1210604c413a84c9073a2c340944033816600cc0c740c98166064a040c5d7010102ce372801d020a03cc40b816b0166029c064900b017503268ab8109063e04ec06441098166029c39a8b07015a0d9437285911f2604c408485cd037105ae37280f3102e041458380ad06ca007404b87cd0352053c0f49157063e032429883e30b7e178425081470b0e126c0b541a9812e0f6437280f3102e041458380ad06ca0ed419e831f019202d48db406580ca0b12065c53b22c5004e1b285910e8a17540094079893214742ee86e100f2072427a80cb22a10686298810a833f16a400441898c3200220a8c2dd02c6062209bce17026e199c33286610c0504de3638d830bfe124c11b8d83066211140a88136832746040c74117843a04141b18b6f022d063e03e88fd027b35fc5838036827712840a383ce826f04dc09d813c831b058466641858c1e100a0a9c7350a521e32062c0eb018a402c0b4414f87b20cf2095c1d1054e04aa013c02700950526210804b868a012c7d0413d827a34c2097c0510ca204ba09fc0071eea34a209ec1370276113468f413b88b20a8209bcd291eb211447a1412f889e050208ec385046d04661dc81d3025d044e18782d306f5037654280dd08aa111c68f40dd9a26113c78e40a1814200240d7807c817306c400440a1814206d403e40a1960e2eb203ec0a114722c1c03e40a38bbe0bc203ec0a1147201f416f8036814302e409e80a103962ae2050c0a3018604d403e80a1156e022e1b2808a814701f409e81b1151a028c54081cb07e22ae2051c13d03622a3406e8ab90bb602840ab90731fb6010c29881130bee046c08c8741072e11ac2ba814703e2101c26480a304961aec2e38c9b02f22f7a08cc07d01422adc09e915311ea40d447292071545044e2cd813c81bb1f0c66e40a1814202e60d88a8c814302840618591027a008c3e48157043e02e45408761029e04ec13440b9876e04f43e483db08020a3403e90250d0643843998fdb1c2602a41ae8a4e814306fc09e407d9afe01f2045c5d50e8a16440f2401b83860ae400d80a1035e022c58381688117022c6bf81af160e02f480580ea811706bc15e808a8143070c00d814900cb2c1c050806503260ae41b181a101d5028603282bd09c21dfc1fc8193031e0ae404580a1001205a47eb90d30172037407590590ce6102428d9083064d)) (q (ReplayFast.packedGroup 6 0x34cc0978f4c81133d742028d3680f71e4c605406f9a6e3d9c0988f5080cb35047ab81ed1e7d018e69b8f3702be3d9a02dc05b1a4234cc08b8d1480b7016c79981311e3d016e0af81ed1e99015e20290f91e65015602a816d02b2335a02ac18d1b69014e185877880a3050c3bb400380063e4c0044003819205a406880090006460487d80cd017a1d141d790ed11ea23dc47287e300a21cd40db40518f161a0c128830b0edd000e0648d7f0006031405e400380121264027801d00ca000a027c07d213203240c74049809204cc581404981920332001c0eb001205a409182a703a2000a020cb5523d100ae059802b145e0ab455f403f802e0c7a018cd172206348a00fcf2d1e8e07b46964011855e0acc1528b48800f452c0d491408007000c717803f19b2004487c813102be38c40038e2b1c52196408e90ae8023007c01f8cd9000638bc0bc8010803f00fc66c800300a2014c02a80571af637547078e2b003e389c26f8136803f00fc66c80551c1e015c715866700a637540018e2f0eda1dac71b902b1c7100460018e2f002238e4718801f007e3364090889720a20cfc0188e2a802338ec01f8cd9008238ac0088009094638c400f80490c6e11e488d80070dca05ac0c8886c809338ac01f8cd9000638a4246871700b501067188031807e33642338e29006211b4003801f000638bc090889b0fde03bc044403f807e01042408e30808300fc07a8e29003e0104003803f000638bc715848b009e05c44358fe1009238dc3b384191c7238ec0ef8e32809338ac001803f0082122c027801f000e012471a817110de2264436888d1c5218d40318e27031601bc37286e7202e38ec71986170c2a1e4c35a91ed054603a2037c041000e00fc05781150956237c0868d4e80c7007c01f80031c5e05ec09040499c56000c01f80410916013c714801f000e38bc27b8e33009238dc3b687670832389c71c885d0cee41447078063031101260208003007e0124245404f800638bc327864b0ca638e471a8e0f0cee389c3b68e37009320e471d403f800638bc01f8e2b0252012201fc03f0093001c020ce3101fe38ea01fc0031c5e1a9c06e8e29227e38c200fce31000638bc1858557007e012423a8481090e38ac2ae855f1c72375432b80cf1c4e1db471b8e3b0e52433431a90f5003e1eac7c5403f800638bc185855700de01ec0208dd50abe38ac23a846d19b2013c01f8e270eda38dc86681db024e1b6a020c003008233640c08481090e09ea03dc06f000638bc1858e390ac215743b58dd51c56389c0c1846708da09ea037c0031c5e164411d8008809338c40018e2f0b220c2c2ab80490012108c03d865700de37540678e2701ce1db471b8e3b219a1f0488f406f9c6201240018e2f0b220024251830b084638a466c8031032a219c3f7855f00a638ac044846d00dd033e80a833521fe153203dc0031c5e1644004830b1c7215843a587450ed61d9c6ea80cf019a389c71d8e37065a18d41288109024a081c3c984b0809338c466c80031c5e0c2c0088e2b08da04e4003403f802238ac0018e2f007e38a423382c121f208bc071403f8082375402980111c5619640ab80031c5e057c018846d0092001c71b80ef007e3ec2027c0411baa014c0088e2b08ce38a4018846d000e196403d8157000638bc6db8199009238dc7d8886310ce1ffc3f7810f01121cd406d8e3b1af644c42758e331c6a12a4373828280931ca47fe90cd0c6a405c00f836f05ca1b6a020c0111c56082c02080111c564644714803100ea403c003820b02ae000c717804901de02243f587ed1fc222347d88115101a38da008c0031c5e0044098404981f6013c02a8e0f06820552020c0111c56119c714803108da001c32c807b02ae000c717819d01de40546c18e371c1e3ec402a803f90ce1fbc044401180f6000c71780491c52010400885570abe375440a8e0f1c7e07fc31b84791c4e001c88d83350ec200fc09c406f81de001a008c05702ae000c717801102d501060ab8003008238ba02dc003085201ec20b84910cae38bc88f866d1c6e3ec4431889900dd0126001842900f6105c24881571c5e012442e886320a2226419f8e390cae016c33690171c6e01be090876d0aae157c7139173066a375202dc003085201ec20b84911c5e414419f8e390cae123402b87010e1a38d4719864b0c5a19e40c485570abe375440a8e0f038e07fc0378e270e4a404a024c003085201ec20b84911c5e3ec471b848d02ae04740018e2f223e010671c855d067e004643788990241000e718812b1c56000c66c84890022012400391031c5201042d4859b232e016a024c00319b20a74024801100063364244852b06220024713816302de37542088db6809316a4008c00319b21224339811d00063364244812b1c561a9c00391031c52436c070829d00220122070c00319b212240958e2b000e440c71487431c1e151471b85471b6e0384713830d05d203ac0c38dd5062a044446080e681c3000c66c831102ae389c0b78db701c2058c6ea40e18006336424485491c6e052c3b48e38809344f42d740038092000c003812b1c56120c0f68e2903e6353c070801c8093000c00385f31c75000e0018d4f01ca04ac715812f08fa38a42558049020a19b4323912320ca0502082c12b1c5604bc0018d4f01ca11f471484ab0062) (ReplayFast.packedGroup 6 0xec01c403380660044002904f002a3fec05d8086806700140878032807715c4849403995260cac35d403380220014016c059058500560028059002a00b43858011000a02ec01988bb008900ce016801105863fea00ac005002201d40828e990e720cac08d8526802300140a980110e1600cc00280bb005e03d437d871302ae041400a8039008a00ec470853d1afe056c01e8cd502c6033201ec28502c2020c0b280e0807701640024039807a03e48cb81ac802b055c02c81a30656005439c9209036500ce01980048023001400880338a8e18040d140118022001405d8673008a043c04c402d821e0012008c01106761e5c0028441022600bc07e81a48023001408980bb005e004435d87970d7606940fa917701c640ba008c005021e00cc0088673000a044c05d802f00123e4405b83bf034a092412280e3005a1f3c01c88e1069100e621f85b502e60ddc10180aa805b02ec01d80b2804701c402e40118022017c02080988023001402c803301e203bc3398005022602ec470844300e205740e084f50cfa1ad431f813e801f040c0354005801e001408b400f8e22045a002c011000a1aec07882ca800b02ec00780050ce60364008823f09aa00bc69a855b018d0046339800f0176001406c84d5007202d40178073002201843c9869d0d5e00b4011819b1972136c47040238ce603640be8673011e03dc04b88e100ee008c16c406180f602ec339800f000a01cc00880d909be1f3c26780a700c101ee583803880231aec078801080e73b3c76e815f19f1001601c800f017600bc899863d00f601cc35d86b901e21e5c33f800480e72454047809b0c7a01cc1fb8797077222a43e78375066a0492039c601122a023c04d863d0ce616f410a82130f2601cc0a480c7863e0c2c6b1407b922a026c01783fb0fc208e412180059ff6002c48a808f013601ec002837501aa031a03dc1dd207d01ae26d814c80a301d40284039801e19cc05d81bd0011003e2b980bb00d600e4208809903163ed42aa8793116a14c435d8119001d01ae01c8411017602640c590f31f6900e604c818b0ce602ec05a8197007a40dc8c1806b007201ec0854039917e14c429985430f5200e2049c1150121019e3a28048801f019c007809281a310bc074404181a20102086c08d0ce5010608a810d023a14c40f390f30a9e010404940d1822a043408e81e711e5031e08a81a0812f358c71f80c703f21d9c7424005801e055404b8004803b034400e4007800e00720acc4f1003901e603c801c82a7067c00e40c981920072079c0f30039009e013801c8097012c00e4149829200720a5c71d0039051e2d0801c828b072c00e41418376007209cc1c9003904de383801c8267443c00e412ba1c20072094d1410039049e42f801c824721a400e41219aaa007208fd0b500390476734801c822f40f400e41158bb60072089c5ef003904462f6801c821f16a400e410d8b460072084c5dd003904163e2801c81ff1efc00e40fb8bbe007207ac7cb003903c63e4801c81df1f0c00e40ed8a3a0072075c5fb003903a62fc801c81cf17dc00e40e58bea007205dc5f3003902d62f8801c8153379400e40a5a1f23d9a051cf391a7610147af40a18b4e0072046c5250039022e00e85a7005d02060bc8e0480db42cc00e40598b360072028c4db212500ce0508033002d010e39a8d452091009646b800b2141007600e8025160e06bc0048025016a000a020c181008100de1b580510f4900ce18e80a100f9008e01185a3028a0c8c8b68e6909aa00bc2bc40118022004c153807c80472c1c012401b8e8a030a00bc01714d6006c0968a868037005c53581b11f5a002200bc01701722a1a00bc01d160e00240e58aa7002e0fc453d4017803a2c1c004907305be3f6c02180170a62176c1da83db0046006c20087cb006e292405b859b080e01640a3857f00ee01ac054843b0ce5006e00e81cb154e3f6c8398043002e176c29883db00460a3400d807d00660ae452d86c304aa0812019c01b006e2922011c77f14f203c489c85c7048a40b200bc01d160e00240e58aa707b20d94061813501162a9401990e08027004c00b8a448027007400980c3004606fc52840238026030c00e859b0046028c5294023803a355400e87cb00fa0204521806d144e16840a1807d005e007473483d90bb214c42ed8347014a008c3a0808c80470074734859b0bb61e9447a88f711ca1f8c011876f14921ccc05d84bd09760c6a052c01d0b360292036ce690b36176c0a2837122da408c0cd866308de01b2040c5d91ab623d4472801d0b36008c11d8a48804747dc04040138046291400980819afe2902011c3e7002f01a40d88a268027004c00b8a2680270d942c880e5003a004c52880230102294a009c0e5003a004c0e58a5280270eb46af801281cb0074399873521c22942012cd7f0049014647b87e300a103462d385470a7615146f3403581a200d2066c37d0199018603082b100f9028609d8153014102ae6fd800902c203b46808dc500d602aa036c02f00d900d601a8f2a81c7139423040e18362295a01ac0351e89037670181611a55036e39a877481a30344881812f1a29034678f84051a41033e089837c818b03146858eff025e3bec89d8f0a819b3bf477a84051a0903166858ef7080a3bfa05ec1611c1102ce0268d28815f))) (q (q (ReplayFast.packedGroup 5 0x41cc083854902fe04ac4038abb11ba036a005c10f014201642c4800b001a030c0338d7f002629d41b581b1026a2a4483981070a9205fc09588071576237439a80528027016400d400d821e0164006845d035e000a006c745021e06bc024400b810a030c026806680030284000802f0a76003408985470015003629d85470002044c050802f03460cac2e38047142d002e7df8425003d0006000854720e5000608780010032002a000c0010a8e13140d1400b8002151c08780a1013200240a8808b0222151c29d810f00b202841a384a10586007a000c10f014200041be838701320312000c0130a8e14ec087800106f601fc0a540018026003402c85470a76151408780a101320b4c010830f0016007447081fd0052000443e82c8801700a457786ab001500861ca814a803b3d847a9812f1a79004e006810f01420024026800f813234f2006c0590a8e151408780a1013218dc33890030cb6003460d90a1001e00741c380c4801f0dec06782c30445003605086370ce2195489d8138801746340ac80ea800f0084007800b025e04c47ad8007006a004c0368547191e044c00681a28043002c003800f006a3d1464090f9015e151c29d8dcb02da052c0a9400d808e428406584c08017001c00780350026002c6a081a90271002e003800f006a004c8508047001600340b34013801e001c69b8f5d025e3d42007c007001e01bc05d8f76801f003c003805b01760192007c10901a2043c0458547022218dc0f180ed02a600b402a4007800e008420b8063004a009c5ef800f0222004c26a84610079009e6518027001f01d401c803b02ae003a013c0bd082e004c0a94025804202240034021821a001c0108bdf080a323a010c11709d202c40108cd703563312010c117000e101427484170026042406e80a90011004e0768f88800f001c0128013021203b424c8027025200842ad8f950b39009e07680311f11004e0098025994631cc31b81748027004c26a80250ab6306c0134025802602343398f368027004c0038f2b00ae3cdc2748033000e3cac0a980568027042400380130ab600947ae85c721f214ec7b340139836004c013c8e1004a0e32009c49f09ca139c003843d00b2004c010c0a51eb9004e08480e5183618dc8508101008e009c025872905ae19d438c824f01a6004c06f90f90041001e68a8d3717be18dc00384270016235c2ad805909aa045a003cbdf0932052c29d855b0402001a01ec05502a500ee08484d5068d00e60768152806738040b08d14806314ec0a5401f8656068c26080c0802b007c0188405025e3c8a008c3870199001600a8011000a00cc2b88075007e) (ReplayFast.packedGroup 4 0x8a013c0250007042400180e8804b0514011c01f152204dc008801f002601a40048021002e01f454786871afe299c0568042804316240998142803f004c05c40018002050200ec0110ce5006e58380c880330f641e58a90802304240468010802b34c406c802f002a00240b681611b9a0144040401581b2137c65780d9021213541a38577007d004e08480ed00230004073400f960e2ba40d78a72801b0164049400b814204ca000c001021e028404c800b0026000c00680ef056e049a006c0a10016000408780991afe0df41c3801101763c2a005c00301f60164050867301fe048c38080f3047a15ea001c00d021e016400c80030142020c00580010132003c01780150036028c06b86630045006e33980f5023d003e05d801b0142043c0074019803a02ec00680190142020c08780991afe0df41c38d0a803b028400680190106002c000810f013201646bf837d070e00440c28d088033016422e800b021e162400c8d7f070d0056000810f0142026402c8045030a005200cc0490eee1744468400d8016043c02c8589018600340018049145e0d9c85c8f54801b002c00680590186175405080188037043c050809900b219cc0c280f51a8500661ec80368027011405d809e801b0dac050804d00b2030c00585891afe29d40d881351522)) (q (ReplayFast.packedGroup 3 0x609d8000801f042405f400d82120272003c1af0001001600882c6800700443e740018016042400a8001001a030c011801500262c1c004812d0006003c1b2814e80070044009801500461e840068003000a0ed48418fdb20e601f458380170d0e001c8238095003a36a2006c0590026005458380090286007400681b4802b0424008801908ba004c09e8009003e005c03e81210a62047402c8147000a024400386870d162a3c52283c10ce608b4010907f00290066009813d0012008c3d08d7f015a006419e40238022004c00b80250046009c0788abb0b9a01f43438b07001200a453a873506ca00840dc4029825a) (ReplayFast.packedGroup 1 0x5813d002200bc000800700360024076800f0296004c00e8ed5000a01e47b0800d00050046003813d0022013a009c0110055))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27839 : (runProg 6 (evenMask 217) (s27839,get4 s27839 0) p27839).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6239 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h52 h60 h64 h72 h78 h79 h80 h84 h103 h106 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s27839 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3422,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z1000 20),Z4606,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1656 u80 80),Z6188,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2491 49),Z7357,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u20 Z155 20),Z3672,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1195,(R Z4845 u72 72),Z1195,Z1195⟩,⟨Z1860,Z6584,Z1860,Z1860⟩,⟨Z2731,(R Z7553 u52 52),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z446 65),(R Z3975 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1348,Z5010,Z1348,Z1348⟩,⟨Z2043,Z6831,Z2043,Z2043⟩,⟨Z2872,(R Z7712 u52 52),Z2872,Z2872⟩⟩,⟨⟨Z593,Z4352,Z593,Z593⟩,⟨(R u29 Z1469 29),Z5604,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2238,Z7086,Z2238,Z2238⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7845 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3515,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1107,Z4718,Z1107,Z1107⟩,⟨(R Z1737 u42 42),Z6388,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2517 113),Z7498,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3739,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1211,(R Z4871 u72 72),Z1211,Z1211⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6652 u64 64),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2771,Z7576,Z2771,Z2771⟩⟩,⟨⟨(R u106 (R u78 Z498 78) 106),(R Z4026 u72 72),(R u106 (R u78 Z498 78) 106),(R u106 (R u78 Z498 78) 106)⟩,⟨Z1382,Z5047,Z1382,Z1382⟩,⟨(R u103 Z2061 103),Z6851,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2891,Z7738,Z2891,Z2891⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4428,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u93 Z1497 93),Z5708,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2273,(R Z7122 u52 52),Z2273,Z2273⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3579,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1135,(R Z4800 u72 72),Z1135,Z1135⟩,⟨(R u103 Z1810 103),Z6451,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2556 113),Z7514,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3824,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R Z1248 u72 72) u84 84),Z4956,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1957,Z6740,Z1957,Z1957⟩,⟨Z2787,Z7635,Z2787,Z2787⟩⟩,⟨⟨Z546,Z4066,Z546,Z546⟩,⟨Z1406,Z5454,Z1406,Z1406⟩,⟨(R u106 Z2171 106),(R Z6877 u64 64),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2999,Z7769,Z2999,Z2999⟩⟩,⟨⟨(R u16 Z797 16),Z4490,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1535 93),Z5774,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2322 109),(R Z7209 u52 52),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3299⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3635,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1167,(R Z4822 u72 72),Z1167,Z1167⟩,⟨(R Z1843 u52 52),Z6516,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u113 Z2614 113),(R Z7533 u52 52),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3868,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1309,Z4982,Z1309,Z1309⟩,⟨(R u103 Z2011 103),(R Z6800 u52 52),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u103 Z2833 103),Z7671,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u16 Z570 16),Z4115,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u60 Z1426 60),Z5538,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2199,Z6974,Z2199,Z2199⟩,⟨(R Z3048 u124 124),(R (R Z7807 u52 52) u64 64),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z936,Z4546,Z936,Z936⟩,⟨(R u93 Z1590 93),Z6016,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7314 u52 52),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3460,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u20 Z1011 20) u52 52),Z4615,(R (R u20 Z1011 20) u52 52),(R (R u20 Z1011 20) u52 52)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6232 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2505 49),(R Z7383 u52 52),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z163,Z3689,Z163,Z163⟩,⟨Z1199,(R Z4853 u72 72),Z1199,Z1199⟩,⟨Z1864,(R Z6600 u64 64),Z1864,Z1864⟩,⟨Z2749,Z7557,Z2749,Z2749⟩⟩,⟨⟨(R Z480 u14 14),(R Z3998 u72 72),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1355,Z5017,Z1355,Z1355⟩,⟨Z2048,Z6837,Z2048,Z2048⟩,⟨Z2876,(R Z7721 u52 52),Z2876,Z2876⟩⟩,⟨⟨Z601,Z4363,Z601,Z601⟩,⟨(R u29 Z1474 29),Z5623,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2242,Z7090,Z2242,Z2242⟩,⟨(R Z3179 u64 64),(R Z7851 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3531,Z35,Z35⟩,⟨Z1116,(R Z4737 u72 72),Z1116,Z1116⟩,⟨Z1765,Z6404,Z1765,Z1765⟩,⟨Z2522,Z7502,Z2522,Z2522⟩⟩,⟨⟨Z247,Z3763,Z247,Z247⟩,⟨Z1215,(R Z4889 u72 72),Z1215,Z1215⟩,⟨Z1936,(R Z6668 u52 52),Z1936,Z1936⟩,⟨Z2775,Z7586,Z2775,Z2775⟩⟩,⟨⟨(R u78 Z502 78),(R Z4032 u72 72),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1390,Z5053,Z1390,Z1390⟩,⟨Z2068,(R Z6857 u52 52),Z2068,Z2068⟩,⟨(R u113 Z2921 113),(R Z7742 u52 52),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),Z4446,(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨(R u29 Z1504 29),Z5719,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u106 Z2281 106),(R Z7158 u52 52),(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3242⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3594,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1140,(R Z4804 u72 72),Z1140,Z1140⟩,⟨Z1820,Z6464,Z1820,Z1820⟩,⟨(R u49 Z2586 49),Z7518,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3828,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R (R Z1252 u72 72) u84 84),Z4964,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z1969,Z6753,Z1969,Z1969⟩,⟨Z2815,Z7640,Z2815,Z2815⟩⟩,⟨⟨Z558,Z4078,Z558,Z558⟩,⟨Z1410,Z5460,Z1410,Z1410⟩,⟨(R u106 Z2178 106),Z6893,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u60 Z3007 60),(R Z7775 u64 64),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4515,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1555 29),Z5964,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2331 45),Z7243,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3306⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3642,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1173,(R Z4828 u72 72),Z1173,Z1173⟩,⟨Z1848,(R Z6532 u64 64),Z1848,Z1848⟩,⟨Z2660,Z7539,Z2660,Z2660⟩⟩,⟨⟨(R u16 Z368 16),Z3876,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1323,Z4989,Z1323,Z1323⟩,⟨(R u103 Z2021 103),Z6807,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2844,Z7680,Z2844,Z2844⟩⟩,⟨⟨Z574,Z4120,Z574,Z574⟩,⟨(R u60 Z1432 60),Z5555,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2212,Z7029,Z2212,Z2212⟩,⟨(R u60 Z3056 60),(R Z7820 u52 52),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z979,Z4551,Z979,Z979⟩,⟨(R u16 Z1612 16),Z6052,(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u16 Z2453 16),Z7318,(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3501,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u29 Z1044 29),Z4687,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6292 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2509 113),Z7490,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3716,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1203,(R Z4858 u72 72),Z1203,Z1203⟩,⟨Z1868,Z6616,Z1868,Z1868⟩,⟨Z2755,Z7564,Z2755,Z2755⟩⟩,⟨⟨(R (R Z485 u14 14) u42 42),(R Z4007 u72 72),(R (R Z485 u14 14) u42 42),(R (R Z485 u14 14) u42 42)⟩,⟨Z1359,Z5024,Z1359,Z1359⟩,⟨(R Z2052 u39 39),Z6841,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2880,(R Z7726 u64 64),Z2880,Z2880⟩⟩,⟨⟨Z611,Z4374,Z611,Z611⟩,⟨(R u93 Z1485 93),Z5658,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 Z2252 60),(R Z7094 u64 64),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3183⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3550,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1120,(R Z4741 u72 72),Z1120,Z1120⟩,⟨Z1789,Z6420,Z1789,Z1789⟩,⟨(R u49 Z2532 49),(R Z7506 u52 52),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z269 u14 14),Z3774,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u20 Z1219 20),(R Z4894 u72 72),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z1945,(R Z6688 u64 64),Z1945,Z1945⟩,⟨Z2779,(R Z7618 u52 52),Z2779,Z2779⟩⟩,⟨⟨Z512,(R Z4042 u72 72),Z512,Z512⟩,⟨Z1394,Z5427,Z1394,Z1394⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z6863 u52 52),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2942,(R Z7748 u52 52),Z2942,Z2942⟩⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z4452,(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u93 Z1527 93),Z5738,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2297 45),Z7177,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3259⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3614,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1145,(R Z4811 u72 72),Z1145,Z1145⟩,⟨Z1827,Z6480,Z1827,Z1827⟩,⟨(R u49 Z2590 49),Z7522,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u16 Z355 16),Z3858,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u29 Z1261 29),Z4970,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z1975 u110 110),Z6768,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u103 Z2819 103),(R Z7651 u64 64),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z562,Z4087,Z562,Z562⟩,⟨(R u20 Z1415 20),Z5495,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R (R u106 Z2185 106) u110 110),Z6948,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨Z3038,(R Z7782 u52 52),Z3038,Z3038⟩⟩,⟨⟨(R u20 Z894 20),Z4520,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5984,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u45 Z2385 45),(R Z7286 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R Z3313 u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3649,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1179,(R Z4834 u72 72),Z1179,Z1179⟩,⟨Z1852,(R Z6548 u52 52),Z1852,Z1852⟩,⟨(R (R Z2678 u84 84) u124 124),Z7543,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z372,Z3880,Z372,Z372⟩,⟨Z1331,Z4997,Z1331,Z1331⟩,⟨(R u103 Z2025 103),Z6815,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R (R Z2862 u52 52) u64 64),(R Z7686 u64 64),(R (R Z2862 u52 52) u64 64),(R (R Z2862 u52 52) u64 64)⟩⟩,⟨⟨(R u16 Z578 16),Z4319,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1445,Z5587,Z1445,Z1445⟩,⟨Z2224,Z7055,Z2224,Z2224⟩,⟨(R (R u60 (R Z3074 u52 52) 60) u64 64),(R Z7831 u64 64),(R (R u60 (R Z3074 u52 52) 60) u64 64),(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩⟩,⟨⟨(R Z985 u84 84),Z4567,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1639,Z6072,Z1639,Z1639⟩,⟨Z2469,Z7330,Z2469,Z2469⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3508,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1083 93),Z4702,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1733 u42 42),Z6364,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2513 113),Z7494,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3729,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R u20 Z1207 20),(R Z4864 u72 72),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6632 u52 52),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2764,Z7570,Z2764,Z2764⟩⟩,⟨⟨(R u78 Z491 78),(R Z4012 u72 72),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1370,Z5042,Z1370,Z1370⟩,⟨Z2056,(R Z6847 u64 64),Z2056,Z2056⟩,⟨Z2884,Z7733,Z2884,Z2884⟩⟩,⟨⟨Z615,Z4418,Z615,Z615⟩,⟨(R u93 Z1490 93),Z5675,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2264 u42 42),Z7113,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3206⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3568,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1125,(R Z4747 u72 72),Z1125,Z1125⟩,⟨Z1799,Z6436,Z1799,Z1799⟩,⟨(R u113 Z2552 113),Z7510,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3816,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1229,(R Z4900 u72 72),Z1229,Z1229⟩,⟨Z1950,Z6719,Z1950,Z1950⟩,⟨Z2783,(R Z7629 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R u15 Z531 15),(R Z4047 u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1401,Z5441,Z1401,Z1401⟩,⟨(R u109 Z2122 109),(R Z6871 u52 52),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u106 Z2982 106),(R Z7757 u52 52),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z4466,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u93 Z1531 93),Z5745,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z7204,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3292⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3619,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1154,(R Z4816 u72 72),Z1154,Z1154⟩,⟨Z1836,Z6500,Z1836,Z1836⟩,⟨(R u113 Z2604 113),Z7528,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z359,Z3862,Z359,Z359⟩,⟨(R u93 Z1292 93),Z4977,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2007 103),Z6794,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u103 Z2827 103),Z7664,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u16 Z566 16),Z4104,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u20 Z1421 20),Z5516,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2191,Z6952,Z2191,Z2191⟩,⟨Z3044,(R Z7797 u52 52),Z3044,Z3044⟩⟩,⟨⟨(R Z931 u84 84),Z4535,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z6000,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z7310,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,Z3317⟩⟩,⟨⟨⟨Z139,Z3656,Z139,Z139⟩,⟨Z1184,(R Z4839 u72 72),Z1184,Z1184⟩,⟨Z1856,(R Z6568 u64 64),Z1856,Z1856⟩,⟨(R u49 Z2682 49),Z7547,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3884,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1343,Z5003,Z1343,Z1343⟩,⟨(R u103 Z2029 103),(R Z6823 u52 52),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2867,(R Z7699 u52 52),Z2867,Z2867⟩⟩,⟨⟨(R u16 Z583 16),Z4327,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R (R Z1463 u84 84) u124 124),Z5598,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2232,Z7082,Z2232,Z2232⟩,⟨(R (R u60 (R Z3078 u52 52) 60) u64 64),(R (R Z7839 u52 52) u64 64),(R (R u60 (R Z3078 u52 52) 60) u64 64),(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩⟩,⟨⟨(R u20 Z992 20),Z4584,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1647,(R Z6148 u52 52),Z1647,Z1647⟩,⟨(R (R Z2484 u80 80) u110 110),(R Z7342 u64 64),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3425,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z1001 20),Z4607,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1657 u80 80),Z6200,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2493 49),Z7372,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z159,Z3674,Z159,Z159⟩,⟨Z1196,(R Z4847 u72 72),Z1196,Z1196⟩,⟨Z1861,Z6588,Z1861,Z1861⟩,⟨Z2734,(R Z7554 u52 52),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z447 65),(R Z3976 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1349,Z5011,Z1349,Z1349⟩,⟨Z2044,Z6832,Z2044,Z2044⟩,⟨Z2873,Z7714,Z2873,Z2873⟩⟩,⟨⟨Z594,Z4354,Z594,Z594⟩,⟨(R u29 Z1470 29),Z5606,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2239,Z7087,Z2239,Z2239⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7846,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3527,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1108,Z4719,Z1108,Z1108⟩,⟨(R u106 Z1749 106),Z6392,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2518 113),Z7499,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3756,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u20 Z1212 20),(R Z4872 u72 72),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1924,(R Z6656 u52 52),Z1924,Z1924⟩,⟨Z2772,(R Z7577 u64 64),Z2772,Z2772⟩⟩,⟨⟨Z499,(R Z4029 u72 72),Z499,Z499⟩,⟨Z1383,Z5049,Z1383,Z1383⟩,⟨(R u103 Z2062 103),Z6854,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2892,Z7739,Z2892,Z2892⟩⟩,⟨⟨(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),Z4432,(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5712,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2275,(R Z7127 u64 64),Z2275,Z2275⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3589,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1136,(R Z4801 u72 72),Z1136,Z1136⟩,⟨Z1815,Z6452,Z1815,Z1815⟩,⟨(R u113 Z2557 113),Z7515,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z300,Z3825,Z300,Z300⟩,⟨(R Z1249 u84 84),Z4960,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z1962,(R Z6742 u52 52),Z1962,Z1962⟩,⟨Z2796,Z7636,Z2796,Z2796⟩⟩,⟨⟨Z547,Z4070,Z547,Z547⟩,⟨Z1407,Z5455,Z1407,Z1407⟩,⟨(R u106 Z2172 106),(R Z6883 u64 64),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u60 Z3002 60),(R Z7770 u52 52),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u16 (R Z803 u14 14) 16),Z4494,(R u16 (R Z803 u14 14) 16),(R u16 (R Z803 u14 14) 16)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5807,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u109 Z2323 109),Z7233,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3300⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3637,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1170,(R Z4824 u72 72),Z1170,Z1170⟩,⟨Z1845,Z6520,Z1845,Z1845⟩,⟨(R u113 Z2615 113),Z7536,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z365,Z3873,Z365,Z365⟩,⟨Z1316,Z4985,Z1316,Z1316⟩,⟨(R u103 Z2013 103),Z6802,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2835,(R Z7672 u64 64),Z2835,Z2835⟩⟩,⟨⟨(R u16 Z571 16),Z4116,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5540,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨Z2209,Z6975,Z2209,Z2209⟩,⟨(R Z3049 u124 124),Z7810,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u20 Z941 20),Z4547,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u93 Z1592 93),Z6024,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2420 109),Z7315,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3465,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u20 Z1013 20) u52 52),Z4619,(R (R u20 Z1013 20) u52 52),(R (R u20 Z1013 20) u52 52)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6239,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2506 113),Z7390,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z176,Z3690,Z176,Z176⟩,⟨Z1200,(R Z4854 u72 72),Z1200,Z1200⟩,⟨Z1865,Z6604,Z1865,Z1865⟩,⟨Z2750,Z7558,Z2750,Z2750⟩⟩,⟨⟨(R (R Z481 u14 14) u42 42),(R Z3999 u72 72),(R (R Z481 u14 14) u42 42),(R (R Z481 u14 14) u42 42)⟩,⟨Z1356,Z5019,Z1356,Z1356⟩,⟨Z2049,(R Z6838 u64 64),Z2049,Z2049⟩,⟨Z2877,(R (R Z7722 u52 52) u64 64),Z2877,Z2877⟩⟩,⟨⟨Z605,Z4366,Z605,Z605⟩,⟨(R u29 Z1477 29),Z5643,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 Z2248 60),Z7091,(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3534,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1117,(R Z4738 u72 72),Z1117,Z1117⟩,⟨(R Z1786 u39 39),Z6408,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2527 49),Z7503,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z250,Z3765,Z250,Z250⟩,⟨Z1216,(R Z4890 u72 72),Z1216,Z1216⟩,⟨Z1937,(R (R Z6672 u52 52) u64 64),Z1937,Z1937⟩,⟨Z2776,(R Z7587 u64 64),Z2776,Z2776⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),(R Z4034 u72 72),(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,⟨Z1391,Z5056,Z1391,Z1391⟩,⟨Z2070,Z6858,Z2070,Z2070⟩,⟨(R u113 Z2928 113),Z7743,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z4447,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u29 Z1505 29),Z5720,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u106 Z2283 106),Z7165,(R u106 Z2283 106),(R u106 Z2283 106)⟩,Z3243⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3595,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1142,(R Z4807 u72 72),Z1142,Z1142⟩,⟨Z1822,Z6468,Z1822,Z1822⟩,⟨(R u49 Z2587 49),Z7519,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3829,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R (R Z1253 u72 72) u84 84),Z4966,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R Z1971 u110 110),Z6757,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u103 Z2816 103),Z7641,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z559 u79 79),Z4079,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1411,Z5462,Z1411,Z1411⟩,⟨(R u106 Z2182 106),Z6896,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u60 Z3009 60),(R Z7776 u52 52),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4516,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5968,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u45 Z2332 45),Z7260,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3310⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3644,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1175,(R Z4829 u72 72),Z1175,Z1175⟩,⟨Z1849,Z6536,Z1849,Z1849⟩,⟨(R Z2675 u124 124),(R Z7540 u52 52),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z369,Z3877,Z369,Z369⟩,⟨Z1328,Z4990,Z1328,Z1328⟩,⟨(R u103 Z2022 103),Z6810,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2850,(R Z7681 u64 64),Z2850,Z2850⟩⟩,⟨⟨Z575,Z4314,Z575,Z575⟩,⟨(R u60 (R u20 Z1433 20) 60),Z5577,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨Z2217,(R Z7030 u64 64),Z2217,Z2217⟩,⟨(R u60 Z3062 60),(R Z7821 u52 52),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z980,Z4552,Z980,Z980⟩,⟨(R u16 Z1623 16),Z6056,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R Z2456 u64 64),(R Z7319 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3503,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1070 93),Z4691,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6352,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2510 113),Z7491,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3719,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1204,(R Z4859 u72 72),Z1204,Z1204⟩,⟨Z1869,Z6620,Z1869,Z1869⟩,⟨Z2757,(R Z7566 u64 64),Z2757,Z2757⟩⟩,⟨⟨(R u78 Z486 78),(R Z4008 u72 72),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1360,Z5025,Z1360,Z1360⟩,⟨(R Z2053 u39 39),(R Z6842 u52 52),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2881,(R Z7729 u64 64),Z2881,Z2881⟩⟩,⟨⟨(R Z612 u80 80),Z4378,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1486 93),Z5659,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u60 Z2259 60),Z7095,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3195⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3563,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1121,(R Z4742 u72 72),Z1121,Z1121⟩,⟨(R Z1791 u39 39),Z6424,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2549 113),Z7507,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z270,Z3810,Z270,Z270⟩,⟨(R u20 Z1220 20),(R Z4896 u72 72),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z1946,(R Z6708 u64 64),Z1946,Z1946⟩,⟨Z2780,(R Z7620 u52 52),Z2780,Z2780⟩⟩,⟨⟨(R u15 Z518 15),(R Z4043 u72 72),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1395,Z5432,Z1395,Z1395⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6864,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2946,Z7749,Z2946,Z2946⟩⟩,⟨⟨(R u16 (R u15 Z784 15) 16),Z4454,(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨(R u93 Z1528 93),Z5739,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2298 45),Z7181,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3260⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3615,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1146,(R Z4812 u72 72),Z1146,Z1146⟩,⟨Z1829,Z6484,Z1829,Z1829⟩,⟨(R u49 Z2591 49),Z7523,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z356,Z3859,Z356,Z356⟩,⟨(R u93 Z1281 93),Z4973,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z1976 u110 110),Z6772,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u103 Z2821 103),(R Z7659 u64 64),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z563 u79 79),Z4099,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1416,Z5499,Z1416,Z1416⟩,⟨(R (R u106 Z2187 106) u110 110),Z6949,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3041,(R (R Z7786 u52 52) u64 64),Z3041,Z3041⟩⟩,⟨⟨Z926,Z4530,Z926,Z926⟩,⟨(R u29 Z1566 29),Z5988,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z7307,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,Z3314⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3651,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1180,(R Z4836 u72 72),Z1180,Z1180⟩,⟨Z1853,Z6552,Z1853,Z1853⟩,⟨(R (R Z2679 u84 84) u124 124),Z7544,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u16 Z373 16),Z3881,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1333,Z4998,Z1333,Z1333⟩,⟨(R u103 Z2026 103),Z6818,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R Z2864 u64 64),(R Z7687 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z579,Z4320,Z579,Z579⟩,⟨Z1451,Z5592,Z1451,Z1451⟩,⟨Z2225,Z7056,Z2225,Z2225⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7832 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z986 u84 84),Z4575,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1641,(R Z6080 u52 52),Z1641,Z1641⟩,⟨Z2478,Z7332,Z2478,Z2478⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3509,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1091,Z4706,Z1091,Z1091⟩,⟨(R Z1734 u42 42),Z6372,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2514 113),(R Z7495 u52 52),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z194,Z3732,Z194,Z194⟩,⟨(R u20 Z1208 20),(R Z4866 u72 72),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u109 Z1905 109),Z6636,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2768,Z7571,Z2768,Z2768⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),(R Z4014 u72 72),(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,⟨Z1375,Z5043,Z1375,Z1375⟩,⟨(R u103 Z2057 103),Z6848,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2885,Z7734,Z2885,Z2885⟩⟩,⟨⟨(R Z616 u80 80),Z4422,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1492 93),Z5693,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u106 Z2269 106),Z7114,(R u106 Z2269 106),(R u106 Z2269 106)⟩,(R Z3207 u110 110)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3572,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1132,(R Z4749 u72 72),Z1132,Z1132⟩,⟨Z1800,Z6440,Z1800,Z1800⟩,⟨(R u113 Z2553 113),(R Z7511 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u78 Z290 78),Z3820,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1231,(R Z4903 u72 72),Z1231,Z1231⟩,⟨Z1951,Z6723,Z1951,Z1951⟩,⟨Z2784,Z7630,Z2784,Z2784⟩⟩,⟨⟨Z536,(R Z4048 u72 72),Z536,Z536⟩,⟨Z1402,Z5443,Z1402,Z1402⟩,⟨(R u106 Z2164 106),(R Z6872 u52 52),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u106 Z2989 106),(R (R Z7758 u52 52) u64 64),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u16 Z794 16),Z4467,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5746,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u109 Z2318 109),Z7205,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3293⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3620,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1155,(R Z4817 u72 72),Z1155,Z1155⟩,⟨(R Z1839 u52 52),Z6504,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u113 Z2605 113),Z7529,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z360,Z3863,Z360,Z360⟩,⟨(R u93 Z1293 93),Z4979,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2008 103),Z6795,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u103 Z2829 103),(R Z7666 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z567,Z4106,Z567,Z567⟩,⟨(R u60 (R u20 Z1422 20) 60),Z5527,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨Z2194,(R Z6953 u52 52),Z2194,Z2194⟩,⟨Z3045,Z7798,Z3045,Z3045⟩⟩,⟨⟨(R Z932 u84 84),Z4536,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1580 93),Z6004,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2409 109),Z7311,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3318⟩⟩,⟨⟨⟨Z141,Z3658,Z141,Z141⟩,⟨Z1186,(R Z4840 u72 72),Z1186,Z1186⟩,⟨Z1857,Z6572,Z1857,Z1857⟩,⟨(R u113 Z2708 113),Z7550,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3885,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1344,Z5006,Z1344,Z1344⟩,⟨Z2030,Z6824,Z2030,Z2030⟩,⟨Z2868,(R Z7704 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u16 Z584 16),Z4328,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R (R Z1464 u84 84) u124 124),Z5599,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2235,Z7083,Z2235,Z2235⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7840 u52 52),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u20 Z994 20),Z4587,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1650,Z6156,Z1650,Z1650⟩,⟨(R (R Z2485 u80 80) u110 110),Z7345,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3427,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z1003 20),Z4608,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1658 u80 80),Z6208,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2494 49),(R Z7377 u52 52),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u20 Z160 20),Z3675,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1197,(R Z4849 u72 72),Z1197,Z1197⟩,⟨Z1862,Z6592,Z1862,Z1862⟩,⟨Z2743,(R Z7555 u52 52),Z2743,Z2743⟩⟩,⟨⟨(R Z455 u77 77),(R Z3990 u72 72),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1353,Z5012,Z1353,Z1353⟩,⟨Z2045,(R Z6833 u52 52),Z2045,Z2045⟩,⟨Z2874,(R Z7718 u52 52),Z2874,Z2874⟩⟩,⟨⟨Z599,Z4355,Z599,Z599⟩,⟨(R u29 Z1472 29),Z5607,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2240,Z7088,Z2240,Z2240⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7847 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3528,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1111,Z4731,Z1111,Z1111⟩,⟨(R u106 Z1756 106),Z6396,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2519 113),(R Z7500 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3759,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u20 Z1213 20),(R Z4874 u72 72),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1925,(R Z6660 u52 52),Z1925,Z1925⟩,⟨Z2773,Z7581,Z2773,Z2773⟩⟩,⟨⟨(R u106 Z500 106),(R Z4030 u72 72),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1388,Z5050,Z1388,Z1388⟩,⟨(R u103 Z2064 103),(R Z6855 u64 64),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2893,(R Z7740 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),Z4434,(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110)⟩,⟨(R u29 Z1501 29),Z5713,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2277,(R Z7146 u52 52),Z2277,Z2277⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3591,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1137,(R Z4802 u72 72),Z1137,Z1137⟩,⟨Z1818,Z6456,Z1818,Z1818⟩,⟨(R u113 Z2558 113),(R Z7516 u52 52),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3826,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1250 u72 72) u84 84),Z4961,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z1963,Z6743,Z1963,Z1963⟩,⟨(R Z2808 u39 39),(R Z7637 u52 52),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z548,Z4071,Z548,Z548⟩,⟨Z1408,Z5458,Z1408,Z1408⟩,⟨(R u106 Z2176 106),Z6887,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u60 Z3005 60),Z7771,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4498,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1553,Z5809,Z1553,Z1553⟩,⟨(R u109 Z2325 109),Z7240,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3304⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3639,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1171,(R Z4826 u72 72),Z1171,Z1171⟩,⟨Z1846,Z6524,Z1846,Z1846⟩,⟨(R u113 Z2616 113),Z7537,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z366,Z3874,Z366,Z366⟩,⟨Z1321,Z4986,Z1321,Z1321⟩,⟨(R u103 Z2015 103),Z6803,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2840,(R Z7675 u52 52),Z2840,Z2840⟩⟩,⟨⟨(R u16 Z572 16),Z4118,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u60 Z1429 60),Z5542,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2210,Z7011,Z2210,Z2210⟩,⟨(R Z3050 u124 124),(R Z7811 u64 64),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u20 Z943 20),Z4548,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R u93 Z1594 93),(R Z6028 u64 64),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7316,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3471,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u20 Z1015 20) u52 52),Z4620,(R (R u20 Z1015 20) u52 52),(R (R u20 Z1015 20) u52 52)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6240,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2507 113),(R Z7397 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z182,Z3691,Z182,Z182⟩,⟨Z1201,(R Z4855 u72 72),Z1201,Z1201⟩,⟨Z1866,(R Z6608 u52 52),Z1866,Z1866⟩,⟨Z2752,Z7559,Z2752,Z2752⟩⟩,⟨⟨(R (R Z482 u14 14) u42 42),(R Z4002 u72 72),(R (R Z482 u14 14) u42 42),(R (R Z482 u14 14) u42 42)⟩,⟨Z1357,Z5020,Z1357,Z1357⟩,⟨Z2050,Z6839,Z2050,Z2050⟩,⟨Z2878,Z7724,Z2878,Z2878⟩⟩,⟨⟨Z606,Z4367,Z606,Z606⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5645,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u60 Z2250 60),Z7092,(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3536,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1118,(R Z4739 u72 72),Z1118,Z1118⟩,⟨(R Z1787 u39 39),Z6412,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2528 49),Z7504,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z263,Z3767,Z263,Z263⟩,⟨Z1217,(R Z4892 u72 72),Z1217,Z1217⟩,⟨Z1940,Z6680,Z1940,Z1940⟩,⟨Z2777,(R Z7606 u52 52),Z2777,Z2777⟩⟩,⟨⟨(R u106 (R u78 Z504 78) 106),(R Z4035 u72 72),(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,⟨Z1392,Z5420,Z1392,Z1392⟩,⟨Z2073,Z6861,Z2073,Z2073⟩,⟨(R u113 Z2933 113),Z7746,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4448,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u29 Z1507 29),Z5721,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2286,(R Z7166 u64 64),Z2286,Z2286⟩,Z3246⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3596,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1143,(R Z4808 u72 72),Z1143,Z1143⟩,⟨Z1823,(R Z6472 u52 52),Z1823,Z1823⟩,⟨(R u49 Z2588 49),Z7520,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3830,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1254,Z4968,Z1254,Z1254⟩,⟨(R Z1972 u110 110),Z6759,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2817,(R Z7642 u64 64),Z2817,Z2817⟩⟩,⟨⟨(R Z560 u79 79),Z4080,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1412,Z5476,Z1412,Z1412⟩,⟨(R (R u106 Z2183 106) u110 110),Z6918,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨Z3018,Z7777,Z3018,Z3018⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4518,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1557 29),Z5976,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2337 45),(R Z7272 u52 52),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3311 u124 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3645,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1177,(R Z4832 u72 72),Z1177,Z1177⟩,⟨Z1850,Z6540,Z1850,Z1850⟩,⟨(R (R Z2676 u84 84) u124 124),Z7541,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u16 Z370 16),Z3878,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1329,Z4991,Z1329,Z1329⟩,⟨(R u103 Z2023 103),Z6811,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2856,Z7683,Z2856,Z2856⟩⟩,⟨⟨(R u16 Z576 16),Z4315,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1440,Z5579,Z1440,Z1440⟩,⟨Z2220,Z7039,Z2220,Z2220⟩,⟨(R u60 Z3068 60),Z7825,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z983 u84 84),Z4556,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1628 u64 64),Z6064,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2466,Z7320,Z2466,Z2466⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3505,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1077 93),Z4694,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6356,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2511 113),Z7492,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3722,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1205,(R Z4862 u72 72),Z1205,Z1205⟩,⟨Z1870,Z6624,Z1870,Z1870⟩,⟨Z2762,Z7567,Z2762,Z2762⟩⟩,⟨⟨Z488,(R Z4009 u72 72),Z488,Z488⟩,⟨Z1368,Z5027,Z1368,Z1368⟩,⟨(R Z2054 u39 39),Z6843,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2882,(R Z7731 u64 64),Z2882,Z2882⟩⟩,⟨⟨(R Z613 u80 80),Z4402,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1488 93),Z5661,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u60 Z2261 60),(R Z7106 u64 64),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3197⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3564,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1122,(R Z4745 u72 72),Z1122,Z1122⟩,⟨(R u103 Z1796 103),(R Z6428 u52 52),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2550 113),Z7508,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z273 u14 14),Z3811,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1221,(R Z4897 u72 72),Z1221,Z1221⟩,⟨Z1947,(R Z6712 u64 64),Z1947,Z1947⟩,⟨Z2781,(R (R Z7622 u52 52) u64 64),Z2781,Z2781⟩⟩,⟨⟨(R u15 Z519 15),(R Z4044 u72 72),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1396,Z5434,Z1396,Z1396⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z6868 u64 64),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u60 Z2959 60),(R Z7753 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u16 (R u15 Z785 15) 16),Z4455,(R u16 (R u15 Z785 15) 16),(R u16 (R u15 Z785 15) 16)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5741,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u45 Z2299 45),Z7183,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3261⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3616,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1147,(R Z4813 u72 72),Z1147,Z1147⟩,⟨Z1831,Z6488,Z1831,Z1831⟩,⟨(R u113 Z2602 113),Z7524,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z357,Z3860,Z357,Z357⟩,⟨(R u93 Z1286 93),Z4974,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2004 103),(R Z6773 u52 52),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2822,(R Z7661 u52 52),Z2822,Z2822⟩⟩,⟨⟨(R Z564 u79 79),Z4102,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u60 Z1417 60),Z5501,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R u106 Z2188 106) u110 110),Z6950,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨Z3042,Z7789,Z3042,Z3042⟩⟩,⟨⟨Z927,Z4531,Z927,Z927⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5992,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u45 Z2394 45),Z7308,(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R Z3315 u124 124)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3653,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1181,(R Z4837 u72 72),Z1181,Z1181⟩,⟨Z1854,Z6556,Z1854,Z1854⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z7545 u64 64),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z406,Z3882,Z406,Z406⟩,⟨Z1335,Z5001,Z1335,Z1335⟩,⟨(R u103 Z2027 103),Z6821,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R (R Z2865 u52 52) u64 64),(R Z7691 u52 52),(R (R Z2865 u52 52) u64 64),(R (R Z2865 u52 52) u64 64)⟩⟩,⟨⟨Z580,Z4322,Z580,Z580⟩,⟨(R (R Z1461 u84 84) u124 124),Z5593,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2229,Z7064,Z2229,Z2229⟩,⟨(R u60 (R Z3076 u52 52) 60),(R Z7835 u52 52),(R u60 (R Z3076 u52 52) 60),(R u60 (R Z3076 u52 52) 60)⟩⟩,⟨⟨(R u20 Z990 20),Z4576,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1643,(R Z6100 u64 64),Z1643,Z1643⟩,⟨(R Z2482 u110 110),Z7339,(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3510,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1095,Z4714,Z1095,Z1095⟩,⟨Z1735,(R Z6380 u52 52),Z1735,Z1735⟩,⟨(R u113 Z2515 113),Z7496,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3733,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1209,(R Z4867 u72 72),Z1209,Z1209⟩,⟨(R u109 Z1906 109),Z6644,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2769,(R Z7572 u52 52),Z2769,Z2769⟩⟩,⟨⟨(R u78 Z496 78),(R Z4015 u72 72),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1380,Z5045,Z1380,Z1380⟩,⟨(R u103 Z2058 103),Z6849,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2886,(R Z7735 u52 52),Z2886,Z2886⟩⟩,⟨⟨(R Z617 u80 80),Z4426,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1493 93),Z5700,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u106 Z2270 106),Z7116,(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R Z3208 u110 110)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3574,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1133,(R Z4750 u72 72),Z1133,Z1133⟩,⟨(R u103 Z1808 103),Z6444,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2554 113),Z7512,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u78 Z291 78),Z3821,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1236,Z4953,Z1236,Z1236⟩,⟨Z1953,Z6726,Z1953,Z1953⟩,⟨Z2785,Z7633,Z2785,Z2785⟩⟩,⟨⟨Z541,Z4062,Z541,Z541⟩,⟨Z1403,Z5445,Z1403,Z1403⟩,⟨(R u106 Z2166 106),(R (R Z6873 u52 52) u64 64),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u106 Z2991 106),Z7761,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u16 Z795 16),Z4468,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u93 Z1533 93),Z5748,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2319 109),Z7207,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3294⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3632,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1158,(R Z4820 u72 72),Z1158,Z1158⟩,⟨(R Z1841 u52 52),Z6508,(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨(R u113 Z2612 113),Z7531,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u16 Z362 16),Z3864,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1304,Z4980,Z1304,Z1304⟩,⟨(R u103 Z2009 103),Z6798,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u103 Z2830 103),(R Z7667 u52 52),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z568,Z4107,Z568,Z568⟩,⟨(R u60 Z1423 60),Z5536,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2197,Z6954,Z2197,Z2197⟩,⟨(R Z3046 u124 124),(R Z7803 u52 52),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z933 u84 84),Z4538,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1581 93),(R Z6008 u52 52),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7312,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3323⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3660,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1192,(R Z4843 u72 72),Z1192,Z1192⟩,⟨Z1858,Z6576,Z1858,Z1858⟩,⟨(R u113 Z2713 113),(R Z7551 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3886,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1345,Z5007,Z1345,Z1345⟩,⟨Z2041,Z6826,Z2041,Z2041⟩,⟨Z2869,(R Z7706 u52 52),Z2869,Z2869⟩⟩,⟨⟨Z585,Z4335,Z585,Z585⟩,⟨(R (R Z1465 u84 84) u124 124),Z5602,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2236,Z7084,Z2236,Z2236⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7842 u52 52) u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u20 Z995 20),Z4588,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1653 u80 80),(R Z6168 u64 64),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2487 u80 80) u110 110),(R Z7347 u52 52),(R (R Z2487 u80 80) u110 110),(R (R Z2487 u80 80) u110 110)⟩,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3439,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z1006 20),Z4614,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6212 u52 52),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2495 49),Z7381,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u20 Z161 20),Z3677,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1198,(R Z4850 u72 72),Z1198,Z1198⟩,⟨Z1863,Z6596,Z1863,Z1863⟩,⟨Z2748,(R (R Z7556 u52 52) u64 64),Z2748,Z2748⟩⟩,⟨⟨Z459,(R Z3994 u72 72),Z459,Z459⟩,⟨Z1354,Z5016,Z1354,Z1354⟩,⟨Z2046,Z6834,Z2046,Z2046⟩,⟨Z2875,(R Z7720 u52 52),Z2875,Z2875⟩⟩,⟨⟨Z600,Z4362,Z600,Z600⟩,⟨(R u29 Z1473 29),Z5621,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2241,(R Z7089 u52 52),Z2241,Z2241⟩,⟨Z3158,(R Z7848 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3530,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1114,(R Z4736 u72 72),Z1114,Z1114⟩,⟨Z1761,(R Z6400 u64 64),Z1761,Z1761⟩,⟨(R u113 Z2521 113),Z7501,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3762,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u20 Z1214 20),(R Z4875 u72 72),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z1935,(R Z6664 u52 52),Z1935,Z1935⟩,⟨Z2774,(R Z7582 u52 52),Z2774,Z2774⟩⟩,⟨⟨(R u106 Z501 106),(R Z4031 u72 72),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1389,Z5052,Z1389,Z1389⟩,⟨Z2067,Z6856,Z2067,Z2067⟩,⟨(R u49 Z2895 49),Z7741,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),Z4435,(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110)⟩,⟨(R u29 Z1502 29),Z5715,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u106 Z2279 106),(R Z7152 u52 52),(R u106 Z2279 106),(R u106 Z2279 106)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3593,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1138,(R Z4803 u72 72),Z1138,Z1138⟩,⟨Z1819,Z6460,Z1819,Z1819⟩,⟨Z2575,Z7517,Z2575,Z2575⟩⟩,⟨⟨(R Z323 u39 39),Z3827,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1251 u72 72),Z4962,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1966,Z6748,Z1966,Z1966⟩,⟨(R Z2810 u39 39),Z7639,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z554,Z4074,Z554,Z554⟩,⟨Z1409,Z5459,Z1409,Z1409⟩,⟨(R u106 Z2177 106),Z6889,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u60 Z3006 60),Z7774,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4510,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1554 29),Z5864,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z7241,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,Z3305⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3641,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1172,(R Z4827 u72 72),Z1172,Z1172⟩,⟨Z1847,Z6528,Z1847,Z1847⟩,⟨(R u113 Z2617 113),(R Z7538 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u16 Z367 16),Z3875,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1322,Z4987,Z1322,Z1322⟩,⟨(R u103 Z2016 103),Z6806,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2843,(R (R Z7677 u52 52) u64 64),Z2843,Z2843⟩⟩,⟨⟨Z573,Z4119,Z573,Z573⟩,⟨(R u60 (R u20 Z1431 20) 60),Z5554,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨Z2211,Z7017,Z2211,Z2211⟩,⟨(R u60 Z3055 60),(R Z7818 u52 52),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z962,Z4550,Z962,Z962⟩,⟨Z1606,Z6036,Z1606,Z1606⟩,⟨Z2435,Z7317,Z2435,Z2435⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1042,Z4679,Z1042,Z1042⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6272 u52 52),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2508 113),Z7489,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3696,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R u20 Z1202 20),(R Z4857 u72 72),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1867,Z6612,Z1867,Z1867⟩,⟨Z2754,(R Z7560 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R Z483 u42 42),(R Z4006 u72 72),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1358,Z5023,Z1358,Z1358⟩,⟨(R Z2051 u39 39),Z6840,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2879,Z7725,Z2879,Z2879⟩⟩,⟨⟨Z607,Z4370,Z607,Z607⟩,⟨(R u93 Z1484 93),Z5648,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2251,Z7093,Z2251,Z2251⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3540,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1119,(R Z4740 u72 72),Z1119,Z1119⟩,⟨(R Z1788 u39 39),Z6416,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2530 49),Z7505,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z268 u14 14),Z3773,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u20 Z1218 20),(R Z4893 u72 72),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1943,Z6684,Z1943,Z1943⟩,⟨Z2778,(R Z7612 u52 52),Z2778,Z2778⟩⟩,⟨⟨(R u106 Z505 106),(R Z4036 u72 72),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1393,Z5425,Z1393,Z1393⟩,⟨(R Z2082 u72 72),(R Z6862 u64 64),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u113 Z2934 113),(R Z7747 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 (R u15 Z782 15) 16),Z4450,(R u16 (R u15 Z782 15) 16),(R u16 (R u15 Z782 15) 16)⟩,⟨(R u29 Z1509 29),Z5723,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2293 u124 124),(R Z7169 u64 64),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3258⟩⟩,⟨⟨⟨Z88,Z3613,Z88,Z88⟩,⟨Z1144,(R Z4809 u72 72),Z1144,Z1144⟩,⟨Z1825,Z6476,Z1825,Z1825⟩,⟨(R u49 Z2589 49),(R Z7521 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z354,Z3854,Z354,Z354⟩,⟨(R u29 Z1255 29),Z4969,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z1974 u110 110),Z6765,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2818,(R Z7646 u52 52),Z2818,Z2818⟩⟩,⟨⟨(R Z561 u79 79),Z4084,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1413,Z5480,Z1413,Z1413⟩,⟨(R (R u106 Z2184 106) u110 110),Z6947,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨Z3037,(R Z7781 u64 64),Z3037,Z3037⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4519,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1564 29),Z5980,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2383 45),Z7285,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R Z3312 u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3647,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1178,(R Z4833 u72 72),Z1178,Z1178⟩,⟨Z1851,Z6544,Z1851,Z1851⟩,⟨(R Z2677 u84 84),Z7542,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u16 Z371 16),Z3879,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1330,Z4992,Z1330,Z1330⟩,⟨(R u103 Z2024 103),(R Z6812 u52 52),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R (R Z2861 u52 52) u64 64),(R Z7684 u64 64),(R (R Z2861 u52 52) u64 64),(R (R Z2861 u52 52) u64 64)⟩⟩,⟨⟨(R u16 Z577 16),Z4318,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1442,Z5580,Z1442,Z1442⟩,⟨Z2223,Z7054,Z2223,Z2223⟩,⟨(R (R u60 (R Z3073 u52 52) 60) u64 64),(R Z7826 u64 64),(R (R u60 (R Z3073 u52 52) 60) u64 64),(R (R u60 (R Z3073 u52 52) 60) u64 64)⟩⟩,⟨⟨(R Z984 u84 84),Z4566,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1637,Z6068,Z1637,Z1637⟩,⟨Z2467,Z7328,Z2467,Z2467⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3506,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1082 93),Z4696,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1712,Z6360,Z1712,Z1712⟩,⟨(R u113 Z2512 113),Z7493,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3725,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R u20 Z1206 20),(R Z4863 u72 72),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1871,(R Z6628 u64 64),Z1871,Z1871⟩,⟨Z2763,Z7569,Z2763,Z2763⟩⟩,⟨⟨(R u106 Z489 106),(R Z4010 u72 72),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1369,Z5028,Z1369,Z1369⟩,⟨(R Z2055 u39 39),Z6846,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2883,(R Z7732 u64 64),Z2883,Z2883⟩⟩,⟨⟨(R Z614 u80 80),Z4414,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1489 93),Z5666,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 Z2262 60),Z7110,(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3199⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3566,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1124,(R Z4746 u72 72),Z1124,Z1124⟩,⟨(R u103 Z1797 103),Z6432,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2551 113),Z7509,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3813,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1225,(R Z4899 u72 72),Z1225,Z1225⟩,⟨Z1948,Z6713,Z1948,Z1948⟩,⟨Z2782,Z7625,Z2782,Z2782⟩⟩,⟨⟨Z522,(R Z4046 u72 72),Z522,Z522⟩,⟨Z1400,Z5439,Z1400,Z1400⟩,⟨(R u109 Z2121 109),(R Z6869 u52 52),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u106 Z2978 106),(R Z7754 u52 52),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u16 (R u15 Z786 15) 16),Z4463,(R u16 (R u15 Z786 15) 16),(R u16 (R u15 Z786 15) 16)⟩,⟨(R u93 Z1530 93),Z5743,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2303 45),Z7203,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3263⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3617,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1148,(R Z4815 u72 72),Z1148,Z1148⟩,⟨Z1833,(R Z6492 u64 64),Z1833,Z1833⟩,⟨(R u113 Z2603 113),(R Z7525 u52 52),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3861,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u93 Z1287 93),Z4975,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2006 103),Z6774,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u103 Z2823 103),Z7662,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z565,Z4103,Z565,Z565⟩,⟨(R u60 Z1420 60),Z5510,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2189,Z6951,Z2189,Z2189⟩,⟨Z3043,(R Z7790 u64 64),Z3043,Z3043⟩⟩,⟨⟨(R Z930 u84 84),Z4534,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1568 29),Z5996,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z7309,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,(R Z3316 u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3654,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1182,(R Z4838 u72 72),Z1182,Z1182⟩,⟨Z1855,Z6560,Z1855,Z1855⟩,⟨Z2681,(R Z7546 u52 52),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z408 1),Z3883,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1336,Z5002,Z1336,Z1336⟩,⟨(R u103 Z2028 103),Z6822,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R (R Z2866 u52 52) u64 64),(R Z7696 u64 64),(R (R Z2866 u52 52) u64 64),(R (R Z2866 u52 52) u64 64)⟩⟩,⟨⟨(R u16 Z582 16),Z4326,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1462 u124 124),Z5594,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2230,Z7066,Z2230,Z2230⟩,⟨(R (R u60 (R Z3077 u52 52) 60) u64 64),(R (R Z7836 u52 52) u64 64),(R (R u60 (R Z3077 u52 52) 60) u64 64),(R (R u60 (R Z3077 u52 52) 60) u64 64)⟩⟩,⟨⟨(R u20 Z991 20),Z4583,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1645,Z6136,Z1645,Z1645⟩,⟨(R (R Z2483 u80 80) u110 110),Z7341,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3512,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1096,Z4715,Z1096,Z1096⟩,⟨(R Z1736 u42 42),Z6384,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2516 113),Z7497,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3738,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1210,(R Z4870 u72 72),Z1210,Z1210⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6648,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2770,Z7575,Z2770,Z2770⟩⟩,⟨⟨(R u78 Z497 78),(R Z4016 u72 72),(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1381,Z5046,Z1381,Z1381⟩,⟨(R u103 Z2059 103),(R Z6850 u52 52),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2889,Z7736,Z2889,Z2889⟩⟩,⟨⟨(R u78 Z714 78),Z4427,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u93 Z1495 93),Z5701,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u106 Z2272 106),(R Z7117 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,(R Z3209 u110 110)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3575,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1134,(R Z4799 u72 72),Z1134,Z1134⟩,⟨(R u103 Z1809 103),(R Z6448 u64 64),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2555 113),Z7513,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u78 Z293 78),Z3823,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1242,Z4955,Z1242,Z1242⟩,⟨Z1954,Z6736,Z1954,Z1954⟩,⟨Z2786,Z7634,Z2786,Z2786⟩⟩,⟨⟨Z542,Z4063,Z542,Z542⟩,⟨Z1404,Z5453,Z1404,Z1404⟩,⟨(R u106 Z2170 106),Z6876,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z2994 u124 124),(R Z7762 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u16 Z796 16),Z4470,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5757,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u109 Z2320 109),Z7208,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3298⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3633,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1161,(R Z4821 u72 72),Z1161,Z1161⟩,⟨(R Z1842 u52 52),(R Z6512 u52 52),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u113 Z2613 113),Z7532,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z363,Z3866,Z363,Z363⟩,⟨Z1307,Z4981,Z1307,Z1307⟩,⟨(R u103 Z2010 103),Z6799,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u103 Z2832 103),Z7668,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z569,Z4114,Z569,Z569⟩,⟨(R u20 Z1424 20),Z5537,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2198,Z6957,Z2198,Z2198⟩,⟨(R Z3047 u124 124),(R Z7806 u52 52),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z934,Z4539,Z934,Z934⟩,⟨(R u93 Z1583 93),Z6012,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2411 109),Z7313,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3326⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3671,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z1193,(R Z4844 u72 72),Z1193,Z1193⟩,⟨Z1859,(R Z6580 u52 52),Z1859,Z1859⟩,⟨(R u113 Z2714 113),(R Z7552 u52 52),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z3974 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1347,Z5008,Z1347,Z1347⟩,⟨Z2042,(R Z6828 u64 64),Z2042,Z2042⟩,⟨Z2871,(R Z7711 u64 64),Z2871,Z2871⟩⟩,⟨⟨Z589,Z4350,Z589,Z589⟩,⟨(R u29 Z1468 29),Z5603,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2237,Z7085,Z2237,Z2237⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7844,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u20 Z997 20),Z4599,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1655 u80 80),Z6184,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2490 49),Z7351,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3417⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27839 ok27839)
